/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance

/-!
# Pooled `KeyHistory::add` & `ChainEpochDirection::keyAdvanceLoop` (`Spqr.PoolAlloc2b`)

Part of [LibsignalBinary](../../../README.md).

Instantiates the unified `ChainRecvKeyReserve` and `ChainRecvKeyAdvance` contracts over
`PoolAlloc1.deserHeap0PoolAllocIface` (`DeserHeap0` + `prevPotPhys` / `prevPotSlots6400`):
1. `recv_prev_reserve4_pool` (`0x1f0 .. 0x208`) and `recv_prev_write4_reserve32_pool`
   (`0x208 .. 0x198`).
2. `recv_key_advance_loop_pool` (`0x1c0 .. 0x268 -> 0x268`), bounding all `steps ≤ 25,000`
   skipped-key derivations and `≤ 2,000` `KeyHistory::add` insertions within `384 * steps +
   prevPotPhys maxCap capP` bytes and `375 * steps + prevPotSlots6400 capP` slot-units.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc2b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches ReachesAt SepPersistent SepProp
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB ChainEpochDirection spqrHkdfWith
)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (
  RecvCsPreserved recv_prev_reserve4_unified recv_prev_write4_reserve32_unified
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (recv_key_advance_loop_unified)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (SpqrPoolEnv deserHeap0PoolAllocIface)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (
  prevPotPhys prevPotSlots6400 prevPot_grow_step next_key_internal_pool_atom_ok
)

/-! ## 1. Pooled `KeyHistory::add` Reserve Steps (`0x1f0 .. 0x208 .. 0x198`) -/

theorem recv_prev_reserve4_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrChainPlacement pl) (_hplRaw : SpqrRawVecPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (_hraw : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretPtr linkPtr prevPtr0 : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remExtraP remExtraS cap0 maxBase maxCap sb : Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_re : 112 + 4960 ≤ sb) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap0_le : prevBs.length ≤ cap0) (hcap0_lt63 : cap0 < 2 ^ 63)
    (hprev0_ne : prevPtr0 ≠ 0#64) (hprev0_bnd : prevPtr0.toNat + cap0 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase) (hbase_le : maxBase ≤ 524288)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x30#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx)
    (hx21 : rb.x21 = linkPtr + 0x68#64) (hx22 : rb.x22 = linkPtr)
    (hx23 : rb.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb.x24 = spF + 8#64)
    (hsimd : RecvCsPreserved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x1f0#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap0) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr0 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        (if cap0 = 0 then emp
         else ptsTo prevPtr0 .full prevBs ∗
           ptsToUninit (prevPtr0 + BitVec.ofNat 64 prevBs.length) (cap0 - prevBs.length) ∗
           MallocngBlock γ prevPtr0 cap0) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remExtraP + prevPotPhys maxCap cap0) (remExtraS + prevPotSlots6400 cap0))
      (∃ₛ (cap1 : Nat) (prevPtr1 : BitVec 64) (rb1 : AtomSep.MachineRegs),
        ⌜prevBs.length + 4 ≤ cap1 ∧ cap1 < 2 ^ 63 ∧ prevPtr1 ≠ 0#64 ∧
          prevPtr1.toNat + cap1 ≤ 2 ^ 64 ∧
          rb1.sp = spF ∧ rb1.x29 = spF + 0x30#64 ∧
          rb1.x1 = BitVec.ofNat 64 prevBs.length ∧
          rb1.x10 = BitVec.ofNat 64 cap1 ∧
          rb1.x19 = sretPtr ∧ rb1.x20.truncate 32 = idx ∧
          rb1.x21 = linkPtr + 0x68#64 ∧ rb1.x22 = linkPtr ∧
          rb1.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb1.x24 = spF + 8#64 ∧
          rb1.x25 = BitVec.zeroExtend 64 ctr' ∧
          RecvCsPreserved rb0 rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        MallocngBlock γ prevPtr1 cap1 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remExtraP + prevPotPhys maxCap cap1) (remExtraS + prevPotSlots6400 cap1)) := by
  let a := deserHeap0PoolAllocIface env gid0 ma0 m0 paFloor saFloor
  exact recv_prev_reserve4_unified a.Heap a.Block a.maxReq a.maxReq_le
    a.allocPhys a.allocSlots a.reallocPhys a.reallocSlots a.freeRefund
    (fun hp hs => a.Heap_mono hp hs) hpl hctx hcode
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) env.hplR env.hrt)
    a.alloc_ok a.realloc_ok spF sretPtr linkPtr prevPtr0 cap0 maxBase maxCap
    (remExtraP + prevPotPhys maxCap cap0) (remExtraS + prevPotSlots6400 cap0) sb
    (fun c => remExtraP + prevPotPhys maxCap c) (fun c => remExtraS + prevPotSlots6400 c)
    prevBs ctr' idx maxOoo rb0 rb
    hsp_al hsp_bnd (by dsimp only [a, deserHeap0PoolAllocIface]; omega) hsb_re hlink_bnd
    hcap0_le hcap0_lt63 hprev0_ne hprev0_bnd hlen_36 hmaxCap_eq
    (by dsimp only [a, deserHeap0PoolAllocIface]; rw [← hmaxCap_eq]
        exact Nat.max_le.mpr ⟨by omega, by decide⟩)
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    (fun hc0 => by
      subst hc0
      have ⟨_, _, hpotP, hpotS⟩ :=
        prevPot_grow_step (oldCap := 0) (reqCap := 4) (by omega) (by omega) hbase_le hmaxCap_eq
      dsimp only [a, deserHeap0PoolAllocIface]
      exact ⟨by omega, by omega, by omega, by omega⟩)
    (fun _ hsm => by
      have ⟨_, _, hpotP, hpotS⟩ :=
        prevPot_grow_step hsm (reqCap := prevBs.length + 4) (by omega) hbase_le hmaxCap_eq
      dsimp only [a, deserHeap0PoolAllocIface]
      exact ⟨by omega, by omega, by omega, by omega⟩)
    hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hsimd

theorem recv_prev_write4_reserve32_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrChainPlacement pl) (_hplRaw : SpqrRawVecPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (_hraw : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretPtr linkPtr prevPtr1 : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remExtraP remExtraS cap1 maxBase maxCap sb : Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb1 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsb_re : 112 + 4960 ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap1_ge4 : prevBs.length + 4 ≤ cap1) (hcap1_lt63 : cap1 < 2 ^ 63)
    (hprev1_ne : prevPtr1 ≠ 0#64) (hprev1_bnd : prevPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase) (hbase_le : maxBase ≤ 524288)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hsp : rb1.sp = spF) (hx29 : rb1.x29 = spF + 0x30#64)
    (hx1 : rb1.x1 = BitVec.ofNat 64 prevBs.length)
    (hx10 : rb1.x10 = BitVec.ofNat 64 cap1)
    (hx19 : rb1.x19 = sretPtr) (hx20 : rb1.x20.truncate 32 = idx)
    (hx21 : rb1.x21 = linkPtr + 0x68#64) (hx22 : rb1.x22 = linkPtr)
    (hx23 : rb1.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb1.x24 = spF + 8#64)
    (hx25 : rb1.x25 = BitVec.zeroExtend 64 ctr')
    (hsimd : RecvCsPreserved rb0 rb1) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        MallocngBlock γ prevPtr1 cap1 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remExtraP + prevPotPhys maxCap cap1) (remExtraS + prevPotSlots6400 cap1))
      (∃ₛ (cap2 : Nat) (prevPtr2 : BitVec 64) (rb2 : AtomSep.MachineRegs),
        ⌜prevBs.length + 36 ≤ cap2 ∧ cap2 < 2 ^ 63 ∧ prevPtr2 ≠ 0#64 ∧
          prevPtr2.toNat + cap2 ≤ 2 ^ 64 ∧
          rb2.sp = spF ∧ rb2.x29 = spF + 0x30#64 ∧
          rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4) ∧
          rb2.x9 = prevPtr2 ∧
          rb2.x19 = sretPtr ∧ rb2.x20.truncate 32 = idx ∧
          rb2.x21 = linkPtr + 0x68#64 ∧ rb2.x22 = linkPtr ∧
          rb2.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb2.x24 = spF + 8#64 ∧
          RecvCsPreserved rb0 rb2⌝ ∗
        ctx ∗ regsOwn rb2 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
          (cap2 - (prevBs.length + 4)) ∗
        MallocngBlock γ prevPtr2 cap2 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remExtraP + prevPotPhys maxCap cap2) (remExtraS + prevPotSlots6400 cap2)) := by
  let a := deserHeap0PoolAllocIface env gid0 ma0 m0 paFloor saFloor
  exact recv_prev_write4_reserve32_unified a.Heap a.Block a.maxReq a.maxReq_le
    a.reallocPhys a.reallocSlots a.freeRefund (fun hp hs => a.Heap_mono hp hs)
    hpl hctx hcode a.realloc_ok spF sretPtr linkPtr prevPtr1 cap1 maxBase maxCap
    (remExtraP + prevPotPhys maxCap cap1) (remExtraS + prevPotSlots6400 cap1) sb
    (fun c => remExtraP + prevPotPhys maxCap c) (fun c => remExtraS + prevPotSlots6400 c)
    prevBs ctr' idx maxOoo rb0 rb1
    hsp_al hsb_re hlink_bnd hcap1_ge4 hcap1_lt63 hprev1_ne hprev1_bnd
    hlen_36 hmaxCap_eq
    (by dsimp only [a, deserHeap0PoolAllocIface]; rw [← hmaxCap_eq]
        exact Nat.max_le.mpr ⟨by omega, by decide⟩)
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    (fun hsm => by
      have ⟨_, _, hpotP, hpotS⟩ :=
        prevPot_grow_step hsm (reqCap := (prevBs.length + 4) + 32) (by omega) hbase_le hmaxCap_eq
      dsimp only [a, deserHeap0PoolAllocIface]
      exact ⟨by omega, by omega, by omega, by omega⟩)
    hsp hx29 hx1 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hsimd

/-! ## 2. Pooled `ChainEpochDirection::keyAdvanceLoop` (`0x1c0 .. 0x268 -> 0x268`) -/

private theorem reachesAt_frame_exists3 {onExit : ProcessOutcome → Prop} {pc0 pc1 : BitVec 64}
    {α β γ' : Type} {P : α → β → γ' → Prop} {A1 A2 R : SepProp} {B1 B2 : α → β → γ' → SepProp}
    (hpre : A2 ⊢ A1 ∗ R)
    (hpost : ∀ a b c, B1 a b c ∗ R ⊢ B2 a b c)
    (hr : ReachesAt onExit pc0 pc1 A1
      (∃ₛ (a : α) (b : β) (c : γ'), ⌜P a b c⌝ ∗ B1 a b c)) :
    ReachesAt onExit pc0 pc1 A2
      (∃ₛ (a : α) (b : β) (c : γ'), ⌜P a b c⌝ ∗ B2 a b c) := by
  refine ReachesAt.conseq hpre ?_ (ReachesAt.frame R hr)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun a => Entails.trans ?_ (sepExists_intro _ a)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun b => Entails.trans ?_ (sepExists_intro _ b)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun c => Entails.trans ?_ (sepExists_intro _ c)
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (hpost a b c))

theorem recv_key_advance_loop_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {hkdfStackNeed : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrChainPlacement pl) (hplRaw : SpqrRawVecPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hhkdf : ∀ (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F shaInv dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (spF sretPtr linkPtr nextPtr : BitVec 64)
    (idx : BitVec 32) (params : ChainParamsPB)
    (gid0 ma0 m0 paFloor saFloor remBaseP remBaseS maxBase maxCap sb : Nat)
    (self1 : ChainEpochDirection) (rb0 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_nki : 176 + (96 + 4880) + hkdfStackNeed + 1680 ≤ sb)
    (hsb_re : 112 + 4960 ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64)
    (hbase_le : maxBase ≤ 524288)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection)
      (rb : AtomSep.MachineRegs),
      self.ctr.toNat + 1 + steps = idx.toNat →
      self.next.length = 32 →
      self.prev.data.length + 36 * Nat.min steps params.maxOooKeysOrDefault.toNat ≤ maxBase →
      self.prev.data.length ≤ capP →
      capP < 2 ^ 63 →
      prevPtr ≠ 0#64 →
      prevPtr.toNat + capP ≤ 2 ^ 64 →
      ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) self idx params = .ok self1 →
      rb.sp = spF →
      rb.x29 = spF + 0x30#64 →
      rb.x8.truncate 32 = self.ctr →
      rb.x19 = sretPtr →
      rb.x20.truncate 32 = idx →
      rb.x21 = linkPtr + 0x68#64 →
      rb.x22 = linkPtr →
      rb.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault →
      rb.x24 = spF + 8#64 →
      RecvCsPreserved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
        (pl.atomAddr chainRecvKeyAtom.id + 0x268#64)
        (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗
          (if capP = 0 then emp
           else ptsTo prevPtr .full self.prev.data ∗
             ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length)
               (capP - self.prev.data.length) ∗
             MallocngBlock γ prevPtr capP) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remBaseP + 384 * steps + prevPotPhys maxCap capP)
            (remBaseS + 375 * steps + prevPotSlots6400 capP) ∗
          shaInv)
        (∃ₛ (capP' : Nat) (prevPtr' : BitVec 64) (rbOut : AtomSep.MachineRegs),
          ⌜self1.next.length = 32 ∧ self1.ctr.toNat + 1 = idx.toNat ∧
            self1.prev.data.length ≤ capP' ∧ capP' < 2 ^ 63 ∧
            prevPtr' ≠ 0#64 ∧ prevPtr'.toNat + capP' ≤ 2 ^ 64 ∧
            rbOut.sp = spF ∧ rbOut.x29 = spF + 0x30#64 ∧
            rbOut.x8.truncate 32 = self1.ctr ∧
            rbOut.x19 = sretPtr ∧ rbOut.x20.truncate 32 = idx ∧
            rbOut.x21 = linkPtr + 0x68#64 ∧ rbOut.x22 = linkPtr ∧
            rbOut.x23 = BitVec.zeroExtend 64 params.maxOooKeysOrDefault ∧
            RecvCsPreserved rb0 rbOut⌝ ∗
          ctx ∗ regsOwn rbOut ∗ AtomSep.StackBelow spF sb ∗
          ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self1.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
          (if capP' = 0 then emp
           else ptsTo prevPtr' .full self1.prev.data ∗
             ptsToUninit (prevPtr' + BitVec.ofNat 64 self1.prev.data.length)
               (capP' - self1.prev.data.length) ∗
             MallocngBlock γ prevPtr' capP') ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remBaseP remBaseS ∗
          shaInv) := by
  intro steps capP prevPtr self rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
    hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
  have hmain := recv_key_advance_loop_unified F
    (fun p s => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p s ∗ shaInv)
    (MallocngBlock γ) (fun hp hs => sepConj_mono_left shaInv (deserHeap0_mono γ pl hp hs))
    hpl hcode 384 375 0 0 384 375 (by omega) (by omega)
    (prevPotPhys maxCap) (prevPotSlots6400) spF sretPtr linkPtr nextPtr idx params
    remBaseP remBaseS maxBase sb self1 rb0 hsp_al hsp_bnd hsb_nki hlink_bnd hnext_bnd
    (fun next ctr pa sa =>
      next_key_internal_pool_atom_ok F shaInv env (spF + 8#64) nextPtr (linkPtr + 0x68#64)
        next ctr gid0 ma0 m0 paFloor saFloor pa sa hkdfStackNeed
        hpl hctx hro_cst32 hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
        hmemcpy hhkdf)
    (fun prevPtr0 cap0 remP remS prevBs ctr' rb1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      simp only [Nat.add_zero]
      exact reachesAt_frame_exists3 (R := shaInv) (by sep_perm) (fun _ _ _ => by sep_perm)
        (recv_prev_reserve4_pool env hpl hplRaw hctx hraw hcode spF sretPtr linkPtr prevPtr0
          gid0 ma0 m0 paFloor saFloor remP remS cap0 maxBase maxCap sb prevBs ctr' idx
          params.maxOooKeysOrDefault rb0 rb1 hsp_al hsp_bnd hsb_re hlink_bnd
          h1 h2 h3 h4 h5 hbase_le hmaxCap_eq h6 h7 h8 h9 h10 h11 h12 h13 h14))
    (fun prevPtr1 cap1 remP remS prevBs ctr' rb1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 => by
      simp only [Nat.add_zero]
      exact reachesAt_frame_exists3 (R := shaInv) (by sep_perm) (fun _ _ _ => by sep_perm)
        (recv_prev_write4_reserve32_pool env hpl hplRaw hctx hraw hcode spF sretPtr linkPtr prevPtr1
          gid0 ma0 m0 paFloor saFloor remP remS cap1 maxBase maxCap sb prevBs ctr' idx
          params.maxOooKeysOrDefault rb0 rb1 hsp_al hsb_re hlink_bnd
          h1 h2 h3 h4 h5 hbase_le hmaxCap_eq h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17))
    steps capP prevPtr self rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
    hloop hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
  exact hmain

end LibsignalBinary.Proofs.Spqr.PoolAlloc2b
