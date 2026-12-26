/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKey
import LibsignalBinary.Proofs.Spqr.PoolAlloc2b

/-!
# Pooled `Chain::recv_key` Cost Model & `ctr < idx` Path (`Spqr.PoolAlloc2c`)

Part of [LibsignalBinary](../../../README.md).

Defines the pooled `Chain::recv_key` cost model (`CHAIN_RECV_KEY_POOL_PHYS = 12,000,000` B,
`CHAIN_RECV_KEY_POOL_SLOTS = 1,620` VMA slots under `chainRecvKeySmallB`) and proves
`recv_key_gt_ac_pool` (`0xac .. return`) over `SpqrPoolEnv.mShared` via
`ChainRecvKey.recv_key_gt_ac_gen` and `PoolAlloc2b.recv_key_advance_loop_pool`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch ChainResult KeyHistory ChainEpoch Chain
  SpqrApiError SpqrApiResult spqrHkdfWith
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (deserHeap0_mono)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym SpqrByteVecOwn ChainOwn ByteVecResultOwn
)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom hkdfToSliceCallSpec
  SpqrChainCodeCtx
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (
  chainRecvKeyExcept chainRecvKeyPhysCost chainRecvKeySlotsCost
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (
  exactAbiPost reaches_exactAbiPost RecvLinkCtx RecvChainRest
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail (
  CalleeSavedSlotsRecv128 recv_key_tail_268
)
open LibsignalBinary.Proofs.Spqr.ChainRecvKey (recv_key_gt_ac_gen)
open LibsignalBinary.Proofs.Spqr.Chain (ChainPlacement ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (ChainRecvKeyPostOwn chainRecvKeySpec)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (
  mSharedSha mSharedSha_block mSharedSha_heap
  prevPotPhys prevPotSlots6400 prevPotPhys_le prevPotSlots6400_le
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2b (recv_key_advance_loop_pool)

/-! ## 1. Pooled `Chain::recv_key` Cost Model & Pure Bridges -/

/-- Pooled marginal physical-byte budget (`12.0 MB`) for `Chain::recv_key` on `mShared`. -/
@[expose] def CHAIN_RECV_KEY_POOL_PHYS : Nat := 12000000

/-- Pooled marginal VMA-slot budget (`1,620` slots) for `Chain::recv_key` on `mShared`. -/
@[expose] def CHAIN_RECV_KEY_POOL_SLOTS : Nat := 1620

/-- Stack requirement (`16,800 + hkdfSN` B) for `Chain::recv_key` on `mShared`. -/
@[expose] def chainRecvKeyPoolSN (hkdfSN : Nat) : Nat :=
  304 + 4976 + hkdfSN + 4880 + 4960 + 1680

/-- Decidable tightness guard satisfied by every `TopStateTight` / `ChainOk` + `RecvSmallTight`
chain (`maxJumpOrDefault ≤ 25,000`, `maxOooKeysOrDefault ≤ 2,000`, `prev.data.length ≤ 79,236`). -/
@[expose] def chainRecvKeySmallB (ch : Chain) : Bool :=
  decide (ch.params.maxJumpOrDefault.toNat ≤ 25000 ∧
    ch.params.maxOooKeysOrDefault.toNat ≤ 2000 ∧
    ∀ l ∈ ch.links, l.recv.prev.data.length ≤ 79236)

/-- Upper bound on `Nat.max (2 * l.recv.prev.data.length) 8` across all links of `ch` (used only
on the out-of-band `chainRecvKeySmallB ch = false` fallback). -/
@[expose] def chainMaxPrev2 (ch : Chain) : Nat :=
  ch.links.foldr (fun l acc => Nat.max (Nat.max (2 * l.recv.prev.data.length) 8) acc) 8

theorem mem_le_chainMaxPrev2 {ch : Chain} {l : ChainEpoch} (hl : l ∈ ch.links) :
    Nat.max (2 * l.recv.prev.data.length) 8 ≤ chainMaxPrev2 ch := by
  unfold chainMaxPrev2
  suffices ∀ (ls : List ChainEpoch), l ∈ ls →
      Nat.max (2 * l.recv.prev.data.length) 8 ≤
        ls.foldr (fun x acc => Nat.max (Nat.max (2 * x.recv.prev.data.length) 8) acc) 8 from
    this ch.links hl
  intro ls hmem
  induction ls with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- Pooled physical-byte cost function for `SpqrTopApiDeps.chainRecvKeyPhys`. -/
@[expose] def chainRecvKeyPoolPhys (ch : Chain) (epoch : Epoch) (idx : BitVec 32) : Nat :=
  if chainRecvKeySmallB ch then CHAIN_RECV_KEY_POOL_PHYS
  else chainRecvKeyPhysCost ch epoch idx + chainMaxPrev2 ch

/-- Pooled VMA-slot cost function for `SpqrTopApiDeps.chainRecvKeySlots`. -/
@[expose] def chainRecvKeyPoolSlots (ch : Chain) (epoch : Epoch) (idx : BitVec 32) : Nat :=
  if chainRecvKeySmallB ch then CHAIN_RECV_KEY_POOL_SLOTS
  else chainRecvKeySlotsCost ch epoch idx

theorem not_chain_isPanic_of_api {F : ShaCompress} {ch : Chain} {ep : Epoch} {idx : BitVec 32}
    (h : !(SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) ep idx)).isPanic = true) :
    !(ch.recvKey (spqrHkdfWith F) ep idx).isPanic = true := by
  cases hr : ch.recvKey (spqrHkdfWith F) ep idx with
  | ok _ => rfl
  | error ce =>
    cases ce with
    | err _ => rfl
    | panic p =>
      rw [hr] at h
      simp [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError,
        SpqrApiResult.isPanic, SpqrApiError.isPanic] at h

theorem except_post_to_api_post (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
    (pa sa pn sn pa' sa' : Nat)
    (hnoP : !(SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) ep idx)).isPanic = true)
    (hpa : pa - pn ≤ pa') (hsa : sa - sn ≤ sa') :
    (match chainRecvKeyExcept F ch ep idx with
     | .ok (ch', outKey) =>
       ChainOwn block selfPtr .full ch' ∗
       ByteVecResultOwn block sretPtr .full (.ok outKey) ∗
       heap pa' sa'
     | .error err =>
       ChainOwn block selfPtr .full ch ∗
       ByteVecResultOwn block sretPtr .full (.error err) ∗
       heap pa' sa') ⊢
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜pa - pn ≤ physAfter ∧ sa - sn ≤ slotsAfter⌝ ∗
      ChainRecvKeyPostOwn block sretPtr selfPtr
        (SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) ep idx)) ∗
      heap physAfter slotsAfter := by
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa')
  refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
  cases hr : ch.recvKey (spqrHkdfWith F) ep idx with
  | ok pair =>
    rcases pair with ⟨ch', rawKey⟩
    simp only [chainRecvKeyExcept, hr, SpqrApiResult.ofChainResult, ChainRecvKeyPostOwn]
    sep_perm
  | error ce =>
    cases ce with
    | err err =>
      simp only [chainRecvKeyExcept, hr, SpqrApiResult.ofChainResult,
        SpqrApiError.ofChainError, ChainRecvKeyPostOwn]
      refine Entails.trans ?_
        (sepConj_mono_left (heap pa' sa') (sepExists_intro _ ch))
      sep_perm
    | panic p =>
      rw [hr] at hnoP
      simp [SpqrApiResult.ofChainResult, SpqrApiError.ofChainError,
        SpqrApiResult.isPanic, SpqrApiError.isPanic] at hnoP

theorem epochIdx_ok_bounds {ch : Chain} {epoch : Epoch} {epochIndex : Nat}
    (hepoch : ch.epochIdx epoch = .ok epochIndex) :
    ¬ (epoch > ch.currentEpoch) ∧
      (ch.currentEpoch - epoch).toNat < ch.links.length ∧
      epochIndex = ch.links.length - 1 - (ch.currentEpoch - epoch).toNat ∧
      epochIndex < ch.links.length := by
  unfold Chain.epochIdx at hepoch
  split at hepoch
  · cases hepoch
  · rename_i hng; dsimp only at hepoch
    split at hepoch
    · cases hepoch
    · rename_i hnb; cases hepoch; exact ⟨hng, Nat.lt_of_not_ge hnb, rfl, by omega⟩

/-! ## 2. Pooled `targetLink.recv.ctr < idx` Path (`0xac .. return`) -/

section ChainRecvKeyGtAcPoolProof
attribute [local irreducible] spqrHkdfWith

theorem recv_key_gt_ac_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {hs : Nat}
    (F : ShaCompress) (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : ChainPlacement pl) (hplRaw : SpqrRawVecPlacement pl)
    (hctxCh : ctx ⊢ SpqrChainCodeCtx pl) (hraw : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (deps : ChainExtDeps onExit pl ctx F (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor)
      4976 hs 4880 4960 1680)
    (hhkdf_sha : ∀ (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F shaInv dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (c : RecvLinkCtx (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor))
    (rb : AtomSep.MachineRegs) (paAvail saAvail : Nat)
    (hgt_ctr : c.targetLink.recv.ctr < c.idx)
    (hnoP_api : !(SpqrApiResult.ofChainResult
      (c.ch.recvKey (spqrHkdfWith F) c.epoch c.idx)).isPanic = true)
    (hp_need : chainRecvKeyPoolPhys c.ch c.epoch c.idx ≤ paAvail)
    (hs_need : chainRecvKeyPoolSlots c.ch c.epoch c.idx ≤ saAvail)
    (hcase : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault ∨
      chainRecvKeySmallB c.ch = true)
    (hsp : rb.sp = c.rb0.sp - 128#64) (hx29 : rb.x29 = c.rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = c.selfPtr) (hx8 : rb.x8.truncate 32 = c.targetLink.recv.ctr)
    (hx10 : rb.x10.truncate 32 = c.ch.params.maxOooKeys) (hx19 : rb.x19 = c.sretPtr)
    (hx20 : rb.x20.truncate 32 = c.idx) (hx21 : rb.x21 = c.linkPtr + 0x68#64)
    (hx22 : rb.x22 = c.linkPtr) (hcs : RecvCsPreserved c.rb0 rb) :
    let m := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
    let stackNeed := chainRecvKeyPoolSN hs
    let spF := c.rb0.sp - 128#64
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
        ptsToUninit spF 48 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
        SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full c.targetLink.recv.next ∗
        ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
        ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
        ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 c.targetLink.recv.prev.data.length) ∗
        ptsToU32 (c.linkPtr + 0x68#64) .full c.targetLink.recv.ctr ∗
        (if c.capP = 0 then emp
         else ptsTo c.prevPtr .full c.targetLink.recv.prev.data ∗
           ptsToUninit (c.prevPtr + BitVec.ofNat 64 c.targetLink.recv.prev.data.length)
             (c.capP - c.targetLink.recv.prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
        RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus ∗
        ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail)
      (exactAbiPost c.rb0
        (chainRecvKeySpec F m.Heap (MallocngBlock γ) c.sretPtr c.selfPtr c.ch c.epoch c.idx
          paAvail saAvail (chainRecvKeyPoolPhys c.ch c.epoch c.idx)
          (chainRecvKeyPoolSlots c.ch c.epoch c.idx) stackNeed)) := by
  intro m stackNeed spF
  have hm_blk : m.Block = MallocngBlock γ := mSharedSha_block env shaInv _ _ _ _ _
  refine recv_key_gt_ac_gen (F := F) hcode c rb paAvail saAvail stackNeed _ rfl
    (by unfold stackNeed chainRecvKeyPoolSN; omega) hgt_ctr (not_chain_isPanic_of_api hnoP_api)
    hsp hx29 hx1 hx8 hx10 hx19 hx20 hx21 hx22 hcs ?_ ?_
  · intro _ hexc_j _
    dsimp only [chainRecvKeySpec]
    have hpost := except_post_to_api_post F m.Heap (MallocngBlock γ) c.sretPtr c.selfPtr
      c.ch c.epoch c.idx paAvail saAvail
      (chainRecvKeyPoolPhys c.ch c.epoch c.idx) (chainRecvKeyPoolSlots c.ch c.epoch c.idx)
      paAvail saAvail hnoP_api (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [hexc_j, ← hm_blk] at hpost; dsimp only at hpost
    exact Entails.trans (by sep_perm) hpost
  · intro hjump capN nextPtr self1 prevGc rb1c0 hnext_recv_len hcN_le hcN_lt63 hnext_ne
      hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok hsp1 hx29_1 hx8_1 hx19_1 hx20_1 hx21_1
      hx22_1 hx23_1 hx24_1 hcs1
    have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
    have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := by
      dsimp only [spF]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ c.rb0.sp.toNat; omega)]; rfl
    have hspF_al : spF.toNat % 16 = 0 := by omega
    have hspF_bnd48 : spF.toNat + 0x30 ≤ 2 ^ 64 := by omega
    have hsmall : chainRecvKeySmallB c.ch = true := hcase.resolve_left hjump
    obtain ⟨hjump25k, hooo2k, hlinks79k⟩ :
        c.ch.params.maxJumpOrDefault.toNat ≤ 25000 ∧
          c.ch.params.maxOooKeysOrDefault.toNat ≤ 2000 ∧
          ∀ l ∈ c.ch.links, l.recv.prev.data.length ≤ 79236 := by
      unfold chainRecvKeySmallB at hsmall; exact of_decide_eq_true hsmall
    have hprev79k : c.targetLink.recv.prev.data.length ≤ 79236 :=
      hlinks79k c.targetLink (List.mem_of_getElem? c.hlink_ok)
    have hctr_lt_idx : c.targetLink.recv.ctr.toNat < c.idx.toNat := BitVec.lt_def.mp hgt_ctr
    have hdiff_le25k : c.idx.toNat - c.targetLink.recv.ctr.toNat ≤ 25000 := by
      have hsub_le : (c.idx - c.targetLink.recv.ctr).toNat ≤ c.ch.params.maxJumpOrDefault.toNat := by
        dsimp only [GT.gt] at hjump
        exact BitVec.le_def.mp (by bv_omega : c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault)
      rw [BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt_ctr)] at hsub_le; omega
    let steps := c.idx.toNat - c.targetLink.recv.ctr.toNat - 1
    have hsteps_le25k : steps ≤ 25000 := by omega
    have hcostP : chainRecvKeyPoolPhys c.ch c.epoch c.idx = CHAIN_RECV_KEY_POOL_PHYS := by
      simp [chainRecvKeyPoolPhys, hsmall]
    have hcostS : chainRecvKeyPoolSlots c.ch c.epoch c.idx = CHAIN_RECV_KEY_POOL_SLOTS := by
      simp [chainRecvKeyPoolSlots, hsmall]
    have hp_avail : 12000000 ≤ paAvail := by rw [hcostP] at hp_need; exact hp_need
    have hs_avail : 1620 ≤ saAvail := by rw [hcostS] at hs_need; exact hs_need
    let self0 := if c.idx > c.targetLink.recv.ctr + c.ch.params.maxOooKeysOrDefault then
      { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } else c.targetLink.recv
    have hctr0_eq : self0.ctr = c.targetLink.recv.ctr := by dsimp only [self0]; split <;> rfl
    have hprev0_le : self0.prev.data.length ≤ c.targetLink.recv.prev.data.length := by
      dsimp only [self0, KeyHistory.clear]; split <;> simp
    have hmin_le2k : Nat.min steps c.ch.params.maxOooKeysOrDefault.toNat ≤ 2000 :=
      Nat.le_trans (Nat.min_le_right _ _) hooo2k
    have hpotP_le : 384 * steps + prevPotPhys 302472 c.capP ≤ 11330000 := by
      have := prevPotPhys_le 302472 c.capP; omega
    have hpotS_le : 375 * steps + prevPotSlots6400 c.capP ≤ 6400 * 1550 := by
      have := prevPotSlots6400_le c.capP; omega
    let paRem := paAvail - 11330000
    let saRem := saAvail - 1550
    have hcarve := Entails.trans
      (sharedPool_to_deserHeap0 env (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor)
        (pa := paAvail) (sa := saAvail) (dP := 11330000) (dS := 1550)
        (by omega) (by omega))
      (deserHeap0_mono γ pl (paFloor := paFloor + paRem) (saFloor := saFloor + saRem)
        (remPhys := 11330000) (remPhys' := 0 + 384 * steps + prevPotPhys 302472 c.capP)
        (remSlots6400 := 6400 * 1550) (remSlots6400' := 0 + 375 * steps + prevPotSlots6400 c.capP)
        (by omega) (by omega))
    dsimp only [m, mSharedSha_heap]
    sep_rw [hcarve]
    have hadv := recv_key_advance_loop_pool F shaInv env hpl hplRaw hctxCh hraw
      hcode deps.ro_cst32 hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1
      hmemcpy hhkdf_sha spF c.sretPtr c.linkPtr nextPtr c.idx c.ch.params
      gid0 ma0 m0 (paFloor + paRem) (saFloor + saRem) 0 0 151236 302472 (stackNeed - 128)
      self1 c.rb0 hspF_al hspF_bnd48
      (by unfold stackNeed chainRecvKeyPoolSN; omega)
      (by unfold stackNeed chainRecvKeyPoolSN; omega)
      c.hlink_bnd (by omega) (by decide) (by decide)
      steps c.capP c.prevPtr self0 rb1c0
      (by rw [hctr0_eq]; omega) hn0_len (by omega)
      (Nat.le_trans hprev0_le c.hprev_le) c.hcapP_lt63 c.hprev_ne c.hprev_bnd
      hloop_ok hsp1 hx29_1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hcs1
    rw [hm_blk]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hadv ?_
    sym_open_inv as ⟨capP', prevPtr', rbOut, hnext1_len, hctr1_step, hprev1_le, hcapP'_lt63,
      hp'_ne, hp'_bnd, hsp_o, hx29_o, hx8_o, hx19_o, _, hx21_o, hx22_o, hx23_o, hcs_o⟩
    sep_rw [deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor paRem saRem 0 0]
    have hcost_tail : mallocPhysCost 35 + mallocPhysCost 32 = 265360 := by decide
    have hsl_tail : mallocSlotsCost 35 + mallocSlotsCost 32 = 64 := by decide
    have htail := recv_key_tail_268 (stackNeed := stackNeed) F m hpl
      hctxCh hcode deps.ro_cst32 deps.ro_cst16_100 deps.slice_concat_ok deps.hkdf_ok
      deps.shim_ok deps.alloc_ok deps.dealloc_ok
      c.sretPtr c.selfPtr c.bufPtr c.linkPtr nextPtr prevPtr'
      c.cap c.head c.epochIndex capN capP' paRem saRem
      c.ch c.targetLink c.idx self1 prevGc c.padSelf c.padR c.Rfocus c.rb0 rbOut
      hsp0 hsp_ge
      (by unfold stackNeed chainRecvKeyPoolSN; omega)
      (by unfold stackNeed chainRecvKeyPoolSN; omega)
      c.hsret_bnd c.hself_bnd c.hlink_bnd (by omega) hnext_ne
      hcN_le hcN_lt63 hnext_cap_bnd
      hnext1_len hctr1_step hprev1_le hcapP'_lt63 hp'_ne hp'_bnd
      hgc_ok c.hpadSelf c.hpadR c.hrep_focus
      (by dsimp only [paRem]; omega) (by dsimp only [saRem]; omega)
      hsp_o hx29_o hx8_o hx19_o hx21_o hx22_o hx23_o hcs_o
    dsimp only [RecvChainRest]
    rw [← hm_blk]
    refine reaches_exactAbiPost
      (Reaches.mono_pre (by dsimp only [m, mSharedSha_heap, paRem, saRem]; sep_perm) htail)
      fun _ => ?_
    dsimp only [chainRecvKeySpec]
    apply sepExists_elim; intro n'; apply sepExists_elim; intro ok'
    apply sepExists_elim; intro c'; apply pure_sepConj_elim_left; intro hnki'
    have hpost := except_post_to_api_post F m.Heap (MallocngBlock γ) c.sretPtr c.selfPtr
      c.ch c.epoch c.idx paAvail saAvail
      (chainRecvKeyPoolPhys c.ch c.epoch c.idx) (chainRecvKeyPoolSlots c.ch c.epoch c.idx)
      (paRem - (mallocPhysCost 35 + mallocPhysCost 32))
      (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32))
      hnoP_api (by rw [hcostP]; dsimp only [CHAIN_RECV_KEY_POOL_PHYS, paRem]; omega)
      (by rw [hcostS]; dsimp only [CHAIN_RECV_KEY_POOL_SLOTS, saRem]; omega)
    rw [hbridge_ok n' ok' c' hnki', ← hm_blk] at hpost
    dsimp only [m] at hpost ⊢
    exact Entails.trans (by sep_perm) hpost

end ChainRecvKeyGtAcPoolProof

end LibsignalBinary.Proofs.Spqr.PoolAlloc2c
