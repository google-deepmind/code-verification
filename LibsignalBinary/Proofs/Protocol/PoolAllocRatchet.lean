/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# Pooled `RatchetState::consume_message_key` (`P109`) in `64 MiB / 32,768 Slots` (`Protocol.PoolAllocRatchet`)

Part of [LibsignalBinary](../../../README.md).

Closes `RatchetState::consume_message_key` (`P109`) under `rs.maxForwardJumps ≤ 25000` in
`CONSUME_MK_POOL_PHYS = 67,108,864` B (`64 MiB`) and `CONSUME_MK_POOL_SLOTS = 32,768` VMA slots.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName StackBelow SepProp SepPersistent Entails Reaches regsOwn
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memmoveInBufSpec
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (divergeSpec divergeSpec_frameX16 divergeSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey ReceiverChain RatchetState
  MessageType maxMessageKeys)
open CryptoVerification.SessionModel (ChainsOk chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1 chainStepN_index_eq
  index_toNat_add_sub_eq findReceiverChainIndex_set_thm getElem?_set_eq_of_some set_set_eq
  consumeMessageKey_advance_thm consumeMessageKey_panic_iff_thm)
open CryptoVerification.SignalSession (cliAbortStderrBanners)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK PANIC_HOOK_HEAP_PHYS
  PANIC_HOOK_HEAP_SLOTS CliPanicLocContracts PanicLocationAt panicBannerBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolConsumeMkCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt ChainKeyAt OptSenderChainAt
  VecProtoChainOwn RatchetStateOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto sha256CompressBlocksCallSpec sha512CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec_frameX16
  hmacSha256Spec_frameX30 hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_pure_4th
  reaches_forget_ptsTo ofNat64_toNat memcpy_in_rt simdCsEq_refl simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom
  ratchetConsumeMessageKeySym findReceiverChainIndexSpec_frameX16
  findReceiverChainIndexSpec_frameX30 intro_ro_atom find_receiver_chain_index_atom_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMessageKeySpec
  ratchetConsumeMessageKeySpec_frameX16 ratchetConsumeMessageKeySpec_frameX30
  ratchetConsumeMkStackNeed ConsumeSavedRegs)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (optionExpectAtSpec optionExpectAt_of_hook StepIterRegs)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicPlacement
  ProtocolRatchetPanicRoCtx ProtocolRatchetPanicCoreRoCtx panicConstAtSpec
  panicConstAddAt_of_hook optionExpectAt_of_loc panicConstAddAt_of_loc
  protocolRatchetPanic_contexts protocolRatchetPanicCore_contexts
  protocolRatchetPanicRoCtx_to_core)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2 (consume_post_loop_at_50c reach_344_from_288
  split_entry_frame_480 split_288_stack merge_96_to_160)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2 (ratchetConsumeMessageKeyAbortSpec
  ratchetConsumeMessageKeyAbortSpec_frameX16 ratchetConsumeMessageKeyAbortSpec_frameX30
  ratchet_consume_message_key_abort_at_atom_ok)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore mallocngWithFrame_block
  mallocngWithFrame_mallocStackNeed mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
  hmacSha256_frame_left non_loop_budget_le_pool pooled_advance_chain_loop_at_360
)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
  str1_1_off4dAtom)

export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 (RatchetPoolHeap enter_ratchetPoolHeap
  ratchetPoolHeap_seed_mono exit_ratchetPoolHeap mkRatchetPoolIface)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 (ratchetGrowPhys ratchetGrowSlots
  ratchetGrowPhys_le ratchetGrowSlots_le)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore
)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  mallocngWithFrame_block mallocngWithFrame_mallocStackNeed
  mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
)

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30

private theorem ph_phys_le_2mp32 : PANIC_HOOK_HEAP_PHYS ≤ 2 * mallocPhysCost 32 := by decide
private theorem ph_slots_le_2ms32 : PANIC_HOOK_HEAP_SLOTS ≤ 2 * mallocSlotsCost 32 := by decide
private theorem ph_phys_le_pool_sub32 : PANIC_HOOK_HEAP_PHYS ≤ 67108864 - mallocPhysCost 32 := by decide
private theorem ph_slots_le_pool_sub32 : PANIC_HOOK_HEAP_SLOTS ≤ 32768 - mallocSlotsCost 32 := by decide

attribute [local irreducible]
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost

/-! ## 1. Pooled `P109` Budget Constants (`64 MiB` / `32,768` VMA Slots) -/

/-- Pooled per-call physical-memory budget (`64 MiB` = `67,108,864` B) for `consume_message_key`. -/
@[expose] def CONSUME_MK_POOL_PHYS : Nat := 67108864

/-- Pooled per-call VMA-slot budget (`32,768` slots) for `consume_message_key`. -/
@[expose] def CONSUME_MK_POOL_SLOTS : Nat := 32768

/-- Lifts `ProtocolExtCrypto` on `fun _ _ => heapFrame` to `fun pa sa => heap0 pa sa ∗ heapFrame`. -/
theorem protocolExtCrypto_frame_left {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap0 : Nat → Nat → SepProp} {heapFrame : SepProp}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (h : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps) :
    ProtocolExtCrypto onExit pl ctx (fun pa sa => heap0 pa sa ∗ heapFrame) F Rep kyberDecaps where
  decaps_len := h.decaps_len
  sha256_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
    abiCallOk_frame_conseq (heap0 pa sa) (h.sha256_compress_ok pa sa stPtr blkPtr dqBlk st n bs)
      (Nat.le_refl _)
      (fun _ => Entails.of_eq (by dsimp only [sha256CompressBlocksCallSpec]; sep_perm))
      (fun _ _ => Entails.of_eq (by dsimp only [sha256CompressBlocksCallSpec]; sep_perm))
  sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
    abiCallOk_frame_conseq (heap0 pa sa) (h.sha512_compress_ok pa sa stPtr blkPtr dqBlk st n bs)
      (Nat.le_refl _)
      (fun _ => Entails.of_eq (by dsimp only [sha512CompressBlocksCallSpec]; sep_perm))
      (fun _ _ => Entails.of_eq (by dsimp only [sha512CompressBlocksCallSpec]; sep_perm))
  x25519_dh_ok := h.x25519_dh_ok
  x25519_pub_from_static_ok := h.x25519_pub_from_static_ok
  x25519_shared_drop_ok := h.x25519_shared_drop_ok
  x25519_static_drop_ok := h.x25519_static_drop_ok
  mont_to_ed_ok := h.mont_to_ed_ok
  ed_torsion_free_ok := h.ed_torsion_free_ok
  ed_compress_ok := h.ed_compress_ok
  ed_neg_ok := h.ed_neg_ok
  ed_dsmb_ok := h.ed_dsmb_ok
  scalar_mod_ok := h.scalar_mod_ok
  scalar_wide_ok := h.scalar_wide_ok

/-! ## 2. Top-Level Pooled `AbiCallOk` Contracts (`P109`, `64 MiB` / `32,768` Slots) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem ratchet_consume_message_key_abort_at_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed)
    (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hexpect_loop : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      PANIC_HOOK_HEAP_PHYS ≤ physAvail - mallocPhysCost 32 →
      PANIC_HOOK_HEAP_SLOTS ≤ slotsAvail - mallocSlotsCost 32 →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
        (optionExpectAtSpec
          (mallocngWithFrame (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame).Heap
          (240 + panicStack) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id) 47
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) abortPre))
    (hexpect_post : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∀ paP saP, PANIC_HOOK_HEAP_PHYS ≤ paP → PANIC_HOOK_HEAP_SLOTS ≤ saP →
        AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
          (optionExpectAtSpec
            (mallocngWithFrame (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame).Heap
            (240 + panicStack) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id) 52
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id) paP saP abortPre))
    (hadd_ovf : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
        (panicConstAtSpec (208 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) abortPre))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  by_cases hloop : ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps
  · obtain ⟨hlt_ctr, hjump_le⟩ := hloop
    have hle : ck.index ≤ counter := BitVec.le_of_lt hlt_ctr
    set stackRem := Nat.max 5120
      (Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
        (Nat.max m.freeStackNeed (240 + panicStack)))
    refine AbiCallOk.conseq
      (spec := ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed (480 + stackRem))
      hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
      Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
    have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
      Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
    have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
    have hhmac0 := fun outPtr keyPtr dataPtr dqK dqD key data =>
      hmac_sha256_atom_ok F heapFrame outPtr keyPtr dataPtr dqK dqD key data
        hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok 0 0) hmemcpy hmemset
    have hhmac := fun (paH saH : Nat) outPtr keyPtr dataPtr dqK dqD key data =>
      hmacSha256_frame_left
        (extra := (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Heap paH saH)
        (hhmac0 outPtr keyPtr dataPtr dqK dqD key data)
    have hfindIdx := fun bufPtr dqRs rcs =>
      find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk
        hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
    have hst_hmac : 5120 ≤ stackRem := Nat.le_max_left _ _
    have hst_r1 : Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
        (Nat.max m.freeStackNeed (240 + panicStack)) ≤ stackRem := Nat.le_max_right _ _
    have hst_grow : 112 + Nat.max 4880 (Nat.max 64 4960) ≤ stackRem :=
      Nat.le_trans (Nat.le_max_left _ _) hst_r1
    have hst_r2 : Nat.max m.freeStackNeed (240 + panicStack) ≤ stackRem :=
      Nat.le_trans (Nat.le_max_right _ _) hst_r1
    have hst_free : 1680 ≤ stackRem := Nat.le_trans (Nat.le_max_left _ _) hst_r2
    have hst_panic : 240 + panicStack ≤ stackRem := Nat.le_trans (Nat.le_max_right _ _) hst_r2
    have hst_alloc : m.mallocStackNeed ≤ stackRem :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left 4880 _) (Nat.le_add_left _ 112)) hst_grow
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp0_al
    dsimp only [ratchetConsumeMessageKeyAbortSpec]
    refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, _hw4, hx5, hx6,
      hsret_al, hsret_bnd, _haddr63, _haddrBnd, hdqCk, hchains, hmaxJumps64, hpn_le, hsln_le⟩ => ?_
    subst hdqCk
    have hr0 : rb0 = { rb0 with
        x8 := sretPtr, x0 := rsPtr, x1 := theirEkPtr, x2 := ckPtr,
        x5 := addrStrPtr, x6 := BitVec.ofNat 64 addrStr.length } := by
      cases rb0; dsimp only at *; rw [hx8, hx0, hx1, hx2, hx5, hx6]
    conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
    sym_open_inv as ⟨hckBnd⟩
    sym_stack_alloc 480
    have hsp_bound : 480 ≤ rb0.sp.toNat := ‹480 ≤ rb0.sp.toNat›
    have hsp_lt := rb0.sp.isLt
    simp only [Nat.add_sub_cancel_left]
    conv in regsOwn rb0 => rw [hr0]
    sym_steps to 0x004
    set spF := rb0.sp - 480#64
    have hsp_tn : spF.toNat = rb0.sp.toNat - 480 := by dsimp only [spF]; bv_omega
    have hf_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by omega
    have hsp_al : spF.toNat % 16 = 0 := by omega
    sep_rw [Entails.of_eq (split_entry_frame_480 spF)]
    sym_steps to 0x048
    rw [hw3]
    have hpack_saved :
        (ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
        ConsumeSavedRegs spF rb0 := Entails.rfl
    sep_rw [hpack_saved]
    sym_branch hhs_ctr
    · conv => enter [3]; conv in RatchetStateOwn _ _ _ _ => unfold RatchetStateOwn
      sym_open_inv as ⟨padRs, hrs176, hpadRs⟩
      sym_steps to 0x18c
      have hrepack_rs0 :
          (VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
            ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
            ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
            ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
            ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
          RatchetStateOwn m.Block rsPtr .full rs := by
        unfold RatchetStateOwn
        refine Entails.trans ?_ (sepExists_intro _ padRs)
        rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]; exact Entails.rfl
      sep_rw [hrepack_rs0]
      sym_branch hhs_jmp
      · have hpack_ck :
            (ptsTo ckPtr .full (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) .full ck.index) ⊢
            ChainKeyAt ckPtr .full ck :=
          pure_sepConj_intro_left hckBnd Entails.rfl
        sep_rw [hpack_ck]
        refine reaches_forget_ptsTo (spF + 128#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (spF + 148#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (spF + 152#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
        sep_rw [Entails.of_eq (split_288_stack spF)]
        sym_bind_regs r288
        have hw20_288 : r288.x20.truncate 32 = counter := by dsimp only [r288]; simp
        have hw28_288 : r288.x28.truncate 32 = ck.index := by dsimp only [r288]; simp
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (reach_344_from_288 rb0 r288 spF ckPtr hcode hlog rfl rfl rfl (simdCsEq_refl rb0)) ?_
        sym_open_inv as ⟨r344, h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, h3_27, h3_20, h3_28, hs344⟩
        have hx27_3 : r344.x27 = spF + 256#64 := by rw [h3_27]; dsimp only [r288]; bv_omega
        have hw20_3 : r344.x20.truncate 32 = counter := by rw [h3_20]; exact hw20_288
        have hw28_3 : r344.x28.truncate 32 = ck.index := by rw [h3_28]; exact hw28_288
        have hr3 : r344 = { r344 with
            sp := spF, x29 := spF + 384#64, x21 := ckPtr,
            x22 := sretPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
          cases r344; dsimp only at *; rw [h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, hx27_3]
        rw [hr3]
        clear h3_sp h3_fp h3_21 h3_22 h3_23 h3_26 h3_27 h3_20 h3_28 hx27_3 hw20_288 hw28_288 hr3 r288
        sym_steps to 0x34c
        sym_branch hhs_eq
        · exfalso; rw [hw28_3, hw20_3] at hhs_eq
          simp only [decide_eq_true_eq] at hhs_eq; bv_omega
        · refine Reaches.mono_pre (sepConj_mono_left _ (intro_ro_atom cst16_off170Atom hro170)) ?_
          sym_open_inv as ⟨_h170_al, h170_bnd⟩
          have h170_64 : (pl.atomAddr cst16_off170Atom.id).toNat + 16 ≤ 2 ^ 64 := by omega
          sym_steps to 0x360
          rw [show leBytes128 (word128OfBytesLE cst16_off170Atom.bytes 0) =
            leBytes64 0#64 ++ leBytes64 32#64 by decide]
          sym_bind_regs r360
          have hregs360 : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ck.index r360 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw28_3, simdCsEq_v8_15 hs344⟩
          have hpa_pool : 67108864 ≤ physAvail := Nat.le_trans hphys hpn_le
          have hsa_pool : 32768 ≤ slotsAvail := Nat.le_trans hslots hsln_le
          refine Reaches.mono_pre (by sep_frame)
            (pooled_advance_chain_loop_at_360 hplM muslDeps auxvPtr pairs randPtr rand16
              secureByte γ heapFrame F abortPre rb0 r360 spF rsPtr theirEkPtr ckPtr dqEk
              rs theirEk ck counter msgType physAvail slotsAvail panicStack stackRem
              (ptsToUninit sretPtr 0x58 ∗ ptsToUninit spF 88 ∗
                ptsToU64 (spF + 88#64) .full sretPtr ∗ ptsToUninit (spF + 112#64) 12 ∗
                ptsToUninit (spF + 128#64) 32 ∗ ptsToUninit (spF + 192#64) 64 ∗
                ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0 ∗
                ptsTo addrStrPtr dqAddr addrStr)
              _ hpl halloc hcode hrt hm hhmac0 hfindIdx hmemmove
              (fun hp => hexpect_loop hp
                (Nat.le_trans ph_phys_le_pool_sub32 (Nat.sub_le_sub_right hpa_pool _))
                (Nat.le_trans ph_slots_le_pool_sub32 (Nat.sub_le_sub_right hsa_pool _)))
              hsp_al (Nat.le_trans (Nat.add_le_add_left (by decide : 384 ≤ 480) _) hf_bnd)
              hst_hmac hst_grow hst_free hst_panic
              hlt_ctr hjump_le hmaxJumps hchains hpa_pool hsa_pool hregs360 ?_)
          intro ci ch0 r50c hci hch0 hregs50c
          set jump := (counter - ck.index).toNat
          set ckc := chainStepN F jump ck
          set chMid : ReceiverChain :=
            { ch0 with
              messageKeys := (skippedKeys F jump ck ++ ch0.messageKeys).take maxMessageKeys }
          set rsMid : RatchetState := { rs with receiverChains := rs.receiverChains.set ci chMid }
          have hidx_ckc : ckc.index = counter :=
            chainStepN_index_eq F jump ck counter (index_toNat_add_sub_eq ck counter hle)
          have hci_mid : rsMid.findReceiverChainIndex theirEk = some ci := by
            rw [findReceiverChainIndex_set_thm rs theirEk ci chMid ⟨ch0, hch0, rfl⟩, hci]
          have hch_mid : rsMid.receiverChains[ci]? = some chMid :=
            getElem?_set_eq_of_some rs.receiverChains ci ch0 chMid hch0
          set pa1 := (physAvail - 67108864) + 2 * mallocPhysCost 32
          set sa1 := (slotsAvail - 32768) + 2 * mallocSlotsCost 32
          have hp_ovf : ckc.index = BitVec.allOnes 32 →
              (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic :=
            fun hall => (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr
              ⟨hle, hjump_le, Or.inl (hidx_ckc.symm.trans hall)⟩
          have hp_none : rsMid.findReceiverChainIndex theirEk = none →
              (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic :=
            fun hnone => absurd (hci_mid.symm.trans hnone) (by simp)
          have hres_gt : ∀ ci' chMid', ckc.index ≠ BitVec.allOnes 32 →
              rsMid.findReceiverChainIndex theirEk = some ci' →
              rsMid.receiverChains[ci']? = some chMid' →
              RatchetState.consumeMessageKey F theirEk ck counter msgType rs =
                (.ok (ckc.messageKeys F),
                  { rsMid with
                    receiverChains :=
                      rsMid.receiverChains.set ci'
                        { chMid' with chainKey := some (step1 F ckc) } }) := by
            intro ci' chMid' hne hci' hch'
            cases Option.some.inj (hci'.symm.trans hci_mid)
            cases Option.some.inj (hch'.symm.trans hch_mid)
            obtain ⟨ch, hch, hadv⟩ := consumeMessageKey_advance_thm F rs theirEk ck counter
              msgType (by rwa [← hidx_ckc]) hle hjump_le ci hci hchains
            cases Option.some.inj (hch.symm.trans hch0)
            change (RatchetState.consumeMessageKey F theirEk ck counter msgType).exec rs = _
            rw [hadv]; dsimp only [rsMid, chMid]; rw [set_set_eq]; rfl
          obtain ⟨h5_sp, h5_fp, _, h5_21, h5_23, h5_26, h5_27, h5_28, hs50c⟩ := hregs50c
          have hw28_50c : r50c.x28.truncate 32 = ckc.index := h5_28.trans hidx_ckc.symm
          refine reaches_forget_ptsTo (spF + 96#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo (spF + 124#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
          sep_rw [Entails.of_eq (merge_96_to_160 spF)]
          have hpost := consume_post_loop_at_50c m F abortPre rb0 r50c sretPtr rsPtr theirEkPtr ckPtr
            dqEk rsMid theirEk ckc (RatchetState.consumeMessageKey F theirEk ck counter msgType rs)
            pa1 sa1 panicStack stackRem (ptsTo addrStrPtr dqAddr addrStr)
            hpl hcode hrt hm hhmac hfindIdx hp_ovf hp_none hadd_ovf
            (fun hp => hexpect_post hp pa1 sa1
              (Nat.le_trans ph_phys_le_2mp32 (Nat.le_add_left _ _))
              (Nat.le_trans ph_slots_le_2ms32 (Nat.le_add_left _ _)))
            hres_gt hsp_bound hsp_al hst_hmac hst_alloc hst_free hst_panic
            (Nat.le_add_left _ _) (Nat.le_add_left _ _)
            hsret_al hsret_bnd h5_sp h5_fp h5_21 h5_23 h5_26 h5_27 hw28_50c hs50c
          refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ hpost)
          intro _; refine sepConj_mono_right _ (sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
          refine Entails.trans ?_ (sepExists_intro _ (pa1 - 2 * mallocPhysCost 32))
          refine Entails.trans ?_ (sepExists_intro _ (sa1 - 2 * mallocSlotsCost 32))
          have hp_out : physAvail - physNeed ≤ pa1 - 2 * mallocPhysCost 32 := by
            dsimp only [pa1]; rw [Nat.add_sub_cancel]; exact Nat.sub_le_sub_left hphys physAvail
          have hs_out : slotsAvail - slotsNeed ≤ sa1 - 2 * mallocSlotsCost 32 := by
            dsimp only [sa1]; rw [Nat.add_sub_cancel]; exact Nat.sub_le_sub_left hslots slotsAvail
          rw [pure_eq_emp ⟨hp_out, hs_out⟩, emp_sepConj]; sep_frame
      · exfalso
        simp only [decide_eq_false_iff_not, BitVec.not_le, BitVec.lt_def,
          ofNat64_toNat hmaxJumps64] at hhs_jmp
        have hz : (BitVec.zeroExtend 64 (counter - ck.index)).toNat =
            (counter - ck.index).toNat := by bv_omega
        omega
    · exfalso; simp only [decide_eq_false_iff_not] at hhs_ctr; bv_omega
  · obtain ⟨hp_nl, hs_nl⟩ := non_loop_budget_le_pool rs ck counter hloop
    exact ratchet_consume_message_key_abort_at_atom_ok m F abortPre sretPtr rsPtr theirEkPtr ckPtr
      addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
      physAvail slotsAvail physNeed slotsNeed panicStack stackNeed
      (Nat.le_trans hp_nl hphys) (Nat.le_trans hs_nl hslots) hstack
      hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
      (protocolExtCrypto_frame_left hextCrypto) hbb hmemset hmemmove
      hexpect_loop hexpect_post hadd_ovf hlog_align hlog_bnd

/-- Atom-level pooled `0-sorry` contract for `RatchetState::consume_message_key` (`P109`). -/
theorem ratchet_consume_message_key_abort_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
        addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_abort_at_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    hextCrypto hbb hmemset hmemmove
    (fun hp _ _ => optionExpectAt_of_hook _ panicStack _ 47 _ _ _ abortPre hpl hrt (hpanic hp))
    (fun hp paP saP _ _ => optionExpectAt_of_hook _ panicStack _ 52 _ paP saP abortPre hpl hrt (hpanic hp))
    (fun hp => panicConstAddAt_of_hook panicStack _ abortPre hpl hrt (hpanic hp))
    hlog_align hlog_bnd

/-- Polymorphic location-aware atom-level pooled `0-sorry` contract for
`RatchetState::consume_message_key`, requiring only `ProtocolRatchetPanicCoreRoCtx` plus
panic-guarded `PanicLocationAt` witnesses for `_288` and `_294`. -/
theorem ratchet_consume_message_key_abort_loc_pool_core_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) panicStack ≤ stackNeed)
    (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
    (hpl : ProtocolPlacementCore pl) (hplP : ProtocolRatchetPanicPlacement pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      CliPanicLocContracts onExit pl ctx
        (mallocngWithFrame
          (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
          heapFrame).Heap abortPre)
    (hloc288 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
        (str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈ cliAbortStderrBanners)
    (hloc294 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
        (str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈ cliAbortStderrBanners)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
        addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  obtain ⟨hs287, hs293, hl321⟩ := protocolRatchetPanicCore_contexts hplP hroC
  exact ratchet_consume_message_key_abort_at_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr rs
    theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack stackNeed
    hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog hextCrypto hbb
    hmemset hmemmove
    (fun hp hpa hsa =>
      let ⟨_, _, hl288, hban⟩ := hloc288 hp
      optionExpectAt_of_loc hs287 hl288 hstk_ph hpa hsa (hpanic hp) (hban := hban))
    (fun hp _ _ hpa hsa =>
      let ⟨_, _, hl294, hban⟩ := hloc294 hp
      optionExpectAt_of_loc hs293 hl294 hstk_ph hpa hsa (hpanic hp) (hban := hban))
    (fun hp => panicConstAddAt_of_loc hl321 hstk_ph (hpanic hp)) hlog_align hlog_bnd

/-- Polymorphic location-aware symbol-level pooled `0-sorry` contract for
`ratchetConsumeMessageKeyAbortSpec`. -/
theorem ratchet_consume_message_key_abort_loc_pool_core_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) panicStack ≤ stackNeed)
    (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
    (hpl : ProtocolPlacementCore pl) (hplP : ProtocolRatchetPanicPlacement pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      CliPanicLocContracts onExit pl ctx
        (mallocngWithFrame
          (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
          heapFrame).Heap abortPre)
    (hloc288 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
        (str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈ cliAbortStderrBanners)
    (hloc294 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
        (str1_1_off4dAtom.bytes.take 52) l c) ∧
        panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈ cliAbortStderrBanners)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
        addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m; unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  exact ratchet_consume_message_key_abort_loc_pool_core_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
    dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hstk_ph hpl hplP halloc hcore hcrypto hsess hfind hcmk hro
    hroC hrt hm hlog hextCrypto hbb hmemset hmemmove hpanic hloc288 hloc294 hlog_align hlog_bnd

/-- Location-aware atom-level pooled `0-sorry` contract for `RatchetState::consume_message_key`. -/
theorem ratchet_consume_message_key_abort_loc_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) panicStack ≤ stackNeed)
    (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
    (hpl : ProtocolPlacementCore pl) (hplP : ProtocolRatchetPanicPlacement pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hroP : ctx ⊢ ProtocolRatchetPanicRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      CliPanicLocContracts onExit pl ctx
        (mallocngWithFrame
          (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
          heapFrame).Heap abortPre)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
        addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  obtain ⟨_, hl288, _, hl294, _⟩ := protocolRatchetPanic_contexts hplP hroP
  exact ratchet_consume_message_key_abort_loc_pool_core_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
    dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hstk_ph hpl hplP halloc hcore hcrypto hsess hfind hcmk
    hro (Entails.trans hroP protocolRatchetPanicRoCtx_to_core) hrt hm hlog hextCrypto hbb hmemset
    hmemmove hpanic
    (fun _ => ⟨0x15d#32, 0xe#32, hl288,
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)
    (fun _ => ⟨0x16e#32, 0xe#32, hl294,
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)
    hlog_align hlog_bnd

/-- Location-aware symbol-level pooled `0-sorry` contract for `ratchetConsumeMessageKeyAbortSpec`. -/
theorem ratchet_consume_message_key_abort_loc_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) panicStack ≤ stackNeed)
    (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
    (hpl : ProtocolPlacementCore pl) (hplP : ProtocolRatchetPanicPlacement pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hroP : ctx ⊢ ProtocolRatchetPanicRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      CliPanicLocContracts onExit pl ctx
        (mallocngWithFrame
          (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
          heapFrame).Heap abortPre)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
        addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m; unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  exact ratchet_consume_message_key_abort_loc_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
    dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hstk_ph hpl hplP halloc hcore hcrypto hsess hfind hcmk hro
    hroP hrt hm hlog hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd

/-- Symbol-level pooled `0-sorry` contract for `ratchetConsumeMessageKeyAbortSpec` (`P109`). -/
theorem ratchet_consume_message_key_abort_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed)
    (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m; unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  exact ratchet_consume_message_key_abort_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
    dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd

/-- Atom-level pooled corollary for `ratchetConsumeMessageKeySpec` (`abortPre := emp`). -/
theorem ratchet_consume_message_key_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed)
    (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  have hm64 : rs.maxForwardJumps < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hmaxJumps (by decide : 25000 < 2 ^ 64)
  refine AbiCallOk.conseq
    (spec := ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block emp sretPtr rsPtr theirEkPtr ckPtr
      addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (ratchet_consume_message_key_abort_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr
      rand16 secureByte γ heapFrame F emp sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
      dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed
      panicStack stackNeed hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro
      hrt hm hlog hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd)
  dsimp only [ratchetConsumeMessageKeySpec, ratchetConsumeMessageKeyAbortSpec]
  simp only [ite_self, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ => ?_
  exact pure_sepConj_intro_left
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdqCk, hchains, hm64, h13, h14⟩
    Entails.rfl

/-- Symbol-level pooled corollary for `ratchetConsumeMessageKeySpec` (`abortPre := emp`). -/
theorem ratchet_consume_message_key_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed)
    (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m; unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  exact ratchet_consume_message_key_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hdqCk hchains hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk
    hro hrt hm hlog hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd

/-- Zero-`hpanic` symbol-level pooled corollary when `consumeMessageKey` does not hit `.error .panic`. -/
theorem ratchet_consume_message_key_valid_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hvalid : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed)
    (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) 0 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mallocngWithFrame
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed 0 stackNeed
    hdqCk hchains hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk
    hro hrt hm hlog hextCrypto hbb hmemset hmemmove (fun hp => absurd hp hvalid) hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet
