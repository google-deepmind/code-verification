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
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ChainRecvKeyDecomp
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Chain::recv_key` (`LibsignalBinary.Proofs.Spqr.ChainRecvKey`)

Proves the `0-sorry` `AbiCallOk` contract `chain_recv_key_atom_ok` for `chainRecvKeyAtom`
(`Chain::recv_key(sret @ x0, &mut self @ x1, epoch @ x2, idx @ w3)`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKey

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU32 ptsToU64
  ptsToUninit regsOwn sepExists_intro sepConj_mono_left pure_sepConj_intro_left ptsTo_nil
  ptsTo_append ptsTo_uninit_of_full)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost
  reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym doReserveFreshSpec doReserveGrowSpec
  rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (ChainError ChainResult Error KeyHistory ChainEpochDirection
  ChainEpoch Chain spqrHkdfWith ChainParamsPB)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
  VecDequeChainEpochOwn ChainOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom
  cst32Off0Atom cst16Off100Atom nextKeyInternalAtom
  SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  sliceConcat2CallSpec vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
  roDataAtomLoaded_ptsTo_bounds cst16Off100Atom_bytes128)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom spqrFinishGrowAtom
  spqr_do_reserve_fresh_atom_ok spqr_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false nextKeyInternalSpec
  next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_materialize_uninit reaches_split_uninit
  reaches_join_ptsTo reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt vecDequeWithCap_eq_exists_at
  pack_vecDequeOwn_of_at vecDequeAt_focus_nth mvn_add_epochIdx split_bytes32_as_u128x2)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (recvMaxCap recvStepPhys recvStepSlots
  ChainRecvKeyValid chainRecvKeyExcept chainRecvKeyPhysCost chainRecvKeySlotsCost chainRecvKeySpec
  pack_recvKey_ok_empty pack_recvKey_ok_32 pack_recvKey_err_oor pack_recvKey_err_jump
  pack_recvKey_err_u32 bv_trimSize_mul36_eq csel_maxJump_eq csel_maxOoo_eq rev32U32
  leBytes32_rev32U32 rev32U32_involutive word32_eq_rev32_iff_take4_eq_be rev32_lt_iff_bytesLt_be
  mallocPhysCost_le_bound reallocPhysCost_le_bound mallocSlotsCost_le_36 reallocSlotsCost_le_36)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt
  max_malloc_req_lt_pow63 growCap_u8_le_maxCap)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (exactAbiPost reaches_exactAbiPost
  bv64_umulh_eq bv_umulh_div36_mul36_eq tr32_ze64 csel64_maxJump_eq csel64_maxOoo_eq
  recv_lt_extract recv_gt_extract ord_cmp_u32_flags RecvLinkCtx RecvChainRest
  repack_chainOwn_from_recv chain_set_self_eq VecDequeBody unpack_vecDequeAt
  keyAdvanceLoop_done keyAdvanceLoop_step)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet (getLoop_step getLoop_done
  gcLoop_step gcLoop_done word32OfBytesLE_readSlice_drop)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail (CalleeSavedSlotsRecv128 recv_epilogue_f8)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open GeneratedLean.VDec.SpqrV5ChainRecvKeyDecomp (
  spqrChainRecvKey_cc spqrChainRecvKey_ccTable spqrChainRecvKey_hints
  spqrChainRecvKey_l1
)
open ProofLib.V4 (Val BlockId V4Fn V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx Arm64CallCfg arm64V4Arch
  FrameChunksAbLayout AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  isLiveAtomOffset checkArm64Atom checkArm64AtomNoTpidrFast checkArm64Atom_of_noTpidrFast fnUsesTlsBase
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg MidBlockCtx wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
)

private theorem sp128_toNat {sp : BitVec 64} (h : 128 ≤ sp.toNat) :
    (sp - 128#64).toNat = sp.toNat - 128 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ sp.toNat; omega)]; rfl

private abbrev ordCmpWord (ctr idx : BitVec 32) : BitVec 32 :=
  (if decide (ctr ≤ idx) = true then
      if decide (ctr < idx) = true then 1#32 else 0#32
    else 4294967295#32) &&& 255#32

abbrev recvGtSelf0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m) : ChainEpochDirection :=
  if c.idx > c.targetLink.recv.ctr + c.ch.params.maxOooKeysOrDefault then
    { c.targetLink.recv with prev := c.targetLink.recv.prev.clear }
  else c.targetLink.recv

private abbrev RecvLinkPreAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m)
    (ctx : SepProp) (rb : AtomSep.MachineRegs) (paAvail saAvail stackNeed : Nat) : SepProp :=
  let spF := c.rb0.sp - 128#64
  ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF (stackNeed - 128) ∗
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
    ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail

/-! ## Shared AtomSep Prefix Lemmas (for External Panic/Pool Callers) -/

section RecvKeyBranches
attribute [local irreducible] spqrHkdfWith

set_option maxHeartbeats 800000 in
/-- Shared `targetLink.recv.ctr < idx` path (`0xac .. 0x1c0` plus the `keyJump` error exit)
parameterized over an arbitrary `postSpec`, jump-error post bridge, and `0x1c0` continuation. -/
theorem recv_key_gt_ac_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (c : RecvLinkCtx m) (rb : AtomSep.MachineRegs) (paAvail saAvail stackNeed : Nat)
    (postSpec : AbiSpec) (hsn_eq : postSpec.stackNeed = stackNeed) (hsn_ge : 128 ≤ stackNeed)
    (hgt_ctr : c.targetLink.recv.ctr < c.idx)
    (hnoP : !(c.ch.recvKey (spqrHkdfWith F) c.epoch c.idx).isPanic)
    (hsp : rb.sp = c.rb0.sp - 128#64) (hx29 : rb.x29 = c.rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = c.selfPtr) (hx8 : rb.x8.truncate 32 = c.targetLink.recv.ctr)
    (hx10 : rb.x10.truncate 32 = c.ch.params.maxOooKeys) (hx19 : rb.x19 = c.sretPtr)
    (hx20 : rb.x20.truncate 32 = c.idx) (hx21 : rb.x21 = c.linkPtr + 0x68#64)
    (hx22 : rb.x22 = c.linkPtr) (hcs : RecvCsPreserved c.rb0 rb)
    (hjump_post : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault →
      chainRecvKeyExcept F c.ch c.epoch c.idx = .error (.keyJump c.targetLink.recv.ctr c.idx) →
      ∀ rb',
        ChainOwn m.Block c.selfPtr .full c.ch ∗
          ByteVecResultOwn m.Block c.sretPtr .full (.error (.keyJump c.targetLink.recv.ctr c.idx)) ∗
          m.Heap paAvail saAvail ⊢ postSpec.post c.rb0 rb')
    (hcont_1c0 : ¬ (c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault) →
      ∀ (capN : Nat) (nextPtr : BitVec 64)
        (self1 : ChainEpochDirection) (prevGc : KeyHistory)
        (rb1c0 : AtomSep.MachineRegs),
        c.targetLink.recv.next.length = 32 →
        32 ≤ capN → capN < 2 ^ 63 → nextPtr ≠ 0#64 → nextPtr.toNat + capN ≤ 2 ^ 64 →
        (recvGtSelf0 c).next.length = 32 →
        ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F) (recvGtSelf0 c) c.idx c.ch.params = .ok self1 →
        self1.prev.gc self1.ctr c.ch.params = .ok prevGc →
        (∀ n' ok' c',
          ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr =
            .ok (n', c', (c', ok')) →
          chainRecvKeyExcept F c.ch c.epoch c.idx = .ok
            ({ c.ch with
                 links := c.ch.links.set c.epochIndex
                   { c.targetLink with recv := { ctr := c', next := n', prev := prevGc } } }, ok')) →
        rb1c0.sp = c.rb0.sp - 128#64 → rb1c0.x29 = c.rb0.sp - 128#64 + 0x30#64 →
        rb1c0.x8.truncate 32 = (recvGtSelf0 c).ctr → rb1c0.x19 = c.sretPtr →
        rb1c0.x20.truncate 32 = c.idx → rb1c0.x21 = c.linkPtr + 0x68#64 →
        rb1c0.x22 = c.linkPtr → rb1c0.x23 = BitVec.zeroExtend 64 c.ch.params.maxOooKeysOrDefault →
        rb1c0.x24 = c.rb0.sp - 128#64 + 8#64 → RecvCsPreserved c.rb0 rb1c0 →
        Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
          (ctx ∗ regsOwn rb1c0 ∗ AtomSep.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
            ptsToUninit (c.rb0.sp - 128#64) 8 ∗ ptsToUninit (c.rb0.sp - 128#64 + 8#64) 36 ∗
            ptsToUninit (c.rb0.sp - 128#64 + 44#64) 4 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
            ptsToU64 (c.linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗
            ptsTo (c.linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
            ptsTo nextPtr .full (recvGtSelf0 c).next ∗ VecTail m.Block capN nextPtr 32 ∗
            ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
            ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
            ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 (recvGtSelf0 c).prev.data.length) ∗
            ptsToU32 (c.linkPtr + 0x68#64) .full (recvGtSelf0 c).ctr ∗
            (if c.capP = 0 then emp
             else ptsTo c.prevPtr .full (recvGtSelf0 c).prev.data ∗
               ptsToUninit (c.prevPtr + BitVec.ofNat 64 (recvGtSelf0 c).prev.data.length)
                 (c.capP - (recvGtSelf0 c).prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
            RecvChainRest m.Block c.selfPtr c.linkPtr c.ch c.targetLink c.padSelf c.padR c.Rfocus ∗
            ptsToUninit c.sretPtr 0x20 ∗ m.Heap paAvail saAvail)
          (exactAbiPost c.rb0 postSpec)) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
        ptsToUninit (c.rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 c.rb0 ∗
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
      (exactAbiPost c.rb0 postSpec) := by
  let spF := c.rb0.sp - 128#64; have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
  have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := sp128_toNat hsp_ge
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hlt_false : ¬ (c.idx < c.targetLink.recv.ctr) := by bv_omega
  have heq_false : (c.idx == c.targetLink.recv.ctr) = false := beq_false_of_ne (by intro h; rw [h] at hgt_ctr; exact BitVec.lt_irrefl _ hgt_ctr)
  let w8Full := rb.x8; let w10Full := rb.x10; let w20Full := rb.x20
  have hw8_tr : w8Full.truncate 32 = c.targetLink.recv.ctr := hx8
  have hw10_tr : w10Full.truncate 32 = c.ch.params.maxOooKeys := hx10
  have hw20_tr : w20Full.truncate 32 = c.idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := c.selfPtr, x8 := w8Full, x10 := w10Full,
      x19 := c.sretPtr, x20 := w20Full, x21 := c.linkPtr + 0x68#64, x22 := c.linkPtr } := by
    cases rb; dsimp only [spF, w8Full, w10Full, w20Full] at *; simp only [hsp, hx29, hx1, hx19, hx21, hx22]
  conv in regsOwn rb => rw [hrb]
  have hblo_ac : decide (w20Full.truncate 32 < w8Full.truncate 32) = false := by rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; exact hlt_false
  dsimp only [RecvChainRest]; sym_steps to 0xc4
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hw8_tr, hw20_tr]; rw [csel64_maxJump_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
  by_cases hjump : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = false := by dsimp only [GT.gt] at hjump; rw [decide_eq_false_iff_not]; bv_omega
    have hsret_seg : ptsToUninit c.sretPtr 0x20 = (ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 1 ∗ ptsToUninit (c.sretPtr + 9#64) 3 ∗
        ptsToUninit (c.sretPtr + 0x0c#64) 8 ∗ ptsToUninit (c.sretPtr + 0x14#64) 12) := by
      have h := ptsToUninit_eq_segments [8, 1, 3, 8, 12] c.sretPtr (by decide); dsimp only [listNatSum, UninitSegments] at h
      rw [addr_add_nat_add c.sretPtr 8 1, addr_add_nat_add c.sretPtr 9 3, addr_add_nat_add c.sretPtr 12 8] at h; exact h
    sep_rw [Entails.of_eq hsret_seg]; sym_steps to 0xf8; conv in ptsTo (c.sretPtr + 0x0c#64) _ _ => rw [hw8_tr, hw20_tr]
    refine reaches_materialize_uninit (c.sretPtr + 9#64) 3 (by sep_frame; exact Entails.rfl) fun pad3 hp3 => ?_
    refine reaches_materialize_uninit (c.sretPtr + 0x14#64) 12 (by sep_frame; exact Entails.rfl) fun pad12 hp12 => ?_
    sep_rw [pack_recvKey_err_jump m.Block c.sretPtr c.targetLink.recv.ctr c.idx pad3 pad12 c.hsret_bnd hp3 hp12]
    have hpack0 := repack_chainOwn_from_recv c c.targetLink.recv.prev c.hprev_le
    dsimp only [RecvChainRest] at hpack0; rw [chain_set_self_eq c.hlink_ok] at hpack0; sep_rw [hpack0]
    have hexc_j : chainRecvKeyExcept F c.ch c.epoch c.idx = .error (.keyJump c.targetLink.recv.ctr c.idx) := by
      unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
      simp [c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump, ChainResult.ofError, Bind.bind, Except.bind]
    sym_bind_regs rbf8
    have hepi := recv_epilogue_f8 (onExit := onExit) (stackNeed := postSpec.stackNeed) hcode
      (ChainOwn m.Block c.selfPtr .full c.ch ∗ ByteVecResultOwn m.Block c.sretPtr .full (.error (.keyJump c.targetLink.recv.ctr c.idx)) ∗ m.Heap paAvail saAvail)
      c.rb0 rbf8 hsp0 hsp_ge (by omega) rfl (by by_recv_cs)
    exact reaches_exactAbiPost (Reaches.mono_pre (by rw [hsn_eq]; sep_perm) hepi) (hjump_post hjump hexc_j)
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = true := by dsimp only [GT.gt] at hjump; rw [decide_eq_true_iff]; bv_omega
    obtain ⟨hadd_ooo_lt32, self1, prevGc, _, _, _, hn0_len, hloop_ok, hgc_ok, _, hbridge_ok⟩ := recv_gt_extract c.hne0 c.hepoch_ok c.hlink_ok hgt_ctr hjump hnoP
    let maxOoo := c.ch.params.maxOooKeysOrDefault
    let self0 := if c.idx > c.targetLink.recv.ctr + maxOoo then { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } else c.targetLink.recv
    have hnext_recv_len : c.targetLink.recv.next.length = 32 := by dsimp only [self0] at hn0_len; split at hn0_len <;> exact hn0_len
    conv in SpqrByteVecOwn _ (c.linkPtr + 0x38#64) _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨capN, nextPtr, _, hcN_le, hcN_lt63, hnext_ne, hnext_cap_bnd⟩
    rw [spqrByteVec_body_eq m.Block hcN_le, hnext_recv_len, show c.linkPtr + 0x38#64 + 8#64 = c.linkPtr + 0x40#64 from addr_add_nat_add c.linkPtr 56 8,
      show c.linkPtr + 0x38#64 + 16#64 = c.linkPtr + 0x48#64 from addr_add_nat_add c.linkPtr 56 16, show BitVec.ofNat 64 32 = 32#64 from rfl]
    refine reaches_join_ptsTo (c.linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64) (by simp)
      (by rw [show c.linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length = c.linkPtr + 0x48#64 from addr_add_nat_add c.linkPtr 64 8]; sep_frame; exact Entails.rfl) ?_
    have hsp_seg := ptsToUninit_eq_segments [8, 36, 4] spF (by decide); dsimp only [listNatSum, UninitSegments] at hsp_seg; simp only [BitVec.add_assoc] at hsp_seg
    sep_rw [Entails.of_eq hsp_seg]; sym_steps to 0x174
    conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hw8_tr, hw10_tr, hw20_tr]; rw [csel64_maxOoo_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
    have hbhs_ovf2 : decide (4294967296 ≤ (w8Full.truncate 32).toNat + c.ch.params.maxOooKeysOrDefault.toNat) = false := by rw [hw8_tr, decide_eq_false_iff_not]; omega
    have hctr_lt_idx : c.targetLink.recv.ctr.toNat < c.idx.toNat := BitVec.lt_def.mp hgt_ctr
    have hcmn_ctr : (w8Full.truncate 32 + BitVec.truncate 32 1#64 == 0#32) = false := by rw [hw8_tr]; exact add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := c.idx) hctr_lt_idx)
    have hprev_le := c.hprev_le; have hcall1c0 := hcont_1c0 hjump capN nextPtr self1 prevGc
    by_cases hclear : c.idx > c.targetLink.recv.ctr + maxOoo
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = false := by dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; bv_omega
      have hself0_eq : recvGtSelf0 c = { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } := by dsimp only [recvGtSelf0]; exact ite_eq_left_iff.mpr fun h => absurd hclear h
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; simp only [KeyHistory.clear, List.length_nil] at hh; dsimp only [RecvChainRest] at hh
      by_cases hcP0 : c.capP = 0
      · simp only [hcP0, ite_true] at hh ⊢; exact Reaches.mono_pre (by sep_perm) hh
      · simp only [hcP0, ite_false] at hh ⊢
        refine reaches_forget_ptsTo c.prevPtr c.targetLink.recv.prev.data.length (by sep_frame; exact Entails.rfl) rfl ?_
        have hprev_bnd := c.hprev_bnd
        refine reaches_merge_uninit c.prevPtr c.targetLink.recv.prev.data.length (c.capP - c.targetLink.recv.prev.data.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [Nat.add_sub_of_le hprev_le]
        have hemp_nil : ptsToUninit c.prevPtr c.capP = (ptsTo c.prevPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit (c.prevPtr + 0#64) (c.capP - 0)) := by rw [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, AtomSep.emp_sepConj]
        conv in ptsToUninit c.prevPtr c.capP => rw [hemp_nil]
        exact Reaches.mono_pre (by sep_perm) hh
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = true := by dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_true_iff]; bv_omega
      have hself0_eq : recvGtSelf0 c = c.targetLink.recv := by dsimp only [recvGtSelf0]; exact ite_eq_right_iff.mpr fun h => absurd h hclear
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; dsimp only [RecvChainRest] at hh; exact Reaches.mono_pre (by sep_perm) hh

set_option maxHeartbeats 800000 in
/-- Shared `0x40 .. 0x9c` dispatch on an in-range `ch.epochIdx epoch = .ok epochIndex`: focuses
`targetLink`, computes `linkPtr`, and normalizes `x9` to `ord_cmp_u32_flags idx targetLink.recv.ctr`. -/
private theorem recv_key_40_to_9c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl) (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch) (paAvail saAvail cPhys cSlots stackNeed : Nat) (rb0 rb : AtomSep.MachineRegs) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false) (hepoch_ok : ch.epochIdx epoch = .ok epochIndex) (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hphys : chainRecvKeyPhysCost ch epoch idx ≤ cPhys) (hslots : chainRecvKeySlotsCost ch epoch idx ≤ cSlots)
    (hsp : rb.sp = rb0.sp - 128#64) (hx29 : rb.x29 = rb0.sp - 128#64 + 0x30#64) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = epoch)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx) (hcs : RecvCsPreserved rb0 rb)
    (hcont_9c : ∀ (c : RecvLinkCtx m) (rb9c : AtomSep.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx → c.epochIndex = epochIndex → c.targetLink = targetLink →
      c.physAvail = cPhys → c.slotsAvail = cSlots → c.rb0 = rb0 → rb9c.sp = rb0.sp - 128#64 → rb9c.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb9c.x1 = selfPtr → rb9c.x8.truncate 32 = targetLink.recv.ctr → rb9c.x9 = BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) →
      rb9c.pstate = AtomSep.logicalPState (ordCmpWord targetLink.recv.ctr idx) → rb9c.x19 = sretPtr → rb9c.x20.truncate 32 = idx →
      rb9c.x21 = c.linkPtr + 0x68#64 → rb9c.x22 = c.linkPtr → RecvCsPreserved rb0 rb9c →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x9c#64) (RecvLinkPreAt c ctx rb9c paAvail saAvail stackNeed) post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗ ptsToUninit (rb0.sp - 128#64) 48 ∗
        CalleeSavedSlotsRecv128 rb0 ∗ ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail) post := by
  let spF := rb0.sp - 128#64; let w20Full := rb.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := selfPtr, x2 := epoch, x19 := sretPtr, x20 := w20Full } := by
    cases rb; dsimp only [spF, w20Full] at *; simp only [hsp, hx29, hx1, hx2, hx19]
  conv in regsOwn rb => rw [hrb]
  sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
  rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
  rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
  obtain ⟨Body, hBody_eq, hvd_eq, _⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
  rw [hvd_eq]; sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have ⟨hng_cur, hback_lt, heI_eq, hidx_lt⟩ : ¬ (epoch > ch.currentEpoch) ∧ (ch.currentEpoch - epoch).toNat < ch.links.length ∧
      epochIndex = ch.links.length - 1 - (ch.currentEpoch - epoch).toNat ∧ epochIndex < ch.links.length := by
    unfold Chain.epochIdx at hepoch_ok; split at hepoch_ok; · cases hepoch_ok
    · rename_i hng; dsimp only at hepoch_ok; split at hepoch_ok; · cases hepoch_ok
      · rename_i hnb; cases hepoch_ok; exact ⟨hng, Nat.lt_of_not_ge hnb, rfl, by omega⟩
  let back := (ch.currentEpoch - epoch).toNat
  have hle_cur : epoch ≤ ch.currentEpoch := by dsimp only [GT.gt] at hng_cur; bv_omega
  have hblo48 : decide (ch.currentEpoch < epoch) = false := by dsimp only [GT.gt] at hng_cur; exact decide_eq_false hng_cur
  have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - epoch) = false := by
    rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hhd_lt : head < cap := hhd_pos (by omega); have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
  have hblo60 : decide ((BitVec.ofNat 64 ch.links.length).toNat + (~~~(ch.currentEpoch - epoch)).toNat < 18446744073709551616) = false := by
    rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]; omega
  rw [hBody_eq]; dsimp only [VecDequeBody]
  obtain ⟨_, Rfocus, hex_focus, hrep_focus⟩ := vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
  sep_rw [hex_focus]
  let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
  have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]; conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
  rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
    show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
    show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
  conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
  sym_open_inv as ⟨padR, capP, prevPtr, _, _, hpadR, _, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
  rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
    show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]; simp only [↓reduceIte]
  refine reaches_join_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]; sep_frame; exact Entails.rfl) ?_
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
  sym_steps to 0x64; have hmvn := mvn_add_epochIdx hle_cur hback_lt (by omega); rw [← heI_eq] at hmvn
  conv in regsOwn _ => rw [hmvn]
  sym_steps to 0x88
  refine reaches_split_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]
  conv in ptsTo (selfPtr + 8#64) .full (leBytes64 bufPtr) => change ptsToU64 (selfPtr + 8#64) .full bufPtr
  conv in ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 head)) => change ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head)
  have hx22_link : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
      (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = linkPtr := by
    change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by intro b x y; cases b <;> rfl]; exact hcsel_madd
  conv in regsOwn _ => rw [hx22_link]
  sym_steps to 0x9c
  have hx9_norm : (BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (targetLink.recv.ctr ≤ BitVec.truncate 32 w20Full) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (if decide (BitVec.truncate 32 w20Full ≤ targetLink.recv.ctr) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
      else 18446744073709551615#64)) &&& 1095216660735#64) = BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) := by
    rw [hw20_tr]; unfold ordCmpWord
    by_cases h1 : targetLink.recv.ctr ≤ idx
    · by_cases h2 : idx ≤ targetLink.recv.ctr
      · rw [decide_eq_true h1, decide_eq_true h2, show decide (targetLink.recv.ctr < idx) = false by rw [decide_eq_false_iff_not, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, show decide (targetLink.recv.ctr < idx) = true by rw [decide_eq_true_iff, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  conv in regsOwn _ => rw [hx9_norm]
  let RfocusFull : SepProp := ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rfocus
  have hrep_focus_full : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ RfocusFull ⊢ VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep') :=
    fun ep' => Entails.trans (by dsimp only [RfocusFull, linkPtr, linkIdx]; sep_cancel) (hrep_focus ep')
  sym_bind_regs rb9c
  let cLink : RecvLinkCtx m :=
    { sretPtr, selfPtr, bufPtr, linkPtr, prevPtr, cap, head, epochIndex, capP, physAvail := cPhys, slotsAvail := cSlots, ch, targetLink, epoch, idx,
      padSelf, padR, Rfocus := RfocusFull, rb0, hsp0, hsp_ge, hsret_bnd, hself_bnd, hlink_bnd, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd, hpadSelf, hpadR, hne0, hepoch_ok, hlink_ok,
      hphys, hslots, hrep_focus := hrep_focus_full }
  have hcall := hcont_9c cLink rb9c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb9c]; exact tr32_ze64 _) rfl rfl rfl (by dsimp only [rb9c]; exact hw20_tr) rfl rfl (by by_recv_cs)
  exact Reaches.mono_pre (by dsimp only [RecvLinkPreAt, RecvChainRest, RfocusFull, cLink, spF]; sep_cancel) hcall

private theorem recv_prologue_to_40_ne0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr epoch : BitVec 64) (idx : BitVec 32) (stackNeed : Nat) (R : SepProp) (rb0 : AtomSep.MachineRegs) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsn128 : 128 ≤ stackNeed) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx) (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hcont : ∀ rb40 : AtomSep.MachineRegs, 128 ≤ rb0.sp.toNat → rb40.sp = rb0.sp - 128#64 → rb40.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb40.x1 = selfPtr → rb40.x2 = epoch → rb40.x19 = sretPtr → rb40.x20.truncate 32 = idx → RecvCsPreserved rb0 rb40 →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
        (ctx ∗ regsOwn rb40 ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗ ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id) (ctx ∗ regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackNeed ∗ R) post := by
  subst hx0 hx1 hx2; sym_stack_alloc 128; let spF := rb0.sp - 128#64; sym_steps to 0x24
  have hor_idx : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) = BitVec.zeroExtend 64 idx := by simp
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx3_tr, hor_idx]
  have hpack_cs : (ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗
      ptsToUninit (spF + 0x48#64) 8 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedSlotsRecv128 rb0 := by unfold CalleeSavedSlotsRecv128; dsimp only; sep_perm
  dsimp only [spF] at hpack_cs; sep_rw [hpack_cs]
  by_cases hex2_0 : rb0.x2 = 0#64
  · have hcbnz_w20 : (idx != 0#32) = true := bne_iff_ne.mpr fun hz => by simp [hex2_0, hz] at hne0
    conv in regsOwn _ => rw [hex2_0]
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm) (hcont rb40 (by omega) rfl rfl rfl (by dsimp only [rb40]; exact hex2_0.symm) rfl (by dsimp only [rb40]; simp) (AtomSep.CalleeSavedPreserved.refl rb0))
  · have hcbnz_x2 : (rb0.x2 != 0#64) = true := bne_iff_ne.mpr hex2_0
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm) (hcont rb40 (by omega) rfl rfl rfl rfl rfl (by dsimp only [rb40]; simp) (AtomSep.CalleeSavedPreserved.refl rb0))

/-- Shared `0x00 .. 0xac` prologue for `Chain::recv_key` on the in-range `targetLink.recv.ctr < idx`
path, handing `c : RecvLinkCtx m` and `rbac` directly to a `0xac` continuation. -/
theorem recv_key_prologue_to_ac_gt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch)
    (paAvail saAvail stackNeed : Nat) (rb0 : AtomSep.MachineRegs)
    (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : stackNeed ≤ rb0.sp.toNat) (hsn128 : 128 ≤ stackNeed)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hepoch_ok : ch.epochIdx epoch = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hgt_ctr : targetLink.recv.ctr < idx)
    (hcont_ac : ∀ (c : RecvLinkCtx m) (rbac : AtomSep.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx →
      c.epochIndex = epochIndex → c.targetLink = targetLink → c.rb0 = rb0 →
      rbac.sp = rb0.sp - 128#64 → rbac.x29 = rb0.sp - 128#64 + 0x30#64 →
      rbac.x1 = selfPtr → rbac.x8.truncate 32 = targetLink.recv.ctr →
      rbac.x10.truncate 32 = ch.params.maxOooKeys → rbac.x19 = sretPtr →
      rbac.x20.truncate 32 = idx → rbac.x21 = c.linkPtr + 0x68#64 →
      rbac.x22 = c.linkPtr → RecvCsPreserved rb0 rbac →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
        (ctx ∗ regsOwn rbac ∗ AtomSep.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗
          ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗
          SpqrByteVecOwn m.Block (c.linkPtr + 0x38#64) .full targetLink.recv.next ∗
          ptsToU64 (c.linkPtr + 0x50#64) .full (BitVec.ofNat 64 c.capP) ∗
          ptsToU64 (c.linkPtr + 0x58#64) .full c.prevPtr ∗
          ptsToU64 (c.linkPtr + 0x60#64) .full (BitVec.ofNat 64 targetLink.recv.prev.data.length) ∗
          ptsToU32 (c.linkPtr + 0x68#64) .full targetLink.recv.ctr ∗
          (if c.capP = 0 then emp
           else ptsTo c.prevPtr .full targetLink.recv.prev.data ∗
             ptsToUninit (c.prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length)
               (c.capP - targetLink.recv.prev.data.length) ∗ m.Block c.prevPtr c.capP) ∗
          RecvChainRest m.Block selfPtr c.linkPtr ch targetLink c.padSelf c.padR c.Rfocus ∗
          ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail)
        post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id)
      (ctx ∗ regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackNeed ∗
        ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail)
      post := by
  refine recv_prologue_to_40_ne0 hcode sretPtr selfPtr epoch idx stackNeed _ rb0 post
    hsp0 hsn128 hx0 hx1 hx2 hx3_tr hne0 fun rb40 _ hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40 => ?_
  refine recv_key_40_to_9c hcode sretPtr selfPtr ch epoch idx epochIndex targetLink
    paAvail saAvail (chainRecvKeyPhysCost ch epoch idx) (chainRecvKeySlotsCost ch epoch idx)
    stackNeed rb0 rb40 post hsp0 (Nat.le_trans hsn128 hsp_ge) hsret_bnd hne0 hepoch_ok hlink_ok
    (Nat.le_refl _) (Nat.le_refl _) hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40 ?_
  intro c rb9c hsret hself hch hep hidx heI hlk _ _ hrb0 hsp9 hx29_9 hx1_9 hx8_9 hx9_9
    hpst9 hx19_9 hx20_9 hx21_9 hx22_9 hcs9
  obtain ⟨_, _, hcmp_gt⟩ := ord_cmp_u32_flags idx targetLink.recv.ctr
  have hw9_1 : ordCmpWord targetLink.recv.ctr idx = 1#32 := hcmp_gt hgt_ctr
  have hrb9c : rb9c = { rb9c with
      x1 := selfPtr, x9 := BitVec.zeroExtend 64 (1#32 : BitVec 32),
      pstate := AtomSep.logicalPState (1#32 : BitVec 32) } := by
    cases rb9c; dsimp only at *; rw [hw9_1] at hx9_9 hpst9; simp [hx1_9, hx9_9, hpst9]
  dsimp only [RecvLinkPreAt, RecvChainRest]; rw [hself, hch]
  conv in regsOwn rb9c => rw [hrb9c]
  sym_steps to 0xac; sym_bind_regs rbac
  have hc_call := hcont_ac c rbac hsret hself hch hep hidx heI hlk hrb0
    hsp9 hx29_9 rfl hx8_9 (by dsimp only [rbac]; exact tr32_ze64 _) hx19_9 hx20_9 hx21_9 hx22_9 hcs9
  exact Reaches.mono_pre (by dsimp only [RecvChainRest]; rw [hsret, hlk, hrb0]; sep_cancel) hc_call

end RecvKeyBranches

/-! ## ProofLib V5 Proof of `chain_recv_key_atom_ok` (`GeneratedLean.VDec.SpqrV5ChainRecvKeyDecomp`) -/

section V5RecvKey
attribute [local irreducible] spqrHkdfWith mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost

private def spqrChainRecvKey_hintsDead : Arm64AtomHints :=
  { spqrChainRecvKey_hints with
    callees := spqrChainRecvKey_hints.callees.take 4
    syms := []
    blocks :=
      spqrChainRecvKey_hints.blocks.take 60 ++
      ((spqrChainRecvKey_hints.blocks.drop 60).take 12).map
        (fun b => { b with insnsLen := 0, dead := true }) ++
      spqrChainRecvKey_hints.blocks.drop 72 }

private def spqrChainRecvKey_l1Dead : V4Fn :=
  { spqrChainRecvKey_l1 with
    blocks :=
      spqrChainRecvKey_l1.blocks.take 60 ++
      ((spqrChainRecvKey_l1.blocks.drop 60).take 12).map
        (fun b => { b with ops := [], term := .unreachable }) ++
      spqrChainRecvKey_l1.blocks.drop 72 }

private theorem spqrChainRecvKey_atomDead_noTpidr_fast_ok :
    checkArm64AtomNoTpidrFast chainRecvKeyAtom spqrChainRecvKey_ccTable
      spqrChainRecvKey_hintsDead spqrChainRecvKey_l1Dead = true := by
  decide +kernel

private theorem spqrChainRecvKey_atomDead_ok :
    checkArm64Atom chainRecvKeyAtom spqrChainRecvKey_ccTable
      spqrChainRecvKey_hintsDead spqrChainRecvKey_l1Dead = true :=
  checkArm64Atom_of_noTpidrFast chainRecvKeyAtom spqrChainRecvKey_ccTable
    spqrChainRecvKey_hintsDead spqrChainRecvKey_l1Dead
    spqrChainRecvKey_atomDead_noTpidr_fast_ok

private theorem spqrChainRecvKey_noTpidrDead :
    fnUsesTlsBase spqrChainRecvKey_l1Dead = false := by
  decide +kernel

private def liveCallOffsets : List Nat :=
  [0x1d8, 0x23c, 0x258, 0x2a0, 0x2a4, 0x2b0, 0x328, 0x334]

private theorem spqrChainRecvKey_live_relocs_check :
    chainRecvKeyAtom.relocs.all (fun r =>
      if (r.kind == .call26 || r.kind == .jump26) &&
         spqrChainRecvKey_hintsDead.blocks.any
           (fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) then
        r.offset ∈ liveCallOffsets
      else true) = true := by
  decide +kernel

private theorem spqrChainRecvKey_liveVeneers {pl : LinkPlacement} (hpl : SpqrChainPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded chainRecvKeyAtom spqrChainRecvKey_hintsDead pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hmem hkind hlive => ?_
  have hall := List.all_eq_true.mp spqrChainRecvKey_live_relocs_check r hmem
  have hk_b : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hl_b : spqrChainRecvKey_hintsDead.blocks.any
      (fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) = true := by
    rcases hlive with ⟨b, hb, hd, h1, h2⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, h1, h2]⟩
  simp only [hk_b, hl_b, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hall
  dsimp only [liveCallOffsets] at hall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
  rcases hall with h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_recv_nki1
  · exact hpl.ven_recv_reserve1
  · exact hpl.ven_recv_reserve2
  · exact hpl.ven_recv_nki2
  · exact hpl.ven_recv_shim1
  · exact hpl.ven_recv_alloc1
  · exact hpl.ven_recv_shim2
  · exact hpl.ven_recv_alloc2

/-! ### V5 External Callee Specs & Environment -/

private def nkiV4Pre (heap : Nat → Nat → SepProp) (op np cp : BitVec 64) (nxt : List (BitVec 8))
    (ctr : BitVec 32) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [a0, a1, a2, a3] =>
    ⌜a0 = op ∧ a1 = np ∧ a2 = 32#64 ∧ a3 = cp ∧
      nxt.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
      op.toNat + 36 ≤ 2 ^ 64 ∧ np.toNat + 32 ≤ 2 ^ 64 ∧ cp.toNat + 4 ≤ 2 ^ 64 ∧
      mallocPhysCost 35 ≤ pa ∧ mallocSlotsCost 35 ≤ sa⌝ ∗
    ptsToUninit op 36 ∗ ptsTo np .full nxt ∗ ptsToU32 cp .full ctr ∗ heap pa sa
  | _ => ⌜False⌝

private def nkiV4Post (F : ShaState → List (BitVec 8) → ShaState) (heap : Nat → Nat → SepProp)
    (op np cp : BitVec 64) (nxt : List (BitVec 8)) (ctr : BitVec 32) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
  let ctr' := ctr + 1#32
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) nxt
    (toBEBytes 4 ctr' ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64
  let next' := genr8r.take 32
  let outKey := (genr8r.drop 32).take 32
  ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) nxt ctr = .ok (next', ctr', (ctr', outKey)) ∧
    next'.length = 32 ∧ outKey.length = 32⌝ ∗
  ptsTo np .full next' ∗ ptsToU32 cp .full ctr' ∗ ptsToU32 op .full ctr' ∗
  ptsTo (op + 4#64) .full outKey ∗ heap (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35)

private def reserveFreshV4Pre (heap : Nat → Nat → SepProp) (sp op : BitVec 64) (pa sa : Nat) :
    List (BitVec 64) → SepProp
  | [a0, a1, a2, a3, a4] =>
    let newCap := rawVecGrowCapGen 1 0 (a1.toNat + a2.toNat)
    ⌜a0 = sp ∧ sp.toNat + 16 ≤ 2 ^ 64 ∧ a3 = 1#64 ∧ a4 = 1#64 ∧
      newCap ≤ MAX_MALLOC_REQ ∧ mallocPhysCost newCap ≤ pa ∧ mallocSlotsCost newCap ≤ sa⌝ ∗
    ptsToU64 sp .full 0#64 ∗ ptsToU64 (sp + 8#64) .full op ∗ heap pa sa
  | _ => ⌜False⌝

private def reserveFreshV4Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sp : BitVec 64) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, a1, a2, _, _], _ =>
    let newCap := rawVecGrowCapGen 1 0 (a1.toNat + a2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sp .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (sp + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (pa - mallocPhysCost newCap) (sa - mallocSlotsCost newCap)
  | _, _ => ⌜False⌝

private def reserveGrowV4Pre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sp op : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    List (BitVec 64) → SepProp
  | [a0, a1, a2, a3, a4] =>
    let newCap := rawVecGrowCapGen 1 oc (a1.toNat + a2.toNat)
    ⌜a0 = sp ∧ sp.toNat + 16 ≤ 2 ^ 64 ∧ a3 = 1#64 ∧ a4 = 1#64 ∧
      1 ≤ oc ∧ op ≠ 0#64 ∧ bs.length ≤ oc ∧
      newCap ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newCap ≤ pa ∧ reallocSlotsCost newCap ≤ sa⌝ ∗
    ptsToU64 sp .full (BitVec.ofNat 64 oc) ∗ ptsToU64 (sp + 8#64) .full op ∗
    ptsTo op .full bs ∗ ptsToUninit (op + BitVec.ofNat 64 bs.length) (oc - bs.length) ∗
    block op oc ∗ heap pa sa
  | _ => ⌜False⌝

private def reserveGrowV4Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sp : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, a1, a2, _, _], _ =>
    let newCap := rawVecGrowCapGen 1 oc (a1.toNat + a2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sp .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (sp + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (pa - reallocPhysCost newCap + freePhysRefund oc) (sa - reallocSlotsCost newCap)
  | _, _ => ⌜False⌝

private def rdlAllocV4Pre (heap : Nat → Nat → SepProp) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [a0, a1] =>
    let req := a0.toNat
    let align := a1.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
    heap pa sa
  | _ => ⌜False⌝

private def rdlAllocV4Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [a0, _], [ptr] =>
    let req := a0.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ Arm64.USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
  | _, _ => ⌜False⌝

private def recvKeySymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr nextKeyInternalAtom.id
  | 1 => pl.atomAddr spqrDoReserveAtom.id
  | 2 => pl.symAddr rustNoAllocShimSym
  | 3 => pl.symAddr rustAllocSym
  | 4 => pl.atomAddr cst16Off100Atom.id
  | 5 => pl.atomAddr chainRecvKeyAtom.id
  | _ => 0#64

private def recvKeyStackOf (mcs : Nat) (s : ProofLib.V4.SymId) : Nat :=
  if s = 5 then 128 + mcs else mcs

private def recvKeyExtBase (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := recvKeySymAddr pl
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := spqrChainRecvKey_ccTable }

private def recvKeyExt (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pl : LinkPlacement) : Arm64EnvCtx :=
  (recvKeyExtBase pl)
    |>.withCallFam 0 1 (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × BitVec 32 × Nat × Nat) =>
        mkV4GprSpec 1 4 0
          (nkiV4Pre heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
          (nkiV4Post F heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2))
    |>.withCallFam 1 2 (fun (p : BitVec 64 × BitVec 64 × Nat × Nat) =>
        mkV4GprSpec 2 5 0
          (reserveFreshV4Pre heap p.1 p.2.1 p.2.2.1 p.2.2.2)
          (reserveFreshV4Post heap block p.1 p.2.2.1 p.2.2.2))
    |>.withCallFam 1 2 (fun (p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat) =>
        mkV4GprSpec 2 5 0
          (reserveGrowV4Pre heap block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
          (reserveGrowV4Post heap block p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
    |>.withCall 2 3 (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp))
    |>.withCallFam 3 4 (fun (p : Nat × Nat) =>
        mkV4GprSpec 4 2 1 (rdlAllocV4Pre heap p.1 p.2) (rdlAllocV4Post heap block p.1 p.2))

private def recvKeyProg : MidProg :=
  MidProg.add MidProg.empty 5
    { cc := 0
      fn := spqrChainRecvKey_l1Dead
      abPred := FrameChunksAbLayout spqrChainRecvKey_hintsDead.frameSize spqrChainRecvKey_hintsDead.chunks }

private theorem recvKeyExt_calls_nki (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (op np cp : BitVec 64) (nxt : List (BitVec 8)) (ctr : BitVec 32) (pa sa : Nat) :
    (recvKeyExt F heap block pl).calls 0 1
      (mkV4GprSpec 1 4 0 (nkiV4Pre heap op np cp nxt ctr pa sa)
        (nkiV4Post F heap op np cp nxt ctr pa sa)) := by
  unfold recvKeyExt
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (op, np, cp, nxt, ctr, pa, sa), rfl⟩))))

private theorem recvKeyExt_calls_fresh (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (sp op : BitVec 64) (pa sa : Nat) :
    (recvKeyExt F heap block pl).calls 1 2
      (mkV4GprSpec 2 5 0 (reserveFreshV4Pre heap sp op pa sa)
        (reserveFreshV4Post heap block sp pa sa)) := by
  unfold recvKeyExt
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (sp, op, pa, sa), rfl⟩)))

private theorem recvKeyExt_calls_grow (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (sp op : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    (recvKeyExt F heap block pl).calls 1 2
      (mkV4GprSpec 2 5 0 (reserveGrowV4Pre heap block sp op oc bs pa sa)
        (reserveGrowV4Post heap block sp oc bs pa sa)) := by
  unfold recvKeyExt
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (sp, op, oc, bs, pa, sa), rfl⟩))

private theorem recvKeyExt_calls_shim (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement) :
    (recvKeyExt F heap block pl).calls 2 3
      (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)) := by
  unfold recvKeyExt
  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem recvKeyExt_calls_alloc (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pl : LinkPlacement)
    (pa sa : Nat) :
    (recvKeyExt F heap block pl).calls 3 4
      (mkV4GprSpec 4 2 1 (rdlAllocV4Pre heap pa sa) (rdlAllocV4Post heap block pa sa)) := by
  unfold recvKeyExt
  exact Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩

private theorem recvKeyExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (cs hs as_ rs fs : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_))
    (hrealloc : ∀ oldPtr bs oldReq pa sa,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs)) :
    Arm64ExtSound onExit ctx (recvKeyExt F m.Heap m.Block pl)
      (recvKeyStackOf (176 + cs + hs + as_ + rs + fs)) .sysv := by
  have hcode_res : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx SpqrRawVecCodeCtx; sep_cancel)
  have h0 : Arm64ExtSound onExit ctx (recvKeyExtBase pl) (recvKeyStackOf (176 + cs + hs + as_ + rs + fs)) .sysv := by
    intro _ _ _ _ _ h; cases h
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × BitVec 32 × Nat × Nat)
    (sym := 0) (ccId := 1) (nArgs := 4) (nRets := 0)
    (preFn := fun p => nkiV4Pre m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (postFn := fun p => nkiV4Post F m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    h0 rfl
    (fun _ => by show 176 + cs + hs + fs ≤ 176 + cs + hs + as_ + rs + fs; omega)
    (fun _ _ => Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => next_key_internal_atom_ok F m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 cs hs fs hpl hctx hro_cst32 hconcat hhkdf hdealloc)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × Nat × Nat)
    (sym := 1) (ccId := 2) (nArgs := 5) (nRets := 0)
    (preFn := fun p => reserveFreshV4Pre m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2)
    (postFn := fun p => reserveFreshV4Post m.Heap m.Block p.1 p.2.2.1 p.2.2.2)
    h1 rfl
    (fun _ => by show 112 + as_ ≤ 176 + cs + hs + as_ + rs + fs; omega)
    (fun p rb => by
      dsimp only [reserveFreshV4Pre, doReserveFreshSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      rw [Nat.one_mul]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h3, h4, by omega, by omega, by omega, h5, h6, h7⟩ Entails.rfl)
    (fun p rb rb' => by
      dsimp only [reserveFreshV4Post, doReserveFreshSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      rw [Nat.one_mul]; exact Entails.rfl)
    (fun p => spqr_do_reserve_fresh_atom_ok m p.1 p.2.1 1 1 p.2.2.1 p.2.2.2 as_ hcode_res hcode_fg
      hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc hshim (halloc p.2.2.1 p.2.2.2))
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat)
    (sym := 1) (ccId := 2) (nArgs := 5) (nRets := 0)
    (preFn := fun p => reserveGrowV4Pre m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (postFn := fun p => reserveGrowV4Post m.Heap m.Block p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    h2 rfl
    (fun _ => by show 112 + rs ≤ 176 + cs + hs + as_ + rs + fs; omega)
    (fun p rb => by
      dsimp only [reserveGrowV4Pre, doReserveGrowSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      rw [Nat.one_mul, Nat.one_mul]
      exact AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h3, h4, by omega, by omega, by omega, h5, h6, h7, h8, h9, h10⟩ Entails.rfl)
    (fun p rb rb' => by
      dsimp only [reserveGrowV4Post, doReserveGrowSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      rw [Nat.one_mul, Nat.one_mul]; exact Entails.rfl)
    (fun p => spqr_do_reserve_grow_atom_ok m p.1 p.2.1 1 1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 rs hcode_res hcode_fg
      hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_realloc (fun oldReq => hrealloc p.2.1 p.2.2.2.1 oldReq p.2.2.2.2.1 p.2.2.2.2.2))
  have h4 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 0) (nRets := 0)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp) h3 rfl
    (by show 0 ≤ 176 + cs + hs + as_ + rs + fs; omega)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    hshim
  exact arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := Nat × Nat) (sym := 3) (ccId := 4) (nArgs := 2) (nRets := 1)
    (preFn := fun p => rdlAllocV4Pre m.Heap p.1 p.2)
    (postFn := fun p => rdlAllocV4Post m.Heap m.Block p.1 p.2)
    h4 rfl
    (fun _ => by show as_ ≤ 176 + cs + hs + as_ + rs + fs; omega)
    (fun _ _ => Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => halloc p.1 p.2)

private theorem recvKeyProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (cs hs as_ rs fs : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_))
    (hrealloc : ∀ oldPtr bs oldReq pa sa,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs)) :
    Arm64ProgLinked onExit ctx recvKeyProg (recvKeyExt F m.Heap m.Block pl)
      (recvKeyStackOf (176 + cs + hs + as_ + rs + fs)) .sysv := by
  let mcs := 176 + cs + hs + as_ + rs + fs
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded chainRecvKeyAtom spqrChainRecvKey_hintsDead pl :=
    Entails.trans (by sep_cancel) (spqrChainRecvKey_liveVeneers hpl)
  have hExt := recvKeyExt_sound F m cs hs as_ rs fs hpl hctx hro_cst32 hconcat hhkdf hshim halloc hrealloc hdealloc
  refine arm64ProgLinked_add (cc := spqrChainRecvKey_cc) (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ hCc hCalls => ?_
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ spqrChainRecvKey_cc.preservedLocs :=
    fun _ h => h
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit chainRecvKeyAtom pl ctx spqrChainRecvKey_ccTable spqrChainRecvKey_cc
    spqrChainRecvKey_hintsDead spqrChainRecvKey_l1Dead envCtx mcs
    (fun d => recvKeyStackOf mcs d.sym)
    (by decide) hPres spqrChainRecvKey_noTpidrDead hcode hven spqrChainRecvKey_atomDead_ok
    (fun d hd => by
      dsimp only [spqrChainRecvKey_hintsDead, spqrChainRecvKey_hints] at hd
      simp only [List.take, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [recvKeyStackOf])
    (fun desc calleeCc sig spec hmem hlk hsig hcall => by
      dsimp only [spqrChainRecvKey_hintsDead, spqrChainRecvKey_hints] at hmem
      simp only [List.take, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hid : nextKeyInternalAtom.id =
            Generated.Spqr.rNvMs5_NtCs9vWyNfiRYgx_4spqr5chainNtB5_19ChainEpochDirection17next_key_internalAtomId := by
          decide
        simpa [recvKeyExt, recvKeyExtBase, recvKeySymAddr, hid] using
          hCalls 0 1 calleeCc sig spec hlk hsig hcall
      · refine ⟨rfl, ?_⟩
        have hid : spqrDoReserveAtom.id =
            Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId := by
          decide
        simpa [recvKeyExt, recvKeyExtBase, recvKeySymAddr, hid] using
          hCalls 1 2 calleeCc sig spec hlk hsig hcall
      · refine ⟨rfl, ?_⟩
        simpa [recvKeyExt, recvKeyExtBase, recvKeySymAddr, rustNoAllocShimSym] using
          hCalls 2 3 calleeCc sig spec hlk hsig hcall
      · refine ⟨rfl, ?_⟩
        simpa [recvKeyExt, recvKeyExtBase, recvKeySymAddr, rustAllocSym] using
          hCalls 3 4 calleeCc sig spec hlk hsig hcall)
    (hDataRefs := fun desc hmem => by
      dsimp only [spqrChainRecvKey_hintsDead, spqrChainRecvKey_hints] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      rw [hSym]
      have hid : cst16Off100Atom.id = Generated.Spqr.cst16_off100AtomId := by decide
      simp [recvKeyExt, recvKeyExtBase, recvKeySymAddr, hid])
  simpa [recvKeyExt, recvKeyExtBase, recvKeySymAddr, recvKeyStackOf, spqrChainRecvKey_hintsDead,
    spqrChainRecvKey_hints, mcs] using hLower1

/-! ### V5 Pure & Separation-Logic Helpers -/

private abbrev PrevBufOwn (block : BitVec 64 → Nat → SepProp) (capP : Nat) (prevPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if capP = 0 then emp
  else ptsTo prevPtr .full bs ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 bs.length) (capP - bs.length) ∗ block prevPtr capP

private abbrev recvBlkCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := recvKeyProg
  ext := recvKeyExt F m.Heap m.Block pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := spqrChainRecvKey_l1Dead
  ab := ab
  post := post

private theorem bvBswap_w32_eq_rev32U32 (w : BitVec 32) :
    ProofLib.V4.bvBswap .w32 w = rev32U32 w := by
  unfold ProofLib.V4.bvBswap rev32U32 Arm64.rev32_64
  bv_solve

private theorem addr_page_off_add (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  bv_solve

private theorem ofNat64_add_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := a + b) h]

private theorem ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem ofNat64_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have htn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
  exact hne htn

private theorem bv_sub_eq_zero_iff {n : Nat} (a b : BitVec n) :
    (a - b == 0#n) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_eq_false_iff_ne]
    intro hs
    have h' := congrArg (· + b) hs
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at h'
    exact h h'

private theorem bv_not_uge_eq_ult {n : Nat} (a b : BitVec n) :
    (!(b.ule a)) = a.ult b := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem bv_ule_and_sub_ne_eq_ult {n : Nat} (a b : BitVec n) :
    (a.ule b && !(b - a == 0#n)) = a.ult b := by
  rw [bv_sub_eq_zero_iff]
  simp only [BitVec.ule, BitVec.ult]
  by_cases h1 : a.toNat ≤ b.toNat <;> by_cases h2 : b = a
  · subst h2; simp
  · have hne : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h.symm)
    simp [h1, h2, show a.toNat < b.toNat by omega]
  · subst h2; simp at h1
  · simp [h1, show ¬ (a.toNat < b.toNat) by omega]

private theorem bv_not_ult_eq_ule {n : Nat} (a b : BitVec n) :
    (!(a.ule b && !(b - a == 0#n))) = b.ule a := by
  rw [bv_ule_and_sub_ne_eq_ult]
  simp only [BitVec.ult, BitVec.ule]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ (b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem bv32_not_ult_eq_ule (a b : BitVec 32) :
    (!(a.ule b && !(b - a == 0#32))) = b.ule a := bv_not_ult_eq_ule a b

private theorem bv32_not_uge_eq_ult (a b : BitVec 32) :
    (!(b.ule a)) = a.ult b := bv_not_uge_eq_ult a b

private theorem bv32_sub_eq_zero_iff (a b : BitVec 32) :
    (a - b == 0#32) = (a == b) := bv_sub_eq_zero_iff a b

private theorem bv64_not_uge_eq_ult (a b : BitVec 64) :
    (!(b.ule a)) = a.ult b := bv_not_uge_eq_ult a b

private theorem bv64_not_ult_eq_ule (a b : BitVec 64) :
    (!(a.ule b && !(b - a == 0#64))) = b.ule a := bv_not_ult_eq_ule a b

private theorem bv64_ule_and_sub_ne_eq_ult (a b : BitVec 64) :
    (a.ule b && !(b - a == 0#64)) = a.ult b := bv_ule_and_sub_ne_eq_ult a b

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) :
    (a - b == 0#64) = (a == b) := bv_sub_eq_zero_iff a b

private theorem bv64_zero_or (a : BitVec 64) : (0#64 ||| a) = a := BitVec.zero_or

private theorem ptsToU32_rev32_eq (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full (rev32U32 w) = ptsTo p .full (toBEBytes 4 w) := by
  dsimp only [ptsToU32]; congr 1; exact leBytes32_rev32U32 w

private theorem ptsTo_eq_u128 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo p dq bs = AtomSep.ptsToU128 p dq (word128OfBytesLE bs 0) := by
  dsimp only [AtomSep.ptsToU128]; congr 1
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_eq_u32 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo p dq bs = ptsToU32 p dq (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]; congr 1
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_eq_u64 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p dq bs = ptsToU64 p dq (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]; congr 1
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_eq_u8 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (h : bs.length = 1) :
    ptsTo p dq bs = AtomSep.ptsToU8 p dq (bs[0]'(by omega)) := by
  match bs, h with
  | [b], _ => rfl

private theorem leBytes128_take16 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (bs.take 16) 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero,
    List.take_of_length_le (by simp [h])]

private theorem leBytes128_drop16 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs.drop 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero,
    List.take_of_length_le (by simp [h])]

private theorem uninit_of_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ ptsTo_uninit_of_full p bs

private theorem uninit_split2 (p : BitVec 64) (a b : Nat) (hbnd : p.toNat + (a + b) ≤ 2 ^ 64) :
    ptsToUninit p (a + b) ⊢ ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b := by
  have h := ptsToUninit_eq_segments [a, b] p (by dsimp only [listNatSum]; omega)
  dsimp only [listNatSum, UninitSegments] at h
  rw [show a + (b + 0) = a + b by omega] at h; rw [h]; sep_perm

private theorem uninit_join2 (p : BitVec 64) (a b : Nat) (hbnd : p.toNat + (a + b) ≤ 2 ^ 64) :
    (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) ⊢ ptsToUninit p (a + b) := by
  have h := ptsToUninit_eq_segments [a, b] p (by dsimp only [listNatSum]; omega)
  dsimp only [listNatSum, UninitSegments] at h
  rw [show a + (b + 0) = a + b by omega] at h; rw [h]; sep_perm

private theorem ptsTo_split_at (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length)
    (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs ⊢ ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by rw [List.length_take_of_le hk, List.length_drop]; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at h; exact Entails.of_eq h

private theorem ptsTo_join_at (p : BitVec 64) (l1 l2 : List (BitVec 8)) (k : Nat) (hk : l1.length = k)
    (hbnd : l1.length + l2.length ≤ 2 ^ 64) :
    (ptsTo p .full l1 ∗ ptsTo (p + BitVec.ofNat 64 k) .full l2) ⊢ ptsTo p .full (l1 ++ l2) := by
  subst hk; exact Entails.of_eq (ptsTo_append (addr := p) (dq := .full) (bs1 := l1) (bs2 := l2) hbnd).symm

private theorem ptsToU64_pair_join (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) :=
  ptsTo_join_at p (leBytes64 a) (leBytes64 b) 8 (by simp) (by simp)

private theorem ptsToU64_pair_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) ⊢ ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h; exact Entails.of_eq h

private theorem sret_split_u32_err (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 3 ∗
        ptsToUninit (p + 0xc#64) 4 ∗ ptsToUninit (p + 0x10#64) 16 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 3, 4, 16] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (3 + (4 + (16 + 0)))) from rfl, h1,
    show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + 3#64) = 0xc#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + (3#64 + 4#64)) = 0x10#64 from rfl]; sep_perm

private theorem sret_split_jump (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 3 ∗
        ptsToUninit (p + 0xc#64) 8 ∗ ptsToUninit (p + 0x14#64) 12 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 3, 8, 12] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (3 + (8 + (12 + 0)))) from rfl, h1,
    show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + 3#64) = 0xc#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + (3#64 + 8#64)) = 0x14#64 from rfl]; sep_perm

private theorem sret_split_oor (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 7 ∗
        ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 := by
  have h1 := ptsToUninit_eq_segments [8, 1, 7, 8, 8] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (1 + (7 + (8 + (8 + 0)))) from rfl, h1,
    show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + 7#64) = 0x10#64 from rfl,
    show (8#64 : BitVec 64) + (1#64 + (7#64 + 8#64)) = 0x18#64 from rfl]; sep_perm

private theorem sret_split_8_8_8_8 (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 := by
  have h1 := ptsToUninit_eq_segments [8, 8, 8, 8] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1; simp only [BitVec.add_assoc] at h1
  rw [show (0x20 : Nat) = 8 + (8 + (8 + (8 + 0))) from rfl, h1,
    show (8#64 : BitVec 64) + 8#64 = 0x10#64 from rfl,
    show (8#64 : BitVec 64) + 0x10#64 = 0x18#64 from rfl]; sep_perm

private theorem sret_split_16_8_8 (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 := by
  have h1 := ptsToUninit_eq_segments [16, 8, 8] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1
  rw [show (0x20 : Nat) = 16 + (8 + (8 + 0)) from rfl, h1, addr_add_nat_add p 16 8]; sep_perm

private theorem sret_split_8_16_8 (p : BitVec 64) :
    ptsToUninit p 0x20 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 0x18#64) 8 := by
  have h1 := ptsToUninit_eq_segments [8, 16, 8] p (by decide)
  dsimp only [listNatSum, UninitSegments] at h1
  rw [show (0x20 : Nat) = 8 + (16 + (8 + 0)) from rfl, h1, addr_add_nat_add p 8 16]; sep_perm

private theorem list_swap36_take_eq (self : KeyHistory) (i : Nat) (params : ChainParamsPB)
    (hlt : i + 36 < self.data.length) :
    let newEnd := self.data.length - 36
    let upd := self.data.take i ++ self.data.drop newEnd ++ self.data.drop (i + 36)
    upd.length = self.data.length ∧ upd.take newEnd = (self.remove i params).data := by
  intro newEnd upd
  have hlen : upd.length = self.data.length := by dsimp only [upd, newEnd]; simp; omega
  refine ⟨hlen, ?_⟩
  unfold KeyHistory.remove KeyHistory.KEY_SIZE
  simp only [show i + (4 + 32) < self.data.length from hlt, show (4 : Nat) + 32 = 36 from rfl, ↓reduceIte]
  dsimp only [upd, newEnd]
  have hti : (self.data.take i).length = i := List.length_take_of_le (by omega)
  simp only [List.take_append, List.length_append, hti, List.length_drop,
    show self.data.length - (self.data.length - 36) = 36 by omega, List.drop_take, List.take_take, Nat.min_self]

private theorem ptsTo_rejoin_write36 (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (w32 w4 : List (BitVec 8))
    (hi : i + 36 ≤ bs.length) (hw32 : w32.length = 32) (hw4 : w4.length = 4) (hbnd : bs.length < 2 ^ 63) :
    (ptsTo p .full (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) .full w32 ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64) .full w4 ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64 + 4#64) .full (((bs.drop i).drop 32).drop 4)) ⊢
      ptsTo p .full (bs.take i ++ (w32 ++ w4) ++ bs.drop (i + 36)) := by
  have h1 := ptsTo_join_at (p + BitVec.ofNat 64 i) w32 w4 32 hw32 (by omega)
  have h2 := ptsTo_join_at (p + BitVec.ofNat 64 i) (w32 ++ w4) (((bs.drop i).drop 32).drop 4) 36
    (by simp [hw32, hw4]) (by simp [hw32, hw4]; omega)
  have h3 := ptsTo_join_at p (bs.take i) ((w32 ++ w4) ++ (((bs.drop i).drop 32).drop 4)) i
    (by simp; omega) (by simp [hw32, hw4]; omega)
  rw [show p + BitVec.ofNat 64 i + 36#64 = p + BitVec.ofNat 64 i + 32#64 + 4#64 by
    rw [addr_add_nat_add, addr_add_nat_add, addr_add_nat_add]] at h2
  rw [List.drop_drop, List.drop_drop, show i + (32 + 4) = i + 36 by omega, ← List.append_assoc] at h3
  rw [show (((bs.drop i).drop 32).drop 4) = bs.drop (i + 36) by rw [List.drop_drop, List.drop_drop]] at h2 ⊢
  refine Entails.trans ?_ h3
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl h2)
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono h1 Entails.rfl)); sep_perm

private theorem remove_len_le (self : KeyHistory) (i : Nat) (params : ChainParamsPB) :
    (self.remove i params).data.length ≤ self.data.length := by
  unfold KeyHistory.remove; split <;> simp [KeyHistory.KEY_SIZE]

private theorem remove_len_sub36 (self : KeyHistory) (i : Nat) (params : ChainParamsPB)
    (hi : i + 36 < self.data.length) :
    (self.remove i params).data.length = self.data.length - 36 := by
  have hiL : i ≤ self.data.length := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right i 36) hi)
  have h36L : 36 ≤ self.data.length := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 36 i) hi)
  unfold KeyHistory.remove
  simp only [KeyHistory.KEY_SIZE, hi, ↓reduceIte, List.length_take, List.length_append, List.length_drop]
  rw [Nat.min_eq_left hiL, Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_sub_self h36L]
  refine Nat.min_eq_left ?_
  by_cases hle : i + 36 ≤ self.data.length - 36
  · rw [Nat.add_sub_of_le hle]
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le hle)) (Nat.le_add_right _ _)

private theorem gcLoop_len_le {self prevGc : KeyHistory} {h : List (BitVec 8)} {params : ChainParamsPB} {i : Nat}
    (hgc : self.gcLoop h params i = .ok prevGc) : prevGc.data.length ≤ self.data.length := by
  induction hk : self.data.length - i using Nat.strong_induction_on generalizing i self with
  | ind d ihd =>
    unfold KeyHistory.gcLoop at hgc; split at hgc
    · split at hgc; · cases hgc
      · dsimp only at hgc; split at hgc
        · have hlt := KeyHistory.remove_length_lt self i params (by omega)
          exact Nat.le_trans (ihd ((self.remove i params).data.length - i) (by omega) (i := i)
            (self := self.remove i params) hgc rfl) (remove_len_le self i params)
        · exact ihd (self.data.length - (i + KeyHistory.KEY_SIZE)) (by dsimp only [KeyHistory.KEY_SIZE]; omega)
            (i := i + KeyHistory.KEY_SIZE) (self := self) hgc rfl
    · cases hgc; exact Nat.le_refl _

private theorem getLoop_len_le {self self' : KeyHistory} {idx : BitVec 32} {w key : List (BitVec 8)}
    {params : ChainParamsPB} {i : Nat} (hgl : self.getLoop idx w params i = .ok (self', key)) :
    self'.data.length ≤ self.data.length := by
  induction hk : self.data.length - i using Nat.strong_induction_on generalizing i with
  | ind d ihd =>
    unfold KeyHistory.getLoop at hgl; split at hgl
    · dsimp only at hgl; split at hgl
      · cases hgl; exact remove_len_le self i params
      · exact ihd (self.data.length - (i + KeyHistory.KEY_SIZE)) (by dsimp only [KeyHistory.KEY_SIZE]; omega)
          (i := i + KeyHistory.KEY_SIZE) hgl rfl
    · cases hgl

private theorem pack_next_vec (block : BitVec 64 → Nat → SepProp) (linkPtr nextPtr : BitVec 64)
    (capN : Nat) (next' : List (BitVec 8))
    (hhdr : (linkPtr + 0x38#64).toNat + 24 ≤ 2 ^ 64) (hlen : next'.length = 32) (hle : 32 ≤ capN)
    (hc : capN < 2 ^ 63) (hne : nextPtr ≠ 0#64) (hbnd : nextPtr.toNat + capN ≤ 2 ^ 64) :
    (ptsToU64 (linkPtr + 0x38#64) .full (BitVec.ofNat 64 capN) ∗
      ptsToU64 (linkPtr + 0x40#64) .full nextPtr ∗ ptsToU64 (linkPtr + 0x48#64) .full 32#64 ∗
      ptsTo nextPtr .full next' ∗ ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ block nextPtr capN) ⊢
      SpqrByteVecOwn block (linkPtr + 0x38#64) .full next' := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ capN)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hhdr, by omega, hc, hne, hbnd⟩ Entails.rfl)
  rw [show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
    show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 0x38 16, hlen]
  simp only [show capN ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem wp_elim_bupd {P Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q] (h : P ⊢ Q) : (|==> P) ⊢ Q :=
  Entails.trans (AtomSep.bupd_mono h) hE.elim_bupd

private theorem wp_uninit_ptsTo {P R Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q]
    (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n)
    (hPre : P ⊢ ptsTo p .full bs ∗ R)
    (hCont : (ptsToUninit p n ∗ R) ⊢ Q) : P ⊢ Q := by
  have h1 : P ⊢ |==> (ptsToUninit p n ∗ R) :=
    Entails.trans hPre (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
      (h ▸ ptsTo_uninit_of_full p bs)
      (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl))
  exact Entails.trans h1 (Entails.trans (AtomSep.bupd_mono hCont) hE.elim_bupd)

private theorem unpack_spqrByteVec {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    {bs : List (BitVec 8)} {P R Q : SepProp}
    (hPre : P ⊢ SpqrByteVecOwn block p .full bs ∗ R)
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      p.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ PrevBufOwn block cap bufPtr bs ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hPre ?_
  unfold SpqrByteVecOwn
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  refine Entails.trans ?_ (h cap bufPtr h1 h2 h3 h4 h5)
  dsimp only [PrevBufOwn]; simp only [↓reduceIte]; sep_perm

private theorem v5_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hro_cst16 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    (sretPtr linkPtr : BitVec 64) (self1 : ChainEpochDirection) (paRem saRem : Nat) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hnext_len : self1.next.length = 32) (hctr_ne : self1.ctr ≠ 0xffffffff#32)
    (hpa : mallocPhysCost 35 + mallocPhysCost 32 ≤ paRem)
    (hsa : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saRem)
    (hpost : ∀ next' outKey ctr',
      ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) self1.next self1.ctr = .ok (next', ctr', (ctr', outKey)) →
      (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗ ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
        m.Heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32)) (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32)) ∗
        ptsToUninit (ab 0 + 8#64) 40 ∗ Frame) ⊢ post []) :
    (ctx ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗ ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
      (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paRem saRem ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 34 [.int .w64 sretPtr, .int .w64 (linkPtr + 0x68#64), .int .w64 linkPtr] := by
  prog_enter
  dsimp only [recvBlkCtx]
  refine Entails.trans (by
    refine Entails.trans (by sep_perm) (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono Entails.rfl
      (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl)) :
    _ ⊢ |==> (ptsToUninit (ab 0 + 8#64) 40 ∗ (ctx ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗
      ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paRem saRem ∗ Frame))) ?_
  refine wp_elim_bupd ?_
  have hab8_bnd : (ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 40) (by omega)
  have hro_ext : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16Off100Atom.id) .discarded
      (leBytes128 0x0000000000000020_0000000000000000#128) := by
    refine Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (AtomSep.sepConj_mono Entails.rfl
      (Entails.trans hro_cst16 (Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16Off100Atom)) ?_)))
    rw [cst16Off100Atom_bytes128]; apply AtomSep.pure_sepConj_elim_left; intro _; exact Entails.rfl
  refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hro_ext Entails.rfl)) ?_
  refine unpack_spqrByteVec (by sep_frame; exact Entails.rfl) fun capN nextPtr hnext_hdr_bnd hnext_len_le hcapN_lt63 hnext_ne hnext_bnd => ?_
  have hcapN_ne0 : capN ≠ 0 := by omega
  rw [show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
    show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 0x38 16, hnext_len]
  dsimp only [PrevBufOwn]; simp only [hcapN_ne0, ↓reduceIte]
  refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono (uninit_split2 (ab 0 + 8#64) 36 4 (by omega)) Entails.rfl)) ?_
  prog_steps_block
  prog_ext_call! (recvKeyExt_calls_nki F m.Heap m.Block pl (ab 0 + 8#64) nextPtr (linkPtr + 0x68#64) self1.next self1.ctr paRem saRem) => _
  · exact ⟨rfl, rfl, rfl, rfl, hnext_len, hctr_ne, by omega, by omega,
      add_ofNat_bound (n1 := 0x68) (n2 := 4) (by omega), by omega, by omega⟩
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hnki_ok, hnext'_len, houtKey_len⟩ => ?_
  generalize (spqrHkdfWith F (List.replicate 32 0#8) self1.next
    (toBEBytes 4 (self1.ctr + 1#32) ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64) = genr8r
    at hnki_ok hnext'_len houtKey_len ⊢
  let ctr' := self1.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
  change next'.length = 32 at hnext'_len; change outKey.length = 32 at houtKey_len
  prog_ext_call! (recvKeyExt_calls_shim F m.Heap m.Block pl) => _
  prog_steps_block
  prog_ext_call! (recvKeyExt_calls_alloc F m.Heap m.Block pl (paRem - mallocPhysCost 35) (saRem - mallocSlotsCost 35)) => outBufPtr
  · exact ⟨by decide, by decide, by decide, by decide,
      by change mallocPhysCost 32 ≤ _; omega, by change mallocSlotsCost 32 ≤ _; omega⟩
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hout_ne, _, _, hout_bnd⟩ => ?_
  rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hout_bnd ⊢
  prog_steps_block
  prog_branch
  prog_enter
  sep_rw [ptsTo_split_at (ab 0 + 8#64 + 4#64) outKey 16 (by omega) (by omega),
    uninit_split2 outBufPtr 16 16 (by omega),
    sret_split_16_8_8 sretPtr]
  rw [show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4,
    show ab 0 + 12#64 + 16#64 = ab 0 + 28#64 from addr_add_nat_add (ab 0) 12 16,
    ptsTo_eq_u128 (p := ab 0 + 12#64) (by simp [houtKey_len]),
    ptsTo_eq_u128 (p := ab 0 + 28#64) (by simp [houtKey_len]),
    show ptsTo (pl.atomAddr cst16Off100Atom.id) .discarded (leBytes128 0x0000000000000020_0000000000000000#128) =
      AtomSep.ptsToU128 (pl.atomAddr cst16Off100Atom.id) .discarded 0x0000000000000020_0000000000000000#128 from rfl]
  prog_steps_block
  prog_enter; prog_steps_block
  dsimp only [AtomSep.ptsToU128, Val.encodeLE]
  rw [leBytes128_take16 houtKey_len, leBytes128_drop16 houtKey_len,
    show leBytes128 0x0000000000000020_0000000000000000#128 = leBytes64 0#64 ++ leBytes64 32#64 by decide]
  sep_rw [ptsTo_join_at (ab 0 + 12#64) (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
  rw [List.take_append_drop]
  sep_rw [show ptsTo (ab 0 + 12#64) .full outKey = ptsTo (ab 0 + 8#64 + 4#64) .full outKey by rw [addr_add_nat_add],
    ptsTo_join_at (ab 0 + 8#64) (leBytes32 ctr') outKey 4 rfl (by simp [houtKey_len])]
  refine wp_uninit_ptsTo (ab 0 + 8#64) (leBytes32 ctr' ++ outKey) 36 (by simp [houtKey_len])
    (by sep_frame; exact Entails.rfl) ?_
  sep_rw [uninit_join2 (ab 0 + 8#64) 36 4 (by omega),
    ptsTo_join_at outBufPtr (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
  rw [List.take_append_drop]
  rw [hnext_len]
  sep_rw [pack_next_vec m.Block linkPtr nextPtr capN next' hnext_hdr_bnd hnext'_len (by omega) hcapN_lt63 hnext_ne hnext_bnd,
    ptsToU64_pair_split sretPtr 0#64 32#64,
    show ptsToU64 (sretPtr + 0x18#64) .full 32#64 = ptsToU64 (sretPtr + 0x10#64 + 8#64) .full 32#64 by rw [addr_add_nat_add],
    ptsToU64_pair_join (sretPtr + 0x10#64) outBufPtr 32#64]
  dsimp only [ptsToU64]
  sep_rw [pack_recvKey_ok_32 m.Block sretPtr outBufPtr outKey hsret_bnd houtKey_len hout_ne hout_bnd]
  refine Entails.trans ?_ (hpost next' outKey ctr' hnki_ok)
  rw [Nat.sub_sub, Nat.sub_sub]; sep_cancel

private theorem nat_lt64_of_lt63 {n : Nat} (h : n < 2 ^ 63) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem nat_le64_of_lt63 {n : Nat} (h : n < 2 ^ 63) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (nat_lt64_of_lt63 h)

private theorem nat_le_of_add_right {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem nat_le_of_add_left {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left b a) h

private theorem nat_sub_ge_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b :=
  Nat.le_sub_of_add_le h

private theorem nat_sub_ge_of_add3 {a b c d x : Nat} (hd : d ≤ b) (h : a + b + c ≤ x) :
    a + c ≤ x - d :=
  Nat.le_sub_of_add_le (by
    rw [Nat.add_right_comm]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hd a) c) h)

private theorem nat_sub_add_ge_of_add3 {a b c d r x : Nat} (hd : d ≤ b) (h : a + b + c ≤ x) :
    a + c ≤ x - d + r :=
  Nat.le_trans (nat_sub_ge_of_add3 hd h) (Nat.le_add_right _ r)

private theorem nat_mid_le_of_add3 {a b c d x : Nat} (hd : d ≤ b) (h : a + b + c ≤ x) : d ≤ x :=
  Nat.le_trans hd (Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right _ c) h))

private theorem nat_split2_sub {a b c d x : Nat} (h : a + (b + 2 * c) + d ≤ x) :
    a + c + d ≤ x - b := by
  refine Nat.le_sub_of_add_le ?_
  have hle : a + c + d + b ≤ a + (b + 2 * c) + d := by
    rw [Nat.two_mul, Nat.add_right_comm (a + c) d b]
    refine Nat.add_le_add_right ?_ d
    rw [Nat.add_assoc a c b, Nat.add_comm c b, ← Nat.add_assoc a b c, ← Nat.add_assoc a b (c + c)]
    exact Nat.add_le_add_left (Nat.le_add_right c c) (a + b)
  exact Nat.le_trans hle h

private theorem nat_le_sub_of_add2 {a b c d e x : Nat} (hd : d ≤ c) (h : a + (b + 2 * c) + e ≤ x) :
    d ≤ x - b :=
  nat_mid_le_of_add3 hd (nat_split2_sub h)

private theorem nat_sub2_ge {a b c d e x : Nat} (hd : d ≤ c) (h : a + (b + 2 * c) + e ≤ x) :
    a + c + e ≤ x - b - d := by
  refine Nat.le_sub_of_add_le (Nat.le_sub_of_add_le ?_)
  have hle : a + c + e + d + b ≤ a + (b + 2 * c) + e := by
    rw [Nat.two_mul, Nat.add_right_comm (a + c) e d, Nat.add_right_comm _ e b]
    refine Nat.add_le_add_right ?_ e
    rw [Nat.add_assoc a c d, Nat.add_assoc a (c + d) b, Nat.add_comm (c + d) b, ← Nat.add_assoc a b (c + d), ← Nat.add_assoc a b (c + c)]
    exact Nat.add_le_add_left (Nat.add_le_add_left hd c) (a + b)
  exact Nat.le_trans hle h

private theorem nat_sub2_add_ge {a b c d e r x : Nat} (hd : d ≤ c) (h : a + (b + 2 * c) + e ≤ x) :
    a + c + e ≤ x - b - d + r :=
  Nat.le_trans (nat_sub2_ge hd h) (Nat.le_add_right _ r)

private theorem nat_le_of_mul_succ {a b s x : Nat} (h : a + (s + 1) * b ≤ x) :
    a + b + s * b ≤ x := by
  rw [Nat.succ_mul, Nat.add_comm (s * b) b, ← Nat.add_assoc] at h; exact h

private theorem nat_sub_ge_of_add_step {a b c d x : Nat} (h : a + (b + c) + d ≤ x) :
    a + d ≤ x - b := by
  refine Nat.le_sub_of_add_le ?_
  have hle : a + d + b ≤ a + (b + c) + d := by
    rw [Nat.add_right_comm a d b]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right b c) a) d
  exact Nat.le_trans hle h

private theorem nat_ge_add_of_sub_le {a b c d e x : Nat} (hle : c ≤ d) (h : d + a + b ≤ x)
    (hsub : x - c ≤ e) : a + b ≤ e := by
  refine Nat.le_trans (Nat.le_sub_of_add_le ?_) hsub
  rw [Nat.add_comm (a + b) c]
  exact Nat.le_trans (Nat.add_le_add_right hle (a + b)) (by rw [← Nat.add_assoc]; exact h)

private theorem nat_sub_add_le_sub_sub {a b c d e x : Nat} (hle : c ≤ d) (hsub : x - c ≤ e) :
    x - (d + a + b) ≤ e - (a + b) := by
  rw [Nat.add_assoc d a b, ← Nat.sub_sub]
  exact Nat.sub_le_sub_right (Nat.le_trans (Nat.sub_le_sub_left hle x) hsub) (a + b)

private theorem nat_sub_eq_add_sub {a b c : Nat} (h : a + b ≤ c) : c - a = b + (c - (a + b)) := by
  rw [Nat.sub_add_eq, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' h)]

private theorem nat_add_sub_eq_sub_sub {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  rw [Nat.add_comm, Nat.sub_add_sub_cancel h2 h1]

private theorem nat_sub36_add_eq {n c : Nat} (h36 : 36 ≤ n) (hnc : n ≤ c) :
    36 + (c - n) = c - (n - 36) := by
  have h1 := nat_add_sub_eq_sub_sub (Nat.sub_le n 36) hnc
  rwa [Nat.sub_sub_self h36] at h1

private theorem nat_add_sub_eq_left {a b c : Nat} (h1 : a + b ≤ c) :
    a + (b + (c - (a + b))) = c := by
  rw [← Nat.add_assoc, Nat.add_sub_of_le h1]

private theorem bv_ule_add36_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b + 36 < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b + 36#64) = true) : a ≤ b + 36 := by
  rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq hb,
    BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

private theorem bv_ule_add36_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b + 36 < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b + 36#64) = true) : b + 36 < a := by
  rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq hb,
    BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact Nat.lt_of_not_le h

private theorem bv_not_lt_of_le {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
  rw [ofNat64_lt_iff ha (Nat.lt_of_le_of_lt h ha)]; exact Nat.not_lt.mpr h

private theorem bv_lt_of_lt {a b : Nat} (h : a < b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b := by
  rw [ofNat64_lt_iff (Nat.lt_trans h hb) hb]; exact h

private theorem bv_ult_sub_gt {k c l : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 c - BitVec.ofNat 64 l) = true) : k < c - l := by
  rw [ChainRecvKeyReserve.ofNat64_sub hl hc, BitVec.ult_eq_decide, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le c l) hc)] at h
  exact h

private theorem bv_not_ult_sub_le {k c l : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 c - BitVec.ofNat 64 l) = true) : c - l ≤ k := by
  rw [ChainRecvKeyReserve.ofNat64_sub hl hc, BitVec.ult_eq_decide, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le c l) hc)] at h
  exact Nat.le_of_not_lt h

private theorem bv_ule_sub_le {k c l : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : (BitVec.ofNat 64 c - BitVec.ofNat 64 l).ule (BitVec.ofNat 64 k) = true) : c - l ≤ k := by
  rw [ChainRecvKeyReserve.ofNat64_sub hl hc, BitVec.ule_eq_decide, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le c l) hc)] at h
  exact h

private theorem bv_not_ule_sub_gt {k c l : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 c - BitVec.ofNat 64 l).ule (BitVec.ofNat 64 k) = true) : k < c - l := by
  rw [ChainRecvKeyReserve.ofNat64_sub hl hc, BitVec.ule_eq_decide, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le c l) hc)] at h
  exact Nat.lt_of_not_le h

private theorem ptsTo_split_u32_at (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (h4 : i + 4 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs ⊢
      (ptsTo p .full (bs.take i) ∗
        ptsToU32 (p + BitVec.ofNat 64 i) .full (word32OfBytesLE ((bs.drop i).take 4) 0) ∗
        ptsTo (p + BitVec.ofNat 64 i + 4#64) .full ((bs.drop i).drop 4)) := by
  refine Entails.trans (ptsTo_split_at p bs i (by omega) hbnd) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 i) (bs.drop i) 4 (by simp; omega) (by simp; omega))) ?_
  rw [ptsTo_eq_u32 (p := p + BitVec.ofNat 64 i) (by simp; omega)]
  exact Entails.rfl

private theorem ptsTo_join_u32_at (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (h4 : i + 4 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take i) ∗
      ptsToU32 (p + BitVec.ofNat 64 i) .full (word32OfBytesLE ((bs.drop i).take 4) 0) ∗
      ptsTo (p + BitVec.ofNat 64 i + 4#64) .full ((bs.drop i).drop 4)) ⊢
      ptsTo p .full bs := by
  rw [← ptsTo_eq_u32 (p := p + BitVec.ofNat 64 i) (by simp; omega)]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_join_at (p + BitVec.ofNat 64 i) ((bs.drop i).take 4) ((bs.drop i).drop 4) 4 (by simp; omega) (by simp; omega))) ?_
  rw [List.take_append_drop]
  refine Entails.trans (ptsTo_join_at p (bs.take i) (bs.drop i) i (by simp; omega) (by simp; omega)) ?_
  rw [List.take_append_drop]; exact Entails.rfl

private theorem ptsTo_split_4_16_16_rest (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (h36 : i + 36 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo (p + BitVec.ofNat 64 i + 4#64) .full ((bs.drop i).drop 4) ⊢
      (AtomSep.ptsToU128 (p + BitVec.ofNat 64 i + 4#64) .full (word128OfBytesLE (((bs.drop i).drop 4).take 16) 0) ∗
        AtomSep.ptsToU128 (p + BitVec.ofNat 64 i + 20#64) .full (word128OfBytesLE ((((bs.drop i).drop 4).drop 16).take 16) 0) ∗
        ptsTo (p + BitVec.ofNat 64 i + 20#64 + 16#64) .full ((((bs.drop i).drop 4).drop 16).drop 16)) := by
  refine Entails.trans (ptsTo_split_at (p + BitVec.ofNat 64 i + 4#64) ((bs.drop i).drop 4) 16 (by simp; omega) (by simp; omega)) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 i + 4#64 + 16#64) (((bs.drop i).drop 4).drop 16) 16 (by simp; omega) (by simp; omega))) ?_
  rw [show p + BitVec.ofNat 64 i + 4#64 + 16#64 = p + BitVec.ofNat 64 i + 20#64 from addr_add_nat_add _ 4 16,
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i + 4#64) (by simp; omega),
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i + 20#64) (by simp; omega)]
  exact Entails.rfl

private theorem ptsTo_join_4_16_16_all (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (h36 : i + 36 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take i) ∗
      ptsToU32 (p + BitVec.ofNat 64 i) .full (word32OfBytesLE ((bs.drop i).take 4) 0) ∗
      AtomSep.ptsToU128 (p + BitVec.ofNat 64 i + 4#64) .full (word128OfBytesLE (((bs.drop i).drop 4).take 16) 0) ∗
      AtomSep.ptsToU128 (p + BitVec.ofNat 64 i + 20#64) .full (word128OfBytesLE ((((bs.drop i).drop 4).drop 16).take 16) 0) ∗
      ptsTo (p + BitVec.ofNat 64 i + 20#64 + 16#64) .full ((((bs.drop i).drop 4).drop 16).drop 16)) ⊢
      ptsTo p .full bs := by
  rw [← ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i + 4#64) (by simp; omega),
    ← ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i + 20#64) (by simp; omega)]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_join_at (p + BitVec.ofNat 64 i + 20#64) ((((bs.drop i).drop 4).drop 16).take 16)
      ((((bs.drop i).drop 4).drop 16).drop 16) 16 (by simp; omega) (by simp; omega))))) ?_
  rw [List.take_append_drop,
    show p + BitVec.ofNat 64 i + 20#64 = p + BitVec.ofNat 64 i + 4#64 + 16#64 from (addr_add_nat_add _ 4 16).symm]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_join_at (p + BitVec.ofNat 64 i + 4#64) (((bs.drop i).drop 4).take 16)
      (((bs.drop i).drop 4).drop 16) 16 (by simp; omega) (by simp; omega)))) ?_
  rw [List.take_append_drop]
  exact ptsTo_join_u32_at p bs i (by omega) hbnd

private theorem ptsTo_split_36_tail (p : BitVec 64) (bs : List (BitVec 8)) (newEnd : Nat)
    (h36 : newEnd + 36 = bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs ⊢
      (ptsTo p .full (bs.take newEnd) ∗
        AtomSep.ptsToU128 (p + BitVec.ofNat 64 newEnd) .full (word128OfBytesLE ((bs.drop newEnd).take 16) 0) ∗
        AtomSep.ptsToU128 (p + BitVec.ofNat 64 newEnd + 16#64) .full (word128OfBytesLE (((bs.drop newEnd).drop 16).take 16) 0) ∗
        ptsToU32 (p + BitVec.ofNat 64 newEnd + 32#64) .full (word32OfBytesLE (((bs.drop newEnd).drop 16).drop 16) 0)) := by
  refine Entails.trans (ptsTo_split_at p bs newEnd (by omega) hbnd) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 newEnd) (bs.drop newEnd) 16 (by simp; omega) (by simp; omega))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 newEnd + 16#64) ((bs.drop newEnd).drop 16) 16 (by simp; omega) (by simp; omega)))) ?_
  rw [show p + BitVec.ofNat 64 newEnd + 16#64 + 16#64 = p + BitVec.ofNat 64 newEnd + 32#64 from addr_add_nat_add _ 16 16,
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 newEnd) (by simp; omega),
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 newEnd + 16#64) (by simp; omega),
    ptsTo_eq_u32 (p := p + BitVec.ofNat 64 newEnd + 32#64) (by simp; omega)]
  exact Entails.rfl

private theorem ptsTo_join_36_tail (p : BitVec 64) (bs : List (BitVec 8)) (newEnd : Nat)
    (h36 : newEnd + 36 = bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take newEnd) ∗
      AtomSep.ptsToU128 (p + BitVec.ofNat 64 newEnd) .full (word128OfBytesLE ((bs.drop newEnd).take 16) 0) ∗
      AtomSep.ptsToU128 (p + BitVec.ofNat 64 newEnd + 16#64) .full (word128OfBytesLE (((bs.drop newEnd).drop 16).take 16) 0) ∗
      ptsToU32 (p + BitVec.ofNat 64 newEnd + 32#64) .full (word32OfBytesLE (((bs.drop newEnd).drop 16).drop 16) 0)) ⊢
      ptsTo p .full bs := by
  rw [← ptsTo_eq_u128 (p := p + BitVec.ofNat 64 newEnd) (by simp; omega),
    ← ptsTo_eq_u128 (p := p + BitVec.ofNat 64 newEnd + 16#64) (by simp; omega),
    ← ptsTo_eq_u32 (p := p + BitVec.ofNat 64 newEnd + 32#64) (by simp; omega),
    show p + BitVec.ofNat 64 newEnd + 32#64 = p + BitVec.ofNat 64 newEnd + 16#64 + 16#64 from (addr_add_nat_add _ 16 16).symm]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_join_at (p + BitVec.ofNat 64 newEnd + 16#64) (((bs.drop newEnd).drop 16).take 16)
      (((bs.drop newEnd).drop 16).drop 16) 16 (by simp; omega) (by simp; omega)))) ?_
  rw [List.take_append_drop]
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_join_at (p + BitVec.ofNat 64 newEnd) ((bs.drop newEnd).take 16)
      ((bs.drop newEnd).drop 16) 16 (by simp; omega) (by simp; omega))) ?_
  rw [List.take_append_drop]
  refine Entails.trans (ptsTo_join_at p (bs.take newEnd) (bs.drop newEnd) newEnd (by simp; omega) (by simp; omega)) ?_
  rw [List.take_append_drop]; exact Entails.rfl

private theorem ptsTo_split_36_at (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat)
    (h36 : i + 36 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs ⊢
      (ptsTo p .full (bs.take i) ∗
        AtomSep.ptsToU128 (p + BitVec.ofNat 64 i) .full (word128OfBytesLE ((bs.drop i).take 16) 0) ∗
        AtomSep.ptsToU128 (p + BitVec.ofNat 64 i + 16#64) .full (word128OfBytesLE (((bs.drop i).drop 16).take 16) 0) ∗
        ptsToU32 (p + BitVec.ofNat 64 i + 32#64) .full (word32OfBytesLE ((((bs.drop i).drop 16).drop 16).take 4) 0) ∗
        ptsTo (p + BitVec.ofNat 64 i + 32#64 + 4#64) .full ((((bs.drop i).drop 16).drop 16).drop 4)) := by
  refine Entails.trans (ptsTo_split_at p bs i (by omega) hbnd) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 i) (bs.drop i) 16 (by simp; omega) (by simp; omega))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 i + 16#64) ((bs.drop i).drop 16) 16 (by simp; omega) (by simp; omega)))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + BitVec.ofNat 64 i + 16#64 + 16#64) (((bs.drop i).drop 16).drop 16) 4 (by simp; omega) (by simp; omega))))) ?_
  rw [show p + BitVec.ofNat 64 i + 16#64 + 16#64 = p + BitVec.ofNat 64 i + 32#64 from addr_add_nat_add _ 16 16,
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i) (by simp; omega),
    ptsTo_eq_u128 (p := p + BitVec.ofNat 64 i + 16#64) (by simp; omega),
    ptsTo_eq_u32 (p := p + BitVec.ofNat 64 i + 32#64) (by simp; omega)]
  exact Entails.rfl

private theorem ptsTo_rejoin_swap36_words (p : BitVec 64) (bs : List (BitVec 8)) (i newEnd : Nat)
    (h36 : newEnd + 36 = bs.length) (hi : i + 36 ≤ bs.length) (hbnd : bs.length < 2 ^ 63) :
    (ptsTo p .full (bs.take i) ∗
      ptsTo (p + BitVec.ofNat 64 i) .full (leBytes128 (word128OfBytesLE ((bs.drop newEnd).take 16) 0)) ∗
      ptsTo (p + BitVec.ofNat 64 i + 16#64) .full (leBytes128 (word128OfBytesLE (((bs.drop newEnd).drop 16).take 16) 0)) ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64) .full (leBytes32 (word32OfBytesLE (((bs.drop newEnd).drop 16).drop 16) 0)) ∗
      ptsTo (p + BitVec.ofNat 64 i + 32#64 + 4#64) .full ((((bs.drop i).drop 16).drop 16).drop 4)) ⊢
      ptsTo p .full (bs.take i ++ bs.drop newEnd ++ bs.drop (i + 36)) := by
  have hle16_a : leBytes128 (word128OfBytesLE ((bs.drop newEnd).take 16) 0) = (bs.drop newEnd).take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero,
      List.take_of_length_le (by simp)]
  have hle16_b : leBytes128 (word128OfBytesLE (((bs.drop newEnd).drop 16).take 16) 0) = ((bs.drop newEnd).drop 16).take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero,
      List.take_of_length_le (by simp)]
  have hle4_c : leBytes32 (word32OfBytesLE (((bs.drop newEnd).drop 16).drop 16) 0) = ((bs.drop newEnd).drop 16).drop 16 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp; omega), List.drop_zero,
      List.take_of_length_le (by simp; omega)]
  rw [hle16_a, hle16_b, hle4_c]
  sep_rw [ptsTo_join_at (p + BitVec.ofNat 64 i) ((bs.drop newEnd).take 16) (((bs.drop newEnd).drop 16).take 16) 16
    (by simp; omega) (by simp; omega)]
  have h32_eq : (bs.drop newEnd).take 16 ++ ((bs.drop newEnd).drop 16).take 16 = (bs.drop newEnd).take 32 := by
    rw [← List.take_append_drop 16 ((bs.drop newEnd).take 32), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
  have h4_eq : ((bs.drop newEnd).drop 16).drop 16 = (bs.drop newEnd).drop 32 := by rw [List.drop_drop]
  rw [h32_eq, h4_eq, show (((bs.drop i).drop 16).drop 16).drop 4 = (((bs.drop i).drop 32).drop 4) by simp [List.drop_drop]]
  refine Entails.trans (by sep_perm)
    (Entails.trans (ptsTo_rejoin_write36 p bs i ((bs.drop newEnd).take 32) ((bs.drop newEnd).drop 32)
      hi (by simp; omega) (by simp; omega) hbnd) ?_)
  rw [List.take_append_drop]; exact Entails.rfl

set_option maxHeartbeats 800000 in
private theorem v5_gc_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    (sretPtr linkPtr prevPtr : BitVec 64) (capP : Nat) (idx : BitVec 32)
    (params : ChainParamsPB) (horizon : BitVec 32) (prevGc : KeyHistory) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64) (hcapP_lt63 : capP < 2 ^ 63)
    (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hcont : (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗
        PrevBufOwn m.Block capP prevPtr prevGc.data ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 34 [.int .w64 sretPtr, .int .w64 (linkPtr + 0x68#64), .int .w64 linkPtr]) :
    ∀ (k i : Nat) (self : KeyHistory),
      i + k = self.data.length → i < self.data.length → self.data.length ≤ capP →
      self.gcLoop (toBEBytes 4 horizon) params i = .ok prevGc →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.data.length) ∗
        PrevBufOwn m.Block capP prevPtr self.data ∗
        ptsToU32 (ab 0 + 8#64) .full (rev32U32 horizon) ∗ ptsToUninit (ab 0 + 12#64) 36 ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 53
        [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 self.data.length),
          .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 prevPtr,
          .int .w64 (linkPtr + 0x68#64), .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
          .int .w64 linkPtr] := by
  have hab8_bnd : (ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 40) (by omega)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i self hk hilt hlen_le hgc
    have hlen_lt63 : self.data.length < 2 ^ 63 := Nat.lt_of_le_of_lt hlen_le hcapP_lt63
    have hlen_lt64 : self.data.length < 2 ^ 64 := nat_lt64_of_lt63 hlen_lt63
    have hlen_le64 : self.data.length ≤ 2 ^ 64 := Nat.le_of_lt hlen_lt64
    have hcapP_ne0 : capP ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) (Nat.lt_of_lt_of_le hilt hlen_le))
    have hi4_le : i + 4 ≤ self.data.length := by
      by_contra h; rw [gcLoop_step hilt] at hgc; simp [Nat.lt_of_not_le h] at hgc
    have hi_le : i ≤ self.data.length := Nat.le_of_lt hilt
    have hi4_lt64 : i + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hi4_le hlen_lt64
    have hnot_hi53 : ¬ (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 i + 4#64) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat64_add_eq hi4_lt64]
      exact bv_not_lt_of_le hi4_le hlen_lt64
    prog_enter; prog_steps_block
    prog_branch
    prog_enter
    sep_rw [show PrevBufOwn m.Block capP prevPtr self.data =
        (ptsTo prevPtr .full self.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) ∗ m.Block prevPtr capP) by
      dsimp only [PrevBufOwn]; simp [hcapP_ne0],
      ptsTo_split_u32_at prevPtr self.data i hi4_le hlen_le64]
    prog_steps_block
    rw [bvBswap_w32_eq_rev32U32, bvBswap_w32_eq_rev32U32, rev32U32_involutive]
    have hw_eq : word32OfBytesLE ((self.data.drop i).take 4) 0 = word32OfBytesLE self.data i := by
      simpa [AtomSep.Pure.readSlice] using word32OfBytesLE_readSlice_drop (bs := self.data) (k := i) (m := 0) hi4_le
    have hblt := rev32_lt_iff_bytesLt_be (bs := self.data) (i := i) horizon hi4_le
    sep_rw [ptsTo_join_u32_at prevPtr self.data i hi4_le hlen_le64]
    prog_branch
    · rename_i hle54
      rw [bv32_not_ult_eq_ule, hw_eq] at hle54
      have hblt_f : CryptoVerification.LibsignalSpqrV1.bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = false := by
        rw [← hblt, decide_eq_false_iff_not]; simp only [BitVec.ule_eq_decide, decide_eq_true_eq] at hle54
        exact fun hlt => Nat.not_le.mpr (BitVec.lt_def.mp hlt) hle54
      rw [gcLoop_step hilt, hblt_f] at hgc
      simp only [Nat.not_lt.mpr hi4_le, Bool.false_eq_true, ↓reduceIte] at hgc
      prog_enter; prog_steps_block
      prog_enter; prog_steps_block
      have hi36_lt64 : i + 36 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hilt hlen_lt63) 36) (by decide)
      prog_branch
      · rename_i hge52
        have hge52' : self.data.length ≤ i + 36 := bv_ule_add36_ge hlen_lt64 hi36_lt64 hge52
        rw [gcLoop_done (Nat.not_lt.mpr hge52')] at hgc; cases hgc
        have hrecl : (ptsToU32 (ab 0 + 8#64) .full (rev32U32 horizon) ∗ ptsToUninit (ab 0 + 12#64) 36) ⊢
            |==> ptsToUninit (ab 0 + 8#64) 40 := by
          refine Entails.trans (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
            (uninit_of_ptsTo (p := ab 0 + 8#64) (bs := leBytes32 (rev32U32 horizon)) (n := 4) rfl)
            (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl)) (AtomSep.bupd_mono ?_)
          rw [show ab 0 + 12#64 = ab 0 + 8#64 + 4#64 from (addr_add_nat_add (ab 0) 8 4).symm]
          exact uninit_join2 (ab 0 + 8#64) 4 36 hab8_bnd
        exact Entails.trans (Entails.trans (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm)
          (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hrecl Entails.rfl)))) hcont
      · rename_i hlt52
        have hlt52' : i + 36 < self.data.length := bv_ule_add36_lt hlen_lt64 hi36_lt64 hlt52
        rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq hi36_lt64]
        have hk36_lt : k - 36 < k := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 35) (by omega)) (by decide)
        exact Entails.trans (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm)
          (ih (k - 36) hk36_lt (i + 36) self (by omega) hlt52' hlen_le hgc)
    · rename_i hgt54
      rw [bv32_not_ult_eq_ule, hw_eq] at hgt54
      have hblt_t : CryptoVerification.LibsignalSpqrV1.bytesLt ((self.data.drop i).take 4) (toBEBytes 4 horizon) = true := by
        rw [← hblt, decide_eq_true_iff]; simp only [BitVec.ule_eq_decide, decide_eq_true_eq] at hgt54
        exact BitVec.lt_def.mpr (Nat.lt_of_not_le hgt54)
      rw [gcLoop_step hilt, hblt_t] at hgc
      simp only [Nat.not_lt.mpr hi4_le, ↓reduceIte] at hgc
      let newEnd := self.data.length - 36
      have hi36_lt64 : i + 36 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hilt hlen_lt63) 36) (by decide)
      prog_enter; prog_steps_block
      prog_branch
      · rename_i hge55
        have hge55' : self.data.length ≤ i + 36 := bv_ule_add36_ge hlen_lt64 hi36_lt64 hge55
        have hrem_d : (self.remove i params).data = self.data.take i := by
          unfold KeyHistory.remove; simp [KeyHistory.KEY_SIZE, Nat.not_lt.mpr hge55']
        have hnot_hi57 : ¬ (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 i) :=
          bv_not_lt_of_le hi_le hlen_lt64
        prog_enter; prog_steps_block
        prog_branch
        prog_enter
        rw [gcLoop_done (by rw [hrem_d, List.length_take_of_le hi_le]; exact Nat.lt_irrefl _)] at hgc; cases hgc
        sep_rw [ptsTo_split_at prevPtr self.data i hi_le hlen_le64]
        refine wp_uninit_ptsTo (prevPtr + BitVec.ofNat 64 i) (self.data.drop i) (self.data.length - i)
          (by rw [List.length_drop]) (by sep_frame; exact Entails.rfl) ?_
        refine wp_uninit_ptsTo (ab 0 + 8#64) (leBytes32 (rev32U32 horizon)) 4 rfl
          (by sep_frame; exact Entails.rfl) ?_
        rw [show ab 0 + 12#64 = ab 0 + 8#64 + 4#64 from (addr_add_nat_add (ab 0) 8 4).symm]
        have hun_bnd : prevPtr.toNat + (i + ((self.data.length - i) + (capP - self.data.length))) ≤ 2 ^ 64 := by
          rw [nat_add_sub_eq_sub_sub hi_le hlen_le, Nat.add_sub_of_le (Nat.le_trans hi_le hlen_le)]; exact hprev_bnd
        sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) =
            ptsToUninit (prevPtr + BitVec.ofNat 64 i + BitVec.ofNat 64 (self.data.length - i)) (capP - self.data.length) by
          rw [addr_add_nat_add, Nat.add_sub_of_le hi_le],
          uninit_join2 (prevPtr + BitVec.ofNat 64 i) (self.data.length - i) (capP - self.data.length)
            (add_ofNat_bound (n1 := i) (n2 := (self.data.length - i) + (capP - self.data.length)) hun_bnd),
          uninit_join2 (ab 0 + 8#64) 4 36 hab8_bnd]
        prog_steps_block
        rw [bv64_not_uge_eq_ult]
        prog_branch
        prog_enter; prog_term
        dsimp only [Val.encodeLE]
        refine Entails.trans ?_ hcont
        dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]
        rw [hrem_d, List.length_take_of_le hi_le, nat_add_sub_eq_sub_sub hi_le hlen_le]
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
          (AtomSep.sepConj_mono (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl) Entails.rfl)))
      · rename_i hlt55
        have hlt55' : i + 36 < self.data.length := bv_ule_add36_lt hlen_lt64 hi36_lt64 hlt55
        have h36_le : 36 ≤ self.data.length := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 36 i) hlt55')
        have hnewEnd_eq : newEnd + 36 = self.data.length := Nat.sub_add_cancel h36_le
        have hnewEnd_bv : BitVec.ofNat 64 self.data.length - 36#64 = BitVec.ofNat 64 newEnd :=
          ChainRecvKeyReserve.ofNat64_sub h36_le hlen_lt64
        prog_enter
        sep_rw [ptsTo_split_36_tail prevPtr self.data newEnd hnewEnd_eq hlen_le64]
        rw [← hnewEnd_bv]
        prog_steps_block 10
        rw [hnewEnd_bv]
        sep_rw [ptsTo_join_36_tail prevPtr self.data newEnd hnewEnd_eq hlen_le64,
          ptsTo_split_36_at prevPtr self.data i (Nat.le_of_lt hlt55') hlen_le64]
        prog_steps_block
        have hnot_hi57 : ¬ (BitVec.ofNat 64 self.data.length < BitVec.ofNat 64 newEnd) :=
          bv_not_lt_of_le (Nat.sub_le _ _) hlen_lt64
        prog_enter; prog_steps_block
        prog_branch
        prog_enter
        dsimp only [AtomSep.ptsToU128, ptsToU32, Val.encodeLE, Val.asInt]
        simp only [↓reduceDIte]
        sep_rw [ptsTo_rejoin_swap36_words prevPtr self.data i newEnd hnewEnd_eq (Nat.le_of_lt hlt55') hlen_lt63]
        have ⟨hupd_len, hupd_take⟩ := list_swap36_take_eq self i params hlt55'
        set upd := self.data.take i ++ self.data.drop newEnd ++ self.data.drop (i + 36)
        have hupd_le64 : upd.length ≤ 2 ^ 64 := by rw [hupd_len]; exact hlen_le64
        sep_rw [ptsTo_split_at prevPtr upd newEnd (by rw [hupd_len]; exact Nat.sub_le _ _) hupd_le64]
        refine wp_uninit_ptsTo (prevPtr + BitVec.ofNat 64 newEnd) (upd.drop newEnd) 36
          (by rw [List.length_drop, hupd_len, Nat.sub_sub_self h36_le]) (by sep_frame; exact Entails.rfl) ?_
        have hun_bnd2 : prevPtr.toNat + (newEnd + (36 + (capP - self.data.length))) ≤ 2 ^ 64 := by
          rw [nat_sub36_add_eq h36_le hlen_le, Nat.add_sub_of_le (Nat.le_trans (Nat.sub_le _ _) hlen_le)]; exact hprev_bnd
        sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self.data.length) (capP - self.data.length) =
            ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd + 36#64) (capP - self.data.length) by
          rw [addr_add_nat_add, hnewEnd_eq],
          uninit_join2 (prevPtr + BitVec.ofNat 64 newEnd) 36 (capP - self.data.length)
            (add_ofNat_bound (n1 := newEnd) (n2 := 36 + (capP - self.data.length)) hun_bnd2)]
        have hi_lt_newEnd : i < newEnd := Nat.lt_sub_of_add_lt hlt55'
        have hlt58 : BitVec.ofNat 64 i < BitVec.ofNat 64 newEnd :=
          bv_lt_of_lt hi_lt_newEnd (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen_lt64)
        prog_steps_block
        rw [bv64_not_uge_eq_ult]
        prog_branch
        have hrem_len : (self.remove i params).data.length = newEnd := remove_len_sub36 self i params hlt55'
        rw [← hrem_len]
        have hk36_lt : k - 36 < k := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 35) (by omega)) (by decide)
        refine Entails.trans ?_
          (ih (k - 36) hk36_lt i (self.remove i params) (by rw [hrem_len]; omega)
            (by rw [hrem_len]; exact hi_lt_newEnd) (by rw [hrem_len]; exact Nat.le_trans (Nat.sub_le _ _) hlen_le) hgc)
        dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]
        rw [hrem_len, ← hupd_take, nat_sub36_add_eq h36_le hlen_le]; sep_perm

set_option maxHeartbeats 800000 in
private theorem v5_get_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    (sretPtr linkPtr prevPtr : BitVec 64) (capP pa sa : Nat) (idx : BitVec 32)
    (params : ChainParamsPB) (self0 : KeyHistory) (sretInit : List (BitVec 8))
    (res : Except ChainError (KeyHistory × CryptoVerification.LibsignalSpqrV1.Bytes)) (Frame : SepProp)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hsretInit : sretInit.length = 0x20)
    (hcapP_lt63 : capP < 2 ^ 63) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hpa : mallocPhysCost 32 ≤ pa) (hsa : mallocSlotsCost 32 ≤ sa)
    (hpost_ok : ∀ self' key, res = .ok (self', key) →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self'.data.length) ∗
        PrevBufOwn m.Block capP prevPtr self'.data ∗
        ByteVecResultOwn m.Block sretPtr .full (.ok key) ∗
        m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢ post [])
    (hpost_err : res = .error (.err (.keyAlreadyRequested idx)) →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗
        PrevBufOwn m.Block capP prevPtr self0.data ∗
        ByteVecResultOwn m.Block sretPtr .full (.error (.keyAlreadyRequested idx)) ∗
        m.Heap pa sa ∗ Frame) ⊢ post []) :
    ∀ (k i : Nat), i + 36 * k = self0.data.length → i % 36 = 0 → self0.data.length % 36 = 0 →
      self0.data.length ≤ capP → self0.getLoop idx (toBEBytes 4 idx) params i = res →
      (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗
        PrevBufOwn m.Block capP prevPtr self0.data ∗
        ptsTo sretPtr .full sretInit ∗ m.Heap pa sa ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 37
        [.int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx),
          .int .w64 (BitVec.zeroExtend 64 (rev32U32 idx)),
          .int .w64 (BitVec.ofNat 64 self0.data.length),
          .int .w64 (BitVec.ofNat 64 self0.data.length),
          .int .w64 linkPtr,
          .int .w64 (prevPtr + BitVec.ofNat 64 i - 36#64),
          .int .w64 (BitVec.ofNat 64 i - 36#64),
          .int .w64 prevPtr] := by
  intro k; induction k with
  | zero =>
    intro i hk _ _ _ hgl_eq
    have hi_eq : i = self0.data.length := by omega
    subst hi_eq
    have hdone : res = .error (.err (.keyAlreadyRequested idx)) := by rw [← hgl_eq]; exact getLoop_done (by omega)
    prog_enter; prog_steps_block
    simp only [BitVec.sub_self, beq_self_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_enter
    sep_rw [ptsTo_split_at sretPtr sretInit 8 (by omega) (by omega),
      ptsTo_split_at (sretPtr + 8#64) (sretInit.drop 8) 1 (by simp [hsretInit]) (by simp [hsretInit]),
      ptsTo_split_at (sretPtr + 8#64 + 1#64) ((sretInit.drop 8).drop 1) 3 (by simp [hsretInit]) (by simp [hsretInit]),
      ptsTo_split_at (sretPtr + 8#64 + 1#64 + 3#64) (((sretInit.drop 8).drop 1).drop 3) 4 (by simp [hsretInit]) (by simp [hsretInit])]
    rw [show sretPtr + 8#64 + 1#64 = sretPtr + 9#64 from addr_add_nat_add sretPtr 8 1,
      show sretPtr + 9#64 + 3#64 = sretPtr + 0x0c#64 from addr_add_nat_add sretPtr 9 3,
      show sretPtr + 0x0c#64 + 4#64 = sretPtr + 0x10#64 from addr_add_nat_add sretPtr 12 4,
      ptsTo_eq_u64 (p := sretPtr) (by simp [hsretInit]),
      ptsTo_eq_u8 (p := sretPtr + 8#64) (by simp [hsretInit]),
      ptsTo_eq_u32 (p := sretPtr + 0x0c#64) (by simp [hsretInit])]
    prog_steps_block
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    dsimp only [Val.encodeLE]
    sep_rw [pack_recvKey_err_u32 m.Block sretPtr (.keyAlreadyRequested idx) 11#8 idx
      (((sretInit.drop 8).drop 1).take 3) ((((sretInit.drop 8).drop 1).drop 3).drop 4)
      hsret_bnd (Or.inr ⟨rfl, rfl⟩) (by simp [hsretInit]) (by simp [hsretInit])]
    exact Entails.trans (by sep_perm) (hpost_err hdone)
  | succ k' ih =>
    intro i hk hi36 hlen36 hlen_le hgl_eq
    have hlen_lt63 : self0.data.length < 2 ^ 63 := Nat.lt_of_le_of_lt hlen_le hcapP_lt63
    have hlen_lt64 : self0.data.length < 2 ^ 64 := nat_lt64_of_lt63 hlen_lt63
    have hlen_le64 : self0.data.length ≤ 2 ^ 64 := Nat.le_of_lt hlen_lt64
    have hi36_le : i + 36 ≤ self0.data.length := by
      rw [← hk, Nat.mul_succ, Nat.add_comm (36 * k') 36, ← Nat.add_assoc]; exact Nat.le_add_right _ _
    have hi4_le : i + 4 ≤ self0.data.length := Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 36) i) hi36_le
    have h36_le : 36 ≤ self0.data.length := Nat.le_trans (Nat.le_add_left 36 i) hi36_le
    have hi_lt : i < self0.data.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 36)) hi36_le
    have hi_lt64 : i < 2 ^ 64 := Nat.lt_trans hi_lt hlen_lt64
    have hi4_lt64 : i + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hi4_le hlen_lt64
    have hi36_lt64 : i + 36 < 2 ^ 64 := Nat.lt_of_le_of_lt hi36_le hlen_lt64
    have hcapP_ne0 : capP ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le i) hi_lt) hlen_le)
    have hi_ne_len : BitVec.ofNat 64 self0.data.length ≠ BitVec.ofNat 64 i :=
      ofNat64_ne_of_ne hlen_lt64 hi_lt64 (Nat.ne_of_gt hi_lt)
    prog_enter; prog_steps_block
    prog_branch
    have hnot_hi38 : ¬ (BitVec.ofNat 64 self0.data.length < BitVec.ofNat 64 i - 36#64 + 40#64) := by
      have h40 : BitVec.ofNat 64 i - 36#64 + 40#64 = BitVec.ofNat 64 (i + 4) := by
        rw [show (40#64 : BitVec 64) = 36#64 + 4#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel,
          show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat64_add_eq hi4_lt64]
      rw [h40]; exact bv_not_lt_of_le hi4_le hlen_lt64
    prog_enter; prog_steps_block
    prog_branch
    prog_enter
    sep_rw [show PrevBufOwn m.Block capP prevPtr self0.data =
        (ptsTo prevPtr .full self0.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) ∗ m.Block prevPtr capP) by
      dsimp only [PrevBufOwn]; simp [hcapP_ne0],
      ptsTo_split_u32_at prevPtr self0.data i hi4_le hlen_le64]
    rw [← show (prevPtr + BitVec.ofNat 64 i - 36#64) + 36#64 = prevPtr + BitVec.ofNat 64 i from BitVec.sub_add_cancel _ _]
    prog_steps_block
    rw [BitVec.sub_add_cancel]
    have hw_eq : word32OfBytesLE ((self0.data.drop i).take 4) 0 = word32OfBytesLE self0.data i := by
      simpa [AtomSep.Pure.readSlice] using word32OfBytesLE_readSlice_drop (bs := self0.data) (k := i) (m := 0) hi4_le
    rw [hw_eq]
    have hbeq := word32_eq_rev32_iff_take4_eq_be (bs := self0.data) (i := i) idx hi4_le
    prog_branch
    · rename_i hne39
      rw [bv32_sub_eq_zero_iff] at hne39
      have hbeq_f : ((self0.data.drop i).take 4 == toBEBytes 4 idx) = false := by
        rw [← hbeq]; simp only [Bool.not_eq_true'] at hne39; exact hne39
      rw [getLoop_step hi_lt, hbeq_f] at hgl_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hgl_eq
      rw [← hw_eq]
      sep_rw [ptsTo_join_u32_at prevPtr self0.data i hi4_le hlen_le64]
      have harg_p : prevPtr + BitVec.ofNat 64 (i + 36) - 36#64 = prevPtr + BitVec.ofNat 64 i := by
        rw [← ofNat64_add_eq hi36_lt64, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have harg_i : BitVec.ofNat 64 (i + 36) - 36#64 = BitVec.ofNat 64 i := by
        rw [← ofNat64_add_eq hi36_lt64, BitVec.add_sub_cancel]
      have hk_next : (i + 36) + 36 * k' = self0.data.length := by
        rw [Nat.add_assoc, Nat.add_comm 36 (36 * k'), ← Nat.mul_succ]; exact hk
      have hih := ih (i + 36) hk_next (by rw [Nat.add_mod_right]; exact hi36) hlen36 hlen_le hgl_eq
      rw [harg_p, harg_i] at hih
      exact Entails.trans (by dsimp only [PrevBufOwn]; simp [hcapP_ne0]; sep_perm) hih
    · rename_i heq39
      rw [bv32_sub_eq_zero_iff] at heq39
      have hbeq_t : ((self0.data.drop i).take 4 == toBEBytes 4 idx) = true := by
        rw [← hbeq]; simp only [Bool.not_eq_true', Bool.not_eq_false] at heq39; exact heq39
      rw [getLoop_step hi_lt, hbeq_t] at hgl_eq; simp only [↓reduceIte] at hgl_eq
      let outKey := (self0.data.drop (i + 4)).take 32
      have houtKey_len : outKey.length = 32 :=
        List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' (by rw [Nat.add_assoc]; exact hi36_le))
      have hgl_ok : res = .ok (self0.remove i params, outKey) := hgl_eq.symm
      have hnot_hi40 : ¬ (BitVec.ofNat 64 self0.data.length < BitVec.ofNat 64 i + 36#64) := by
        rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofNat64_add_eq hi36_lt64]
        exact bv_not_lt_of_le hi36_le hlen_lt64
      prog_enter; prog_steps_block
      prog_branch
      prog_enter
      prog_ext_call! (recvKeyExt_calls_shim F m.Heap m.Block pl) => _
      prog_steps_block
      prog_ext_call! (recvKeyExt_calls_alloc F m.Heap m.Block pl pa sa) => outBufPtr
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hout_ne, _, _, hout_bnd⟩ => ?_
      rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hout_bnd ⊢
      prog_steps_block
      prog_branch
      prog_enter
      sep_rw [uninit_split2 outBufPtr 16 16 hout_bnd,
        ptsTo_split_4_16_16_rest prevPtr self0.data i hi36_le hlen_le64]
      prog_steps_block
      dsimp only [Val.encodeLE]
      have hk0 : (((self0.data.drop i).drop 4).take 16) = outKey.take 16 := by
        dsimp only [outKey]; rw [List.drop_drop, List.take_take]; rfl
      have hk1 : ((((self0.data.drop i).drop 4).drop 16).take 16) = outKey.drop 16 := by
        dsimp only [outKey]; rw [List.drop_drop, List.drop_drop, List.drop_take, List.drop_drop, Nat.add_assoc]
      rw [hk0, hk1, leBytes128_take16 houtKey_len, leBytes128_drop16 houtKey_len]
      sep_rw [ptsTo_join_at outBufPtr (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
      rw [List.take_append_drop]
      rw [← hk0, ← hk1, ← hw_eq]
      sep_rw [ptsTo_join_4_16_16_all prevPtr self0.data i hi36_le hlen_le64]
      let newEnd := self0.data.length - 36
      have hnewEnd_eq : newEnd + 36 = self0.data.length := Nat.sub_add_cancel h36_le
      have hfin : (self0.remove i params).data.length = newEnd →
          ∀ (tailDrop : List (BitVec 8)), tailDrop.length = 36 →
          (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.data.length) ∗
            ptsTo prevPtr .full (self0.remove i params).data ∗
            ptsTo (prevPtr + BitVec.ofNat 64 newEnd) .full tailDrop ∗
            ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) ∗
            m.Block prevPtr capP ∗ ptsTo outBufPtr .full outKey ∗ m.Block outBufPtr 32 ∗
            ptsTo sretPtr .full sretInit ∗ m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) ∗ Frame) ⊢
          (recvBlkCtx F m ab post).wpBlk 44
            [.int .w64 outBufPtr, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 self0.data.length),
              .int .w64 (BitVec.ofNat 64 newEnd), .int .w64 linkPtr] := by
        intro hrem_len tailDrop htd_len
        have hnot_hi44 : ¬ (BitVec.ofNat 64 self0.data.length < BitVec.ofNat 64 newEnd) :=
          bv_not_lt_of_le (Nat.sub_le _ _) hlen_lt64
        prog_enter; prog_steps_block
        prog_branch
        prog_enter
        refine wp_uninit_ptsTo (prevPtr + BitVec.ofNat 64 newEnd) tailDrop 36 htd_len
          (by sep_frame; exact Entails.rfl) ?_
        refine wp_uninit_ptsTo sretPtr sretInit 0x20 hsretInit (by sep_frame; exact Entails.rfl) ?_
        have hun_bnd : prevPtr.toNat + (newEnd + (36 + (capP - self0.data.length))) ≤ 2 ^ 64 := by
          rw [nat_sub36_add_eq h36_le hlen_le, Nat.add_sub_of_le (Nat.le_trans (Nat.sub_le _ _) hlen_le)]; exact hprev_bnd
        sep_rw [show ptsToUninit (prevPtr + BitVec.ofNat 64 self0.data.length) (capP - self0.data.length) =
            ptsToUninit (prevPtr + BitVec.ofNat 64 newEnd + 36#64) (capP - self0.data.length) by
          rw [addr_add_nat_add, hnewEnd_eq],
          uninit_join2 (prevPtr + BitVec.ofNat 64 newEnd) 36 (capP - self0.data.length)
            (add_ofNat_bound (n1 := newEnd) (n2 := 36 + (capP - self0.data.length)) hun_bnd)]
        prog_steps_block
        prog_enter
        sep_rw [sret_split_8_8_8_8 sretPtr]
        prog_steps_block
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block
        sep_rw [show ptsTo (sretPtr + 0x18#64) .full (leBytes64 32#64) = ptsToU64 (sretPtr + 0x10#64 + 8#64) .full 32#64 by
            rw [addr_add_nat_add]; rfl,
          ptsToU64_pair_join (sretPtr + 0x10#64) outBufPtr 32#64]
        sep_rw [pack_recvKey_ok_32 m.Block sretPtr outBufPtr outKey hsret_bnd houtKey_len hout_ne hout_bnd]
        refine Entails.trans ?_ (hpost_ok (self0.remove i params) outKey hgl_ok)
        dsimp only [PrevBufOwn]; simp only [hcapP_ne0, ↓reduceIte]
        rw [hrem_len, nat_sub36_add_eq h36_le hlen_le]; sep_perm
      prog_branch
      · rename_i hge42
        have hge42' : self0.data.length ≤ i + 36 := bv_ule_add36_ge hlen_lt64 hi36_lt64 hge42
        have hi_eq : i = newEnd := by
          have h1 : i + 36 = self0.data.length := Nat.le_antisymm hi36_le hge42'
          dsimp only [newEnd]; rw [← h1, Nat.add_sub_cancel]
        have hrem_d : (self0.remove i params).data = self0.data.take i := by
          unfold KeyHistory.remove; simp [KeyHistory.KEY_SIZE, Nat.not_lt.mpr hge42']
        have hrem_len : (self0.remove i params).data.length = newEnd := by
          rw [hrem_d, List.length_take_of_le (Nat.le_of_lt hi_lt), hi_eq]
        have hrem_d' : self0.data.take newEnd = (self0.remove i params).data := by rw [← hi_eq, hrem_d]
        sep_rw [ptsTo_split_at prevPtr self0.data newEnd (Nat.sub_le _ _) hlen_le64]
        rw [hrem_d', show BitVec.ofNat 64 i = BitVec.ofNat 64 newEnd by rw [hi_eq]]
        exact Entails.trans (by sep_perm) (hfin hrem_len (self0.data.drop newEnd)
          (by rw [List.length_drop, Nat.sub_sub_self h36_le]))
      · rename_i hlt42
        have hlt42' : i + 36 < self0.data.length := bv_ule_add36_lt hlen_lt64 hi36_lt64 hlt42
        have hnewEnd_bv : BitVec.ofNat 64 self0.data.length - 36#64 = BitVec.ofNat 64 newEnd :=
          ChainRecvKeyReserve.ofNat64_sub h36_le hlen_lt64
        prog_enter
        sep_rw [ptsTo_split_36_tail prevPtr self0.data newEnd hnewEnd_eq hlen_le64]
        rw [← hnewEnd_bv]
        prog_steps_block 10
        rw [hnewEnd_bv]
        sep_rw [ptsTo_join_36_tail prevPtr self0.data newEnd hnewEnd_eq hlen_le64,
          ptsTo_split_36_at prevPtr self0.data i hi36_le hlen_le64]
        prog_steps_block
        dsimp only [AtomSep.ptsToU128, ptsToU32, Val.encodeLE, ProofLib.V4.Val.asInt]
        simp only [↓reduceDIte]
        sep_rw [ptsTo_rejoin_swap36_words prevPtr self0.data i newEnd hnewEnd_eq hi36_le hlen_lt63]
        have ⟨hupd_len, hupd_take⟩ := list_swap36_take_eq self0 i params hlt42'
        set upd := self0.data.take i ++ self0.data.drop newEnd ++ self0.data.drop (i + 36)
        have hupd_le64 : upd.length ≤ 2 ^ 64 := by rw [hupd_len]; exact hlen_le64
        sep_rw [ptsTo_split_at prevPtr upd newEnd (by rw [hupd_len]; exact Nat.sub_le _ _) hupd_le64]
        rw [hupd_take]
        have hrem_len : (self0.remove i params).data.length = newEnd := remove_len_sub36 self0 i params hlt42'
        exact Entails.trans (by sep_perm) (hfin hrem_len (upd.drop newEnd)
          (by rw [List.length_drop, hupd_len, Nat.sub_sub_self h36_le]))

set_option maxHeartbeats 1200000 in
private theorem v5_advance_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    (sretPtr linkPtr : BitVec 64) (idx : BitVec 32) (params : ChainParamsPB)
    (maxBase maxCap paMin saMin : Nat) (self1 : ChainEpochDirection) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hmaxCap_eq : maxCap = max (2 * maxBase) 8) (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ)
    (hcont : ∀ capP' prevPtr' paEnd saEnd,
      self1.next.length = 32 → self1.ctr.toNat + 1 = idx.toNat → self1.prev.data.length ≤ capP' → capP' < 2 ^ 63 →
      prevPtr' ≠ 0#64 → prevPtr'.toNat + capP' ≤ 2 ^ 64 → paMin ≤ paEnd → saMin ≤ saEnd →
      (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
        ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗ PrevBufOwn m.Block capP' prevPtr' self1.prev.data ∗
        (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ m.Heap paEnd saEnd ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 33
        [.int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 (BitVec.zeroExtend 64 self1.ctr),
          .int .w64 (linkPtr + 0x68#64), .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
          .int .w64 linkPtr]) :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection) (pa sa : Nat),
      self.ctr.toNat + 1 + steps = idx.toNat → self.next.length = 32 → self.prev.data.length + 36 * steps ≤ maxBase →
      self.prev.data.length ≤ capP → capP < 2 ^ 63 → prevPtr ≠ 0#64 → prevPtr.toNat + capP ≤ 2 ^ 64 →
      paMin + steps * recvStepPhys maxCap ≤ pa → saMin + steps * recvStepSlots ≤ sa →
      self.keyAdvanceLoop (spqrHkdfWith F) idx params = .ok self1 →
      (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self.next ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
        ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗ PrevBufOwn m.Block capP prevPtr self.prev.data ∗
        (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ m.Heap pa sa ∗ Frame) ⊢
      (recvBlkCtx F m ab post).wpBlk 26
        [.int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 (BitVec.zeroExtend 64 self.ctr),
          .int .w64 (linkPtr + 0x68#64), .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
          .int .w64 linkPtr, .int .w64 (ab 0 + 8#64)] := by
  have hab8_bnd : (ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 40) (by omega)
  have hab8_36_bnd : (ab 0 + 8#64).toNat + 36 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (by decide : 36 ≤ 40) _) hab8_bnd
  have hlink50_bnd : (linkPtr + 0x50#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x50) (n2 := 16) (by omega)
  have hlink68_bnd : (linkPtr + 0x68#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x68) (n2 := 4) (by omega)
  intro steps; induction steps with
  | zero =>
    intro capP prevPtr self pa sa hsteps hnext_len _ hprev_le hcapP_lt63 hprev_ne hprev_bnd hpa0 hsa0 hloop
    have hidx_lt := idx.isLt
    have hctr1_eq : self.ctr + 1#32 = idx := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [keyAdvanceLoop_done (spqrHkdfWith F) self idx params (by omega) (by omega)] at hloop; cases hloop
    prog_enter; prog_steps_block
    rw [hctr1_eq]
    prog_branch
    exact hcont capP prevPtr pa sa hnext_len (by omega) hprev_le hcapP_lt63 hprev_ne hprev_bnd (by omega) (by omega)
  | succ steps' ih =>
    intro capP prevPtr self pa sa hsteps hnext_len hbase hprev_le hcapP_lt63 hprev_ne hprev_bnd hpa hsa hloop
    have hidx_lt := idx.isLt; have hmaxReq_lt63 := max_malloc_req_lt_pow63
    have hctr_lt_idx : self.ctr.toNat < idx.toNat := by omega
    have hctr_ne : self.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt hctr_lt_idx
    have hnki_ok0 := LibsignalBinary.Proofs.Spqr.KeyHistory.nextKeyInternal_eq_ok F hnext_len hctr_ne
    have hno_ovf0 : (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat < 2 ^ 32 := by
      by_contra hge
      have hge' : (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat ≥ 2 ^ 32 := by omega
      rw [ChainEpochDirection.keyAdvanceLoop, dite_eq_left (by omega)] at hloop
      split at hloop
      · rename_i p hp; rw [hnki_ok0] at hp; cases hp
      · rename_i n1 c1 k1 hnk1; rw [hnki_ok0] at hnk1; cases hnk1; simp only [hge', ↓reduceIte] at hloop; cases hloop
    rw [keyAdvanceLoop_step (spqrHkdfWith F) self idx params (by omega) hnki_ok0 hno_ovf0] at hloop
    have hpa_step : paMin + recvStepPhys maxCap + steps' * recvStepPhys maxCap ≤ pa := nat_le_of_mul_succ hpa
    have hsa_step : saMin + recvStepSlots + steps' * recvStepSlots ≤ sa := nat_le_of_mul_succ hsa
    have hprev_lt64 : self.prev.data.length < 2 ^ 64 := nat_lt64_of_lt63 (Nat.lt_of_le_of_lt hprev_le hcapP_lt63)
    have hcapP_lt64 : capP < 2 ^ 64 := nat_lt64_of_lt63 hcapP_lt63
    have hstepP_def : recvStepPhys maxCap = mallocPhysCost 35 + 2 * (1081344 + maxCap) := rfl
    have hstepS_def : recvStepSlots = mallocSlotsCost 35 + 72 := rfl
    have hpa_step' : paMin + (mallocPhysCost 35 + 2 * (1081344 + maxCap)) + steps' * recvStepPhys maxCap ≤ pa := hpa_step
    have hsa_step' : saMin + (mallocSlotsCost 35 + 2 * 36) + steps' * recvStepSlots ≤ sa := hsa_step
    prog_enter; prog_steps_block
    prog_branch
    · rename_i hbad; exfalso
      rw [bv32_not_ult_eq_ule] at hbad
      simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add] at hbad
      change idx.toNat ≤ (self.ctr.toNat + 1) % 2 ^ 32 at hbad; omega
    · prog_enter
      dsimp only [recvBlkCtx]
      refine Entails.trans (by
        refine Entails.trans (by sep_perm) (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono Entails.rfl
          (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl)) :
        _ ⊢ |==> (ptsToUninit (ab 0 + 8#64) 40 ∗ (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗ PrevBufOwn m.Block capP prevPtr self.prev.data ∗
          m.Heap pa sa ∗ Frame))) ?_
      refine wp_elim_bupd ?_
      refine unpack_spqrByteVec (by sep_frame; exact Entails.rfl) fun capN nextPtr hnext_hdr_bnd hnext_len_le hcapN_lt63 hnext_ne hnext_bnd => ?_
      have hcapN_ne0 : capN ≠ 0 := by omega
      rw [show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 0x38 8,
        show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 0x38 16, hnext_len]
      sep_rw [show PrevBufOwn m.Block capN nextPtr self.next =
          (ptsTo nextPtr .full self.next ∗ ptsToUninit (nextPtr + 32#64) (capN - 32) ∗ m.Block nextPtr capN) by
        dsimp only [PrevBufOwn]; rw [hnext_len]; simp [hcapN_ne0],
        uninit_split2 (ab 0 + 8#64) 36 4 hab8_bnd]
      prog_steps_block
      prog_ext_call! (recvKeyExt_calls_nki F m.Heap m.Block pl (ab 0 + 8#64) nextPtr (linkPtr + 0x68#64) self.next self.ctr pa sa) => _
      · exact ⟨rfl, rfl, rfl, rfl, hnext_len, hctr_ne, hab8_36_bnd,
          Nat.le_trans (Nat.add_le_add_left (by rw [← hnext_len]; exact hnext_len_le) _) hnext_bnd,
          hlink68_bnd,
          nat_le_of_add_right (nat_mid_le_of_add3 (Nat.le_refl _) hpa_step'),
          nat_le_of_add_right (nat_mid_le_of_add3 (Nat.le_refl _) hsa_step')⟩
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨_, hnext'_len, houtKey_len⟩ => ?_
      let ctr' := self.ctr + 1#32
      let genr8r := spqrHkdfWith F (List.replicate 32 0#8) self.next
        (toBEBytes 4 ctr' ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64
      let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
      change next'.length = 32 at hnext'_len; change outKey.length = 32 at houtKey_len
      sep_rw [pack_next_vec m.Block linkPtr nextPtr capN next' hnext_hdr_bnd hnext'_len (by omega) hcapN_lt63 hnext_ne hnext_bnd]
      prog_term
      -- Block 72: Op.undef, load ctr' from linkPtr + 0x68, check ovf addU
      prog_enter; prog_steps_block
      prog_branch
      · rename_i hovf72; exfalso
        dsimp only [ProofLib.V4.evalOvfPred] at hovf72
        rw [decide_eq_true_eq] at hovf72
        change 2 ^ 32 ≤ (self.ctr + 1#32).toNat + params.maxOooKeysOrDefault.toNat at hovf72
        omega
      -- Block 28: Op.undef, cmp ult (ctr' + maxOoo) idx
      prog_enter; prog_steps_block
      have hctr'_add_eq : ctr'.toNat = self.ctr.toNat + 1 := by
        dsimp only [ctr']; rw [BitVec.toNat_add]; change (self.ctr.toNat + 1) % 2 ^ 32 = _; omega
      have hrecl_ab : (ptsToU32 (ab 0 + 8#64) .full ctr' ∗ ptsTo (ab 0 + 8#64 + 4#64) .full outKey ∗
          ptsToUninit (ab 0 + 8#64 + 36#64) 4) ⊢ |==> ptsToUninit (ab 0 + 8#64) 40 := by
        dsimp only [ptsToU32]
        rw [← AtomSep.sepConj_assoc]
        refine Entails.trans (AtomSep.sepConj_mono (ptsTo_join_at (ab 0 + 8#64) (leBytes32 ctr') outKey 4 rfl (by simp [houtKey_len])) Entails.rfl) ?_
        refine Entails.trans (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
          (uninit_of_ptsTo (p := ab 0 + 8#64) (bs := leBytes32 ctr' ++ outKey) (n := 36) (by simp [houtKey_len]))
          (LibsignalBinary.Proofs.Common.AtomSepHoareBase.entails_bupd Entails.rfl)) (AtomSep.bupd_mono ?_)
        exact uninit_join2 (ab 0 + 8#64) 36 4 hab8_bnd
      have hB25 : ∀ (u0 : Val) (capP2 : Nat) (prevPtr2 : BitVec 64) (self2 : ChainEpochDirection) (pa2 sa2 : Nat),
          self2.ctr = ctr' → self2.next = next' → self2.prev.data.length + 36 * steps' ≤ maxBase →
          self2.prev.data.length ≤ capP2 → capP2 < 2 ^ 63 → prevPtr2 ≠ 0#64 → prevPtr2.toNat + capP2 ≤ 2 ^ 64 →
          paMin + steps' * recvStepPhys maxCap ≤ pa2 → saMin + steps' * recvStepSlots ≤ sa2 →
          self2.keyAdvanceLoop (spqrHkdfWith F) idx params = .ok self1 →
          (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self2.next ∗
            ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP2) ∗
            ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
            ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self2.prev.data.length) ∗
            ptsToU32 (linkPtr + 0x68#64) .full self2.ctr ∗ PrevBufOwn m.Block capP2 prevPtr2 self2.prev.data ∗
            (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ m.Heap pa2 sa2 ∗ Frame) ⊢
          (recvBlkCtx F m ab post).wpBlk 25
            [u0, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 (BitVec.zeroExtend 64 ctr'),
              .int .w64 (linkPtr + 0x68#64), .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
              .int .w64 linkPtr, .int .w64 (ab 0 + 8#64)] := by
        intro u0 capP2 prevPtr2 self2 pa2 sa2 hsc hsn hbase2 hpl2 hc2 hpne2 hpb2 hpa2 hsa2 hl2
        have hctr'_ne_max : ctr' ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
        have hctr'1_ne0 : ctr' + 1#32 ≠ 0#32 := by
          intro h; have := add_one_32_beq_zero_false hctr'_ne_max; rw [h] at this; cases this
        prog_enter; prog_steps_block
        simp only [beq_false_of_ne hctr'1_ne0, Bool.false_eq_true, ↓reduceIte]
        rw [← hsc]
        exact ih capP2 prevPtr2 self2 pa2 sa2 (by rw [hsc]; omega) (by rw [hsn]; exact hnext'_len)
          hbase2 hpl2 hc2 hpne2 hpb2 hpa2 hsa2 hl2
      prog_branch
      · rename_i hlt28
        rw [bv32_not_uge_eq_ult, BitVec.ult_eq_decide, decide_eq_true_eq] at hlt28
        have hnotge28 : ¬ (self.ctr + 1#32 + params.maxOooKeysOrDefault ≥ idx) := by
          change ¬ (idx ≤ _); rw [BitVec.le_def]; omega
        simp only [hnotge28, ↓reduceIte] at hloop
        refine Entails.trans ?_ (hB25 _ capP prevPtr { self with next := next', ctr := ctr' }
          (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) rfl rfl
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 36 (Nat.le_succ steps')) _) hbase)
          hprev_le hcapP_lt63 hprev_ne hprev_bnd
          (nat_sub_ge_of_add_step hpa_step') (nat_sub_ge_of_add_step hsa_step') hloop)
        refine Entails.trans (by dsimp only [PrevBufOwn]; sep_perm)
          (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono hrecl_ab Entails.rfl)))))))
      · rename_i hge28
        rw [bv32_not_uge_eq_ult, BitVec.ult_eq_decide, decide_eq_true_eq] at hge28
        have hge28' : self.ctr + 1#32 + params.maxOooKeysOrDefault ≥ idx := by
          change idx ≤ _; rw [BitVec.le_def]; omega
        simp only [hge28', ↓reduceIte] at hloop
        have hB24 : ∀ (u0 : Val) (capP2 : Nat) (prevPtr2 : BitVec 64) (pa2 sa2 : Nat),
            self.prev.data.length + 36 ≤ capP2 → capP2 < 2 ^ 63 → prevPtr2 ≠ 0#64 → prevPtr2.toNat + capP2 ≤ 2 ^ 64 →
            paMin + steps' * recvStepPhys maxCap ≤ pa2 → saMin + steps' * recvStepSlots ≤ sa2 →
            (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗
              ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP2) ∗
              ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
              ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (self.prev.data.length + 4)) ∗
              ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
              ptsTo prevPtr2 .full (self.prev.data ++ toBEBytes 4 ctr') ∗
              ptsToUninit (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) (capP2 - (self.prev.data.length + 4)) ∗
              m.Block prevPtr2 capP2 ∗ ptsToU32 (ab 0 + 8#64) .full ctr' ∗
              ptsTo (ab 0 + 8#64 + 4#64) .full outKey ∗ ptsToUninit (ab 0 + 8#64 + 36#64) 4 ∗ m.Heap pa2 sa2 ∗ Frame) ⊢
            (recvBlkCtx F m ab post).wpBlk 24
              [u0, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx),
                .int .w64 (BitVec.ofNat 64 (self.prev.data.length + 4)), .int .w64 prevPtr2,
                .int .w64 (linkPtr + 0x68#64), .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault),
                .int .w64 linkPtr, .int .w64 (ab 0 + 8#64)] := by
          intro u0 capP2 prevPtr2 pa2 sa2 hcap36 hc2 hpne2 hpb2 hpa2 hsa2
          prog_enter
          have hcap36' : (self.prev.data.length + 4) + 32 ≤ capP2 := by rw [Nat.add_assoc]; exact hcap36
          have hcap20 : (self.prev.data.length + 4) + 16 ≤ capP2 := Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _) hcap36'
          have hcap20_16 : ((self.prev.data.length + 4) + 16) + 16 ≤ capP2 := by
            rw [Nat.add_assoc (self.prev.data.length + 4) 16 16]; exact hcap36'
          have hsub32 : capP2 - (self.prev.data.length + 4) = 16 + (16 + (capP2 - (self.prev.data.length + 36))) := by
            rw [nat_sub_eq_add_sub hcap20, nat_sub_eq_add_sub hcap20_16, Nat.add_assoc, Nat.add_assoc]
          have hpb_4_32 : prevPtr2.toNat + ((self.prev.data.length + 4) + (16 + (16 + (capP2 - (self.prev.data.length + 36))))) ≤ 2 ^ 64 := by
            rw [← hsub32, Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 32) hcap36')]; exact hpb2
          have hpb_16_16 : (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)).toNat + (16 + (16 + (capP2 - (self.prev.data.length + 36)))) ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := self.prev.data.length + 4) (n2 := 16 + (16 + (capP2 - (self.prev.data.length + 36)))) hpb_4_32
          rw [hsub32]
          sep_rw [ptsTo_split_at (ab 0 + 8#64 + 4#64) outKey 16 (by rw [houtKey_len]; decide) (by rw [houtKey_len]; decide),
            uninit_split2 (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) 16 (16 + (capP2 - (self.prev.data.length + 36))) hpb_16_16,
            uninit_split2 (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4) + 16#64) 16 (capP2 - (self.prev.data.length + 36))
              (add_ofNat_bound (n1 := 16) (n2 := 16 + (capP2 - (self.prev.data.length + 36))) hpb_16_16)]
          rw [show ab 0 + 8#64 + 4#64 + 16#64 = ab 0 + 8#64 + 20#64 from addr_add_nat_add _ 4 16,
            ptsTo_eq_u128 (p := ab 0 + 8#64 + 4#64) (by simp [houtKey_len]),
            ptsTo_eq_u128 (p := ab 0 + 8#64 + 20#64) (by simp [houtKey_len])]
          prog_steps_block
          dsimp only [AtomSep.ptsToU128, Val.encodeLE]
          rw [leBytes128_take16 houtKey_len, leBytes128_drop16 houtKey_len,
            show ab 0 + 8#64 + 20#64 = ab 0 + 8#64 + 4#64 + 16#64 from (addr_add_nat_add _ 4 16).symm]
          sep_rw [ptsTo_join_at (prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4)) (outKey.take 16) (outKey.drop 16) 16
              (by simp [houtKey_len]) (by simp [houtKey_len])]
          rw [List.take_append_drop]
          sep_rw [ptsTo_join_at prevPtr2 (self.prev.data ++ toBEBytes 4 ctr') outKey (self.prev.data.length + 4)
              (by rw [List.length_append]; rfl) (by rw [List.length_append, houtKey_len]; exact nat_le64_of_lt63 (Nat.lt_of_le_of_lt hcap36' hc2)),
            ptsTo_join_at (ab 0 + 8#64 + 4#64) (outKey.take 16) (outKey.drop 16) 16 (by simp [houtKey_len]) (by simp [houtKey_len])]
          rw [List.take_append_drop]
          let self2 : ChainEpochDirection := { self with next := next', prev := self.prev.add (ctr', outKey) params, ctr := ctr' }
          have hs2_d : self2.prev.data = (self.prev.data ++ toBEBytes 4 ctr') ++ outKey := rfl
          have hs2_l : self2.prev.data.length = self.prev.data.length + 36 := by
            rw [hs2_d, List.length_append, List.length_append, houtKey_len, show (toBEBytes 4 ctr').length = 4 from rfl]
          have hlen36_bv : BitVec.ofNat 64 (self.prev.data.length + 4) + 32#64 = BitVec.ofNat 64 self2.prev.data.length := by
            rw [hs2_l, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
              ofNat64_add_eq (nat_lt64_of_lt63 (Nat.lt_of_le_of_lt hcap36' hc2)), Nat.add_assoc]
          rw [hlen36_bv]
          have hbase2 : self2.prev.data.length + 36 * steps' ≤ maxBase := by
            rw [hs2_l, Nat.add_assoc, Nat.add_comm 36 (36 * steps'), ← Nat.mul_succ]; exact hbase
          refine Entails.trans ?_ (hB25 u0 capP2 prevPtr2 self2 pa2 sa2 rfl rfl hbase2 (by rw [hs2_l]; exact hcap36) hc2 hpne2 hpb2 hpa2 hsa2 hloop)
          dsimp only [PrevBufOwn]; simp only [Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 35) (Nat.le_trans (Nat.le_add_left 36 _) hcap36)), ↓reduceIte]
          rw [← hs2_d, hs2_l,
            show prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 4) + 16#64 + 16#64 =
              prevPtr2 + BitVec.ofNat 64 (self.prev.data.length + 36) by
              rw [addr_add_nat_add, addr_add_nat_add, Nat.add_assoc]]
          refine Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
                (AtomSep.sepConj_mono hrecl_ab Entails.rfl)))))))
        have hB30 : ∀ (capP1 : Nat) (prevPtr1 : BitVec 64) (pa1 sa1 : Nat),
            self.prev.data.length + 4 ≤ capP1 → capP1 < 2 ^ 63 → prevPtr1 ≠ 0#64 → prevPtr1.toNat + capP1 ≤ 2 ^ 64 →
            paMin + (1081344 + maxCap) + steps' * recvStepPhys maxCap ≤ pa1 →
            saMin + 36 + steps' * recvStepSlots ≤ sa1 →
            (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full next' ∗
              ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP1) ∗
              ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
              ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
              ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗ ptsTo prevPtr1 .full self.prev.data ∗
              ptsToUninit (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) (capP1 - self.prev.data.length) ∗
              m.Block prevPtr1 capP1 ∗ ptsToU32 (ab 0 + 8#64) .full ctr' ∗
              ptsTo (ab 0 + 8#64 + 4#64) .full outKey ∗ ptsToUninit (ab 0 + 8#64 + 36#64) 4 ∗ m.Heap pa1 sa1 ∗ Frame) ⊢
            (recvBlkCtx F m ab post).wpBlk 30
              [.int .w64 (BitVec.ofNat 64 self.prev.data.length), .int .w64 sretPtr,
                .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 (linkPtr + 0x68#64),
                .int .w64 (BitVec.zeroExtend 64 params.maxOooKeysOrDefault), .int .w64 linkPtr,
                .int .w64 (BitVec.ofNat 64 capP1), .int .w64 (ab 0 + 8#64), .int .w64 (BitVec.zeroExtend 64 ctr')] := by
          intro capP1 prevPtr1 pa1 sa1 hcap4 hc1 hpne1 hpb1 hpa1 hsa1
          have hc1_lt64 : capP1 < 2 ^ 64 := nat_lt64_of_lt63 hc1
          have hlen4_lt64 : self.prev.data.length + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt hcap4 hc1_lt64
          have hpb1_4 : prevPtr1.toNat + (self.prev.data.length + (4 + (capP1 - (self.prev.data.length + 4)))) ≤ 2 ^ 64 := by
            rw [nat_add_sub_eq_left hcap4]; exact hpb1
          prog_enter
          rw [nat_sub_eq_add_sub hcap4]
          sep_rw [uninit_split2 (prevPtr1 + BitVec.ofNat 64 self.prev.data.length) 4 (capP1 - (self.prev.data.length + 4))
              (add_ofNat_bound (n1 := self.prev.data.length) (n2 := 4 + (capP1 - (self.prev.data.length + 4))) hpb1_4)]
          prog_steps_block
          have hlen4_bv : BitVec.ofNat 64 self.prev.data.length + 4#64 = BitVec.ofNat 64 (self.prev.data.length + 4) :=
            ofNat64_add_eq hlen4_lt64
          dsimp only [Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.Val.as64]
          simp only [↓reduceDIte]
          rw [bvBswap_w32_eq_rev32U32, leBytes32_rev32U32, hlen4_bv,
            show prevPtr1 + BitVec.ofNat 64 self.prev.data.length + 4#64 = prevPtr1 + BitVec.ofNat 64 (self.prev.data.length + 4) by
              rw [addr_add_nat_add]]
          sep_rw [ptsTo_join_at prevPtr1 self.prev.data (toBEBytes 4 ctr') self.prev.data.length rfl
            (Nat.le_of_lt hlen4_lt64)]
          prog_branch
          · rename_i hgt31
            rw [bv64_ule_and_sub_ne_eq_ult] at hgt31
            have hgt31' : 31 < capP1 - (self.prev.data.length + 4) :=
              bv_ult_sub_gt (k := 31) hcap4 hc1_lt64 (by decide) hgt31
            have hcap36 : self.prev.data.length + 36 ≤ capP1 := by
              rw [show (36 : Nat) = 4 + 32 from rfl, ← Nat.add_assoc, Nat.add_comm]
              exact Nat.add_le_of_le_sub hcap4 hgt31'
            exact Entails.trans (by sep_perm)
              (hB24 _ capP1 prevPtr1 pa1 sa1 hcap36 hc1 hpne1 hpb1
                (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hpa1)
                (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hsa1))
          · rename_i hle31
            rw [bv64_ule_and_sub_ne_eq_ult] at hle31
            have hle31' : capP1 - (self.prev.data.length + 4) ≤ 31 :=
              bv_not_ult_sub_le (k := 31) hcap4 hc1_lt64 (by decide) hle31
            let newCap := rawVecGrowCapGen 1 capP1 (self.prev.data.length + 36)
            have hnewCap_ge : self.prev.data.length + 36 ≤ newCap := rawVecGrowCapGen_ge_req 1 capP1 _
            have hbase36 : self.prev.data.length + 36 ≤ maxBase :=
              Nat.le_trans (Nat.add_le_add_left (by rw [Nat.mul_succ]; exact Nat.le_add_left 36 _) _) hbase
            have hcapP1_lt : capP1 < self.prev.data.length + 36 := by
              have h1 : capP1 ≤ (self.prev.data.length + 4) + 31 := by
                rw [Nat.add_comm]; exact Nat.le_add_of_sub_le hle31'
              exact Nat.lt_of_le_of_lt h1 (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (by decide : 35 < 36) _)
            have hnewCap_le : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap_eq.symm hbase36 (Nat.le_trans (Nat.le_of_lt hcapP1_lt) hbase36)
            have hnewCap_lt63 : newCap < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_trans hnewCap_le hmaxCap_le) hmaxReq_lt63
            have hp2 : reallocPhysCost newCap ≤ 1081344 + maxCap := reallocPhysCost_le_bound hnewCap_le
            have hs2 : reallocSlotsCost newCap ≤ 36 := reallocSlotsCost_le_36 _
            have hln : (BitVec.ofNat 64 (self.prev.data.length + 4)).toNat + (32#64 : BitVec 64).toNat = self.prev.data.length + 36 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen4_lt64,
                show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.add_assoc]
            prog_enter; prog_steps_block
            rw [show linkPtr + 0x58#64 = linkPtr + 0x50#64 + 8#64 from (addr_add_nat_add linkPtr 0x50 8).symm]
            sep_rw [show ptsToUninit (prevPtr1 + BitVec.ofNat 64 (self.prev.data.length + 4)) (capP1 - (self.prev.data.length + 4)) =
                ptsToUninit (prevPtr1 + BitVec.ofNat 64 (self.prev.data ++ toBEBytes 4 ctr').length) (capP1 - (self.prev.data ++ toBEBytes 4 ctr').length) by
              rw [List.length_append]; rfl]
            prog_ext_call! (recvKeyExt_calls_grow F m.Heap m.Block pl (linkPtr + 0x50#64) prevPtr1 capP1 (self.prev.data ++ toBEBytes 4 ctr') pa1 sa1) => _
            · refine ⟨rfl, hlink50_bnd, rfl, rfl,
                Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 _) hcap4),
                hpne1, ?_, ?_, ?_, ?_⟩
              · rw [List.length_append]; exact hcap4
              · rw [hln]; exact Nat.le_trans hnewCap_le hmaxCap_le
              · rw [hln]; exact nat_mid_le_of_add3 hp2 hpa1
              · rw [hln]; exact nat_mid_le_of_add3 hs2 hsa1
            rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun prevPtr2 => ?_
            rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hpne2, _, _, hpb2⟩ => ?_
            rw [hln] at hpb2 ⊢
            rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
            prog_term
            prog_enter; prog_steps_block
            rw [show (self.prev.data ++ toBEBytes 4 ctr').length = self.prev.data.length + 4 by rw [List.length_append]; rfl]
            exact Entails.trans (by sep_perm)
              (hB24 _ newCap prevPtr2 (pa1 - reallocPhysCost newCap + freePhysRefund capP1) (sa1 - reallocSlotsCost newCap)
                hnewCap_ge hnewCap_lt63 hpne2 hpb2
                (nat_sub_add_ge_of_add3 hp2 hpa1) (nat_sub_ge_of_add3 hs2 hsa1))
        prog_enter; prog_steps_block
        prog_branch
        · rename_i hle3
          rw [bv64_not_ult_eq_ule] at hle3
          have hle3' : capP - self.prev.data.length ≤ 3 :=
            bv_ule_sub_le (k := 3) hprev_le hcapP_lt64 (by decide) hle3
          let newCap := rawVecGrowCapGen 1 capP (self.prev.data.length + 4)
          have hnewCap_ge : self.prev.data.length + 4 ≤ newCap := rawVecGrowCapGen_ge_req 1 capP _
          have hbase36 : self.prev.data.length + 36 ≤ maxBase :=
            Nat.le_trans (Nat.add_le_add_left (by rw [Nat.mul_succ]; exact Nat.le_add_left 36 _) _) hbase
          have hbase4 : self.prev.data.length + 4 ≤ maxBase :=
            Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 36) _) hbase36
          have hcapP_le_base : capP ≤ maxBase :=
            Nat.le_trans (by rw [Nat.add_comm]; exact Nat.le_add_of_sub_le hle3' : capP ≤ self.prev.data.length + 3)
              (Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 4) _) hbase4)
          have hnewCap_le : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap_eq.symm hbase4 hcapP_le_base
          have hnewCap_lt63 : newCap < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_trans hnewCap_le hmaxCap_le) hmaxReq_lt63
          have hln : (BitVec.ofNat 64 self.prev.data.length).toNat + (4#64 : BitVec 64).toNat = self.prev.data.length + 4 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprev_lt64,
              show (4#64 : BitVec 64).toNat = 4 from rfl]
          prog_enter; prog_steps_block
          rw [show linkPtr + 0x58#64 = linkPtr + 0x50#64 + 8#64 from (addr_add_nat_add linkPtr 0x50 8).symm]
          by_cases hcap0 : capP = 0
          · subst hcap0; have hlen0 : self.prev.data.length = 0 := Nat.eq_zero_of_le_zero hprev_le
            have hdata0 : self.prev.data = [] := List.eq_nil_of_length_eq_zero hlen0
            have hp1 : mallocPhysCost newCap ≤ 1081344 + maxCap := mallocPhysCost_le_bound hnewCap_le
            have hs1 : mallocSlotsCost newCap ≤ 36 := mallocSlotsCost_le_36 _
            prog_ext_call! (recvKeyExt_calls_fresh F m.Heap m.Block pl (linkPtr + 0x50#64) prevPtr (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35)) => _
            · refine ⟨rfl, hlink50_bnd, rfl, rfl, ?_, ?_, ?_⟩
              · rw [hln]; exact Nat.le_trans hnewCap_le hmaxCap_le
              · rw [hln]; exact nat_le_sub_of_add2 hp1 hpa_step'
              · rw [hln]; exact nat_le_sub_of_add2 hs1 hsa_step'
            rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun prevPtr1 => ?_
            rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hpne1, _, _, hpb1⟩ => ?_
            rw [hln] at hpb1 ⊢
            rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
            prog_steps_block
            exact Entails.trans (by
                dsimp only [PrevBufOwn, newCap]; simp only [↓reduceIte]; rw [hdata0]; simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]; sep_perm)
              (hB30 newCap prevPtr1 (pa - mallocPhysCost 35 - mallocPhysCost newCap) (sa - mallocSlotsCost 35 - mallocSlotsCost newCap)
                hnewCap_ge hnewCap_lt63 hpne1 hpb1 (nat_sub2_ge hp1 hpa_step') (nat_sub2_ge hs1 hsa_step'))
          · have hp1 : reallocPhysCost newCap ≤ 1081344 + maxCap := reallocPhysCost_le_bound hnewCap_le
            have hs1 : reallocSlotsCost newCap ≤ 36 := reallocSlotsCost_le_36 _
            sep_rw [show PrevBufOwn m.Block capP prevPtr self.prev.data =
                (ptsTo prevPtr .full self.prev.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length) (capP - self.prev.data.length) ∗ m.Block prevPtr capP) by
              dsimp only [PrevBufOwn]; simp [hcap0]]
            prog_ext_call! (recvKeyExt_calls_grow F m.Heap m.Block pl (linkPtr + 0x50#64) prevPtr capP self.prev.data (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35)) => _
            · refine ⟨rfl, hlink50_bnd, rfl, rfl, Nat.pos_of_ne_zero hcap0, hprev_ne, hprev_le, ?_, ?_, ?_⟩
              · rw [hln]; exact Nat.le_trans hnewCap_le hmaxCap_le
              · rw [hln]; exact nat_le_sub_of_add2 hp1 hpa_step'
              · rw [hln]; exact nat_le_sub_of_add2 hs1 hsa_step'
            rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun prevPtr1 => ?_
            rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hpne1, _, _, hpb1⟩ => ?_
            rw [hln] at hpb1 ⊢
            rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8]
            prog_steps_block
            exact Entails.trans (by sep_perm)
              (hB30 newCap prevPtr1 (pa - mallocPhysCost 35 - reallocPhysCost newCap + freePhysRefund capP) (sa - mallocSlotsCost 35 - reallocSlotsCost newCap)
                hnewCap_ge hnewCap_lt63 hpne1 hpb1 (nat_sub2_add_ge hp1 hpa_step') (nat_sub2_ge hs1 hsa_step'))
        · rename_i hgt3
          rw [bv64_not_ult_eq_ule] at hgt3
          have hgt3' : 3 < capP - self.prev.data.length :=
            bv_not_ule_sub_gt (k := 3) hprev_le hcapP_lt64 (by decide) hgt3
          have hcap4 : self.prev.data.length + 4 ≤ capP := by
            rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hprev_le hgt3'
          have hcapP_ne0 : capP ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) (Nat.le_trans (Nat.le_add_left 4 _) hcap4))
          sep_rw [show PrevBufOwn m.Block capP prevPtr self.prev.data =
              (ptsTo prevPtr .full self.prev.data ∗ ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length) (capP - self.prev.data.length) ∗ m.Block prevPtr capP) by
            dsimp only [PrevBufOwn]; simp [hcapP_ne0]]
          exact Entails.trans (by sep_perm)
            (hB30 capP prevPtr (pa - mallocPhysCost 35) (sa - mallocSlotsCost 35) hcap4 hcapP_lt63 hprev_ne hprev_bnd
              (nat_split2_sub hpa_step') (nat_split2_sub hsa_step'))

private theorem sepExists_elim_left {α : Type} {P : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (P x ∗ F) ⊢ Q) : (AtomSep.sepExists P ∗ F) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem unpack_chainOwn {block : BitVec 64 → Nat → SepProp} {selfPtr : BitVec 64} {ch : Chain}
    {P R Q : SepProp} (hPre : P ⊢ ChainOwn block selfPtr .full ch ∗ R)
    (h : ∀ (padSelf : List (BitVec 8)) (cap head : Nat) (bufPtr : BitVec 64),
      selfPtr.toNat + 0x58 ≤ 2 ^ 64 → padSelf.length = 4 →
      (VecDequeAt block selfPtr bufPtr cap head ch.links ∗
        SpqrByteVecOwn block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hPre ?_
  unfold ChainOwn
  refine sepExists_elim_left fun padSelf => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hself_bnd, hpadSelf⟩ => ?_
  rw [vecDequeChainEpochOwn_eq_exists_cap, AtomSep.sepConj_assoc]
  refine sepExists_elim_left fun cap => ?_
  rw [vecDequeWithCap_eq_exists_at]
  refine sepExists_elim_left fun head => ?_
  refine sepExists_elim_left fun bufPtr => ?_
  exact Entails.trans (by sep_perm) (h padSelf cap head bufPtr hself_bnd hpadSelf)

private theorem unpack_chainEpoch {block : BitVec 64 → Nat → SepProp} {linkPtr : BitVec 64} {ce : ChainEpoch}
    {P R Q : SepProp} (hPre : P ⊢ ChainEpochOwn block linkPtr .full ce ∗ R)
    (h : ∀ (padR : List (BitVec 8)),
      linkPtr.toNat + 0x70 ≤ 2 ^ 64 → (linkPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64 → padR.length = 4 →
      (SpqrByteVecOwn block (linkPtr + 0x50#64) .full ce.recv.prev.data ∗
        ChainEpochDirOwn block linkPtr .full ce.send ∗
        SpqrByteVecOwn block (linkPtr + 0x38#64) .full ce.recv.next ∗
        ptsToU32 (linkPtr + 0x68#64) .full ce.recv.ctr ∗
        ptsTo (linkPtr + 0x6c#64) .full padR ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hPre ?_
  unfold ChainEpochOwn
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hlink_bnd => ?_
  rw [AtomSep.sepConj_assoc, AtomSep.sepConj_left_comm]
  rw [show ChainEpochDirOwn block (linkPtr + 0x38#64) .full ce.recv =
      (∃ₛ padR : List (BitVec 8), ⌜(linkPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64 ∧ padR.length = 4⌝ ∗
        SpqrByteVecOwn block (linkPtr + 0x38#64) .full ce.recv.next ∗
        SpqrByteVecOwn block (linkPtr + 0x38#64 + 0x18#64) .full ce.recv.prev.data ∗
        ptsToU32 (linkPtr + 0x38#64 + 0x30#64) .full ce.recv.ctr ∗
        ptsTo (linkPtr + 0x38#64 + 0x34#64) .full padR) from rfl]
  refine sepExists_elim_left fun padR => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨h38_bnd, hpadR⟩ => ?_
  rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 0x38 0x18,
    show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 0x38 0x30,
    show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 0x38 0x34]
  exact Entails.trans (by sep_perm) (h padR hlink_bnd h38_bnd hpadR)

private theorem spqrChainRecvKey_l1Dead_allocas :
    spqrChainRecvKey_l1Dead.allocas = [{ size := 48, align := 16 }] := rfl

private theorem wp_materialize_uninit {Q F : SepProp} [AtomSep.IPM.ElimUninit Q]
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ F) ⊢ Q) :
    (ptsToUninit addr len ∗ F) ⊢ Q :=
  AtomSep.IPM.ElimModal.elim_modal
    (P := ptsToUninit addr len)
    (P' := AtomSep.sepExists fun bs : List (BitVec 8) => ⌜bs.length = len⌝ ∗ ptsTo addr .full bs)
    (R := F) (Q := Q)
    (by
      change (AtomSep.sepExists (fun bs : List (BitVec 8) => ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗ F) ⊢ Q
      rw [AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun bs => ?_
      rw [AtomSep.sepConj_assoc]
      exact AtomSep.pure_sepConj_elim_left (h bs))

private theorem v5_ovf_addU_not_true {a b : BitVec 64} (h : b < a) :
    ProofLib.V4.evalOvfPred .addU .w64 a (~~~b) = true := by
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; rw [decide_eq_true_eq]
  have hlt : b.toNat < a.toNat := BitVec.lt_def.mp h
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  omega

private theorem v5_ovf_addU_w32_iff (a b : BitVec 32) :
    ProofLib.V4.evalOvfPred .addU .w32 a b = true ↔ 2 ^ 32 ≤ a.toNat + b.toNat := by
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; exact decide_eq_true_iff

private theorem v5_csel_slotIdx_madd {bufPtr : BitVec 64} {head epochIndex cap : Nat}
    (hhd : head < cap) (hlen : epochIndex < cap) (hcap : cap * 112 < 2 ^ 63) :
    bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
      (if (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex).ult (BitVec.ofNat 64 cap) = true
        then 0#64 else BitVec.ofNat 64 cap)) * 0x70#64 =
      bufPtr + BitVec.ofNat 64 ((if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap) * 112) := by
  obtain ⟨_, hm⟩ := csel_slotIdx_madd (bufPtr := bufPtr) (len := epochIndex) hhd hlen hcap
  rw [show (if (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex).ult (BitVec.ofNat 64 cap) = true
        then 0#64 else BitVec.ofNat 64 cap) =
      bif decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap)
        then 0#64 else BitVec.ofNat 64 cap by
    rw [BitVec.ult_eq_decide]
    cases decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) <;> rfl]
  exact hm

private theorem v5_ord_cmp_eq (idx ctr : BitVec 32) :
    ((if ctr.ule idx = true then if (!(ctr.ule idx && !(idx - ctr == 0#32))) = true then 0#32 else 1#32 else 0xffffffff#32) &&& 0xff#32) =
      if ctr = idx then 0#32 else if ctr < idx then 1#32 else 0xff#32 := by
  rw [bv32_not_ult_eq_ule]
  by_cases he : ctr = idx
  · subst he; simp [BitVec.ule]
  · by_cases hlt : ctr < idx
    · simp only [he, hlt, ↓reduceIte, BitVec.ule_eq_decide, show ctr.toNat ≤ idx.toNat by bv_omega,
        show ¬ (idx.toNat ≤ ctr.toNat) by bv_omega, decide_true, decide_false, Bool.false_eq_true]; rfl
    · simp only [he, hlt, ↓reduceIte, BitVec.ule_eq_decide, show ¬ (ctr.toNat ≤ idx.toNat) by bv_omega,
        decide_false, Bool.false_eq_true]; rfl

private theorem v5_div36_eq {n : Nat} (hn : n < 2 ^ 63) :
    ((ProofLib.V4.evalBinOp .mulhU .w64 (BitVec.ofNat 64 n) 0xe38e38e38e38e38f#64 >>> 5 +
      ProofLib.V4.evalBinOp .mulhU .w64 (BitVec.ofNat 64 n) 0xe38e38e38e38e38f#64 >>> 5 <<< 3) <<< 2) =
      BitVec.ofNat 64 (n / 36 * 36) := by
  have hmulh : ProofLib.V4.evalBinOp .mulhU .w64 (BitVec.ofNat 64 n) 0xe38e38e38e38e38f#64 =
      (((BitVec.ofNat 64 n).zeroExtend 128 * 0xe38e38e38e38e38f#128) >>> 64).truncate 64 := by
    rw [show (0xe38e38e38e38e38f#128 : BitVec 128) = (0xe38e38e38e38e38f#64 : BitVec 64).zeroExtend 128 by bv_solve]
    exact (bv64_umulh_eq (BitVec.ofNat 64 n) 0xe38e38e38e38e38f#64).symm
  rw [hmulh]
  exact bv_umulh_div36_mul36_eq hn

private theorem v5_trimSize_eq (params : ChainParamsPB) :
    36#64 + ProofLib.V4.evalBinOp .mulhU .w64 (params.maxOooKeysOrDefault.zeroExtend 64 * 11#64) 0x199999999999999a#64 * 36#64 =
      BitVec.ofNat 64 (params.trimSize * 36) := by
  have hmulh : ProofLib.V4.evalBinOp .mulhU .w64 (params.maxOooKeysOrDefault.zeroExtend 64 * 11#64) 0x199999999999999a#64 =
      BitVec.ofNat 64 (((params.maxOooKeysOrDefault.zeroExtend 64 * 11#64).toNat * (0x199999999999999a#64 : BitVec 64).toNat) / 2 ^ 64) := rfl
  rw [hmulh, show (0x199999999999999a#64 : BitVec 64) = (0x9999999999999999#64 ^^^ 0x8000000000000003#64) by decide]
  exact bv_trimSize_mul36_eq params

private theorem ptsTo_sret_split_oor (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 0x20) :
    ptsTo p .full bs ⊢
      (ptsToU64 p .full (word64OfBytesLE (bs.take 8) 0) ∗
        AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) ∗
        ptsTo (p + 9#64) .full ((bs.drop 9).take 7) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 0x18#64) .full (bs.drop 24)) := by
  refine Entails.trans (ptsTo_split_at p bs 8 (by omega) (by omega)) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (ptsTo_split_at (p + 8#64) (bs.drop 8) 1 (by simp [hbs]) (by simp [hbs]))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64) ((bs.drop 8).drop 1) 7 (by simp [hbs]) (by simp [hbs])))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64 + 7#64) (((bs.drop 8).drop 1).drop 7) 8 (by simp [hbs]) (by simp [hbs]))))) ?_
  simp only [List.drop_drop, addr_add_nat_add, Nat.reduceAdd]
  rw [ptsTo_eq_u64 (p := p) (by simp [hbs]), ptsTo_eq_u64 (p := p + 16#64) (by simp [hbs])]
  have h1 : (bs.drop 8).take 1 = [bs[8]'(by omega)] := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]; rfl
  rw [h1, show ptsTo (p + 8#64) .full [bs[8]'(by omega)] = AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) from rfl]
  exact Entails.rfl

private theorem ptsTo_sret_split_u32_err (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 0x20) :
    ptsTo p .full bs ⊢
      (ptsToU64 p .full (word64OfBytesLE (bs.take 8) 0) ∗
        AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) ∗
        ptsTo (p + 9#64) .full ((bs.drop 9).take 3) ∗
        ptsToU32 (p + 0x0c#64) .full (word32OfBytesLE ((bs.drop 12).take 4) 0) ∗
        ptsTo (p + 0x10#64) .full (bs.drop 16)) := by
  refine Entails.trans (ptsTo_split_at p bs 8 (by omega) (by omega)) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (ptsTo_split_at (p + 8#64) (bs.drop 8) 1 (by simp [hbs]) (by simp [hbs]))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64) ((bs.drop 8).drop 1) 3 (by simp [hbs]) (by simp [hbs])))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64 + 3#64) (((bs.drop 8).drop 1).drop 3) 4 (by simp [hbs]) (by simp [hbs]))))) ?_
  simp only [List.drop_drop, addr_add_nat_add, Nat.reduceAdd]
  rw [ptsTo_eq_u64 (p := p) (by simp [hbs]), ptsTo_eq_u32 (p := p + 12#64) (by simp [hbs])]
  have h1 : (bs.drop 8).take 1 = [bs[8]'(by omega)] := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]; rfl
  rw [h1, show ptsTo (p + 8#64) .full [bs[8]'(by omega)] = AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) from rfl]
  exact Entails.rfl

private theorem ptsTo_sret_split_jump (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 0x20) :
    ptsTo p .full bs ⊢
      (ptsToU64 p .full (word64OfBytesLE (bs.take 8) 0) ∗
        AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) ∗
        ptsTo (p + 9#64) .full ((bs.drop 9).take 3) ∗
        ptsToU32 (p + 0x0c#64) .full (word32OfBytesLE ((bs.drop 12).take 4) 0) ∗
        ptsToU32 (p + 0x0c#64 + 4#64) .full (word32OfBytesLE ((bs.drop 16).take 4) 0) ∗
        ptsTo (p + 0x14#64) .full (bs.drop 20)) := by
  refine Entails.trans (ptsTo_split_at p bs 8 (by omega) (by omega)) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (ptsTo_split_at (p + 8#64) (bs.drop 8) 1 (by simp [hbs]) (by simp [hbs]))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64) ((bs.drop 8).drop 1) 3 (by simp [hbs]) (by simp [hbs])))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (ptsTo_split_at (p + 8#64 + 1#64 + 3#64) (((bs.drop 8).drop 1).drop 3) 4 (by simp [hbs]) (by simp [hbs]))))) ?_
  refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
    (AtomSep.sepConj_mono Entails.rfl
      (ptsTo_split_at (p + 8#64 + 1#64 + 3#64 + 4#64) ((((bs.drop 8).drop 1).drop 3).drop 4) 4 (by simp [hbs]) (by simp [hbs])))))) ?_
  simp only [List.drop_drop, addr_add_nat_add, Nat.reduceAdd]
  rw [ptsTo_eq_u64 (p := p) (by simp [hbs]),
    ptsTo_eq_u32 (p := p + 12#64) (by simp [hbs]),
    ptsTo_eq_u32 (p := p + 16#64) (by simp [hbs]),
    show p + 16#64 = p + 0x0c#64 + 4#64 from (addr_add_nat_add p 12 4).symm]
  have h1 : (bs.drop 8).take 1 = [bs[8]'(by omega)] := by
    rw [List.take_one_drop_eq_of_lt_length (by omega)]; rfl
  rw [h1, show ptsTo (p + 8#64) .full [bs[8]'(by omega)] = AtomSep.ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) from rfl]
  exact Entails.rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem v5_block7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    (sretPtr selfPtr bufPtr linkPtr prevPtr : BitVec 64)
    (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch)
    (cap head capP physAvail slotsAvail : Nat)
    (sretInit : List (BitVec 8)) (Frame : SepProp)
    (hab_bnd : (ab 0).toNat + 48 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hsretInit : sretInit.length = 0x20)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hepoch_ok : ch.epochIdx epoch = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hvalid : ChainRecvKeyValid F ch epoch idx)
    (hphys : chainRecvKeyPhysCost ch epoch idx ≤ physAvail)
    (hslots : chainRecvKeySlotsCost ch epoch idx ≤ slotsAvail)
    (hcap_lt63 : cap * 112 < 2 ^ 63) (hhd_lt : head < cap) (hidx_lt : epochIndex < cap)
    (hlink_eq : linkPtr = bufPtr + BitVec.ofNat 64 ((if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap) * 112))
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hprev_le : targetLink.recv.prev.data.length ≤ capP) (hcapP_lt63 : capP < 2 ^ 63)
    (hprev_ne : prevPtr ≠ 0#64) (hprev_bnd : prevPtr.toNat + capP ≤ 2 ^ 64)
    (hrepack : ∀ (newNext : List (BitVec 8)) (newPrev : KeyHistory) (newCtr : BitVec 32) (capP' : Nat) (prevPtr' : BitVec 64),
      newPrev.data.length ≤ capP' → capP' < 2 ^ 63 → prevPtr' ≠ 0#64 → prevPtr'.toNat + capP' ≤ 2 ^ 64 →
      (Frame ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full newNext ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 newPrev.data.length) ∗ ptsToU32 (linkPtr + 0x68#64) .full newCtr ∗
        PrevBufOwn m.Block capP' prevPtr' newPrev.data) ⊢
        ChainOwn m.Block selfPtr .full { ch with links := ch.links.set epochIndex { targetLink with recv := { next := newNext, prev := newPrev, ctr := newCtr } } })
    (hpost_close :
      (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗
        (match chainRecvKeyExcept F ch epoch idx with
        | .ok (ch', outKey) =>
          ChainOwn m.Block selfPtr .full ch' ∗ ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
          m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)
        | .error err =>
          ChainOwn m.Block selfPtr .full ch ∗ ByteVecResultOwn m.Block sretPtr .full (.error err) ∗
          m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)) ∗
        ctx) ⊢ post []) :
    (ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
      ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU32 (linkPtr + 0x68#64) .full targetLink.recv.ctr ∗
      ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
      ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
      ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
      ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 targetLink.recv.prev.data.length) ∗
      SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full targetLink.recv.next ∗
      PrevBufOwn m.Block capP prevPtr targetLink.recv.prev.data ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ Frame ∗ ctx) ⊢
    (recvBlkCtx F m ab post).wpBlk 7
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 (BitVec.ofNat 64 epochIndex)] := by
  let ChainRest : SepProp :=
    Frame ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
    ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys
  have hB48 : ∀ (err : Error) (tag : BitVec 8) (tagW : BitVec 64),
      ((err = .keyTrimmed idx ∧ tag = 10#8 ∧ tagW = 10#64) ∨ (err = .keyAlreadyRequested idx ∧ tag = 11#8 ∧ tagW = 11#64)) →
      chainRecvKeyExcept F ch epoch idx = .error err →
      (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ ChainOwn m.Block selfPtr .full ch ∗
        ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢
      (recvBlkCtx F m ab post).wpBlk 48 [.int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx), .int .w64 tagW] := by
    intro err tag tagW htag hexc
    sep_rw [ptsTo_sret_split_u32_err sretPtr sretInit hsretInit]
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have htb : tagW.truncate 8 = tag := by rcases htag with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
    have hto : (err = .keyTrimmed idx ∧ tag = 10#8) ∨ (err = .keyAlreadyRequested idx ∧ tag = 11#8) := by
      rcases htag with ⟨a, b, _⟩ | ⟨a, b, _⟩; exact Or.inl ⟨a, b⟩; exact Or.inr ⟨a, b⟩
    rw [htb]
    refine Entails.trans ?_ hpost_close
    rw [hexc]; dsimp only [Val.encodeLE]
    have hpk := pack_recvKey_err_u32 m.Block sretPtr err tag idx ((sretInit.drop 9).take 3) (sretInit.drop 16)
      hsret_bnd hto (by simp [hsretInit]) (by simp [hsretInit])
    sep_rw [hpk, m.Heap_mono (Nat.sub_le physAvail (chainRecvKeyPhysCost ch epoch idx)) (Nat.sub_le slotsAvail (chainRecvKeySlotsCost ch epoch idx))]
    sep_perm
  have hlink_madd :
      bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
        (if (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex).ult (BitVec.ofNat 64 cap) = true
          then 0#64 else BitVec.ofNat 64 cap)) * 0x70#64 = linkPtr := by
    rw [hlink_eq]; exact v5_csel_slotIdx_madd hhd_lt hidx_lt hcap_lt63
  prog_enter
  prog_steps_block 5
  prog_pure_n 5
  prog_pure_n 5
  prog_pure_n 5
  rw [bv64_not_uge_eq_ult, hlink_madd]
  prog_pure_n 4
  prog_steps_block
  rw [v5_ord_cmp_eq]
  prog_branch
  · rename_i heq7
    have heq_ctr : idx = targetLink.recv.ctr := heq7.symm
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
    rw [chain_set_self_eq hlink_ok] at hpk0
    refine Entails.trans ?_
      (hB48 (.keyAlreadyRequested idx) 11#8 11#64 (Or.inr ⟨rfl, rfl, rfl⟩)
        (by subst heq_ctr; unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
            simp [hne0, hepoch_ok, hlink_ok, ChainResult.ofError, Bind.bind, Except.bind]))
    sep_rw [hpk0]
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (by sep_perm)))
  · rename_i hne7
    have hne_ctr : idx ≠ targetLink.recv.ctr := Ne.symm hne7
    rw [show ((if targetLink.recv.ctr < idx then (1#32 : BitVec 32) else 0xff#32) == 0#32) = false by split <;> rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    by_cases hlt_ctr : idx < targetLink.recv.ctr
    · have hnot_lt : ¬ (targetLink.recv.ctr < idx) := fun h => absurd (BitVec.lt_trans hlt_ctr h) (BitVec.lt_irrefl _)
      rw [show (if targetLink.recv.ctr < idx then (1#32 : BitVec 32) else 255#32) = 255#32 by simp [hnot_lt],
        show (!(255#32 - 1#32 == 0#32)) = true by decide]
      simp only [↓reduceIte]
      obtain ⟨hprev36, hno_ovf_lt, _⟩ := recv_lt_extract hne0 hepoch_ok hlink_ok hlt_ctr hvalid.1
      have hab8_bnd : (ab 0 + 8#64).toNat + 8 + 32 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      sep_rw [uninit_split2 (ab 0 + 8#64) 8 32 hab8_bnd]
      prog_enter; prog_steps_block
      have hdiv36 := v5_div36_eq (n := targetLink.recv.prev.data.length) (by omega)
      rw [show targetLink.recv.prev.data.length / 36 * 36 = targetLink.recv.prev.data.length by omega] at hdiv36
      rw [hdiv36, bv64_sub_eq_zero_iff]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrecl_ab15 : (ptsTo (ab 0 + 8#64) .full (leBytes64 (BitVec.ofNat 64 targetLink.recv.prev.data.length - BitVec.ofNat 64 targetLink.recv.prev.data.length)) ∗
          ptsToUninit (ab 0 + 8#64 + 8#64) 32) ⊢ |==> ptsToUninit (ab 0 + 8#64) 40 := by
        refine Entails.trans (AtomSep.sepConj_mono (uninit_of_ptsTo (n := 8) rfl) Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact uninit_join2 (ab 0 + 8#64) 8 32 hab8_bnd
      prog_enter; prog_steps_block
      rw [csel_maxOoo_eq]
      have hno_ovf16 : ProofLib.V4.evalOvfPred .addU .w32 ch.params.maxOooKeysOrDefault idx = false := by
        rw [Bool.eq_false_iff, ne_eq, v5_ovf_addU_w32_iff]; omega
      rw [hno_ovf16, BitVec.add_comm ch.params.maxOooKeysOrDefault idx]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      prog_branch
      · rename_i hge17
        rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hge17
        have htoo_f : ¬ (idx + ch.params.maxOooKeysOrDefault < targetLink.recv.ctr) := by
          rw [BitVec.lt_def]; omega
        have hcostP : chainRecvKeyPhysCost ch epoch idx = mallocPhysCost 32 := by
          simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_ctr]
        have hcostS : chainRecvKeySlotsCost ch epoch idx = mallocSlotsCost 32 := by
          simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_ctr]
        have hget_eq : targetLink.recv.prev.get idx targetLink.recv.ctr ch.params =
            targetLink.recv.prev.getLoop idx (toBEBytes 4 idx) ch.params 0 := by
          unfold KeyHistory.get KeyHistory.KEY_SIZE
          simp [hprev36, show ¬ (4294967296 ≤ idx.toNat + ch.params.maxOooKeysOrDefault.toNat) by omega, htoo_f]
        prog_enter; prog_steps_block
        rw [bvBswap_w32_eq_rev32U32,
          show (0xffffffffffffffdc#64 : BitVec 64) = BitVec.ofNat 64 0 - 36#64 from rfl,
          show prevPtr - 36#64 = prevPtr + BitVec.ofNat 64 0 - 36#64 by simp]
        refine Entails.trans ?_
          (v5_get_loop_ok F m ab post sretPtr linkPtr prevPtr capP physAvail slotsAvail idx ch.params
            targetLink.recv.prev sretInit (targetLink.recv.prev.getLoop idx (toBEBytes 4 idx) ch.params 0)
            (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗ ChainRest ∗
              SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full targetLink.recv.next ∗
              ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
              ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
              ptsToU32 (linkPtr + 0x68#64) .full targetLink.recv.ctr ∗ ctx)
            hsret_bnd hsretInit hcapP_lt63 hprev_bnd (by rw [← hcostP]; exact hphys) (by rw [← hcostS]; exact hslots)
            (fun self' key hok => by
              have hexc : chainRecvKeyExcept F ch epoch idx =
                  .ok ({ ch with links := ch.links.set epochIndex { targetLink with recv := { targetLink.recv with prev := self' } } }, key) := by
                unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
                simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hget_eq, hok, ChainResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
              have hpk := hrepack targetLink.recv.next self' targetLink.recv.ctr capP prevPtr
                (Nat.le_trans (getLoop_len_le hok) hprev_le) hcapP_lt63 hprev_ne hprev_bnd
              refine Entails.trans ?_ hpost_close
              rw [hexc, hcostP, hcostS]; dsimp only [ChainRest]
              sep_rw [hpk]; sep_perm)
            (fun herr => by
              have hexc : chainRecvKeyExcept F ch epoch idx = .error (.keyAlreadyRequested idx) := by
                unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
                simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hget_eq, herr, ChainResult.ofError, Bind.bind, Except.bind]
              have hpk := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr
                hprev_le hcapP_lt63 hprev_ne hprev_bnd
              rw [chain_set_self_eq hlink_ok] at hpk
              refine Entails.trans ?_ hpost_close
              rw [hexc]; dsimp only [ChainRest]
              sep_rw [hpk, m.Heap_mono (Nat.sub_le physAvail (chainRecvKeyPhysCost ch epoch idx)) (Nat.sub_le slotsAvail (chainRecvKeySlotsCost ch epoch idx))]
              sep_perm)
            (targetLink.recv.prev.data.length / 36) 0 (by omega) (by omega) hprev36 hprev_le rfl)
        dsimp only [ChainRest]
        exact Entails.trans (by sep_perm)
          (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hrecl_ab15 Entails.rfl))))))
      · rename_i hlt17
        rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hlt17
        have htoo : idx + ch.params.maxOooKeysOrDefault < targetLink.recv.ctr := BitVec.lt_def.mpr (by omega)
        prog_enter; prog_steps_block
        have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
        rw [chain_set_self_eq hlink_ok] at hpk0
        refine Entails.trans ?_
          (hB48 (.keyTrimmed idx) 10#8 10#64 (Or.inl ⟨rfl, rfl, rfl⟩)
            (by unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key KeyHistory.get KeyHistory.KEY_SIZE
                simp [hne0, Bool.false_eq_true, hepoch_ok, hlink_ok, hlt_ctr, hprev36, htoo,
                  show ¬ (4294967296 ≤ idx.toNat + ch.params.maxOooKeysOrDefault.toNat) by omega,
                  ChainResult.ofError, Bind.bind, Except.bind]))
        sep_rw [hpk0]
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hrecl_ab15 (by sep_perm)))
    · have hgt_ctr : targetLink.recv.ctr < idx :=
        BitVec.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun h => hlt_ctr (BitVec.lt_def.mpr h)))
          (fun h => hne_ctr (BitVec.eq_of_toNat_eq h.symm)))
      rw [show (if targetLink.recv.ctr < idx then (1#32 : BitVec 32) else 255#32) = 1#32 by simp [hgt_ctr],
        show (!(1#32 - 1#32 == 0#32)) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt_false : ¬ (idx < targetLink.recv.ctr) := hlt_ctr
      have heq_false : (idx == targetLink.recv.ctr) = false := beq_false_of_ne hne_ctr
      prog_enter; prog_steps_block
      rw [bv32_not_uge_eq_ult]
      have hult9 : idx.ult targetLink.recv.ctr = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; exact hlt_ctr
      rw [hult9]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block; rw [csel_maxJump_eq]
      prog_branch
      · rename_i hle10
        rw [bv32_not_ult_eq_ule, BitVec.ule_eq_decide, decide_eq_true_eq] at hle10
        have hnjump : ¬ (idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault) := by
          change ¬ (ch.params.maxJumpOrDefault < idx - targetLink.recv.ctr); rw [BitVec.lt_def]; omega
        obtain ⟨hno_ovf_gt, self1, prevGc, next', outKey, ctr', hnext0_len, hloop_ok, hgc_ok, _, hbridge_ok⟩ :=
          recv_gt_extract hne0 hepoch_ok hlink_ok hgt_ctr hnjump hvalid.1
        have hmaxCap_le : recvMaxCap targetLink idx ≤ MAX_MALLOC_REQ := hvalid.2 epochIndex targetLink hepoch_ok hlink_ok
        have hctr_lt_idx : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt_ctr
        let steps := idx.toNat - targetLink.recv.ctr.toNat - 1
        let maxBase := targetLink.recv.prev.data.length + 36 * (idx.toNat - targetLink.recv.ctr.toNat)
        let maxCap := recvMaxCap targetLink idx
        have hcostP : chainRecvKeyPhysCost ch epoch idx = (idx.toNat - targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32 := by
          simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hnjump, maxCap]
        have hcostS : chainRecvKeySlotsCost ch epoch idx = (idx.toNat - targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32 := by
          simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hnjump]
        have hstepsP_le := Nat.mul_le_mul_right (recvStepPhys maxCap) (show steps ≤ idx.toNat - targetLink.recv.ctr.toNat by omega)
        have hstepsS_le := Nat.mul_le_mul_right recvStepSlots (show steps ≤ idx.toNat - targetLink.recv.ctr.toNat by omega)
        prog_enter; prog_steps_block
        rw [csel_maxOoo_eq]
        have hno_ovf19 : ProofLib.V4.evalOvfPred .addU .w32 targetLink.recv.ctr ch.params.maxOooKeysOrDefault = false := by
          rw [Bool.eq_false_iff, ne_eq, v5_ovf_addU_w32_iff]; omega
        rw [hno_ovf19]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        have hB22 : ∀ (self0 : ChainEpochDirection),
            self0 = (if idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault then { targetLink.recv with prev := targetLink.recv.prev.clear } else targetLink.recv) →
            (ChainRest ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self0.next ∗
              ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
              ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
              ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self0.prev.data.length) ∗
              ptsToU32 (linkPtr + 0x68#64) .full self0.ctr ∗ PrevBufOwn m.Block capP prevPtr self0.prev.data ∗
              ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
              ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢
            (recvBlkCtx F m ab post).wpBlk 22
              [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx),
                .int .w64 (BitVec.zeroExtend 64 targetLink.recv.ctr),
                .int .w64 (linkPtr + 0x68#64),
                .int .w64 (BitVec.zeroExtend 64 ch.params.maxOooKeysOrDefault),
                .int .w64 linkPtr] := by
          intro self0 hself0
          have hctr0_eq : self0.ctr = targetLink.recv.ctr := by rw [hself0]; split <;> rfl
          have hprev0_le : self0.prev.data.length ≤ targetLink.recv.prev.data.length := by
            rw [hself0]; split <;> simp [KeyHistory.clear]
          prog_enter; prog_steps_block
          have hctr1_ne0 : (targetLink.recv.ctr + 1#32 == 0#32) = false :=
            add_one_32_beq_zero_false (ctr_ne_max_of_lt hctr_lt_idx)
          rw [hctr1_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_steps_block; rw [← hctr0_eq]
          refine Entails.trans ?_
            (v5_advance_loop_ok F m ab post sretPtr linkPtr idx ch.params maxBase maxCap
              (physAvail - steps * recvStepPhys maxCap) (slotsAvail - steps * recvStepSlots) self1
              (ptsToUninit (ab 0) 8 ∗ ptsTo sretPtr .full sretInit ∗ ChainRest ∗ ctx)
              hab_bnd hlink_bnd rfl hmaxCap_le
              (fun capP' prevPtr' paEnd saEnd hn1_len hctr1_st hpl1' hc1' hpne1' hpb1' hpaE hsaE => by
                have hctr1_ne : self1.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
                have hgc_len_le : prevGc.data.length ≤ capP' := by
                  have : prevGc.data.length ≤ self1.prev.data.length := by
                    unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
                    split at hgc_ok
                    · split at hgc_ok; · cases hgc_ok
                      · exact gcLoop_len_le hgc_ok
                    · cases hgc_ok; exact Nat.le_refl _
                  exact Nat.le_trans this hpl1'
                have hpaEnd_ge : mallocPhysCost 35 + mallocPhysCost 32 ≤ paEnd :=
                  nat_ge_add_of_sub_le hstepsP_le (by rw [← hcostP]; exact hphys) hpaE
                have hsaEnd_ge : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ saEnd :=
                  nat_ge_add_of_sub_le hstepsS_le (by rw [← hcostS]; exact hslots) hsaE
                have htail_cont :
                    (ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevGc.data.length) ∗
                      PrevBufOwn m.Block capP' prevPtr' prevGc.data ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗
                      (ctx ∗ SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗
                        ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗ ptsToUninit sretPtr 0x20 ∗
                        m.Heap paEnd saEnd ∗ ChainRest ∗ ptsToUninit (ab 0) 8 ∗
                        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
                        ptsToU64 (linkPtr + 0x58#64) .full prevPtr')) ⊢
                    (recvBlkCtx F m ab post).wpBlk 34 [.int .w64 sretPtr, .int .w64 (linkPtr + 0x68#64), .int .w64 linkPtr] := by
                  refine Entails.trans (by sep_rw [AtomSep.pers_dup (P := ctx)]; sep_perm)
                    (v5_tail_ok F m hro_cst16_100 ab post sretPtr linkPtr self1 paEnd saEnd _
                      hab_bnd hlink_bnd hsret_bnd hn1_len hctr1_ne hpaEnd_ge hsaEnd_ge ?_)
                  intro n' ok' c' hnki'
                  have hpk := hrepack n' prevGc c' capP' prevPtr' hgc_len_le hc1' hpne1' hpb1'
                  have hhm : m.Heap (paEnd - (mallocPhysCost 35 + mallocPhysCost 32)) (saEnd - (mallocSlotsCost 35 + mallocSlotsCost 32)) ⊢
                      m.Heap (physAvail - ((idx.toNat - targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32))
                        (slotsAvail - ((idx.toNat - targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32)) :=
                    m.Heap_mono (nat_sub_add_le_sub_sub hstepsP_le hpaE) (nat_sub_add_le_sub_sub hstepsS_le hsaE)
                  refine Entails.trans ?_ hpost_close
                  rw [hbridge_ok n' ok' c' hnki', hcostP, hcostS]; dsimp only [ChainRest]
                  sep_rw [hpk, hhm]
                  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (by sep_perm)))
                prog_enter; dsimp only [recvBlkCtx]
                refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗
                  (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full self1.next ∗
                    ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗
                    ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
                    ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self1.prev.data.length) ∗
                    ptsToU32 (linkPtr + 0x68#64) .full self1.ctr ∗
                    PrevBufOwn m.Block capP' prevPtr' self1.prev.data ∗
                    m.Heap paEnd saEnd ∗ ptsToUninit (ab 0) 8 ∗ ptsTo sretPtr .full sretInit ∗ ChainRest ∗ ctx))
                  (AtomSep.bupd_frame_r _ _)) (wp_elim_bupd ?_)
                refine wp_uninit_ptsTo sretPtr sretInit 0x20 hsretInit (by sep_frame; exact Entails.rfl) ?_
                prog_steps_block
                rw [v5_trimSize_eq]
                have htrim_lt64 : ch.params.trimSize * 36 < 2 ^ 64 := by
                  unfold CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize; dsimp only; have := ch.params.maxOooKeysOrDefault.isLt; omega
                prog_branch
                · rename_i hge33
                  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt htrim_lt64, Nat.mod_eq_of_lt (nat_lt64_of_lt63 (Nat.lt_of_le_of_lt hpl1' hc1'))] at hge33
                  have hgc_un := hgc_ok; unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_un; dsimp only [GE.ge] at hgc_un
                  simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl, hge33, ↓reduceIte] at hgc_un
                  have hge_oo : ch.params.maxOooKeysOrDefault ≤ self1.ctr := by
                    by_contra hlt
                    have hlt' : self1.ctr < ch.params.maxOooKeysOrDefault :=
                      BitVec.lt_def.mpr (Nat.lt_of_not_ge (fun h => hlt (BitVec.le_def.mpr h)))
                    simp [hlt'] at hgc_un
                  have hnot_lt_oo : ¬ (self1.ctr < ch.params.maxOooKeysOrDefault) :=
                    fun h => Nat.not_lt.mpr (BitVec.le_def.mp hge_oo) (BitVec.lt_def.mp h)
                  simp only [hnot_lt_oo, ↓reduceIte] at hgc_un
                  have hpos_len : 0 < self1.prev.data.length := by
                    unfold CryptoVerification.LibsignalSpqrV1.ChainParamsPB.trimSize at hge33; dsimp only at hge33; omega
                  prog_enter; prog_steps_block
                  rw [bv32_not_uge_eq_ult]
                  have hult49 : self1.ctr.ult ch.params.maxOooKeysOrDefault = false := by
                    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; exact hnot_lt_oo
                  rw [hult49]; simp only [Bool.false_eq_true, ↓reduceIte]
                  sep_rw [uninit_split2 (ab 0 + 8#64) 4 36 (add_ofNat_bound (n1 := 8) (n2 := 40) hab_bnd)]
                  prog_enter; prog_steps_block
                  rw [bvBswap_w32_eq_rev32U32,
                    show ab 0 + 8#64 + 4#64 = ab 0 + 12#64 from addr_add_nat_add (ab 0) 8 4]
                  dsimp only [Val.encodeLE]
                  refine Entails.trans (by dsimp only [ptsToU32]; sep_perm)
                    (v5_gc_loop_ok F m ab post sretPtr linkPtr prevPtr' capP' idx ch.params
                      (self1.ctr - ch.params.maxOooKeysOrDefault) prevGc _ hab_bnd hc1' hpb1' htail_cont
                      self1.prev.data.length 0 self1.prev (Nat.zero_add _) hpos_len hpl1' hgc_un)
                · rename_i hlt33
                  rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt htrim_lt64, Nat.mod_eq_of_lt (nat_lt64_of_lt63 (Nat.lt_of_le_of_lt hpl1' hc1'))] at hlt33
                  have hgc_eq : prevGc = self1.prev := by
                    unfold KeyHistory.gc KeyHistory.KEY_SIZE at hgc_ok; dsimp only [GE.ge] at hgc_ok
                    simp only [show ch.params.trimSize * (4 + 32) = ch.params.trimSize * 36 from rfl,
                      hlt33, ↓reduceIte] at hgc_ok
                    cases hgc_ok; rfl
                  rw [hgc_eq] at htail_cont
                  refine Entails.trans ?_ htail_cont
                  exact Entails.trans (by sep_perm)
                    (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (by sep_perm)))))
              steps capP prevPtr self0 physAvail slotsAvail (by rw [hctr0_eq]; omega) (by rw [hself0]; exact hnext0_len)
              (Nat.add_le_add hprev0_le (Nat.mul_le_mul_left 36 (Nat.sub_le _ _)))
              (Nat.le_trans hprev0_le hprev_le) hcapP_lt63 hprev_ne hprev_bnd
              (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans hstepsP_le (nat_le_of_add_right (nat_le_of_add_right (by rw [← hcostP]; exact hphys))))))
              (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans hstepsS_le (nat_le_of_add_right (nat_le_of_add_right (by rw [← hcostS]; exact hslots))))))
              (by rw [hself0]; exact hloop_ok))
          exact Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl
                (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (by sep_perm))))))))
        prog_branch
        · rename_i hle20
          rw [bv32_not_ult_eq_ule, BitVec.ule_eq_decide, decide_eq_true_eq] at hle20
          exact Entails.trans (by dsimp only [ChainRest]; sep_perm)
            (hB22 targetLink.recv (by simp [show ¬ (idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault) by change ¬ (_ < idx); rw [BitVec.lt_def]; omega]))
        · rename_i hgt20
          rw [bv32_not_ult_eq_ule, BitVec.ule_eq_decide, decide_eq_true_eq] at hgt20
          have hgt_oo : idx > targetLink.recv.ctr + ch.params.maxOooKeysOrDefault := BitVec.lt_def.mpr (by omega)
          by_cases hcap0 : capP = 0
          · subst hcap0
            prog_enter; prog_steps_block
            exact Entails.trans (by dsimp only [ChainRest, PrevBufOwn, KeyHistory.clear, Val.encodeLE, ptsToU64]; simp only [List.length_nil, ↓reduceIte]; sep_perm)
              (hB22 { targetLink.recv with prev := targetLink.recv.prev.clear } (by simp [hgt_oo]))
          · prog_enter
            sep_rw [show PrevBufOwn m.Block capP prevPtr targetLink.recv.prev.data =
                (ptsTo prevPtr .full targetLink.recv.prev.data ∗
                  ptsToUninit (prevPtr + BitVec.ofNat 64 targetLink.recv.prev.data.length) (capP - targetLink.recv.prev.data.length) ∗
                  m.Block prevPtr capP) by dsimp only [PrevBufOwn]; simp [hcap0]]
            refine wp_uninit_ptsTo prevPtr targetLink.recv.prev.data targetLink.recv.prev.data.length rfl
              (by sep_frame; exact Entails.rfl) ?_
            sep_rw [uninit_join2 prevPtr targetLink.recv.prev.data.length (capP - targetLink.recv.prev.data.length) (by omega)]
            prog_steps_block
            exact Entails.trans (by
              dsimp only [ChainRest, PrevBufOwn, KeyHistory.clear, Val.encodeLE, ptsToU64]
              simp only [hcap0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]
              rw [show targetLink.recv.prev.data.length + (capP - targetLink.recv.prev.data.length) = capP by omega]; sep_perm)
              (hB22 { targetLink.recv with prev := targetLink.recv.prev.clear } (by simp [hgt_oo]))
      · rename_i hgt10
        rw [bv32_not_ult_eq_ule, BitVec.ule_eq_decide, decide_eq_true_eq] at hgt10
        have hjump : idx - targetLink.recv.ctr > ch.params.maxJumpOrDefault := BitVec.lt_def.mpr (by omega)
        sep_rw [ptsTo_sret_split_jump sretPtr sretInit hsretInit]
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block
        dsimp only [Val.encodeLE]
        have hpk0 := hrepack targetLink.recv.next targetLink.recv.prev targetLink.recv.ctr capP prevPtr hprev_le hcapP_lt63 hprev_ne hprev_bnd
        rw [chain_set_self_eq hlink_ok] at hpk0
        have hexc : chainRecvKeyExcept F ch epoch idx = .error (.keyJump targetLink.recv.ctr idx) := by
          unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
          simp [hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump, ChainResult.ofError, Bind.bind, Except.bind]
        refine Entails.trans ?_ hpost_close
        rw [hexc, show chainRecvKeyPhysCost ch epoch idx = 0 by simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump],
          show chainRecvKeySlotsCost ch epoch idx = 0 by simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok, hlt_false, heq_false, hjump],
          Nat.sub_zero, Nat.sub_zero]; dsimp only
        have hpk := pack_recvKey_err_jump m.Block sretPtr targetLink.recv.ctr idx
          ((sretInit.drop 9).take 3) (sretInit.drop 20) hsret_bnd (by simp [hsretInit]) (by simp [hsretInit])
        have hjm := ptsTo_join_at (sretPtr + 12#64) (leBytes32 targetLink.recv.ctr) (leBytes32 idx) 4 (by simp) (by simp)
        sep_rw [hjm, hpk0, hpk]
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (by sep_perm)))

set_option maxHeartbeats 800000 in
public theorem chain_recv_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (physAvail slotsAvail cs hs as_ rs fs : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hro_cst16_100 : ctx ⊢ RODataAtomLoaded cst16Off100Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa cs))
    (hhkdf : ∀ pa sa dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa as_))
    (hrealloc : ∀ oldPtr bs oldReq pa sa,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rs))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa fs)) :
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch epoch idx
        physAvail slotsAvail cs hs as_ rs fs) := by
  have hLinked := recvKeyProg_linked F m cs hs as_ rs fs hpl hctx hro_cst32 hconcat hhkdf hshim halloc hrealloc hdealloc
  refine abiCallOk_of_wpProgCall_gpr (sym := 5) (ccId := 0) (nArgs := 4) (nRets := 0) (tp := 0#64)
    hLinked rfl (by show 128 + (176 + cs + hs + as_ + rs + fs) ≤ 304 + cs + hs + as_ + rs + fs; omega)
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
        ⌜a0 = sretPtr ∧ a1 = selfPtr ∧ a2 = epoch ∧ a3.truncate 32 = idx ∧
          sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ ChainRecvKeyValid F ch epoch idx ∧
          chainRecvKeyPhysCost ch epoch idx ≤ physAvail ∧ chainRecvKeySlotsCost ch epoch idx ≤ slotsAvail⌝ ∗
        ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      match chainRecvKeyExcept F ch epoch idx with
      | .ok (ch', outKey) =>
        ChainOwn m.Block selfPtr .full ch' ∗ ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
        m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)
      | .error err =>
        ChainOwn m.Block selfPtr .full ch ∗ ByteVecResultOwn m.Block sretPtr .full (.error err) ∗
        m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx))
    (fun rb => by dsimp only [chainRecvKeySpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [chainRecvKeySpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun xs hLen => by
      rcases xs with _ | ⟨sretV, _ | ⟨selfV, _ | ⟨epV, _ | ⟨idx64V, _ | _⟩⟩⟩⟩
      · simp at hLen
      · simp at hLen
      · simp at hLen
      · simp at hLen
      case cons.cons.cons.cons.cons => simp at hLen
      dsimp only
      rw [AtomSep.sepConj_left_comm]
      refine AtomSep.pure_sepConj_elim_left ?_
      intro ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hvalid, hphys, hslots⟩
      subst sretV selfV epV
      refine Entails.trans (by sep_perm) (wp_materialize_uninit sretPtr 0x20 fun sretInit hsretInit => ?_)
      have hfn5 : recvKeyProg.fns 5 = some
          { cc := 0, fn := spqrChainRecvKey_l1Dead,
            abPred := FrameChunksAbLayout spqrChainRecvKey_hintsDead.frameSize spqrChainRecvKey_hintsDead.chunks } := rfl
      refine ProofLib.Core.V5.wpProgCall_enter (A := arm64V4Arch) hfn5 rfl fun ab _ => ?_
      change (_ ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrChainRecvKey_l1Dead.allocas ab) ⊢ _
      rw [spqrChainRecvKey_l1Dead_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
      change ((ptsTo sretPtr .full sretInit ∗ ctx ∗ ChainOwn m.Block selfPtr .full ch ∗ m.Heap physAvail slotsAvail) ∗
        (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp)) ⊢ _
      rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_
      refine Entails.trans (Entails.trans (by sep_perm)
        (AtomSep.sepConj_mono (uninit_split2 (ab 0) 8 40 (by omega)) Entails.rfl)) ?_
      let post : List Val → SepProp := fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrChainRecvKey_l1Dead.allocas ab ∗
          ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
            match chainRecvKeyExcept F ch epoch idx with
            | .ok (ch', outKey) =>
              ChainOwn m.Block selfPtr .full ch' ∗ ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
              m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)
            | .error err =>
              ChainOwn m.Block selfPtr .full ch ∗ ByteVecResultOwn m.Block sretPtr .full (.error err) ∗
              m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx))
      have hrecl_alloca : (ptsToUninit (ab 0) 8 ∗ |==> ptsToUninit (ab 0 + 8#64) 40) ⊢
          |==> ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic spqrChainRecvKey_l1Dead.allocas ab := by
        rw [spqrChainRecvKey_l1Dead_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
        refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
        refine Entails.trans (uninit_join2 (ab 0) 8 40 (by omega)) ?_
        change ptsToUninit (ab 0) 48 ⊢ (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp)
        exact Entails.trans (by sep_perm) (pure_sepConj_intro_left hab_bnd (by sep_perm))
      have hpost_close :
          (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 40) ∗
            (match chainRecvKeyExcept F ch epoch idx with
            | .ok (ch', outKey) =>
              ChainOwn m.Block selfPtr .full ch' ∗ ByteVecResultOwn m.Block sretPtr .full (.ok outKey) ∗
              m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)
            | .error err =>
              ChainOwn m.Block selfPtr .full ch ∗ ByteVecResultOwn m.Block sretPtr .full (.error err) ∗
              m.Heap (physAvail - chainRecvKeyPhysCost ch epoch idx) (slotsAvail - chainRecvKeySlotsCost ch epoch idx)) ∗
            ctx) ⊢ post [] := by
        dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
        refine Entails.trans (Entails.trans (by sep_cancel)
          (AtomSep.sepConj_mono hrecl_alloca Entails.rfl)) (AtomSep.bupd_frame_r _ _)
      change _ ⊢ (recvBlkCtx F m ab post).wpBlk 0
        [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 epoch, .int .w64 idx64V]
      have hB4 : (epoch == 0#64 && idx == 0#32) = false →
          (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗ ChainOwn m.Block selfPtr .full ch ∗
            ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢
          (recvBlkCtx F m ab post).wpBlk 4
            [.int .w64 selfPtr, .int .w64 epoch, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx)] := by
        intro hne0
        refine unpack_chainOwn (block := m.Block) (selfPtr := selfPtr) (ch := ch)
          (R := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗ ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ ctx)
          (by sep_perm) fun padSelf cap head bufPtr hself_bnd hpadSelf => ?_
        obtain ⟨Body, hBody_eq, hvd_eq, hvd_pack⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
        rw [hvd_eq, AtomSep.sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_
        have hpack_chain : (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
            ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
            Body ∗ SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗ ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
            ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗ ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
            ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗ ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
            ptsTo (selfPtr + 0x54#64) .full padSelf) ⊢ ChainOwn m.Block selfPtr .full ch := by
          unfold ChainOwn; refine Entails.trans ?_ (sepExists_intro _ padSelf)
          refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
          refine Entails.trans ?_ (AtomSep.sepConj_mono (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch.links) Entails.rfl)
          refine Entails.trans ?_ (AtomSep.sepConj_mono (hvd_pack ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩) Entails.rfl); sep_perm
        have hB12 : ch.epochIdx epoch = .error (.epochOutOfRange epoch) →
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗ ChainOwn m.Block selfPtr .full ch ∗
              ptsTo sretPtr .full sretInit ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢
            (recvBlkCtx F m ab post).wpBlk 12 [.int .w64 epoch, .int .w64 sretPtr] := by
          intro herr_ep
          sep_rw [ptsTo_sret_split_oor sretPtr sretInit hsretInit]
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          dsimp only [Val.encodeLE]
          have hexc : chainRecvKeyExcept F ch epoch idx = .error (.epochOutOfRange epoch) := by
            unfold chainRecvKeyExcept Chain.recvKey; simp [hne0, herr_ep, ChainResult.ofError, Bind.bind, Except.bind]
          refine Entails.trans ?_ hpost_close
          rw [hexc, show chainRecvKeyPhysCost ch epoch idx = 0 by simp [chainRecvKeyPhysCost, hne0, herr_ep],
            show chainRecvKeySlotsCost ch epoch idx = 0 by simp [chainRecvKeySlotsCost, hne0, herr_ep],
            Nat.sub_zero, Nat.sub_zero]; dsimp only
          have hpk := pack_recvKey_err_oor m.Block sretPtr epoch ((sretInit.drop 9).take 7) (sretInit.drop 24)
            hsret_bnd (by simp [hsretInit]) (by simp [hsretInit])
          refine Entails.trans (Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono (AtomSep.bupd_intro (ptsToUninit (ab 0 + 8#64) 40)) (AtomSep.sepConj_mono hpk Entails.rfl))) (by sep_perm)
        prog_enter; prog_steps_block
        prog_branch
        · rename_i hlt4
          rw [bv64_not_uge_eq_ult, BitVec.ult_eq_decide, decide_eq_true_eq] at hlt4
          have hgt : epoch > ch.currentEpoch := BitVec.lt_def.mpr hlt4
          refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hpack_chain Entails.rfl)) ?_
          exact Entails.trans (by sep_perm) (hB12 (by unfold Chain.epochIdx; simp [hgt]))
        · rename_i hge4
          rw [bv64_not_uge_eq_ult, BitVec.ult_eq_decide, decide_eq_true_eq] at hge4
          have hle_ep : epoch ≤ ch.currentEpoch := BitVec.le_def.mpr (by omega)
          prog_enter; prog_steps_block
          prog_branch
          · rename_i hge5
            rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch.links.length < 2 ^ 64)] at hge5
            refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hpack_chain Entails.rfl)) ?_
            exact Entails.trans (by sep_perm)
              (hB12 (by unfold Chain.epochIdx; simp only [show ¬ (epoch > ch.currentEpoch) by bv_omega, show (ch.currentEpoch - epoch).toNat ≥ ch.links.length by omega, ↓reduceIte]))
          · rename_i hlt5
            rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch.links.length < 2 ^ 64)] at hlt5
            have hlt_len : (ch.currentEpoch - epoch).toNat < ch.links.length := by omega
            have hback_lt : (ch.currentEpoch - epoch) < BitVec.ofNat 64 ch.links.length := by
              rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ch.links.length < 2 ^ 64)]; exact hlt_len
            let epochIndex := ch.links.length - 1 - (ch.currentEpoch - epoch).toNat
            have hepoch_ok : ch.epochIdx epoch = .ok epochIndex := by
              unfold Chain.epochIdx; simp only [show ¬ (epoch > ch.currentEpoch) by bv_omega, show ¬ ((ch.currentEpoch - epoch).toNat ≥ ch.links.length) by omega, ↓reduceIte, epochIndex]
            have hidx_lt : epochIndex < ch.links.length := by omega
            let targetLink := ch.links[epochIndex]'hidx_lt
            have hlink_ok : ch.links[epochIndex]? = some targetLink := List.getElem?_eq_getElem hidx_lt
            prog_enter; prog_steps_block
            rw [v5_ovf_addU_not_true hback_lt, mvn_add_epochIdx hle_ep hlt_len (by omega)]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
            let linkPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
            obtain ⟨helem_lt, Rfocus, hfocus, hrep_focus⟩ :=
              vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 (hhd_pos (by omega)) hbuf_ne hbuf_al hbuf_bnd hlink_ok
            have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
            rw [hBody_eq]; dsimp only [VecDequeBody]
            refine Entails.trans (Entails.trans (by sep_perm) (AtomSep.sepConj_mono hfocus Entails.rfl)) ?_
            rw [AtomSep.sepConj_assoc]
            refine unpack_chainEpoch Entails.rfl fun padR _ hlink38_bnd hpadR => ?_
            refine unpack_spqrByteVec Entails.rfl
              fun capP prevPtr hprev_hdr_bnd hprev_le hcapP_lt63 hprev_ne hprev_bnd => ?_
            rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8,
              show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 0x50 16]
            let OuterFrame : SepProp :=
              ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rfocus ∗
              ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗ ptsTo (linkPtr + 0x6c#64) .full padR ∗
              SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
              ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
              ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf
            have hrepack : ∀ (newNext : List (BitVec 8)) (newPrev : KeyHistory) (newCtr : BitVec 32) (capP' : Nat) (prevPtr' : BitVec 64),
                newPrev.data.length ≤ capP' → capP' < 2 ^ 63 → prevPtr' ≠ 0#64 → prevPtr'.toNat + capP' ≤ 2 ^ 64 →
                (OuterFrame ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
                  ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
                  ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
                  SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full newNext ∗
                  ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
                  ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 newPrev.data.length) ∗ ptsToU32 (linkPtr + 0x68#64) .full newCtr ∗
                  PrevBufOwn m.Block capP' prevPtr' newPrev.data) ⊢
                  ChainOwn m.Block selfPtr .full { ch with links := ch.links.set epochIndex { targetLink with recv := { next := newNext, prev := newPrev, ctr := newCtr } } } := by
              intro newNext newPrev newCtr capP' prevPtr' hpl' hc' hpne' hpb'
              have hp1 : (ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP') ∗ ptsToU64 (linkPtr + 0x58#64) .full prevPtr' ∗
                  ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 newPrev.data.length) ∗ PrevBufOwn m.Block capP' prevPtr' newPrev.data) ⊢
                  SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full newPrev.data := by
                unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ capP'); refine Entails.trans ?_ (sepExists_intro _ prevPtr')
                refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hprev_hdr_bnd, hpl', hc', hpne', hpb'⟩ Entails.rfl)
                rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 0x50 8,
                  show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 0x50 16]
                dsimp only [PrevBufOwn]; simp only [↓reduceIte]; sep_perm
              have hp2 : (SpqrByteVecOwn m.Block (linkPtr + 0x38#64) .full newNext ∗ SpqrByteVecOwn m.Block (linkPtr + 0x50#64) .full newPrev.data ∗
                  ptsToU32 (linkPtr + 0x68#64) .full newCtr ∗ ptsTo (linkPtr + 0x6c#64) .full padR) ⊢
                  ChainEpochDirOwn m.Block (linkPtr + 0x38#64) .full { next := newNext, prev := newPrev, ctr := newCtr } := by
                unfold ChainEpochDirOwn; refine Entails.trans ?_ (sepExists_intro _ padR)
                rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 0x38 0x18,
                  show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 0x38 0x30,
                  show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 0x38 0x34]
                exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨hlink38_bnd, hpadR⟩ Entails.rfl)
              have hp3 : (ChainEpochDirOwn m.Block linkPtr .full targetLink.send ∗
                  ChainEpochDirOwn m.Block (linkPtr + 0x38#64) .full { next := newNext, prev := newPrev, ctr := newCtr }) ⊢
                  ChainEpochOwn m.Block linkPtr .full { targetLink with recv := { next := newNext, prev := newPrev, ctr := newCtr } } := by
                unfold ChainEpochOwn; exact Entails.trans (by sep_perm) (pure_sepConj_intro_left hlink_bnd Entails.rfl)
              dsimp only [OuterFrame]; unfold ChainOwn; refine Entails.trans ?_ (sepExists_intro _ padSelf)
              refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
              refine Entails.trans ?_ (AtomSep.sepConj_mono (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head _) Entails.rfl)
              refine Entails.trans ?_ (AtomSep.sepConj_mono (hrep_focus _) Entails.rfl)
              sep_rw [hp1]; sep_rw [hp2]; sep_rw [hp3]; sep_perm
            exact Entails.trans (by dsimp only [OuterFrame]; sep_perm)
              (v5_block7_ok F m hro_cst16_100 ab post sretPtr selfPtr bufPtr linkPtr prevPtr ch epoch idx
                epochIndex targetLink cap head capP physAvail slotsAvail sretInit OuterFrame
                hab_bnd hsret_bnd hsretInit hne0 hepoch_ok hlink_ok hvalid hphys hslots
                hcap_lt63 (hhd_pos (by omega)) (by omega) rfl hlink_bnd hprev_le hcapP_lt63 hprev_ne hprev_bnd
                hrepack hpost_close)
      prog_enter; prog_steps_block
      prog_branch
      · rename_i hep0
        have hne0 : (epoch == 0#64 && idx == 0#32) = false := by
          rw [bne_iff_ne] at hep0; rw [beq_false_of_ne hep0]; rfl
        dsimp only [ProofLib.V4.W.bits]; rw [hx3_tr]; exact Entails.trans (by sep_perm) (hB4 hne0)
      · rename_i hep0
        have hep_z : epoch = 0#64 := by simpa [bne_iff_ne] using hep0
        dsimp only [ProofLib.V4.W.bits]; rw [hx3_tr]
        prog_enter; prog_steps_block
        prog_branch
        · rename_i hidx0
          have hidx_ne : idx ≠ 0#32 := by simpa [bne_iff_ne] using hidx0
          exact Entails.trans (by sep_perm) (hB4 (by rw [beq_false_of_ne hidx_ne, Bool.and_false]))
        · rename_i hidx0
          have hidx_z : idx = 0#32 := by simpa [bne_iff_ne] using hidx0
          sep_rw [ptsTo_split_at sretPtr sretInit 8 (by omega) (by omega),
            ptsTo_split_at (sretPtr + 8#64) (sretInit.drop 8) 8 (by simp [hsretInit]) (by simp [hsretInit]),
            ptsTo_split_at (sretPtr + 8#64 + 8#64) ((sretInit.drop 8).drop 8) 8 (by simp [hsretInit]) (by simp [hsretInit])]
          rw [show sretPtr + 8#64 + 8#64 = sretPtr + 0x10#64 from addr_add_nat_add sretPtr 8 8,
            show sretPtr + 0x10#64 + 8#64 = sretPtr + 0x18#64 from addr_add_nat_add sretPtr 16 8,
            ptsTo_eq_u64 (p := sretPtr) (by simp [hsretInit]),
            ptsTo_eq_u64 (p := sretPtr + 8#64) (by simp [hsretInit]),
            ptsTo_eq_u64 (p := sretPtr + 0x10#64) (by simp [hsretInit]),
            ptsTo_eq_u64 (p := sretPtr + 0x18#64) (by simp [hsretInit])]
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          dsimp only [Val.encodeLE]
          sep_rw [show ptsTo (sretPtr + 0x10#64) .full (leBytes64 1#64) ∗ ptsTo (sretPtr + 0x18#64) .full (leBytes64 0#64) =
              ptsTo (sretPtr + 0x10#64) .full (leBytes64 1#64 ++ leBytes64 0#64) by
            rw [ptsTo_append (by simp), show (leBytes64 1#64).length = 8 by simp,
              show sretPtr + 0x10#64 + 8#64 = sretPtr + 0x18#64 from addr_add_nat_add sretPtr 0x10 8]]
          refine Entails.trans ?_ hpost_close
          rw [show chainRecvKeyExcept F ch epoch idx = .ok (ch, []) by rw [hep_z, hidx_z]; rfl,
            show chainRecvKeyPhysCost ch epoch idx = 0 by rw [hep_z, hidx_z]; rfl,
            show chainRecvKeySlotsCost ch epoch idx = 0 by rw [hep_z, hidx_z]; rfl,
            Nat.sub_zero, Nat.sub_zero]; dsimp only
          have hpk := pack_recvKey_ok_empty m.Block sretPtr hsret_bnd
          refine Entails.trans (Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono (AtomSep.bupd_intro (ptsToUninit (ab 0 + 8#64) 40)) (AtomSep.sepConj_mono hpk Entails.rfl))) (by sep_perm))

end V5RecvKey

end LibsignalBinary.Proofs.Spqr.ChainRecvKey
