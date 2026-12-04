/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
import LibsignalBinary.Proofs.Common.CarbonHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# SPQR v1.6.0 `Chain::recv_key` (`LibsignalBinary.Proofs.Spqr.ChainRecvKey`)

Proves the `0-sorry` `AbiCallOk` contract `chain_recv_key_atom_ok` for `chainRecvKeyAtom`
(`Chain::recv_key(sret @ x0, &mut self @ x1, epoch @ x2, idx @ w3)`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKey

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches emp ptsTo ptsToU32 ptsToU64
  ptsToUninit regsOwn sepExists_intro sepConj_mono_left pure_sepConj_intro_left ptsTo_nil)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (ChainError ChainResult KeyHistory ChainEpochDirection
  ChainEpoch Chain spqrHkdfWith)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
  VecDequeChainEpochOwn ChainOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom
  cst32Off0Atom cst16Off100Atom SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  sliceConcat2CallSpec vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_materialize_uninit reaches_split_uninit
  reaches_join_ptsTo reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (VecDequeAt vecDequeWithCap_eq_exists_at
  pack_vecDequeOwn_of_at vecDequeAt_focus_nth mvn_add_epochIdx)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (recvMaxCap recvStepPhys recvStepSlots
  ChainRecvKeyValid chainRecvKeyExcept chainRecvKeyPhysCost chainRecvKeySlotsCost chainRecvKeySpec
  pack_recvKey_ok_empty pack_recvKey_err_jump)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (recv_key_advance_loop exactAbiPost
  reaches_exactAbiPost bv_umulh_div36_mul36_eq tr32_ze64 csel64_maxJump_eq csel64_maxOoo_eq
  recv_lt_extract recv_gt_extract ord_cmp_u32_flags RecvCallees RecvLinkCtx RecvChainRest
  repack_chainOwn_from_recv chain_set_self_eq VecDequeBody unpack_vecDequeAt)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyGet (RecvGetLoopPost recv_get_loop)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyTail (CalleeSavedSlotsRecv128 recv_epilogue_f8
  recv_err_oor_e4 recv_err_u32_388 recv_key_tail_268)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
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
    (ctx : SepProp) (rb : Carbon.MachineRegs) (paAvail saAvail stackNeed : Nat) : SepProp :=
  let spF := c.rb0.sp - 128#64
  ctx ∗ regsOwn rb ∗ Carbon.StackBelow spF (stackNeed - 128) ∗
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

private abbrev RecvLinkPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (c : RecvLinkCtx m)
    (ctx : SepProp) (rb : Carbon.MachineRegs) (stackNeed : Nat) : SepProp :=
  RecvLinkPreAt c ctx rb c.physAvail c.slotsAvail stackNeed

/-! ## Branch Continuations & Main `Chain::recv_key` Proof -/

section RecvKeyBranches
attribute [local irreducible] spqrHkdfWith

set_option maxHeartbeats 800000 in
private theorem recv_key_idx_lt_114 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hc : RecvCallees ctx F m cs hs as_ rs fs) (c : RecvLinkCtx m) (rb : Carbon.MachineRegs)
    (hlt_ctr : c.idx < c.targetLink.recv.ctr)
    (hnoP : !(c.ch.recvKey (spqrHkdfWith F) c.epoch c.idx).isPanic)
    (hsp : rb.sp = c.rb0.sp - 128#64) (hx29 : rb.x29 = c.rb0.sp - 128#64 + 0x30#64)
    (hx8 : rb.x8.truncate 32 = c.targetLink.recv.ctr) (hx10 : rb.x10.truncate 32 = c.ch.params.maxOooKeys)
    (hx19 : rb.x19 = c.sretPtr) (hx20 : rb.x20.truncate 32 = c.idx)
    (hx22 : rb.x22 = c.linkPtr) (hcs : RecvCsPreserved c.rb0 rb) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x114#64)
      (RecvLinkPre c ctx rb (304 + cs + hs + as_ + rs + fs))
      (exactAbiPost c.rb0
        (chainRecvKeySpec F m.Heap m.Block c.sretPtr c.selfPtr c.ch c.epoch c.idx
          c.physAvail c.slotsAvail cs hs as_ rs fs)) := by
  let stackNeed := 304 + cs + hs + as_ + rs + fs
  let spF := c.rb0.sp - 128#64
  dsimp only [RecvLinkPre, RecvLinkPreAt]
  obtain ⟨hmod36, hadd_lt32, hloop_noP⟩ := recv_lt_extract c.hne0 c.hepoch_ok c.hlink_ok hlt_ctr hnoP
  have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
  have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := sp128_toNat hsp_ge
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hcostP : chainRecvKeyPhysCost c.ch c.epoch c.idx = mallocPhysCost 32 := by
    simp [chainRecvKeyPhysCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_ctr]
  have hcostS : chainRecvKeySlotsCost c.ch c.epoch c.idx = mallocSlotsCost 32 := by
    simp [chainRecvKeySlotsCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_ctr]
  have hphys : mallocPhysCost 32 ≤ c.physAvail := hcostP ▸ c.hphys
  have hslots : mallocSlotsCost 32 ≤ c.slotsAvail := hcostS ▸ c.hslots
  let w8Full := rb.x8; let w10Full := rb.x10; let w20Full := rb.x20
  have hw8_tr : w8Full.truncate 32 = c.targetLink.recv.ctr := hx8
  have hw10_tr : w10Full.truncate 32 = c.ch.params.maxOooKeys := hx10
  have hw20_tr : w20Full.truncate 32 = c.idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x10 := w10Full,
      x19 := c.sretPtr, x20 := w20Full, x22 := c.linkPtr } := by
    cases rb; dsimp only [spF, w8Full, w10Full, w20Full] at *; simp only [hsp, hx29, hx19, hx22]
  conv in regsOwn rb => rw [hrb]
  have hsp_seg := ptsToUninit_eq_segments [8, 8, 32] spF (by decide)
  dsimp only [listNatSum, UninitSegments] at hsp_seg; simp only [BitVec.add_assoc] at hsp_seg
  sep_rw [Entails.of_eq hsp_seg]
  have hdiv36_eq : (c.targetLink.recv.prev.data.length / 36) * 36 = c.targetLink.recv.prev.data.length := by omega
  have hprev_lt63 : c.targetLink.recv.prev.data.length < 2 ^ 63 := by have := c.hprev_le; have := c.hcapP_lt63; omega
  have hcode := hc.hcode
  sym_steps to 0x138
  conv in regsOwn _ => rw [bv_umulh_div36_mul36_eq hprev_lt63, hdiv36_eq]
  have hbne_140 : (BitVec.ofNat 64 c.targetLink.recv.prev.data.length -
      BitVec.ofNat 64 c.targetLink.recv.prev.data.length != 0#64) = false := by rw [BitVec.sub_self]; rfl
  sym_steps to 0x154
  refine reaches_forget_ptsTo (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  sep_rw [Entails.of_eq hsp_seg.symm]
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [hw10_tr, hw20_tr]
    rw [csel64_maxOoo_eq]
    simp (config := { failIfUnchanged := false }) only [tr32_ze64]
  have hbhs_ovf : decide (4294967296 ≤ c.ch.params.maxOooKeysOrDefault.toNat + c.idx.toNat) = false := by
    rw [decide_eq_false_iff_not]; omega
  sym_steps to 0x15c
  have hadd_comm32 : c.ch.params.maxOooKeysOrDefault + c.idx = c.idx + c.ch.params.maxOooKeysOrDefault :=
    BitVec.add_comm _ _
  have hbne0 : (c.targetLink.recv.prev.data.length % 36 != 0) = false := by simp [hmod36]
  have hnge32 : ¬ (4294967296 ≤ c.idx.toNat + c.ch.params.maxOooKeysOrDefault.toNat) := by omega
  by_cases htrim : c.idx + c.ch.params.maxOooKeysOrDefault < c.targetLink.recv.ctr
  · have hbhs_trim : decide (w8Full.truncate 32 ≤ c.ch.params.maxOooKeysOrDefault + c.idx) = false := by
      rw [hw8_tr, hadd_comm32, decide_eq_false_iff_not]; bv_omega
    sym_steps to 0x388
    have hpack0 := repack_chainOwn_from_recv c c.targetLink.recv.prev c.hprev_le
    rw [chain_set_self_eq c.hlink_ok] at hpack0; sep_rw [hpack0]
    sep_rw [m.Heap_mono (Nat.sub_le c.physAvail (mallocPhysCost 32)) (Nat.sub_le c.slotsAvail (mallocSlotsCost 32))]
    have hexc_trim : chainRecvKeyExcept F c.ch c.epoch c.idx = .error (.keyTrimmed c.idx) := by
      unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key KeyHistory.get KeyHistory.KEY_SIZE
      simp [c.hne0, c.hepoch_ok, c.hlink_ok, hlt_ctr, show (4 : Nat) + 32 = 36 from rfl,
        show (2 ^ 32 : Nat) = 4294967296 from rfl, GE.ge, hbne0, hnge32, htrim,
        ChainResult.ofError, Bind.bind, Except.bind]
    sym_bind_regs rb388
    exact reaches_exactAbiPost
      (Reaches.mono_pre (by sep_perm)
        (recv_err_u32_388 (stackNeed := stackNeed) m hcode c.sretPtr (.keyTrimmed c.idx) 10#8 c.idx
          (ChainOwn m.Block c.selfPtr .full c.ch ∗
            m.Heap (c.physAvail - mallocPhysCost 32) (c.slotsAvail - mallocSlotsCost 32))
          c.rb0 rb388 hsp0 hsp_ge (by omega) c.hsret_bnd
          (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl hw20_tr (by by_recv_cs)))
      (fun _ => by dsimp only [chainRecvKeySpec]; rw [hexc_trim, hcostP, hcostS]; dsimp only; sep_perm)
  · have hbhs_trim : decide (w8Full.truncate 32 ≤ c.ch.params.maxOooKeysOrDefault + c.idx) = true := by
      rw [hw8_tr, hadd_comm32, decide_eq_true_iff]; bv_omega
    have hnoP_loop := hloop_noP htrim
    sym_steps to 0x2ec; sym_bind_regs rb2ec
    have hg := recv_get_loop m hc.hpl hcode hc.hshim hc.halloc
      spF c.sretPtr c.linkPtr c.prevPtr c.capP c.idx c.ch.params c.physAvail c.slotsAvail (stackNeed - 128) c.rb0
      hspF_al (by omega) c.hsret_bnd c.hlink_bnd c.hcapP_lt63 c.hprev_bnd hphys hslots
      (c.targetLink.recv.prev.data.length / 36) 0 c.targetLink.recv.prev rb2ec
      (by omega) c.hprev_le rfl rfl
      (by dsimp only [rb2ec]; rw [show BitVec.zeroExtend 64 (w20Full.truncate 32) =
            BitVec.zeroExtend 64 c.idx by rw [hw20_tr]]; simp [ChainRecvKeyPure.rev32U32])
      rfl (by dsimp only [rb2ec]; simp) rfl rfl hw20_tr rfl rfl rfl (by by_recv_cs)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hg ?_
    dsimp only [RecvGetLoopPost]
    have hget_eq : c.targetLink.recv.prev.get c.idx c.targetLink.recv.ctr c.ch.params =
        KeyHistory.getLoop c.targetLink.recv.prev c.idx (toBEBytes 4 c.idx) c.ch.params 0 := by
      unfold KeyHistory.get KeyHistory.KEY_SIZE
      simp [show (4 : Nat) + 32 = 36 from rfl, show (2 ^ 32 : Nat) = 4294967296 from rfl,
        GE.ge, hbne0, hnge32, htrim]
    cases hgl : KeyHistory.getLoop c.targetLink.recv.prev c.idx (toBEBytes 4 c.idx) c.ch.params 0 with
    | ok pair =>
      rcases pair with ⟨prev', outKey⟩; dsimp only; sym_open_inv as ⟨rbF, hspF_f, _, hcs_f⟩
      have hp'_le : prev'.data.length ≤ c.capP := by
        have hlen_le : ∀ i p o,
            KeyHistory.getLoop c.targetLink.recv.prev c.idx (toBEBytes 4 c.idx) c.ch.params i = .ok (p, o) →
            p.data.length ≤ c.targetLink.recv.prev.data.length := by
          intro i; fun_induction KeyHistory.getLoop c.targetLink.recv.prev c.idx (toBEBytes 4 c.idx) c.ch.params i with
          | case1 i hi _ =>
            intro p o h; cases h; exact Nat.le_of_lt (KeyHistory.remove_length_lt _ i _ hi)
          | case2 i hi _ ih => exact ih
          | case3 i hi => intro _ _ h; cases h
        exact Nat.le_trans (hlen_le 0 prev' outKey hgl) c.hprev_le
      sep_rw [repack_chainOwn_from_recv c prev' hp'_le]
      have hexc_ok : chainRecvKeyExcept F c.ch c.epoch c.idx = .ok
          ({ c.ch with
               links := c.ch.links.set c.epochIndex
                 { c.targetLink with recv := { c.targetLink.recv with prev := prev' } } }, outKey) := by
        unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
        simp [c.hne0, c.hepoch_ok, c.hlink_ok, hlt_ctr, hget_eq, hgl,
          ChainResult.ofError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact reaches_exactAbiPost
        (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (recv_epilogue_f8 (stackNeed := stackNeed) hcode _ c.rb0 rbF hsp0 hsp_ge (by omega) hspF_f hcs_f))
        (fun _ => by dsimp only [chainRecvKeySpec]; rw [hexc_ok, hcostP, hcostS]; dsimp only; sep_perm)
    | error e =>
      cases e with
      | panic p => simp [hgl, ChainResult.isPanic, ChainError.isPanic] at hnoP_loop
      | err err =>
        dsimp only; sym_open_inv as ⟨rbF, hspF_f, _, hcs_f⟩
        have hpack0 := repack_chainOwn_from_recv c c.targetLink.recv.prev c.hprev_le
        rw [chain_set_self_eq c.hlink_ok] at hpack0; sep_rw [hpack0]
        have hexc_err : chainRecvKeyExcept F c.ch c.epoch c.idx = .error err := by
          unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
          simp [c.hne0, c.hepoch_ok, c.hlink_ok, hlt_ctr, hget_eq, hgl,
            ChainResult.ofError, Bind.bind, Except.bind]
        exact reaches_exactAbiPost
          (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
            (recv_epilogue_f8 (stackNeed := stackNeed) hcode _ c.rb0 rbF hsp0 hsp_ge (by omega) hspF_f hcs_f))
          (fun _ => by dsimp only [chainRecvKeySpec]; rw [hexc_err, hcostP, hcostS]; dsimp only; sep_perm)

set_option maxHeartbeats 800000 in
/-- Shared `targetLink.recv.ctr < idx` path (`0xac .. 0x1c0` plus the `keyJump` error exit)
parameterized over an arbitrary `postSpec`, jump-error post bridge, and `0x1c0` continuation. -/
theorem recv_key_gt_ac_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (c : RecvLinkCtx m) (rb : Carbon.MachineRegs) (paAvail saAvail stackNeed : Nat)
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
        (rb1c0 : Carbon.MachineRegs),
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
          (ctx ∗ regsOwn rb1c0 ∗ Carbon.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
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
      (ctx ∗ regsOwn rb ∗ Carbon.StackBelow (c.rb0.sp - 128#64) (stackNeed - 128) ∗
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
  let spF := c.rb0.sp - 128#64
  have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
  have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := sp128_toNat hsp_ge
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hlt_false : ¬ (c.idx < c.targetLink.recv.ctr) := by bv_omega
  have heq_false : (c.idx == c.targetLink.recv.ctr) = false :=
    beq_false_of_ne (by intro h; rw [h] at hgt_ctr; exact BitVec.lt_irrefl _ hgt_ctr)
  let w8Full := rb.x8; let w10Full := rb.x10; let w20Full := rb.x20
  have hw8_tr : w8Full.truncate 32 = c.targetLink.recv.ctr := hx8
  have hw10_tr : w10Full.truncate 32 = c.ch.params.maxOooKeys := hx10
  have hw20_tr : w20Full.truncate 32 = c.idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := c.selfPtr, x8 := w8Full,
      x10 := w10Full, x19 := c.sretPtr, x20 := w20Full, x21 := c.linkPtr + 0x68#64, x22 := c.linkPtr } := by
    cases rb; dsimp only [spF, w8Full, w10Full, w20Full] at *; simp only [hsp, hx29, hx1, hx19, hx21, hx22]
  conv in regsOwn rb => rw [hrb]
  have hblo_ac : decide (w20Full.truncate 32 < w8Full.truncate 32) = false := by
    rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; exact hlt_false
  dsimp only [RecvChainRest]
  sym_steps to 0xc4
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [hw8_tr, hw20_tr]
    rw [csel64_maxJump_eq]
    simp (config := { failIfUnchanged := false }) only [tr32_ze64]
  by_cases hjump : c.idx - c.targetLink.recv.ctr > c.ch.params.maxJumpOrDefault
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = false := by
      dsimp only [GT.gt] at hjump; rw [decide_eq_false_iff_not]; bv_omega
    have hsret_seg : ptsToUninit c.sretPtr 0x20 =
        (ptsToUninit c.sretPtr 8 ∗ ptsToUninit (c.sretPtr + 8#64) 1 ∗ ptsToUninit (c.sretPtr + 9#64) 3 ∗
          ptsToUninit (c.sretPtr + 0x0c#64) 8 ∗ ptsToUninit (c.sretPtr + 0x14#64) 12) := by
      have h := ptsToUninit_eq_segments [8, 1, 3, 8, 12] c.sretPtr (by decide)
      dsimp only [listNatSum, UninitSegments] at h
      rw [addr_add_nat_add c.sretPtr 8 1, addr_add_nat_add c.sretPtr 9 3, addr_add_nat_add c.sretPtr 12 8] at h
      exact h
    sep_rw [Entails.of_eq hsret_seg]
    sym_steps to 0xf8
    conv in ptsTo (c.sretPtr + 0x0c#64) _ _ => rw [hw8_tr, hw20_tr]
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
      (ChainOwn m.Block c.selfPtr .full c.ch ∗
        ByteVecResultOwn m.Block c.sretPtr .full (.error (.keyJump c.targetLink.recv.ctr c.idx)) ∗
        m.Heap paAvail saAvail)
      c.rb0 rbf8 hsp0 hsp_ge (by omega) rfl (by by_recv_cs)
    exact reaches_exactAbiPost (Reaches.mono_pre (by rw [hsn_eq]; sep_perm) hepi) (hjump_post hjump hexc_j)
  · have hbls_jump : decide (c.idx - c.targetLink.recv.ctr ≤ c.ch.params.maxJumpOrDefault) = true := by
      dsimp only [GT.gt] at hjump; rw [decide_eq_true_iff]; bv_omega
    obtain ⟨hadd_ooo_lt32, self1, prevGc, _, _, _, hn0_len, hloop_ok, hgc_ok, _, hbridge_ok⟩ :=
      recv_gt_extract c.hne0 c.hepoch_ok c.hlink_ok hgt_ctr hjump hnoP
    let maxOoo := c.ch.params.maxOooKeysOrDefault
    let self0 := if c.idx > c.targetLink.recv.ctr + maxOoo then
      { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } else c.targetLink.recv
    have hnext_recv_len : c.targetLink.recv.next.length = 32 := by
      dsimp only [self0] at hn0_len; split at hn0_len <;> exact hn0_len
    conv in SpqrByteVecOwn _ (c.linkPtr + 0x38#64) _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨capN, nextPtr, _, hcN_le, hcN_lt63, hnext_ne, hnext_cap_bnd⟩
    rw [spqrByteVec_body_eq m.Block hcN_le, hnext_recv_len,
      show c.linkPtr + 0x38#64 + 8#64 = c.linkPtr + 0x40#64 from addr_add_nat_add c.linkPtr 56 8,
      show c.linkPtr + 0x38#64 + 16#64 = c.linkPtr + 0x48#64 from addr_add_nat_add c.linkPtr 56 16,
      show BitVec.ofNat 64 32 = 32#64 from rfl]
    refine reaches_join_ptsTo (c.linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64) (by simp)
      (by rw [show c.linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length = c.linkPtr + 0x48#64
              from addr_add_nat_add c.linkPtr 64 8]; sep_frame; exact Entails.rfl) ?_
    have hsp_seg := ptsToUninit_eq_segments [8, 36, 4] spF (by decide)
    dsimp only [listNatSum, UninitSegments] at hsp_seg; simp only [BitVec.add_assoc] at hsp_seg
    sep_rw [Entails.of_eq hsp_seg]
    sym_steps to 0x174
    conv in regsOwn _ =>
      simp (config := { failIfUnchanged := false }) only [hw8_tr, hw10_tr, hw20_tr]
      rw [csel64_maxOoo_eq]; simp (config := { failIfUnchanged := false }) only [tr32_ze64]
    have hbhs_ovf2 : decide (4294967296 ≤ (w8Full.truncate 32).toNat +
        c.ch.params.maxOooKeysOrDefault.toNat) = false := by rw [hw8_tr, decide_eq_false_iff_not]; omega
    have hctr_lt_idx : c.targetLink.recv.ctr.toNat < c.idx.toNat := BitVec.lt_def.mp hgt_ctr
    have hcmn_ctr : (w8Full.truncate 32 + BitVec.truncate 32 1#64 == 0#32) = false := by
      rw [hw8_tr]; exact add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := c.idx) hctr_lt_idx)
    have hprev_le := c.hprev_le
    have hcall1c0 := hcont_1c0 hjump capN nextPtr self1 prevGc
    by_cases hclear : c.idx > c.targetLink.recv.ctr + maxOoo
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = false := by
        dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_false_iff_not]; bv_omega
      have hself0_eq : recvGtSelf0 c = { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } := by
        dsimp only [recvGtSelf0]; exact ite_eq_left_iff.mpr fun h => absurd hclear h
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd
        hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr
        rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; simp only [KeyHistory.clear, List.length_nil] at hh; dsimp only [RecvChainRest] at hh
      by_cases hcP0 : c.capP = 0
      · simp only [hcP0, ite_true] at hh ⊢; exact Reaches.mono_pre (by sep_perm) hh
      · simp only [hcP0, ite_false] at hh ⊢
        refine reaches_forget_ptsTo c.prevPtr c.targetLink.recv.prev.data.length (by sep_frame; exact Entails.rfl) rfl ?_
        have hprev_bnd := c.hprev_bnd
        refine reaches_merge_uninit c.prevPtr c.targetLink.recv.prev.data.length
          (c.capP - c.targetLink.recv.prev.data.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [Nat.add_sub_of_le hprev_le]
        have hemp_nil : ptsToUninit c.prevPtr c.capP =
            (ptsTo c.prevPtr .full ([] : List (BitVec 8)) ∗ ptsToUninit (c.prevPtr + 0#64) (c.capP - 0)) := by
          rw [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, Carbon.emp_sepConj]
        conv in ptsToUninit c.prevPtr c.capP => rw [hemp_nil]
        exact Reaches.mono_pre (by sep_perm) hh
    · have hbls_clr : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + c.ch.params.maxOooKeysOrDefault) = true := by
        dsimp only [GT.gt, maxOoo] at hclear; rw [hw20_tr, hw8_tr, decide_eq_true_iff]; bv_omega
      have hself0_eq : recvGtSelf0 c = c.targetLink.recv := by
        dsimp only [recvGtSelf0]; exact ite_eq_right_iff.mpr fun h => absurd h hclear
      sym_steps to 0x1c0; sym_bind_regs rb1c0
      have hh := hcall1c0 rb1c0 hnext_recv_len (by omega) hcN_lt63 hnext_ne hnext_cap_bnd
        hn0_len hloop_ok hgc_ok hbridge_ok rfl rfl (by rw [hself0_eq]; exact hw8_tr) rfl hw20_tr
        rfl rfl rfl rfl (by by_recv_cs)
      rw [hself0_eq] at hh; dsimp only [RecvChainRest] at hh; exact Reaches.mono_pre (by sep_perm) hh

private theorem recv_key_idx_gt_ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hc : RecvCallees ctx F m cs hs as_ rs fs) (c : RecvLinkCtx m) (rb : Carbon.MachineRegs)
    (hgt_ctr : c.targetLink.recv.ctr < c.idx) (hvalid : ChainRecvKeyValid F c.ch c.epoch c.idx)
    (hsp : rb.sp = c.rb0.sp - 128#64) (hx29 : rb.x29 = c.rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = c.selfPtr) (hx8 : rb.x8.truncate 32 = c.targetLink.recv.ctr)
    (hx10 : rb.x10.truncate 32 = c.ch.params.maxOooKeys) (hx19 : rb.x19 = c.sretPtr)
    (hx20 : rb.x20.truncate 32 = c.idx) (hx21 : rb.x21 = c.linkPtr + 0x68#64)
    (hx22 : rb.x22 = c.linkPtr) (hcs : RecvCsPreserved c.rb0 rb) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
      (RecvLinkPre c ctx rb (304 + cs + hs + as_ + rs + fs))
      (exactAbiPost c.rb0
        (chainRecvKeySpec F m.Heap m.Block c.sretPtr c.selfPtr c.ch c.epoch c.idx
          c.physAvail c.slotsAvail cs hs as_ rs fs)) := by
  let stackNeed := 304 + cs + hs + as_ + rs + fs
  let spF := c.rb0.sp - 128#64
  have hlt_false : ¬ (c.idx < c.targetLink.recv.ctr) := by bv_omega
  have heq_false : (c.idx == c.targetLink.recv.ctr) = false :=
    beq_false_of_ne (by intro h; rw [h] at hgt_ctr; exact BitVec.lt_irrefl _ hgt_ctr)
  refine recv_key_gt_ac_gen hc.hcode c rb c.physAvail c.slotsAvail stackNeed _ rfl (by omega)
    hgt_ctr hvalid.1 hsp hx29 hx1 hx8 hx10 hx19 hx20 hx21 hx22 hcs ?_ ?_
  · intro hjump hexc_j _
    have hcostP : chainRecvKeyPhysCost c.ch c.epoch c.idx = 0 := by
      simp [chainRecvKeyPhysCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump]
    have hcostS : chainRecvKeySlotsCost c.ch c.epoch c.idx = 0 := by
      simp [chainRecvKeySlotsCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump]
    dsimp only [chainRecvKeySpec]; rw [hexc_j, hcostP, hcostS, Nat.sub_zero, Nat.sub_zero]; dsimp only; sep_perm
  · intro hjump capN nextPtr self1 prevGc rb1c0 hnext_recv_len hcN_le hcN_lt63 hnext_ne
      hnext_cap_bnd hn0_len hloop_ok hgc_ok hbridge_ok hsp1 hx29_1 hx8_1 hx19_1 hx20_1 hx21_1
      hx22_1 hx23_1 hx24_1 hcs1
    have hsp0_lt := c.rb0.sp.isLt; have hsp0 := c.hsp0; have hsp_ge := c.hsp_ge
    have hspF_toNat : spF.toNat = c.rb0.sp.toNat - 128 := by
      dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ c.rb0.sp.toNat; omega)]; rfl
    have hspF_al : spF.toNat % 16 = 0 := by omega
    have hspF_bnd48 : spF.toNat + 0x30 ≤ 2 ^ 64 := by omega
    have hmaxCap_le : recvMaxCap c.targetLink c.idx ≤ MAX_MALLOC_REQ :=
      hvalid.2 c.epochIndex c.targetLink c.hepoch_ok c.hlink_ok
    have hctr_lt_idx : c.targetLink.recv.ctr.toNat < c.idx.toNat := BitVec.lt_def.mp hgt_ctr
    let steps := c.idx.toNat - c.targetLink.recv.ctr.toNat - 1
    let maxBase := c.targetLink.recv.prev.data.length + 36 * (c.idx.toNat - c.targetLink.recv.ctr.toNat)
    let maxCap := recvMaxCap c.targetLink c.idx
    have hcostP : chainRecvKeyPhysCost c.ch c.epoch c.idx =
        (c.idx.toNat - c.targetLink.recv.ctr.toNat) * recvStepPhys maxCap + mallocPhysCost 35 + mallocPhysCost 32 := by
      simp [chainRecvKeyPhysCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump, maxCap]
    have hcostS : chainRecvKeySlotsCost c.ch c.epoch c.idx =
        (c.idx.toNat - c.targetLink.recv.ctr.toNat) * recvStepSlots + mallocSlotsCost 35 + mallocSlotsCost 32 := by
      simp [chainRecvKeySlotsCost, c.hne0, c.hepoch_ok, c.hlink_ok, hlt_false, heq_false, hjump]
    have hphys := hcostP ▸ c.hphys; have hslots := hcostS ▸ c.hslots
    have hsteps_le : steps ≤ c.idx.toNat - c.targetLink.recv.ctr.toNat := by omega
    have hstepsP_le := Nat.mul_le_mul_right (recvStepPhys maxCap) hsteps_le
    have hstepsS_le := Nat.mul_le_mul_right recvStepSlots hsteps_le
    let self0 := if c.idx > c.targetLink.recv.ctr + c.ch.params.maxOooKeysOrDefault then
      { c.targetLink.recv with prev := c.targetLink.recv.prev.clear } else c.targetLink.recv
    have hctr0_eq : self0.ctr = c.targetLink.recv.ctr := by dsimp only [self0]; split <;> rfl
    have hprev0_le : self0.prev.data.length ≤ c.targetLink.recv.prev.data.length := by
      dsimp only [self0, KeyHistory.clear]; split <;> simp
    have hadv := recv_key_advance_loop F m hc.hpl hc.hctx hc.hcode hc.hro32
      hc.hconcat hc.hhkdf hc.hshim hc.halloc hc.hrealloc hc.hdealloc
      spF c.sretPtr c.linkPtr nextPtr c.idx c.ch.params maxBase maxCap (stackNeed - 128) self1 c.rb0
      hspF_al hspF_bnd48 (by omega) (by omega) (by omega) c.hlink_bnd (by omega) rfl hmaxCap_le
      steps c.capP c.prevPtr self0 c.physAvail c.slotsAvail rb1c0
      (by rw [hctr0_eq]; omega) hn0_len (by dsimp only [maxBase]; omega)
      (Nat.le_trans hprev0_le c.hprev_le) c.hcapP_lt63 c.hprev_ne c.hprev_bnd
      (by omega) (by omega) hloop_ok hsp1 hx29_1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hcs1
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hadv ?_
    sym_open_inv as ⟨capP', prevPtr', rbOut, hnext1_len, hctr1_step, hprev1_le, hcapP'_lt63,
      hp'_ne, hp'_bnd, hsp_o, hx29_o, hx8_o, hx19_o, _, hx21_o, hx22_o, hx23_o, hcs_o⟩
    let paRem := c.physAvail - steps * recvStepPhys maxCap
    let saRem := c.slotsAvail - steps * recvStepSlots
    have htail := recv_key_tail_268 (stackNeed := stackNeed) F m hc.hpl hc.hctx hc.hcode hc.hro32 hc.hro16
      hc.hconcat hc.hhkdf hc.hshim hc.halloc hc.hdealloc
      c.sretPtr c.selfPtr c.bufPtr c.linkPtr nextPtr prevPtr'
      c.cap c.head c.epochIndex capN capP' paRem saRem
      c.ch c.targetLink c.idx self1 prevGc c.padSelf c.padR c.Rfocus c.rb0 rbOut
      hsp0 hsp_ge (by omega) (by omega)
      c.hsret_bnd c.hself_bnd c.hlink_bnd (by omega) hnext_ne
      hcN_le hcN_lt63 hnext_cap_bnd
      hnext1_len hctr1_step hprev1_le hcapP'_lt63 hp'_ne hp'_bnd
      hgc_ok c.hpadSelf c.hpadR c.hrep_focus
      (by dsimp only [paRem]; omega) (by dsimp only [saRem]; omega)
      hsp_o hx29_o hx8_o hx19_o hx21_o hx22_o hx23_o hcs_o
    dsimp only [RecvChainRest]
    refine reaches_exactAbiPost (Reaches.mono_pre (by sep_perm) htail) fun _ => ?_
    dsimp only [chainRecvKeySpec]
    apply Carbon.sepExists_elim; intro n'; apply Carbon.sepExists_elim; intro ok'
    apply Carbon.sepExists_elim; intro c'; apply Carbon.pure_sepConj_elim_left; intro hnki'
    rw [hbridge_ok n' ok' c' hnki', hcostP, hcostS]; dsimp only
    have hhp : m.Heap (paRem - (mallocPhysCost 35 + mallocPhysCost 32))
          (saRem - (mallocSlotsCost 35 + mallocSlotsCost 32)) ⊢
        m.Heap (c.physAvail - ((c.idx.toNat - c.targetLink.recv.ctr.toNat) * recvStepPhys maxCap +
            mallocPhysCost 35 + mallocPhysCost 32))
          (c.slotsAvail - ((c.idx.toNat - c.targetLink.recv.ctr.toNat) * recvStepSlots +
            mallocSlotsCost 35 + mallocSlotsCost 32)) :=
      m.Heap_mono (by dsimp only [paRem]; omega) (by dsimp only [saRem]; omega)
    exact Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hhp) (by sep_perm))

set_option maxHeartbeats 800000 in
/-- Shared `0x40 .. 0x9c` dispatch on an in-range `ch.epochIdx epoch = .ok epochIndex`: focuses
`targetLink`, computes `linkPtr`, and normalizes `x9` to `ord_cmp_u32_flags idx targetLink.recv.ctr`. -/
private theorem recv_key_40_to_9c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch)
    (paAvail saAvail cPhys cSlots stackNeed : Nat) (rb0 rb : Carbon.MachineRegs)
    (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hepoch_ok : ch.epochIdx epoch = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hphys : chainRecvKeyPhysCost ch epoch idx ≤ cPhys)
    (hslots : chainRecvKeySlotsCost ch epoch idx ≤ cSlots)
    (hsp : rb.sp = rb0.sp - 128#64) (hx29 : rb.x29 = rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = epoch)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx) (hcs : RecvCsPreserved rb0 rb)
    (hcont_9c : ∀ (c : RecvLinkCtx m) (rb9c : Carbon.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx →
      c.epochIndex = epochIndex → c.targetLink = targetLink →
      c.physAvail = cPhys → c.slotsAvail = cSlots → c.rb0 = rb0 →
      rb9c.sp = rb0.sp - 128#64 → rb9c.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb9c.x1 = selfPtr → rb9c.x8.truncate 32 = targetLink.recv.ctr →
      rb9c.x9 = BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) →
      rb9c.pstate = Carbon.logicalPState (ordCmpWord targetLink.recv.ctr idx) →
      rb9c.x19 = sretPtr → rb9c.x20.truncate 32 = idx →
      rb9c.x21 = c.linkPtr + 0x68#64 → rb9c.x22 = c.linkPtr → RecvCsPreserved rb0 rb9c →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x9c#64)
        (RecvLinkPreAt c ctx rb9c paAvail saAvail stackNeed)
        post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
      (ctx ∗ regsOwn rb ∗ Carbon.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗
        ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap paAvail saAvail)
      post := by
  let spF := rb0.sp - 128#64
  let w20Full := rb.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x1 := selfPtr, x2 := epoch,
      x19 := sretPtr, x20 := w20Full } := by
    cases rb; dsimp only [spF, w20Full] at *; simp only [hsp, hx29, hx1, hx2, hx19]
  conv in regsOwn rb => rw [hrb]
  sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
  rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
  rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
  obtain ⟨Body, hBody_eq, hvd_eq, _⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
  rw [hvd_eq]
  sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have ⟨hng_cur, hback_lt, heI_eq, hidx_lt⟩ :
      ¬ (epoch > ch.currentEpoch) ∧ (ch.currentEpoch - epoch).toNat < ch.links.length ∧
      epochIndex = ch.links.length - 1 - (ch.currentEpoch - epoch).toNat ∧
      epochIndex < ch.links.length := by
    unfold Chain.epochIdx at hepoch_ok
    split at hepoch_ok
    · cases hepoch_ok
    · rename_i hng; dsimp only at hepoch_ok
      split at hepoch_ok
      · cases hepoch_ok
      · rename_i hnb; cases hepoch_ok; exact ⟨hng, Nat.lt_of_not_ge hnb, rfl, by omega⟩
  let back := (ch.currentEpoch - epoch).toNat
  have hle_cur : epoch ≤ ch.currentEpoch := by dsimp only [GT.gt] at hng_cur; bv_omega
  have hblo48 : decide (ch.currentEpoch < epoch) = false := by
    dsimp only [GT.gt] at hng_cur; exact decide_eq_false hng_cur
  have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - epoch) = false := by
    rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
  have hblo60 : decide ((BitVec.ofNat 64 ch.links.length).toNat +
      (~~~(ch.currentEpoch - epoch)).toNat < 18446744073709551616) = false := by
    rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]
    have hback_eq : (ch.currentEpoch - epoch).toNat = back := rfl
    rw [hback_eq]; omega
  rw [hBody_eq]; dsimp only [VecDequeBody]
  obtain ⟨_, Rfocus, hex_focus, hrep_focus⟩ :=
    vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex ch.links
      hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
  sep_rw [hex_focus]
  let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
  have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]
  conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
  rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
    show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
    show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
  conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
  sym_open_inv as ⟨padR, capP, prevPtr, _, _, hpadR, _, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
  rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
    show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]
  simp only [↓reduceIte]
  refine reaches_join_ptsTo (selfPtr + 8#64)
    (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64
            from addr_add_nat_add selfPtr 8 8]; sep_frame; exact Entails.rfl) ?_
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
  sym_steps to 0x64
  have hmvn := mvn_add_epochIdx hle_cur hback_lt (by omega)
  rw [← heI_eq] at hmvn
  conv in regsOwn _ => rw [hmvn]
  sym_steps to 0x88
  refine reaches_split_ptsTo (selfPtr + 8#64)
    (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from
    addr_add_nat_add selfPtr 8 8]
  conv in ptsTo (selfPtr + 8#64) .full (leBytes64 bufPtr) => change ptsToU64 (selfPtr + 8#64) .full bufPtr
  conv in ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 head)) =>
    change ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head)
  have hx22_link : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
      (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) =
          true then 0#64 else BitVec.ofNat 64 cap)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = linkPtr := by
    change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
          intro b x y; cases b <;> rfl]
    exact hcsel_madd
  conv in regsOwn _ => rw [hx22_link]
  sym_steps to 0x9c
  have hx9_norm :
      (BitVec.zeroExtend 64 (BitVec.truncate 32
          (if decide (targetLink.recv.ctr ≤ BitVec.truncate 32 w20Full) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32
                (if decide (BitVec.truncate 32 w20Full ≤ targetLink.recv.ctr) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
          else 18446744073709551615#64)) &&& 1095216660735#64) =
      BitVec.zeroExtend 64 (ordCmpWord targetLink.recv.ctr idx) := by
    rw [hw20_tr]; unfold ordCmpWord
    by_cases h1 : targetLink.recv.ctr ≤ idx
    · by_cases h2 : idx ≤ targetLink.recv.ctr
      · rw [decide_eq_true h1, decide_eq_true h2, show decide (targetLink.recv.ctr < idx) = false by
          rw [decide_eq_false_iff_not, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, show decide (targetLink.recv.ctr < idx) = true by
          rw [decide_eq_true_iff, BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega]; rfl
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  conv in regsOwn _ => rw [hx9_norm]
  let RfocusFull : SepProp :=
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
    ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rfocus
  have hrep_focus_full : ∀ ep', ChainEpochOwn m.Block linkPtr .full ep' ∗ RfocusFull ⊢
      VecDequeAt m.Block selfPtr bufPtr cap head (ch.links.set epochIndex ep') :=
    fun ep' => Entails.trans (by dsimp only [RfocusFull, linkPtr, linkIdx]; sep_cancel) (hrep_focus ep')
  sym_bind_regs rb9c
  let cLink : RecvLinkCtx m :=
    { sretPtr, selfPtr, bufPtr, linkPtr, prevPtr, cap, head, epochIndex, capP,
      physAvail := cPhys, slotsAvail := cSlots, ch, targetLink, epoch, idx,
      padSelf, padR, Rfocus := RfocusFull, rb0, hsp0, hsp_ge, hsret_bnd, hself_bnd, hlink_bnd,
      hprev_le, hcapP_lt63, hprev_ne, hprev_bnd, hpadSelf, hpadR, hne0, hepoch_ok, hlink_ok,
      hphys, hslots, hrep_focus := hrep_focus_full }
  have hcall := hcont_9c cLink rb9c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl (by dsimp only [rb9c]; exact tr32_ze64 _) rfl rfl rfl
    (by dsimp only [rb9c]; exact hw20_tr) rfl rfl (by by_recv_cs)
  exact Reaches.mono_pre (by dsimp only [RecvLinkPreAt, RecvChainRest, RfocusFull, cLink, spF]; sep_cancel) hcall

private theorem recv_prologue_to_40_ne0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr epoch : BitVec 64) (idx : BitVec 32)
    (stackNeed : Nat) (R : SepProp) (rb0 : Carbon.MachineRegs) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsn128 : 128 ≤ stackNeed)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx) (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hcont : ∀ rb40 : Carbon.MachineRegs, 128 ≤ rb0.sp.toNat →
      rb40.sp = rb0.sp - 128#64 → rb40.x29 = rb0.sp - 128#64 + 0x30#64 →
      rb40.x1 = selfPtr → rb40.x2 = epoch → rb40.x19 = sretPtr →
      rb40.x20.truncate 32 = idx → RecvCsPreserved rb0 rb40 →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
        (ctx ∗ regsOwn rb40 ∗ Carbon.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗
          ptsToUninit (rb0.sp - 128#64) 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id)
      (ctx ∗ regsOwn rb0 ∗ Carbon.StackBelow rb0.sp stackNeed ∗ R) post := by
  subst hx0 hx1 hx2; sym_stack_alloc 128; let spF := rb0.sp - 128#64
  sym_steps to 0x24
  have hor_idx : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) =
      BitVec.zeroExtend 64 idx := by simp
  conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx3_tr, hor_idx]
  have hpack_cs :
      (ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedSlotsRecv128 rb0 := by unfold CalleeSavedSlotsRecv128; dsimp only; sep_perm
  dsimp only [spF] at hpack_cs; sep_rw [hpack_cs]
  by_cases hex2_0 : rb0.x2 = 0#64
  · have hcbnz_w20 : (idx != 0#32) = true := bne_iff_ne.mpr fun hz => by simp [hex2_0, hz] at hne0
    conv in regsOwn _ => rw [hex2_0]
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm)
      (hcont rb40 (by omega) rfl rfl rfl (by dsimp only [rb40]; exact hex2_0.symm) rfl
        (by dsimp only [rb40]; simp) (Carbon.CalleeSavedPreserved.refl rb0))
  · have hcbnz_x2 : (rb0.x2 != 0#64) = true := bne_iff_ne.mpr hex2_0
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_perm)
      (hcont rb40 (by omega) rfl rfl rfl rfl rfl (by dsimp only [rb40]; simp)
        (Carbon.CalleeSavedPreserved.refl rb0))

/-- Shared `0x00 .. 0xac` prologue for `Chain::recv_key` on the in-range `targetLink.recv.ctr < idx`
path, handing `c : RecvLinkCtx m` and `rbac` directly to a `0xac` continuation. -/
theorem recv_key_prologue_to_ac_gt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (epochIndex : Nat) (targetLink : ChainEpoch)
    (paAvail saAvail stackNeed : Nat) (rb0 : Carbon.MachineRegs)
    (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : stackNeed ≤ rb0.sp.toNat) (hsn128 : 128 ≤ stackNeed)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = selfPtr) (hx2 : rb0.x2 = epoch)
    (hx3_tr : rb0.x3.truncate 32 = idx)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hepoch_ok : ch.epochIdx epoch = .ok epochIndex)
    (hlink_ok : ch.links[epochIndex]? = some targetLink)
    (hgt_ctr : targetLink.recv.ctr < idx)
    (hcont_ac : ∀ (c : RecvLinkCtx m) (rbac : Carbon.MachineRegs),
      c.sretPtr = sretPtr → c.selfPtr = selfPtr → c.ch = ch → c.epoch = epoch → c.idx = idx →
      c.epochIndex = epochIndex → c.targetLink = targetLink → c.rb0 = rb0 →
      rbac.sp = rb0.sp - 128#64 → rbac.x29 = rb0.sp - 128#64 + 0x30#64 →
      rbac.x1 = selfPtr → rbac.x8.truncate 32 = targetLink.recv.ctr →
      rbac.x10.truncate 32 = ch.params.maxOooKeys → rbac.x19 = sretPtr →
      rbac.x20.truncate 32 = idx → rbac.x21 = c.linkPtr + 0x68#64 →
      rbac.x22 = c.linkPtr → RecvCsPreserved rb0 rbac →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0xac#64)
        (ctx ∗ regsOwn rbac ∗ Carbon.StackBelow (rb0.sp - 128#64) (stackNeed - 128) ∗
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
      (ctx ∗ regsOwn rb0 ∗ Carbon.StackBelow rb0.sp stackNeed ∗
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
      pstate := Carbon.logicalPState (1#32 : BitVec 32) } := by
    cases rb9c; dsimp only at *; rw [hw9_1] at hx9_9 hpst9; simp [hx1_9, hx9_9, hpst9]
  dsimp only [RecvLinkPreAt, RecvChainRest]; rw [hself, hch]
  conv in regsOwn rb9c => rw [hrb9c]
  sym_steps to 0xac; sym_bind_regs rbac
  have hc_call := hcont_ac c rbac hsret hself hch hep hidx heI hlk hrb0
    hsp9 hx29_9 rfl hx8_9 (by dsimp only [rbac]; exact tr32_ze64 _) hx19_9 hx20_9 hx21_9 hx22_9 hcs9
  exact Reaches.mono_pre (by dsimp only [RecvChainRest]; rw [hsret, hlk, hrb0]; sep_cancel) hc_call

set_option maxHeartbeats 800000 in
private theorem recv_key_at_40 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {cs hs as_ rs fs : Nat}
    {F : ShaState → List (BitVec 8) → ShaState} {m : MallocngIface onExit pl}
    (hc : RecvCallees ctx F m cs hs as_ rs fs)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (idx : BitVec 32)
    (physAvail slotsAvail : Nat) (rb0 rb : Carbon.MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_ge : 128 ≤ rb0.sp.toNat)
    (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hne0 : (epoch == 0#64 && idx == 0#32) = false)
    (hvalid : ChainRecvKeyValid F ch epoch idx)
    (hphys : chainRecvKeyPhysCost ch epoch idx ≤ physAvail)
    (hslots : chainRecvKeySlotsCost ch epoch idx ≤ slotsAvail)
    (hsp : rb.sp = rb0.sp - 128#64) (hx29 : rb.x29 = rb0.sp - 128#64 + 0x30#64)
    (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = epoch)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx) (hcs : RecvCsPreserved rb0 rb) :
    let stackNeed := 304 + cs + hs + as_ + rs + fs
    let spF := rb0.sp - 128#64
    Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
      (ctx ∗ regsOwn rb ∗ Carbon.StackBelow spF (stackNeed - 128) ∗
        ptsToUninit spF 48 ∗ CalleeSavedSlotsRecv128 rb0 ∗
        ChainOwn m.Block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ m.Heap physAvail slotsAvail)
      (exactAbiPost rb0
        (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch epoch idx
          physAvail slotsAvail cs hs as_ rs fs)) := by
  intro stackNeed spF
  have hcode := hc.hcode
  cases hepoch_ok : ch.epochIdx epoch with
  | error _ =>
    let w20Full := rb.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0x30#64, x1 := selfPtr, x2 := epoch,
        x19 := sretPtr, x20 := w20Full } := by
      cases rb; dsimp only [spF, w20Full] at *; simp only [hsp, hx29, hx1, hx2, hx19]
    conv in regsOwn rb => rw [hrb]
    sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
    rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
    rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
    obtain ⟨Body, _, hvd_eq, hvd_pack⟩ := unpack_vecDequeAt m.Block selfPtr bufPtr cap head ch.links
    rw [hvd_eq]
    sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have hpack_at0 := hvd_pack ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
    have herr_idx : ch.epochIdx epoch = .error (.epochOutOfRange epoch) := by
      unfold Chain.epochIdx at hepoch_ok ⊢
      split at hepoch_ok
      · next h => simp [h]
      · next h =>
        simp only [h, ↓reduceIte]
        dsimp only at hepoch_ok ⊢
        split at hepoch_ok
        · next h2 => simp only [h2, ↓reduceIte]
        · cases hepoch_ok
    by_cases hgt_cur : epoch > ch.currentEpoch <;> (
      first
      | (have hblo48 : decide (ch.currentEpoch < epoch) = true := decide_eq_true hgt_cur
         sym_steps to 0xe4)
      | (have hblo48 : decide (ch.currentEpoch < epoch) = false := by dsimp only [GT.gt] at hgt_cur; exact decide_eq_false hgt_cur
         have hback_ge : (ch.currentEpoch - epoch).toNat ≥ ch.links.length := by
           unfold Chain.epochIdx at hepoch_ok; simp only [hgt_cur, ↓reduceIte] at hepoch_ok
           split at hepoch_ok; · assumption
           · cases hepoch_ok
         have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - epoch) = true := by
           rw [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hback_ge
         sym_steps to 0xe4)
      sep_rw [hpack_at0]; sep_rw [pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch.links]
      have hch : (VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
          SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
          ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗ ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
          ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗ ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
          ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗ ptsTo (selfPtr + 0x54#64) .full padSelf) ⊢
          ChainOwn m.Block selfPtr .full ch := by
        unfold ChainOwn; apply Entails.trans _ (sepExists_intro _ padSelf)
        exact Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
      sep_rw [hch]; sym_bind_regs rbe4
      have hexc : chainRecvKeyExcept F ch epoch idx = .error (.epochOutOfRange epoch) := by
        unfold chainRecvKeyExcept Chain.recvKey; simp [hne0, herr_idx, ChainResult.ofError, Bind.bind, Except.bind]
      exact reaches_exactAbiPost (Reaches.mono_pre (by sep_perm)
          (recv_err_oor_e4 (stackNeed := stackNeed) m hcode sretPtr epoch
            (ChainOwn m.Block selfPtr .full ch ∗ m.Heap physAvail slotsAvail)
            rb0 rbe4 hsp0 hsp_ge (by omega) hsret_bnd rfl rfl rfl (by by_recv_cs)))
        (fun _ => by
          dsimp only [chainRecvKeySpec]
          rw [hexc, show chainRecvKeyPhysCost ch epoch idx = 0 by simp [chainRecvKeyPhysCost, hne0, herr_idx],
            show chainRecvKeySlotsCost ch epoch idx = 0 by simp [chainRecvKeySlotsCost, hne0, herr_idx],
            Nat.sub_zero, Nat.sub_zero]; dsimp only; sep_perm))
  | ok epochIndex =>
    have hidx_lt : epochIndex < ch.links.length := by
      unfold Chain.epochIdx at hepoch_ok
      split at hepoch_ok
      · cases hepoch_ok
      · dsimp only at hepoch_ok; split at hepoch_ok
        · cases hepoch_ok
        · cases hepoch_ok; omega
    let targetLink := ch.links[epochIndex]'hidx_lt
    have hlink_ok : ch.links[epochIndex]? = some targetLink := List.getElem?_eq_getElem hidx_lt
    refine recv_key_40_to_9c hcode sretPtr selfPtr ch epoch idx epochIndex targetLink
      physAvail slotsAvail physAvail slotsAvail stackNeed rb0 rb _
      hsp0 hsp_ge hsret_bnd hne0 hepoch_ok hlink_ok hphys hslots hsp hx29 hx1 hx2 hx19 hx20 hcs ?_
    intro c rb9c hsret hself hch hep hidx heI hlk hp_eq hs_eq hrb0 hsp9 hx29_9 hx1_9 hx8_9 hx9_9
      hpst9 hx19_9 hx20_9 hx21_9 hx22_9 hcs9
    obtain ⟨hcmp_eq, _, hcmp_gt⟩ := ord_cmp_u32_flags idx targetLink.recv.ctr
    by_cases heq_ctr : idx = targetLink.recv.ctr
    · have hw9_0 : ordCmpWord targetLink.recv.ctr idx = 0#32 := hcmp_eq heq_ctr
      have hrb9c : rb9c = { rb9c with
          sp := spF, x9 := 0#64, x19 := sretPtr,
          pstate := Carbon.logicalPState (0#32 : BitVec 32) } := by
        cases rb9c; dsimp only [spF] at *; rw [hw9_0] at hx9_9 hpst9
        simp [hsp9, hx9_9, hx19_9, hpst9]
      dsimp only [RecvLinkPreAt]
      conv in regsOwn rb9c => rw [hrb9c]
      sym_steps to 0x388
      have hpack0 := repack_chainOwn_from_recv c c.targetLink.recv.prev c.hprev_le
      rw [chain_set_self_eq c.hlink_ok] at hpack0; sep_rw [hpack0]
      have hexc_eq : chainRecvKeyExcept F ch epoch idx = .error (.keyAlreadyRequested idx) := by
        subst heq_ctr; unfold chainRecvKeyExcept Chain.recvKey ChainEpochDirection.key
        simp [hne0, hepoch_ok, hlink_ok, ChainResult.ofError, Bind.bind, Except.bind]
      have hcostP : chainRecvKeyPhysCost ch epoch idx = 0 := by
        subst heq_ctr; simp [chainRecvKeyPhysCost, hne0, hepoch_ok, hlink_ok]
      have hcostS : chainRecvKeySlotsCost ch epoch idx = 0 := by
        subst heq_ctr; simp [chainRecvKeySlotsCost, hne0, hepoch_ok, hlink_ok]
      sym_bind_regs rb388
      exact reaches_exactAbiPost
        (Reaches.mono_pre (by dsimp only [spF, stackNeed]; rw [hsret, hself, hch, hrb0]; sep_cancel)
          (recv_err_u32_388 (stackNeed := stackNeed) m hcode sretPtr (.keyAlreadyRequested idx) 11#8 idx
            (ChainOwn m.Block selfPtr .full ch ∗ m.Heap physAvail slotsAvail)
            rb0 rb388 hsp0 hsp_ge (by omega) hsret_bnd (Or.inr ⟨rfl, rfl⟩)
            (by dsimp only [rb388, spF]) (by dsimp only [rb388, spF]; rfl)
            (by dsimp only [rb388, spF]) (by dsimp only [rb388]; exact hx20_9)
            (by by_recv_cs)))
        (fun _ => by dsimp only [chainRecvKeySpec]; rw [hexc_eq, hcostP, hcostS, Nat.sub_zero, Nat.sub_zero]; dsimp only; sep_perm)
    · by_cases hlt_ctr : idx < targetLink.recv.ctr
      · have hw9_ff : ordCmpWord targetLink.recv.ctr idx = 0xff#32 := by
          unfold ordCmpWord
          have hle_f : decide (targetLink.recv.ctr ≤ idx) = false := by
            rw [decide_eq_false_iff_not, BitVec.le_def]; rw [BitVec.lt_def] at hlt_ctr; omega
          rw [hle_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        have hrb9c : rb9c = { rb9c with
            x1 := selfPtr, x9 := BitVec.zeroExtend 64 (0xff#32 : BitVec 32),
            pstate := Carbon.logicalPState (0xff#32 : BitVec 32) } := by
          cases rb9c; dsimp only at *; rw [hw9_ff] at hx9_9 hpst9; simp [hx1_9, hx9_9, hpst9]
        dsimp only [RecvLinkPreAt, RecvChainRest]; rw [hself, hch]
        conv in regsOwn rb9c => rw [hrb9c]
        sym_steps to 0x114; sym_bind_regs rb114
        have hlt_call := recv_key_idx_lt_114 hc c rb114 (by rw [hidx, hlk]; exact hlt_ctr)
          (by rw [hch, hep, hidx]; exact hvalid.1)
          (by rw [hrb0]; exact hsp9) (by rw [hrb0]; exact hx29_9)
          (by rw [hlk]; exact hx8_9) (by dsimp only [rb114]; rw [hch]; exact tr32_ze64 _)
          (by rw [hsret]; exact hx19_9) (by rw [hidx]; exact hx20_9)
          hx22_9 (by rw [hrb0]; exact hcs9)
        rw [hsret, hself, hch, hep, hidx, hp_eq, hs_eq, hrb0] at hlt_call
        exact Reaches.mono_pre (by dsimp only [RecvLinkPre, RecvLinkPreAt, RecvChainRest, spF, stackNeed]; rw [hsret, hself, hch, hlk, hp_eq, hs_eq, hrb0]; sep_cancel) hlt_call
      · have hgt_ctr : targetLink.recv.ctr < idx := by
          rw [BitVec.lt_def] at hlt_ctr ⊢
          have hne : idx.toNat ≠ targetLink.recv.ctr.toNat :=
            fun h => heq_ctr (BitVec.eq_of_toNat_eq h)
          omega
        have hw9_1 : ordCmpWord targetLink.recv.ctr idx = 1#32 := hcmp_gt hgt_ctr
        have hrb9c : rb9c = { rb9c with
            x1 := selfPtr, x9 := BitVec.zeroExtend 64 (1#32 : BitVec 32),
            pstate := Carbon.logicalPState (1#32 : BitVec 32) } := by
          cases rb9c; dsimp only at *; rw [hw9_1] at hx9_9 hpst9; simp [hx1_9, hx9_9, hpst9]
        dsimp only [RecvLinkPreAt, RecvChainRest]; rw [hself, hch]
        conv in regsOwn rb9c => rw [hrb9c]
        sym_steps to 0xac; sym_bind_regs rbac
        have hgt_call := recv_key_idx_gt_ac hc c rbac (by rw [hidx, hlk]; exact hgt_ctr)
          (by rw [hch, hep, hidx]; exact hvalid)
          (by rw [hrb0]; exact hsp9) (by rw [hrb0]; exact hx29_9)
          hself.symm (by rw [hlk]; exact hx8_9)
          (by dsimp only [rbac]; rw [hch]; exact tr32_ze64 _) (by rw [hsret]; exact hx19_9)
          (by rw [hidx]; exact hx20_9) hx21_9 hx22_9 (by rw [hrb0]; exact hcs9)
        rw [hsret, hself, hch, hep, hidx, hp_eq, hs_eq, hrb0] at hgt_call
        exact Reaches.mono_pre (by dsimp only [RecvLinkPre, RecvLinkPreAt, RecvChainRest, spF, stackNeed]; rw [hsret, hself, hch, hlk, hp_eq, hs_eq, hrb0]; sep_cancel) hgt_call

/-- Verified `AbiCallOk` contract for `chainRecvKeyAtom` (`Chain::recv_key`). -/
theorem chain_recv_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hc : RecvCallees ctx F m cs hs as_ rs fs :=
    ⟨hpl, hctx, hcode, hro_cst32, hro_cst16_100, hconcat, hhkdf, hshim, halloc, hrealloc, hdealloc⟩
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainRecvKeySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hvalid, hphys, hslots⟩
  by_cases he0 : (epoch == 0#64 && idx == 0#32) = true
  · subst hx0 hx1 hx2; sym_stack_alloc 128; let spF := rb0.sp - 128#64
    sym_steps to 0x24
    have hor_idx : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) = BitVec.zeroExtend 64 idx := by simp
    conv in regsOwn _ => simp (config := { failIfUnchanged := false }) only [hx3_tr, hor_idx]
    have hpack_cs : (ptsTo (spF + 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x40#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢ CalleeSavedSlotsRecv128 rb0 := by
      unfold CalleeSavedSlotsRecv128; dsimp only; sep_perm
    dsimp only [spF] at hpack_cs; sep_rw [hpack_cs]
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he0; rcases he0 with ⟨he_z, hi_z⟩; subst hi_z
    conv in regsOwn _ => rw [he_z]
    have hsret_seg := ptsToUninit_eq_segments [8, 8, 16] rb0.x0 (by decide)
    dsimp only [listNatSum, UninitSegments] at hsret_seg; simp only [BitVec.add_assoc] at hsret_seg
    sep_rw [Entails.of_eq (show ptsToUninit rb0.x0 0x20 = _ from hsret_seg)]
    sym_steps to 0xf8; sep_rw [pack_recvKey_ok_empty m.Block rb0.x0 hsret_bnd]; sym_bind_regs rbf8
    exact reaches_exactAbiPost (spec := chainRecvKeySpec F m.Heap m.Block rb0.x0 rb0.x1 ch rb0.x2 0#32
        physAvail slotsAvail cs hs as_ rs fs)
      (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (recv_epilogue_f8 (stackNeed := 304 + cs + hs + as_ + rs + fs)
          hcode _ rb0 rbf8 hsp0 (by omega) (by omega) rfl (Carbon.CalleeSavedPreserved.refl rb0)))
      (fun _ => by
        dsimp only [chainRecvKeySpec]
        rw [show chainRecvKeyExcept F ch rb0.x2 0#32 = .ok (ch, []) by rw [he_z]; rfl,
          show chainRecvKeyPhysCost ch rb0.x2 0#32 = 0 by rw [he_z]; rfl,
          show chainRecvKeySlotsCost ch rb0.x2 0#32 = 0 by rw [he_z]; rfl, Nat.sub_zero, Nat.sub_zero]
        dsimp only; sep_perm)
  · have hne0 : (epoch == 0#64 && idx == 0#32) = false := Bool.eq_false_iff.mpr he0
    exact recv_prologue_to_40_ne0 hcode sretPtr selfPtr epoch idx (304 + cs + hs + as_ + rs + fs) _ rb0 _
      hsp0 (by omega) hx0 hx1 hx2 hx3_tr hne0 fun rb40 hsp128 hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40 =>
      recv_key_at_40 hc sretPtr selfPtr ch epoch idx physAvail slotsAvail rb0 rb40
        hsp0 hsp128 hsret_bnd hne0 hvalid hphys hslots
        hsp40 hx29_40 hx1_40 hx2_40 hx19_40 hx20_40 hcs40

end RecvKeyBranches

end LibsignalBinary.Proofs.Spqr.ChainRecvKey
