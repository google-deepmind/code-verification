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
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.CarbonHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::send_key` (`LibsignalBinary.Proofs.Spqr.ChainSend`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_send_key_sym_ok` for
`spqrChainSendKeySym` (`Chain::send_key(&mut self @ x0, epoch @ x1, sret @ x8)`), connected
directly to `CryptoVerification.LibsignalSpqrV1.Chain.sendKey` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainSend

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Error ChainEpochDirection ChainEpoch Chain ChainResult
  EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainSendKeySym SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn
  VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainSendKeyAtom hkdfToSliceAtom sliceConcatAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx
  hkdfToSliceCallSpec sliceConcat2CallSpec SendKeyResultOwn
  VecDequeChainEpochWithCapOwn vecDequeChainEpochOwn_eq_exists_cap
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
  decide_ofNat64_lt_iff decide_ofNat64_le_iff
)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (SimdPreserved)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  VecTail spqrByteVec_body_eq csel_slotIdx_madd
)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (
  ChainSendKeyValid chainSendKeyExcept chainSendKeyPhysCost chainSendKeySlotsCost
  chainSendKeySpec sendKey_target_link_eq mvn_add_epochIdx
  pack_sendKey_err_decreased pack_sendKey_err_oor split_bytes32_as_u128x2 pack_sendKey_ok
  VecDequeAt vecDequeWithCap_eq_exists_at pack_vecDequeOwn_of_at vecDequeAt_focus_nth
)
open LibsignalBinary.Proofs.Spqr.ChainSendLoop (
  sendkey_pop_loop sendkey_clear_link0
)

private abbrev exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) :
    SepProp :=
  ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
      Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

private abbrev SendKeyStackSlots (rb0 : Carbon.MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 208#64 + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 208#64 + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 208#64 + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 208#64 + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 208#64 + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 208#64 + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private abbrev ChainTailFields (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ch : Chain) (padSelf : List (BitVec 8)) : SepProp :=
  SpqrByteVecOwn block (selfPtr + 0x20#64) .full ch.nextRoot ∗
  ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
  ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
  ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
  ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (selfPtr + 0x54#64) .full padSelf

/-! ## 1. Error Envelope Split & Shared `epochOutOfRange` Tail (`0x138 .. 0x214`) -/

private theorem reaches_split_sret_err {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (sretPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hP : P ⊢ ptsToUninit sretPtr 0x28 ∗ R)
    (hk : Reaches onExit pc
      ((ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
        ptsToUninit (sretPtr + 9#64) 7 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsToUninit (sretPtr + 0x18#64) 8 ∗ ptsToUninit (sretPtr + 0x20#64) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  have hs := ptsToUninit_eq_segments [8, 1, 7, 8, 8, 8] sretPtr (by decide)
  dsimp only [listNatSum, UninitSegments] at hs
  simp only [BitVec.add_assoc] at hs
  exact Reaches.mono_pre (Entails.trans hP (by rw [show (0x28 : Nat) = 40 from rfl, hs]; sep_perm)) hk

private theorem sp208_toNat {sp : BitVec 64} (h : 208 ≤ sp.toNat) :
    (sp - 208#64).toNat = sp.toNat - 208 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 208 ≤ sp.toNat; omega)]; rfl

private theorem sendkey_err_oor_138 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (padSelf : List (BitVec 8))
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat)
    (rb0 rb : Carbon.MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4) (hge_send : ¬ epoch < ch.sendEpoch)
    (herr_idx : ch.epochIdx epoch = .error (.epochOutOfRange epoch))
    (hsp_rb : rb.sp = rb0.sp - 208#64) (hx1_rb : rb.x1 = epoch) (hx19_rb : rb.x19 = sretPtr)
    (hsimd : SimdPreserved rb0 rb) :
    let stackNeed := 384 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed
    Reaches onExit (pl.atomAddr chainSendKeyAtom.id + 0x138#64)
      (ctx ∗ regsOwn rb ∗ Carbon.StackBelow (rb0.sp - 208#64) (stackNeed - 208) ∗
        ptsToUninit (rb0.sp - 208#64) 112 ∗ SendKeyStackSlots rb0 ∗
        VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
        ChainTailFields m.Block selfPtr ch padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail)
      (exactAbiPost rb0 (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch
          physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed)) := by
  intro stackNeed
  have _hsimd_cs : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd } := hsimd
  have hrb : rb = { rb with sp := rb0.sp - 208#64, x1 := epoch, x19 := sretPtr } := by
    cases rb; dsimp only at *; simp only [hsp_rb, hx1_rb, hx19_rb]
  conv in regsOwn rb => rw [hrb]
  dsimp only [SendKeyStackSlots, ChainTailFields]
  refine reaches_split_sret_err sretPtr (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x214; sym_stack_free
  refine reaches_materialize_uninit (sretPtr + 9#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hp7 => ?_
  refine reaches_materialize_uninit (sretPtr + 0x18#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hp8 => ?_
  refine reaches_materialize_uninit (sretPtr + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 ht8 => ?_
  sep_rw [pack_sendKey_err_oor m.Block sretPtr epoch pad7 pad8 tail8 hsret_bnd hp7 hp8 ht8]
  have hsend_err : ch.sendKey (spqrHkdfWith F) epoch = .error (.err (.epochOutOfRange epoch)) := by
    unfold Chain.sendKey; simp [hge_send, herr_idx, ChainResult.ofError, Bind.bind, Except.bind]
  have hexc_err : chainSendKeyExcept F ch epoch = .error (.epochOutOfRange epoch) := by
    unfold chainSendKeyExcept; rw [hsend_err]
  unfold exactAbiPost; dsimp only [chainSendKeySpec]
  rw [hexc_err, show chainSendKeyPhysCost ch epoch = 0 by simp [chainSendKeyPhysCost, hge_send, herr_idx],
    show chainSendKeySlotsCost ch epoch = 0 by simp [chainSendKeySlotsCost, hge_send, herr_idx],
    Nat.sub_zero, Nat.sub_zero]
  sym_pack_post unfold [ChainOwn] [padSelf]

/-! ## 2. Shared Key-Derivation Continuation (`0x17c .. 0x214`) -/

section SendKeyDeriveProof
attribute [local irreducible] spqrHkdfWith

private theorem spqrHkdfWith_salt0_eq (F : ShaState → List (BitVec 8) → ShaState)
    (ikm info : List (BitVec 8)) (len : Nat) :
    spqrHkdfWith F [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
      0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
      0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ikm info len =
    spqrHkdfWith F (List.replicate 32 0#8) ikm info len :=
  congrArg (fun s => spqrHkdfWith F s ikm info len) rfl

set_option maxHeartbeats 1600000 in
private theorem sendkey_derive_17c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa,
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ pa sa dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr salt ikm info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ ptr req pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (selfPtr sretPtr bufPtr : BitVec 64) (cap head epochIndex : Nat)
    (ch self1 : Chain) (targetLink : ChainEpoch) (epoch : BitVec 64) (padSelf : List (BitVec 8))
    (physAvail slotsAvail : Nat) (rb0 rb : Carbon.MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 208 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4) (hge_send : ¬ epoch < ch.sendEpoch)
    (hidx_ok : ∃ idx0, ch.epochIdx epoch = .ok idx0) (hepochIdx_lt : epochIndex < self1.links.length)
    (hget_target : self1.links[epochIndex]? = some targetLink)
    (hnext_len : targetLink.send.next.length = 32) (hctr_ne : targetLink.send.ctr ≠ 0xffffffff#32)
    (hsendKey_bridge : ∀ (send' : ChainEpochDirection) (out : BitVec 32 × List (BitVec 8)),
      targetLink.send.nextKey (spqrHkdfWith F) = .ok (send', out) →
      ch.sendKey (spqrHkdfWith F) epoch =
        .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, out))
    (hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ physAvail)
    (hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ slotsAvail)
    (hsp_rb : rb.sp = rb0.sp - 208#64) (hx19_rb : rb.x19 = sretPtr) (hx20_rb : rb.x20 = selfPtr)
    (hx27_rb : rb.x27 = BitVec.ofNat 64 self1.links.length) (hx28_rb : rb.x28 = BitVec.ofNat 64 epochIndex)
    (hx29_rb : rb.x29 = rb0.sp - 208#64 + 0x70#64) (hsimd : SimdPreserved rb0 rb) :
    let stackNeed := 384 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed
    Reaches onExit (pl.atomAddr chainSendKeyAtom.id + 0x17c#64)
      (ctx ∗ regsOwn rb ∗ Carbon.StackBelow (rb0.sp - 208#64) (stackNeed - 208) ∗
        ptsToUninit (rb0.sp - 208#64) 112 ∗ SendKeyStackSlots rb0 ∗
        VecDequeAt m.Block selfPtr bufPtr cap head self1.links ∗
        ChainTailFields m.Block selfPtr self1 padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail)
      (exactAbiPost rb0 (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch
          physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed)) := by
  intro stackNeed
  have _hsimd_cs : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd } := hsimd
  have hven_nki := hpl.ven_send_nki; have hven_sh := hpl.ven_send_shim; have hven_al := hpl.ven_send_alloc
  let spF := rb0.sp - 208#64
  have hsp0_lt := rb0.sp.isLt; have hspF_toNat : spF.toNat = rb0.sp.toNat - 208 := sp208_toNat hsp_bnd
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd112 : spF.toNat + 112 ≤ 2 ^ 64 := by omega
  sym_open_inv [VecDequeAt] as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hepochIdx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hepochIdx_lt hlen_le
  obtain ⟨helem_lt, Rfocus, hex_focus, hrep_focus⟩ :=
    vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex self1.links
      hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hget_target
  sep_rw [hex_focus]
  let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
  have helem_bnd : elemPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
  dsimp only [ChainEpochOwn]
  conv in ChainEpochDirOwn _ elemPtr _ _ => unfold ChainEpochDirOwn
  conv in SpqrByteVecOwn _ elemPtr _ _ => unfold SpqrByteVecOwn
  sym_open_inv as ⟨padS, capN, bufN, _, hdirS_bnd, hpadS, hvecN_bnd, hcN_le, hcN_lt, hbN_ne, hbN_bnd⟩
  rw [spqrByteVec_body_eq m.Block hcN_le]
  have hsp_split := ptsToUninit_eq_segments [32, 32, 12, 36] spF (by decide)
  dsimp only [listNatSum, UninitSegments] at hsp_split; simp only [BitVec.add_assoc] at hsp_split
  sep_rw [Entails.of_eq hsp_split]
  have hrb : rb = { rb with
      sp := spF, x19 := sretPtr, x20 := selfPtr,
      x27 := BitVec.ofNat 64 self1.links.length, x28 := BitVec.ofNat 64 epochIndex, x29 := spF + 0x70#64 } := by
    cases rb; dsimp only at *; simp only [hsp_rb, hx19_rb, hx20_rb, hx27_rb, hx28_rb, hx29_rb, spF]
  conv in regsOwn rb => rw [hrb]
  have hbhs_false : decide (BitVec.ofNat 64 self1.links.length ≤ BitVec.ofNat 64 epochIndex) = false := by
    rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
  obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hepochIdx_lt_cap hcap_lt63
  refine reaches_join_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_join_ptsTo (elemPtr + 8#64) (leBytes64 bufN) (leBytes64 (BitVec.ofNat 64 targetLink.send.next.length)) (by simp)
    (by rw [show elemPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufN).length = elemPtr + 16#64 from addr_add_nat_add elemPtr 8 8]
        sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x1a8
  have hx8_elem :
      bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
          (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) = true then 0#64 else BitVec.ofNat 64 cap)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = elemPtr := by
    change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
    rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by intro b x y; cases b <;> rfl]
    exact hcsel_madd
  conv in regsOwn _ => rw [hx8_elem, show spF + 0x70#64 - 0x24#64 = spF + 0x4c#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  sym_steps to 0x1b0
  conv in regsOwn _ => rw [hnext_len, show BitVec.ofNat 64 32 = 32#64 from rfl]; dsimp only [spF]
  have houtPair_bnd : (spF + 0x4c#64).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 76) (n2 := 36) hspF_bnd112
  have hctr_bnd : (elemPtr + 0x30#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 48) (n2 := 4) (by omega)
  have hbufN32_bnd : bufN.toNat + 32 ≤ 2 ^ 64 := by omega
  sym_call (next_key_internal_atom_ok F m (spF + 0x4c#64) bufN (elemPtr + 0x30#64)
    targetLink.send.next targetLink.send.ctr physAvail slotsAvail concatStackNeed hkdfStackNeed freeStackNeed hpl hctx hro_cst32 hconcat hhkdf hdealloc)
  sym_open_inv as ⟨hnki_eq, hnext'_len, houtKey_len⟩
  rw [spqrHkdfWith_salt0_eq] at hnki_eq hnext'_len houtKey_len ⊢
  generalize (spqrHkdfWith F (List.replicate 32 0#8) targetLink.send.next
    (CryptoGames.HMAC.toBEBytes 4 (targetLink.send.ctr + 1#32) ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64) = genr8r
    at hnki_eq hnext'_len houtKey_len ⊢
  refine reaches_split_ptsTo (selfPtr + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show selfPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = selfPtr + 0x10#64 from addr_add_nat_add selfPtr 8 8]
  refine reaches_split_ptsTo (elemPtr + 8#64) (leBytes64 bufN) (leBytes64 (BitVec.ofNat 64 targetLink.send.next.length)) (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show elemPtr + 8#64 + BitVec.ofNat 64 (leBytes64 bufN).length = elemPtr + 16#64 from addr_add_nat_add elemPtr 8 8]
  let ctr' := targetLink.send.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
  let send' : ChainEpochDirection := { targetLink.send with next := next', ctr := ctr' }
  have hpack_ce :
      (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 bufN) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 targetLink.send.next.length)) ∗
        ptsTo bufN .full next' ∗ VecTail m.Block capN bufN targetLink.send.next.length ∗
        SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗
        ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗ ptsTo (elemPtr + 0x34#64) .full padS ∗
        ChainEpochDirOwn m.Block (elemPtr + 0x38#64) .full targetLink.recv) ⊢
      ChainEpochOwn m.Block elemPtr .full { targetLink with send := send' } := by
    have hnext'_le : next'.length ≤ capN := by rw [hnext'_len]; omega
    rw [hnext_len]
    have hnext_pack : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 bufN) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 32)) ∗ ptsTo bufN .full next' ∗ VecTail m.Block capN bufN 32) ⊢
        SpqrByteVecOwn m.Block elemPtr .full next' := by
      unfold SpqrByteVecOwn; apply Entails.trans _ (Carbon.sepExists_intro _ capN); apply Entails.trans _ (Carbon.sepExists_intro _ bufN)
      refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left ⟨hvecN_bnd, hnext'_le, hcN_lt, hbN_ne, hbN_bnd⟩ Entails.rfl)
      rw [spqrByteVec_body_eq m.Block hnext'_le, hnext'_len]; dsimp only [ptsToU64]; sep_perm
    have hdir :
        ((ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 bufN) ∗
          ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 32)) ∗ ptsTo bufN .full next' ∗ VecTail m.Block capN bufN 32) ∗
          (SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗
           ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗ ptsTo (elemPtr + 0x34#64) .full padS)) ⊢
        ChainEpochDirOwn m.Block elemPtr .full send' := by
      unfold ChainEpochDirOwn; dsimp only [send']; apply Entails.trans _ (Carbon.sepExists_intro _ padS)
      refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left ⟨hdirS_bnd, hpadS⟩ Entails.rfl)
      exact Entails.trans (Carbon.sepConj_mono_left _ hnext_pack) (by sep_perm)
    unfold ChainEpochOwn; dsimp only; refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left helem_bnd Entails.rfl)
    exact Entails.trans (by sep_perm) (Carbon.sepConj_mono_left _ hdir)
  conv in ptsTo (selfPtr + 8#64) .full (leBytes64 bufPtr) => change ptsToU64 (selfPtr + 8#64) .full bufPtr
  conv in ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 head)) => change ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head)
  sep_rw [hpack_ce]; sep_rw [hrep_focus { targetLink with send := send' }]
  sep_rw [pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head (self1.links.set epochIndex { targetLink with send := send' })]
  have houtKey_split := split_bytes32_as_u128x2 houtKey_len
  conv in ptsTo (spF + 0x50#64) .full _ => rw [houtKey_split]
  dsimp only [spF]; sym_steps to 0x1c0; sym_call hshim; sym_steps to 0x1cc
  sym_call (halloc (physAvail - mallocPhysCost 35) (slotsAvail - mallocSlotsCost 35))
  sym_bind_regs rb_out; let outBufPtr := rb_out.x0
  sym_open_inv as ⟨houtBuf_ne, _, _, houtBuf_bnd⟩
  have hcbz_out := beq_false_of_ne houtBuf_ne
  have hreq32 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  rw [hreq32] at houtBuf_bnd ⊢
  have hsret_sp := ptsToUninit_eq_segments [8, 4, 4, 16, 8] sretPtr (by decide)
  dsimp only [listNatSum, UninitSegments] at hsret_sp; simp only [BitVec.add_assoc] at hsret_sp
  sep_rw [Entails.of_eq (show ptsToUninit sretPtr 0x28 = _ from hsret_sp)]
  sym_steps to 0x1f8
  conv in ptsTo rb_out.x0 .full _ => rw [← houtKey_split]
  refine reaches_forget_ptsTo (rb0.sp - 208#64 + 0x20#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.sp - 208#64 + 0x4c#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.sp - 208#64 + 0x50#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  have hsp_mg := ptsToUninit_eq_segments [32, 32, 12, 4, 32] (rb0.sp - 208#64) (by decide)
  dsimp only [listNatSum, UninitSegments] at hsp_mg; simp only [BitVec.add_assoc] at hsp_mg
  sep_rw [Entails.of_eq hsp_mg.symm]
  dsimp only [SendKeyStackSlots]; sym_steps to 0x214; sym_stack_free
  refine reaches_materialize_uninit (sretPtr + 0x0c#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hp4 => ?_
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  sep_rw [pack_sendKey_ok m.Block sretPtr outBufPtr ctr' outKey pad4 hsret_bnd hp4 houtKey_len houtBuf_ne houtBuf_bnd]
  have hsend_ok := hsendKey_bridge send' (ctr', outKey) (by unfold ChainEpochDirection.nextKey; rw [hnki_eq]; rfl)
  have hexc_ok : chainSendKeyExcept F ch epoch =
      .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, (ctr', outKey)) := by
    unfold chainSendKeyExcept; rw [hsend_ok]
  obtain ⟨idx0, hidx0⟩ := hidx_ok
  unfold exactAbiPost; dsimp only [chainSendKeySpec]
  rw [hexc_ok,
    show chainSendKeyPhysCost ch epoch = mallocPhysCost 35 + mallocPhysCost 32 by simp [chainSendKeyPhysCost, hge_send, hidx0],
    show chainSendKeySlotsCost ch epoch = mallocSlotsCost 35 + mallocSlotsCost 32 by simp [chainSendKeySlotsCost, hge_send, hidx0],
    Nat.sub_sub, Nat.sub_sub]
  dsimp only
  have hch_pack : (VecDequeChainEpochOwn m.Block selfPtr .full (self1.links.set epochIndex { targetLink with send := send' }) ∗
      ChainTailFields m.Block selfPtr self1 padSelf) ⊢
      ChainOwn m.Block selfPtr .full ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }) := by
    unfold ChainOwn; apply Entails.trans _ (Carbon.sepExists_intro _ padSelf)
    refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left ⟨hself_bnd, hpadSelf⟩ Entails.rfl)
    dsimp only [ChainTailFields]; sep_perm
  sep_rw [hch_pack]
  refine Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
    Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _
      (Carbon.pure_sepConj_intro_left hsend_ok Entails.rfl))))) ?_
  sym_ret

end SendKeyDeriveProof

/-! ## 3. Exported `spqrChainSendKeySym` Contract (`chain_send_key_sym_ok`) -/

set_option maxHeartbeats 1200000 in
/-- Verified `AbiCallOk` contract for `spqrChainSendKeySym` (`Chain::send_key`). -/
theorem chain_send_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64)
    (physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hconcat : ∀ (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
        (bs0 bs1 : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
        (sliceConcat2CallSpec m.Heap m.Block dq0 dq1 outVecPtr slicesPtr p0 p1
          bs0 bs1 pa sa concatStackNeed))
    (hhkdf : ∀ (pa sa : Nat) (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch
        physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_send_key]
  have hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainSendKeySpec]
  sym_open_inv as ⟨hx0, hx1, hx8, hsret_bnd, hvalid, hphys, hslots⟩
  sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
  subst hx0 hx1 hx8
  sym_stack_alloc 208
  have hsp_bnd : 208 ≤ rb0.sp.toNat := by omega
  let spF := rb0.sp - 208#64
  have hsp0_lt := rb0.sp.isLt; have hspF_toNat : spF.toNat = rb0.sp.toNat - 208 := sp208_toNat hsp_bnd
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd32 : spF.toNat + 32 ≤ 2 ^ 64 := by omega
  by_cases hlt_send : rb0.x1 < ch.sendEpoch
  · have hbhs : decide (ch.sendEpoch ≤ rb0.x1) = false := by rw [decide_eq_false_iff_not]; bv_omega
    refine reaches_split_sret_err rb0.x8 (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x214; sym_stack_free
    refine reaches_materialize_uninit (rb0.x8 + 9#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hp7 => ?_
    refine reaches_materialize_uninit (rb0.x8 + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun tail8 ht8 => ?_
    sep_rw [pack_sendKey_err_decreased m.Block rb0.x8 ch.sendEpoch rb0.x1 pad7 tail8 hsret_bnd hp7 ht8]
    have hsend_err : ch.sendKey (spqrHkdfWith F) rb0.x1 = .error (.err (.sendKeyEpochDecreased ch.sendEpoch rb0.x1)) := by
      unfold Chain.sendKey; simp [hlt_send]
    have hexc_err : chainSendKeyExcept F ch rb0.x1 = .error (.sendKeyEpochDecreased ch.sendEpoch rb0.x1) := by
      unfold chainSendKeyExcept; rw [hsend_err]
    rw [hexc_err, show chainSendKeyPhysCost ch rb0.x1 = 0 by simp [chainSendKeyPhysCost, hlt_send],
      show chainSendKeySlotsCost ch rb0.x1 = 0 by simp [chainSendKeySlotsCost, hlt_send], Nat.sub_zero, Nat.sub_zero]
    sym_pack_post unfold [ChainOwn] [padSelf]
  · have hbhs : decide (ch.sendEpoch ≤ rb0.x1) = true := by rw [decide_eq_true_iff]; bv_omega
    by_cases hgt_cur : ch.currentEpoch < rb0.x1
    · have hblo : decide (ch.currentEpoch < rb0.x1) = true := decide_eq_true hgt_cur
      have herr_idx : ch.epochIdx rb0.x1 = .error (.epochOutOfRange rb0.x1) := by
        unfold Chain.epochIdx; simp [show rb0.x1 > ch.currentEpoch from hgt_cur]
      sym_steps to 0x138; sym_bind_regs rb138
      exact Reaches.mono_pre (by dsimp only [SendKeyStackSlots, ChainTailFields]; simp only [BitVec.add_assoc]; sep_perm)
        (sendkey_err_oor_138 F m hcode rb0.x0 rb0.x8 ch rb0.x1 padSelf
          physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
          rb0 rb138 hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hlt_send herr_idx rfl rfl rfl (by by_cs_preserved))
    · have hblo : decide (ch.currentEpoch < rb0.x1) = false := decide_eq_false hgt_cur
      have hle_cur : rb0.x1 ≤ ch.currentEpoch := by bv_omega
      simp only [vecDequeChainEpochOwn_eq_exists_cap, vecDequeWithCap_eq_exists_at]
      sym_open_inv [VecDequeAt] as ⟨cap, head, bufPtr, hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
      let back := (ch.currentEpoch - rb0.x1).toNat
      by_cases hback_ge : ch.links.length ≤ back
      · have hbhs60 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - rb0.x1) = true := by
          rw [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hback_ge
        have herr_idx : ch.epochIdx rb0.x1 = .error (.epochOutOfRange rb0.x1) := by
          unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; dsimp only [back] at hback_ge
          simp only [hgt_cur, hback_ge, ↓reduceIte]
        sym_steps to 0x138
        sep_rw [Entails.trans (Carbon.pure_sepConj_intro_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
          (Entails.rfl : _ ⊢ _)) (pack_vecDequeOwn_of_at m.Block rb0.x0 bufPtr cap head ch.links)]
        sym_bind_regs rb138
        exact Reaches.mono_pre (by dsimp only [SendKeyStackSlots, ChainTailFields]; simp only [BitVec.add_assoc]; sep_perm)
          (sendkey_err_oor_138 F m hcode rb0.x0 rb0.x8 ch rb0.x1 padSelf
            physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
            rb0 rb138 hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hlt_send herr_idx rfl rfl rfl (by by_cs_preserved))
      · have hback_lt : back < ch.links.length := Nat.lt_of_not_ge hback_ge
        have hbhs60 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - rb0.x1) = false := by
          rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hback_ge
        let idx0 := ch.links.length - 1 - back
        have hidx0_lt : idx0 < ch.links.length := by omega
        have hidx0_ok : ch.epochIdx rb0.x1 = .ok idx0 := by
          unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; dsimp only [back, idx0] at hback_ge ⊢
          simp only [hgt_cur, hback_ge, ↓reduceIte]
        have hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ physAvail := by
          simpa [chainSendKeyPhysCost, hlt_send, hidx0_ok] using ‹chainSendKeyPhysCost ch rb0.x1 ≤ physAvail›
        have hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ slotsAvail := by
          simpa [chainSendKeySlotsCost, hlt_send, hidx0_ok] using ‹chainSendKeySlotsCost ch rb0.x1 ≤ slotsAvail›
        let targetLink := ch.links[idx0]'hidx0_lt
        have hget0 : ch.links[idx0]? = some targetLink := List.getElem?_eq_getElem hidx0_lt
        obtain ⟨hnext_len, hctr_ne⟩ := hvalid idx0 targetLink hidx0_ok hget0
        have hpack_at0 : _ ⊢ VecDequeAt m.Block rb0.x0 bufPtr cap head ch.links :=
          Carbon.pure_sepConj_intro_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl
        sym_steps to 0x70
        conv in regsOwn _ => rw [mvn_add_epochIdx hle_cur hback_lt (by omega)]
        by_cases heq_send : ch.sendEpoch = rb0.x1
        · have hbeq_send : (ch.sendEpoch == rb0.x1) = true := by simp [heq_send]
          have hne_send : (ch.sendEpoch != rb0.x1) = false := by simp [heq_send]
          sym_steps to 0x17c; sep_rw [hpack_at0]; sym_bind_regs rb17c
          refine Reaches.mono_pre (by dsimp only [SendKeyStackSlots, ChainTailFields]; simp only [BitVec.add_assoc]; sep_perm)
            (sendkey_derive_17c F m hpl hctx hcode hro_cst32 hconcat hhkdf hshim halloc hdealloc
              rb0.x0 rb0.x8 bufPtr cap head idx0 ch ch targetLink rb0.x1 padSelf physAvail slotsAvail
              rb0 rb17c hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hlt_send ⟨idx0, hidx0_ok⟩
              hidx0_lt hget0 hnext_len hctr_ne ?_ hphys hslots rfl rfl rfl rfl rfl rfl (by by_cs_preserved))
          intro send' out hnk; unfold Chain.sendKey
          simp [hlt_send, hidx0_ok, hne_send, hget0, hnk, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · have hbeq_send : (ch.sendEpoch == rb0.x1) = false := beq_false_of_ne heq_send
          have hne_send : (ch.sendEpoch != rb0.x1) = true := bne_iff_ne.mpr heq_send
          have hclear_derive : ∀ (head1 rem : Nat) (rb158 : Carbon.MachineRegs),
              1 ≤ idx0 → rem = idx0 - 1 → rb158.sp = spF → rb158.x19 = rb0.x8 → rb158.x20 = rb0.x0 →
              rb158.x27 = BitVec.ofNat 64 (ch.links.drop rem).length → rb158.x29 = spF + 0x70#64 → SimdPreserved rb0 rb158 →
              Reaches onExit (pl.atomAddr chainSendKeyAtom.id + 0x158#64)
                (ctx ∗ regsOwn rb158 ∗
                  Carbon.StackBelow spF (384 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed - 208) ∗
                  ptsToUninit spF 112 ∗ SendKeyStackSlots rb0 ∗ VecDequeAt m.Block rb0.x0 bufPtr cap head1 (ch.links.drop rem) ∗
                  ChainTailFields m.Block rb0.x0 { ch with sendEpoch := rb0.x1 } padSelf ∗
                  ptsToUninit rb0.x8 0x28 ∗ m.Heap physAvail slotsAvail)
                (exactAbiPost rb0 (chainSendKeySpec F m.Heap m.Block rb0.x0 rb0.x8 ch rb0.x1
                    physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed)) := by
            intro head1 rem rb158 hidx_ge1 hrem_eq hsp158 hx19_158 hx20_158 hx27_158 hx29_158 hsimd158
            let links1 := ch.links.drop rem
            have hlinks1_gt1 : 1 < links1.length := by dsimp only [links1]; rw [List.length_drop]; omega
            refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
              (sendkey_clear_link0 (onExit := onExit) m hcode spF rb0.x8 rb0.x0 bufPtr cap head1 links1 rb0 rb158
                hlinks1_gt1 hsp158 hx19_158 hx20_158 hx27_158 hx29_158 hsimd158) ?_
            sym_open_inv as ⟨rb17c, hsp17c, hx19_17c, hx20_17c, hx27_17c, hx28_17c, hx29_17c, hsimd17c⟩
            let self1 : Chain := { ch with sendEpoch := rb0.x1, links := Chain.clearSendNextPrefix 1 links1 }
            have hidx_sub : idx0 - rem = 1 := by omega
            have hget1 : self1.links[1]? = some targetLink := by
              have htgt := sendKey_target_link_eq (ch := ch) (epoch := rb0.x1) hidx0_lt
              simp only [hne_send, ↓reduceIte, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH] at htgt
              have hself1_get : (Chain.clearSendNextPrefix (idx0 - rem) links1)[idx0 - rem]? = ch.links[idx0]? := by
                simpa [hrem_eq, links1] using htgt.2
              rw [hidx_sub] at hself1_get; exact hself1_get.trans hget0
            refine Reaches.mono_pre (by dsimp only [spF, ChainTailFields, self1]; sep_perm)
              (sendkey_derive_17c F m hpl hctx hcode hro_cst32 hconcat hhkdf hshim halloc hdealloc
                rb0.x0 rb0.x8 bufPtr cap head1 1 ch self1 targetLink rb0.x1 padSelf physAvail slotsAvail
                rb0 rb17c hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hlt_send ⟨idx0, hidx0_ok⟩
                (by dsimp only [self1]; rw [ChainSendPure.length_clearSendNextPrefix]; omega)
                hget1 hnext_len hctr_ne ?_ hphys hslots hsp17c hx19_17c hx20_17c hx27_17c hx28_17c hx29_17c hsimd17c)
            intro send' out hnk; unfold Chain.sendKey
            simp only [hlt_send, ↓reduceIte, hidx0_ok, hne_send, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH,
              ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
            dsimp only [self1, links1] at hidx_sub hget1 ⊢; rw [← hrem_eq, hidx_sub, hget1]; dsimp only; rw [hnk]
          by_cases hidx_lt2 : idx0 < 2
          · have hblo7c : decide (BitVec.ofNat 64 idx0 < 2#64) = true := by
              rw [decide_ofNat64_lt_iff (by omega) (by decide), decide_eq_true_iff]; exact hidx_lt2
            dsimp only [idx0, back] at hblo7c; sym_steps to 0x14c
            by_cases hidx0_z : idx0 = 0
            · have hcbnz : (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) != 0#64) = false := by
                rw [show ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat = 0 from hidx0_z]; rfl
              sym_steps to 0x17c; sep_rw [hpack_at0]
              let self1 : Chain := { ch with sendEpoch := rb0.x1 }; sym_bind_regs rb17c
              refine Reaches.mono_pre (by dsimp only [SendKeyStackSlots, ChainTailFields, self1]; simp only [BitVec.add_assoc]; sep_perm)
                (sendkey_derive_17c F m hpl hctx hcode hro_cst32 hconcat hhkdf hshim halloc hdealloc
                  rb0.x0 rb0.x8 bufPtr cap head 0 ch self1 targetLink rb0.x1 padSelf physAvail slotsAvail
                  rb0 rb17c hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hlt_send ⟨idx0, hidx0_ok⟩
                  (by dsimp only [self1]; omega) (by dsimp only [self1]; simpa [hidx0_z] using hget0) hnext_len hctr_ne ?_
                  hphys hslots rfl rfl rfl rfl
                  (by dsimp only [rb17c]; rw [show ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat = 0 from hidx0_z])
                  rfl (by by_cs_preserved))
              intro send' out hnk; have hget_z : ch.links[0]? = some targetLink := by simpa [hidx0_z] using hget0
              unfold Chain.sendKey
              simp [hlt_send, hidx0_ok, hne_send, hidx0_z, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH,
                Chain.clearSendNextPrefix, hget_z, hnk, self1, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
            · have hcbnz : (BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat) != 0#64) = true := by
                rw [show ch.links.length - 1 - (ch.currentEpoch - rb0.x1).toNat = 1 by omega]; rfl
              sym_steps to 0x158; sep_rw [hpack_at0]; sym_bind_regs rb158
              exact Reaches.mono_pre (by dsimp only [spF, SendKeyStackSlots, ChainTailFields]; simp only [List.drop_zero, BitVec.add_assoc]; sep_perm)
                (hclear_derive head 0 rb158 (by omega) (by omega) rfl rfl rfl (by simp [rb158]) rfl (by by_cs_preserved))
          · have hblo7c : decide (BitVec.ofNat 64 idx0 < 2#64) = false := by
              rw [decide_ofNat64_lt_iff (by omega) (by decide), decide_eq_false_iff_not]; exact hidx_lt2
            dsimp only [idx0, back] at hblo7c; let rem := idx0 - 1
            have hsp_sp4 := ptsToUninit_eq_segments [8, 16, 8, 80] spF (by decide)
            dsimp only [listNatSum, UninitSegments] at hsp_sp4; simp only [BitVec.add_assoc] at hsp_sp4
            sep_rw [Entails.of_eq hsp_sp4]
            refine reaches_join_ptsTo rb0.x0 (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp)
              (by rw [show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
            dsimp only [spF]; sym_steps to 0xa4
            refine reaches_split_ptsTo rb0.x0 (leBytes64 (BitVec.ofNat 64 cap)) (leBytes64 bufPtr) (by simp) (by sep_frame; exact Entails.rfl) ?_
            rw [show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl]
            sep_rw [hpack_at0]; sym_bind_regs rbA4
            let sb := 384 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed - 208
            refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
              (sendkey_pop_loop (onExit := onExit) m physAvail slotsAvail freeStackNeed sb (by dsimp only [sb]; omega)
                hpl hcode hdealloc spF rb0.x8 rb0.x0 bufPtr cap rb0 hspF_al hspF_bnd32 rem ch.links head rbA4 (by omega) (by omega)
                rfl rfl rfl rfl rfl rfl (by dsimp only [rbA4, idx0, back, rem]; rw [show idx0 - 1 + 1 = idx0 by omega])
                rfl (by by_cs_preserved)) ?_
            sym_open_inv as ⟨head1, rb154, hsp154, hx19_154, hx20_154, hx27_154, hx28_154, hx29_154, hsimd154⟩
            have hcbz27 : (BitVec.ofNat 64 (ch.links.drop rem).length == 0#64) = false := by
              rw [Bool.eq_false_iff]; intro heq
              have hz := (ofNat64_eq_zero_iff (by rw [List.length_drop]; omega)).mp heq
              rw [List.length_drop] at hz; omega
            have hrb154 : rb154 = { rb154 with
                sp := spF, x19 := rb0.x8, x20 := rb0.x0,
                x27 := BitVec.ofNat 64 (ch.links.drop rem).length, x29 := spF + 0x70#64 } := by
              cases rb154; dsimp only at *; simp only [hsp154, hx19_154, hx20_154, hx27_154, hx29_154]
            conv in regsOwn rb154 => rw [hrb154]
            sym_steps to 0x158
            refine reaches_forget_ptsTo (spF + 8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
            sep_rw [Entails.of_eq hsp_sp4.symm]; sym_bind_regs rb158
            exact Reaches.mono_pre (by dsimp only [spF, sb, SendKeyStackSlots, ChainTailFields]; simp only [BitVec.add_assoc]; sep_perm)
              (hclear_derive head1 rem rb158 (by omega) rfl rfl rfl rfl rfl rfl (by by_cs_preserved))

end LibsignalBinary.Proofs.Spqr.ChainSend
