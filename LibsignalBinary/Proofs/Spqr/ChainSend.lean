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
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistory
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrChainSendKeyDecomp

/-!
# SPQR v1.6.0 `Chain::send_key` (`LibsignalBinary.Proofs.Spqr.ChainSend`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_send_key_sym_ok` for
`spqrChainSendKeySym` (`Chain::send_key(&mut self @ x0, epoch @ x1, sret @ x8)`) via
`ProofLib.VDec` (`GeneratedLean.VDec.SpqrChainSendKeyDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainSend

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Error ChainEpochDirection ChainEpoch Chain ChainResult EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainSendKeySym SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainSendKeyAtom nextKeyInternalAtom hkdfToSliceAtom sliceConcatAtom cst32Off0Atom SpqrChainPlacement
  SpqrChainCodeCtx hkdfToSliceCallSpec sliceConcat2CallSpec vecDequeChainEpochOwn_eq_exists_cap
  add_ofNat_bound addr_add_nat_add SendKeyResultOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec dealloc_no_refund_ok ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.KeyHistory (nextKeyInternalSpec next_key_internal_atom_ok)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (VecTail spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (
  ChainSendKeyValid chainSendKeyExcept chainSendKeyPhysCost chainSendKeySlotsCost chainSendKeySpec
  length_clearSendNextPrefix sendKey_target_link_eq mvn_add_epochIdx pack_sendKey_err_decreased
  pack_sendKey_err_oor split_bytes32_as_u128x2 pack_sendKey_ok VecDequeAt vecDequeWithCap_eq_exists_at
  pack_vecDequeOwn_of_at vecDequeAt_focus_nth vecDeque_pop_front
)
open GeneratedLean.VDec.SpqrChainSendKeyDecomp (
  spqrChainSendKeyMachCFG spqrChainSendKeyHints spqrChainSendKeyIR
  spqrChainSendKey_decompiled spqrChainSendKey_all64 spqrChainSendKey_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom abiCallSpec abiCallSpecSret
  abiCallPostSret liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx
)

private abbrev ChainTailFields (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ch : Chain) (padSelf : List (BitVec 8)) : SepProp :=
  SpqrByteVecOwn block (selfPtr + 0x20#64) .full ch.nextRoot ∗ ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
  ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗ ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗ ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (selfPtr + 0x54#64) .full padSelf

private abbrev sendKeyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (cs hs as_ fs : Nat) : CalleeEnv :=
  calleeEnvOfList pl spqrChainSendKeyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa as_),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa fs),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ outPtr nPtr cPtr nxt ctr pa sa,
      s = abiCallSpec 4 0 (nextKeyInternalSpec F m.Heap outPtr nPtr cPtr nxt ctr pa sa cs hs fs)]

private abbrev sendKeyTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (epoch : BitVec 64) (pa sa cs hs as_ fs : Nat) : List Val → SepProp :=
  abiCallPostSret (chainSendKeySpec F m.Heap m.Block selfPtr sretPtr ch epoch pa sa cs hs as_ fs)
    [.i64 sretPtr, .i64 selfPtr, .i64 epoch] 0

private theorem sub_c_true {x y : BitVec 64} (h : (AtomSep.subPState x y).c = true) : y ≤ x := by
  change ConditionHolds CondCode.CS (AtomSep.subPState x y) = true at h; rw [AtomSep.conditionHolds_CS_subPState, decide_eq_true_iff] at h; exact h

private theorem sub_c_false {x y : BitVec 64} (h : (AtomSep.subPState x y).c = false) : x < y := by
  change ConditionHolds CondCode.CS (AtomSep.subPState x y) = false at h; rw [AtomSep.conditionHolds_CS_subPState, decide_eq_false_iff_not] at h; bv_omega

private theorem sub_not_c_true {x y : BitVec 64} (h : (!(AtomSep.subPState x y).c) = true) : x < y := by
  change ConditionHolds CondCode.CC (AtomSep.subPState x y) = true at h; rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_iff] at h; exact h

private theorem sub_not_c_false {x y : BitVec 64} (h : (!(AtomSep.subPState x y).c) = false) : y ≤ x := by
  change ConditionHolds CondCode.CC (AtomSep.subPState x y) = false at h; rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not] at h; bv_omega

private theorem uninit_of_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs

private theorem pack_chain_own (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ch : Chain) (padSelf : List (BitVec 8)) (hself : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hpad : padSelf.length = 4) :
    (VecDequeChainEpochOwn block selfPtr .full ch.links ∗ ChainTailFields block selfPtr ch padSelf) ⊢
      ChainOwn block selfPtr .full ch := by
  unfold ChainOwn; apply Entails.trans _ (sepExists_intro _ padSelf)
  exact Entails.trans (by dsimp only [ChainTailFields]; sep_perm) (pure_sepConj_intro_left ⟨hself, hpad⟩ Entails.rfl)

private theorem drop_vec24_uninit (p ptr : BitVec 64) (cap len : Nat) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗
      ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 len)) ⊢ |==> ptsToUninit p 24 := by
  rw [show (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 len)) =
      ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len)) by
    rw [List.append_assoc, ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap)).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 ptr).length = 8#64 from rfl, show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8]; rfl]
  exact uninit_of_ptsTo (by simp)

private theorem uninit_epoch112 (p : BitVec 64) (cS cR : BitVec 32) (padS padR : List (BitVec 8))
    (hpS : padS.length = 4) (hpR : padR.length = 4) :
    (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗ ptsToU32 (p + 0x30#64) .full cS ∗ ptsTo (p + 0x34#64) .full padS ∗
      ptsToUninit (p + 0x38#64) 24 ∗ ptsToUninit (p + 0x50#64) 24 ∗ ptsToU32 (p + 0x68#64) .full cR ∗
      ptsTo (p + 0x6c#64) .full padR) ⊢ |==> ptsToUninit p 112 := by
  have hu8 : ∀ (q : BitVec 64) (c : BitVec 32) (pad : List (BitVec 8)), pad.length = 4 →
      (ptsToU32 q .full c ∗ ptsTo (q + 4#64) .full pad) ⊢ |==> ptsToUninit q 8 := fun q c pad hp => by
    rw [show (ptsToU32 q .full c ∗ ptsTo (q + 4#64) .full pad) = ptsTo q .full (leBytes32 c ++ pad) by
      rw [ptsTo_append (by simp [hp]), show BitVec.ofNat 64 (leBytes32 c).length = 4#64 from rfl]; rfl]
    exact uninit_of_ptsTo (by simp [hp])
  have h1 := hu8 (p + 0x30#64) cS padS hpS; rw [addr_add_nat_add p 48 4] at h1
  have h2 := hu8 (p + 0x68#64) cR padR hpR; rw [addr_add_nat_add p 104 4] at h2
  refine Entails.trans (Entails.trans (by sep_perm)
    (AtomSep.sepConj_mono (AtomSep.bupd_sepConj _ _) Entails.rfl |> Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono h1 h2) Entails.rfl)))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [← show (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗ ptsToUninit (p + 0x30#64) 8 ∗
      ptsToUninit (p + 0x38#64) 24 ∗ ptsToUninit (p + 0x50#64) 24 ∗ ptsToUninit (p + 0x68#64) 8) = ptsToUninit p 112 by
    rw [show (112 : Nat) = 24 + (24 + (8 + (24 + (24 + 8)))) by decide, AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega), AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega), addr_add_nat_add p 24 24, addr_add_nat_add p 48 8, addr_add_nat_add p 56 24, addr_add_nat_add p 80 24]]
  sep_perm

private theorem drop_vec_buf (block : BitVec 64 → Nat → SepProp) (cp : Nat) (bp : BitVec 64)
    (bs : List (BitVec 8)) (hne : cp ≠ 0) (hle : bs.length ≤ cp) (hlt : cp < 2 ^ 63) :
    (if cp = 0 then emp else ptsTo bp .full bs ∗ ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cp - bs.length) ∗ block bp cp) ⊢
      |==> (ptsToUninit bp cp ∗ block bp cp) := by
  simp only [hne, ite_false]
  refine Entails.trans (AtomSep.sepConj_mono (ptsTo_uninit_of_full bp bs) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  rw [← AtomSep.sepConj_assoc, ← AtomSep.ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

private theorem clear_vec_own (block : BitVec 64 → Nat → SepProp) (p bp : BitVec 64) (cp : Nat)
    (bs : List (BitVec 8)) (hp : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cp) (hlt : cp < 2 ^ 63) (hne : bp ≠ 0#64) (hb : bp.toNat + cp ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cp) ∗ ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 0x10#64) .full 0#64 ∗
      (if cp = 0 then emp else ptsTo bp .full bs ∗ ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cp - bs.length) ∗ block bp cp)) ⊢
      |==> SpqrByteVecOwn block p .full [] := by
  by_cases hc0 : cp = 0
  · subst hc0; simp only [ite_true]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
    unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ 0); apply Entails.trans _ (sepExists_intro _ bp)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hp, Nat.zero_le _, hlt, hne, hb⟩ Entails.rfl); simp only [ite_true, List.length_nil]; sep_perm
  · refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono (drop_vec_buf block cp bp bs hc0 hle hlt) Entails.rfl)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
    unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ cp); apply Entails.trans _ (sepExists_intro _ bp)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hp, Nat.zero_le _, hlt, hne, hb⟩ Entails.rfl)
    simp only [hc0, ite_false, ite_true, List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; sep_perm

private theorem unfold_epoch_send_next (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (e : ChainEpoch) :
    ChainEpochOwn block p .full e = (⌜p.toNat + 0x70 ≤ 2 ^ 64⌝ ∗
      (∃ₛ pad : List (BitVec 8), ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        (∃ₛ capN : Nat, ∃ₛ bufN : BitVec 64,
          ⌜p.toNat + 0x18 ≤ 2 ^ 64 ∧ e.send.next.length ≤ capN ∧ capN < 2 ^ 63 ∧ bufN ≠ 0#64 ∧ bufN.toNat + capN ≤ 2 ^ 64⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (p + 8#64) .full bufN ∗
          ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 e.send.next.length) ∗
          if capN = 0 then emp else ptsTo bufN .full e.send.next ∗
            ptsToUninit (bufN + BitVec.ofNat 64 e.send.next.length) (capN - e.send.next.length) ∗ block bufN capN) ∗
        SpqrByteVecOwn block (p + 0x18#64) .full e.send.prev.data ∗ ptsToU32 (p + 0x30#64) .full e.send.ctr ∗
        ptsTo (p + 0x34#64) .full pad) ∗ ChainEpochDirOwn block (p + 0x38#64) .full e.recv) := by
  unfold ChainEpochOwn ChainEpochDirOwn SpqrByteVecOwn; simp only [↓reduceIte]

/-! ## 1. Shared Key-Derivation Continuation (`B24 -> B25 -> B26 -> B27 -> ret`) -/

section SendKeyVDecHelpers
attribute [local irreducible] spqrHkdfWith

set_option maxHeartbeats 800000 in
private theorem sendKey_derive_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl) (selfPtr sretPtr bufPtr : BitVec 64)
    (cap head epochIndex : Nat) (ch self1 : Chain) (targetLink : ChainEpoch) (epoch : BitVec 64) (padSelf : List (BitVec 8))
    (physAvail slotsAvail cs hs as_ fs : Nat) (ab : VDec.IR.AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 80 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4) (hge_send : ¬ epoch < ch.sendEpoch) (hidx_ok : ∃ idx0, ch.epochIdx epoch = .ok idx0)
    (hepochIdx_lt : epochIndex < self1.links.length) (hget_target : self1.links[epochIndex]? = some targetLink)
    (hnext_len : targetLink.send.next.length = 32) (hctr_ne : targetLink.send.ctr ≠ 0xffffffff#32)
    (hsendKey_bridge : ∀ (send' : ChainEpochDirection) (out : BitVec 32 × List (BitVec 8)),
      targetLink.send.nextKey (spqrHkdfWith F) = .ok (send', out) →
      ch.sendKey (spqrHkdfWith F) epoch = .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, out))
    (hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ physAvail) (hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ slotsAvail) :
    let callees := sendKeyCallees F m cs hs as_ fs
    let tailPost := sendKeyTailPost F m selfPtr sretPtr ch epoch physAvail slotsAvail cs hs as_ fs
    IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 24
      [.i64 (BitVec.ofNat 64 epochIndex), .i64 (BitVec.ofNat 64 self1.links.length), .i64 selfPtr, .i64 sretPtr]
      (ptsToUninit (ab 0) 80 ∗ VecDequeAt m.Block selfPtr bufPtr cap head self1.links ∗
        ChainTailFields m.Block selfPtr self1 padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
  intro callees tailPost
  conv => arg 7; dsimp only [VecDequeAt]
  ir_pure_left ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hhd_lt : head < cap := hhd_pos (by omega)
  have hepochIdx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hepochIdx_lt hlen_le
  obtain ⟨helem_lt, Rfocus, hex_focus, hrep_focus⟩ :=
    vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head epochIndex self1.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hget_target
  ir_sep_apply hex_focus
  let elemIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
  let elemPtr := bufPtr + BitVec.ofNat 64 (elemIdx * 112)
  have helem_bnd : elemPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := elemIdx * 112) (n2 := 112) (by omega)
  rw [unfold_epoch_send_next]; ir_pure_left _; ir_exists padS; ir_pure_left ⟨hdirS_bnd, hpadS⟩
  ir_exists capN; ir_exists bufN; ir_pure_left ⟨hvecN_bnd, hcN_le, hcN_lt, hbN_ne, hbN_bnd⟩
  rw [show (if capN = 0 then emp else ptsTo bufN .full targetLink.send.next ∗
      ptsToUninit (bufN + BitVec.ofNat 64 targetLink.send.next.length) (capN - targetLink.send.next.length) ∗ m.Block bufN capN) =
      (ptsTo bufN .full targetLink.send.next ∗ VecTail m.Block capN bufN targetLink.send.next.length) by
        rw [← spqrByteVec_body_eq m.Block hcN_le]; simp only [↓reduceIte]]
  ir_alloca_split (ab 0) [32, 12, 36]; ir_enter; ir_branch hcs24
  · exfalso; have hle := sub_c_true hcs24; rw [BitVec.le_def] at hle; simp only [BitVec.toNat_ofNat] at hle; omega
  · ir_enter; ir_steps
    obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hepochIdx_lt_cap hcap_lt63
    rw [show bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
        (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex)
            (BitVec.ofNat 64 cap)) = true then 0#64 else BitVec.ofNat 64 cap)) * BitVec.zeroExtend 64 112#32 = elemPtr by
      rw [AtomSep.conditionHolds_CC_subPState]; change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
      rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by intro b x y; cases b <;> rfl]
      exact hcsel_madd]
    ir_steps
    have hab44_bnd : (ab 0 + 44#64).toNat + 36 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 44) (n2 := 36) hab_bnd
    have hctr_bnd : (elemPtr + 0x30#64).toNat + 4 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 48) (n2 := 4) (by omega)
    apply VDec.IR.wpOps_call0 (spec := abiCallSpec 4 0
      (nextKeyInternalSpec F m.Heap (ab 0 + 44#64) bufN (elemPtr + 0x30#64) targetLink.send.next targetLink.send.ctr physAvail slotsAvail cs hs fs))
    · exact ⟨ab 0 + 44#64, bufN, elemPtr + 0x30#64, targetLink.send.next, targetLink.send.ctr, physAvail, slotsAvail, rfl⟩
    · ir_abi_simp; dsimp only [nextKeyInternalSpec]
      refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, rfl, by rw [hnext_len], rfl, hnext_len, hctr_ne, hab44_bnd, by omega, hctr_bnd, by omega, by omega⟩ Entails.rfl))
    ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, nextKeyInternalSpec]; ir_pure_left ⟨hnki_eq, hnext'_len, houtKey_len⟩
    generalize (spqrHkdfWith F (List.replicate 32 0#8) targetLink.send.next
      (CryptoGames.HMAC.toBEBytes 4 (targetLink.send.ctr + 1#32) ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64) = genr8r
      at hnki_eq hnext'_len houtKey_len ⊢
    let ctr' := targetLink.send.ctr + 1#32; let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
    let send' : ChainEpochDirection := { targetLink.send with next := next', ctr := ctr' }
    have houtKey_split := split_bytes32_as_u128x2 houtKey_len
    rw [show ab 0 + 44#64 + 4#64 = ab 0 + 48#64 from addr_add_nat_add (ab 0) 44 4]
    conv => arg 5; rw [houtKey_split]
    ir_steps
    apply VDec.IR.wpOps_call0 (spec := abiCallSpec 0 0 rustNoAllocShimSpec)
    · rfl
    · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, rustNoAllocShimSpec]; exact Entails.of_eq (AtomSep.emp_sepConj _).symm
    dsimp only [abiCallSpec, VDec.Lift.abiCallPost, rustNoAllocShimSpec]; simp only []; rw [AtomSep.emp_sepConj]; ir_steps
    apply VDec.IR.wpOps_call1 (spec := abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block (physAvail - mallocPhysCost 35) (slotsAvail - mallocSlotsCost 35) as_))
    · exact ⟨physAvail - mallocPhysCost 35, slotsAvail - mallocSlotsCost 35, rfl⟩
    · ir_abi_simp; dsimp only [rdlAllocSpec]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 32 ≤ _; omega, by change mallocSlotsCost 32 ≤ _; omega⟩ Entails.rfl))
    intro outBufPtr; ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, rdlAllocSpec]
    rw [AtomSep.sepConj_assoc]; ir_pure_left ⟨houtBuf_ne, _, _, houtBuf_bnd⟩
    ir_steps; ir_branch hnz_out
    · exfalso; exact houtBuf_ne (by simpa using hnz_out)
    · ir_alloca_split sretPtr [8, 4, 4, 16, 8]; rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; ir_alloca_split outBufPtr [16, 16]
      refine IRReaches.materialize_uninit_pre (sretPtr + 0x0c#64) 4 (by sep_perm) fun pad4 hp4 => ?_
      ir_enter; ir_steps; rw [← houtKey_split]
      have hlen4 : (leBytes32 ctr').length = 4 := rfl; have hlen32 : outKey.length = 32 := houtKey_len
      have hab44_36 : (ptsToU32 (ab 0 + 44#64) .full ctr' ∗ ptsTo (ab 0 + 48#64) .full outKey) ⊢ |==> ptsToUninit (ab 0 + 44#64) 36 := by
        rw [show (ptsToU32 (ab 0 + 44#64) .full ctr' ∗ ptsTo (ab 0 + 48#64) .full outKey) = ptsTo (ab 0 + 44#64) .full (leBytes32 ctr' ++ outKey) by
          rw [ptsTo_append (by rw [hlen4, hlen32]; omega), show BitVec.ofNat 64 (leBytes32 ctr').length = 4#64 from rfl, addr_add_nat_add (ab 0) 44 4]; rfl]
        exact uninit_of_ptsTo (by rw [List.length_append, hlen4, hlen32])
      have hout_eq : (ptsTo outBufPtr .full (leBytes128 (word128OfBytesLE (outKey.take 16) 0)) ∗
          ptsTo (outBufPtr + 16#64) .full (leBytes128 (word128OfBytesLE (outKey.drop 16) 0))) ⊢ ptsTo outBufPtr .full outKey := by
        rw [show leBytes128 (word128OfBytesLE (outKey.take 16) 0) = outKey.take 16 by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlen32]), List.drop_zero, List.take_of_length_le (by simp [hlen32])],
          show leBytes128 (word128OfBytesLE (outKey.drop 16) 0) = outKey.drop 16 by rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hlen32]), List.drop_zero, List.take_of_length_le (by simp [hlen32])]]
        have happ := ptsTo_append (addr := outBufPtr) (dq := .full) (bs1 := outKey.take 16) (bs2 := outKey.drop 16) (by simp [hlen32])
        rw [List.take_append_drop, show BitVec.ofNat 64 (outKey.take 16).length = 16#64 by simp [hlen32]] at happ; exact Entails.of_eq happ.symm
      ir_sep_apply hout_eq; ir_sep_apply (uninit_of_ptsTo (p := ab 0) houtKey_len); ir_sep_apply hab44_36
      ir_alloca_reclaim (ab 0) [32, 12, 36]; rw [show BitVec.zeroExtend 64 32#32 = 32#64 from rfl]; ir_enter; ir_steps
      have hpack_ce : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
            ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 targetLink.send.next.length) ∗
            ptsTo bufN .full next' ∗ VecTail m.Block capN bufN targetLink.send.next.length ∗
            SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗ ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗
            ptsTo (elemPtr + 0x34#64) .full padS ∗ ChainEpochDirOwn m.Block (elemPtr + 0x38#64) .full targetLink.recv) ⊢
          ChainEpochOwn m.Block elemPtr .full { targetLink with send := send' } := by
        have hnext'_le : next'.length ≤ capN := by rw [hnext'_len]; omega
        rw [hnext_len]; unfold ChainEpochOwn; dsimp only; refine pure_sepConj_intro_left helem_bnd ?_
        have hd : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
            ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 32) ∗ ptsTo bufN .full next' ∗ VecTail m.Block capN bufN 32 ∗
            SpqrByteVecOwn m.Block (elemPtr + 0x18#64) .full targetLink.send.prev.data ∗ ptsToU32 (elemPtr + 0x30#64) .full ctr' ∗
            ptsTo (elemPtr + 0x34#64) .full padS) ⊢ ChainEpochDirOwn m.Block elemPtr .full send' := by
          have hv : (ptsToU64 elemPtr .full (BitVec.ofNat 64 capN) ∗ ptsToU64 (elemPtr + 8#64) .full bufN ∗
              ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 32) ∗ ptsTo bufN .full next' ∗ VecTail m.Block capN bufN 32) ⊢ SpqrByteVecOwn m.Block elemPtr .full next' := by
            unfold SpqrByteVecOwn; apply Entails.trans _ (sepExists_intro _ capN); apply Entails.trans _ (sepExists_intro _ bufN)
            refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hvecN_bnd, hnext'_le, hcN_lt, hbN_ne, hbN_bnd⟩ Entails.rfl); rw [spqrByteVec_body_eq m.Block hnext'_le, hnext'_len]; sep_perm
          unfold ChainEpochDirOwn; dsimp only [send']; apply Entails.trans _ (sepExists_intro _ padS)
          exact pure_sepConj_intro_left ⟨hdirS_bnd, hpadS⟩ (Entails.trans (by sep_perm) (sepConj_mono_left _ hv))
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ hd)
      have hsend_ok := hsendKey_bridge send' (ctr', outKey) (by unfold ChainEpochDirection.nextKey; rw [hnki_eq]; rfl)
      have hexc_ok : chainSendKeyExcept F ch epoch = .ok ({ self1 with links := self1.links.set epochIndex { targetLink with send := send' } }, (ctr', outKey)) := by
        unfold chainSendKeyExcept; rw [hsend_ok]
      obtain ⟨idx0, hidx0⟩ := hidx_ok
      have hsret10 : (ptsToU64 (sretPtr + 0x10#64) .full 32#64 ∗ ptsToU64 (sretPtr + 0x10#64 + 8#64) .full outBufPtr) =
          ptsTo (sretPtr + 0x10#64) .full (leBytes64 32#64 ++ leBytes64 outBufPtr) := by rw [ptsTo_append (by simp)]; rfl
      dsimp only [tailPost, sendKeyTailPost, abiCallPostSret, chainSendKeySpec]
      rw [hexc_ok, show chainSendKeyPhysCost ch epoch = mallocPhysCost 35 + mallocPhysCost 32 by simp [chainSendKeyPhysCost, hge_send, hidx0],
        show chainSendKeySlotsCost ch epoch = mallocSlotsCost 35 + mallocSlotsCost 32 by simp [chainSendKeySlotsCost, hge_send, hidx0], Nat.sub_sub, Nat.sub_sub]; dsimp only
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsend_ok Entails.rfl))
      have hsr := pack_sendKey_ok m.Block sretPtr outBufPtr ctr' outKey pad4 hsret_bnd hp4 houtKey_len houtBuf_ne houtBuf_bnd
      have hvd := Entails.trans (hrep_focus { targetLink with send := send' }) (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head _)
      have hch := pack_chain_own m.Block selfPtr { self1 with links := self1.links.set epochIndex { targetLink with send := send' } } padSelf hself_bnd hpadSelf
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 ctr') = ctr' by simp]
      refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.sepConj_mono hch (AtomSep.sepConj_mono hsr Entails.rfl)))
      refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.sepConj_mono (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpack_ce))))) hvd)) Entails.rfl))
      rw [← hsret10]; sep_cancel

end SendKeyVDecHelpers

/-! ## 2. Exported `spqrChainSendKeySym` Contract (`chain_send_key_sym_ok`) -/

local macro "sendkey_free_call" m:term:max p:term:max c:term:max pa:term:max sa:term:max fs:term:max hp:term:max : tactic =>
  `(tactic| (
    apply VDec.IR.wpOps_call0 (spec := abiCallSpec 3 0 (freeBlockNoRefundSpec ($m).Heap ($m).Block $p $c $pa $sa $fs))
    · exact ⟨$p, $c, $pa, $sa, rfl⟩
    · ir_abi_simp; dsimp only [freeBlockNoRefundSpec]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, $hp⟩ Entails.rfl))
    ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, freeBlockNoRefundSpec]; ir_steps))

set_option maxHeartbeats 800000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded chainSendKeyAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  let mcs := 176 + concatStackNeed + hkdfStackNeed + allocStackNeed + freeStackNeed
  let callees := sendKeyCallees F m concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
  have hcallees : VDec.Lift.CalleeAbiEnv onExit chainSendKeyAtom pl ctx mcs spqrChainSendKeyMachCFG.symSigs callees := by
    apply calleeAbiEnv_ofList; intro idx P hget
    match idx with
    | 0 =>
      cases hget; exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) (sretSyms := []) rfl
        (fun r hr hk ht => by dsimp only [chainSendKeyAtom, rustAllocSym] at hr ht; rw [spqrChainSendKey_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht); exact hpl.ven_send_alloc)
        fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, mcs]; omega, halloc pa sa⟩
    | 1 =>
      cases hget; exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by dsimp only [chainSendKeyAtom, rustDeallocSym] at hr ht; rw [spqrChainSendKey_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht) <;> first | exact hpl.ven_send_dealloc1 | exact hpl.ven_send_dealloc2 | exact hpl.ven_send_dealloc3 | exact hpl.ven_send_dealloc4)
        fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega, dealloc_no_refund_ok m ptr req pa sa freeStackNeed hdealloc⟩
    | 2 =>
      cases hget; exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by dsimp only [chainSendKeyAtom, rustNoAllocShimSym] at hr ht; rw [spqrChainSendKey_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht); exact hpl.ven_send_shim)
        fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, hshim⟩
    | 3 =>
      cases hget; exact calleeEntryOk_abi_atom (symId := 3) (calleeId := nextKeyInternalAtom.id) (argCount := 4) (retCount := 0) (sretSyms := []) rfl
        (fun r hr hk ht => by dsimp only [chainSendKeyAtom, nextKeyInternalAtom] at hr ht; rw [spqrChainSendKey_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp at hk ht); exact hpl.ven_send_nki)
        fun _ ⟨outPtr, nPtr, cPtr, nxt, ctr, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [nextKeyInternalSpec, mcs]; omega,
          next_key_internal_atom_ok F m outPtr nPtr cPtr nxt ctr pa sa concatStackNeed hkdfStackNeed freeStackNeed hpl hctx hro_cst32 hconcat hhkdf hdealloc⟩
    | _ + 4 => cases hget
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx chainSendKeyAtom
    spqrChainSendKeyMachCFG spqrChainSendKeyHints spqrChainSendKeyIR callees _ 2 0 mcs
    hcode spqrChainSendKey_decompiled spqrChainSendKey_all64 rfl rfl rfl
    (by dsimp only [chainSendKeySpec, mcs, spqrChainSendKeyHints]; omega) {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  intro ab args hab
  rcases args with _ | ⟨sretArg, _ | ⟨selfArg, _ | ⟨epArg, _ | _⟩⟩⟩
  · exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases selfArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
  · cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases selfArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases epArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    rename_i sretV selfV epV
    rcases hab 0 80 rfl with ⟨_, hab_bnd⟩; dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
    have hab_bnd64 : (ab 0).toNat + 80 ≤ 2 ^ 64 := by omega
    conv => arg 7; dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim, chainSendKeySpec, spqrChainSendKeyIR, VDec.IR.allocasUninit]
    ir_pure_left ⟨hx0, hx1, hx8, hsret_bnd, hvalid, hphys_all, hslots_all⟩
    change selfV = selfPtr at hx0; change epV = epoch at hx1; change sretV = sretPtr at hx8; subst selfV epV sretV
    let tailPost := sendKeyTailPost F m selfPtr sretPtr ch epoch physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
    change IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 0 [.i64 sretPtr, .i64 selfPtr, .i64 epoch] _ tailPost
    conv => arg 7; dsimp only [ChainOwn]
    ir_exists padSelf; ir_pure_left ⟨hself_bnd, hpadSelf⟩
    have herr_post : ∀ (err : Error) (P : SepProp), ch.sendKey (spqrHkdfWith F) epoch = .error (.err err) →
        chainSendKeyPhysCost ch epoch = 0 → chainSendKeySlotsCost ch epoch = 0 → (P ⊢ SendKeyResultOwn m.Block sretPtr .full (.error err)) →
        (ptsToUninit (ab 0) 80 ∗ VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
          ChainTailFields m.Block selfPtr ch padSelf ∗ P ∗ m.Heap physAvail slotsAvail ∗ ctx) ⊢ (tailPost [] ∗ ptsToUninit (ab 0) 80 ∗ emp) := by
      intro err P hse hp0 hs0 hP; have hexc : chainSendKeyExcept F ch epoch = .error err := by unfold chainSendKeyExcept; rw [hse]
      dsimp only [tailPost, sendKeyTailPost, abiCallPostSret, chainSendKeySpec]; rw [hexc, hp0, hs0, Nat.sub_zero, Nat.sub_zero]; dsimp only
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hse Entails.rfl))
      refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.sepConj_mono (pack_chain_own m.Block selfPtr ch padSelf hself_bnd hpadSelf) (AtomSep.sepConj_mono hP Entails.rfl)))
      sep_cancel
    have hB19 : ¬ epoch < ch.sendEpoch → ch.epochIdx epoch = .error (.epochOutOfRange epoch) →
        IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 19 [.i64 sretPtr, .i64 epoch]
          (ptsToUninit (ab 0) 80 ∗ VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
            ChainTailFields m.Block selfPtr ch padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
      intro hge_s herr_i; ir_alloca_split sretPtr [8, 1, 7, 8, 8, 8]
      refine IRReaches.materialize_uninit_pre (sretPtr + 9#64) 7 (by sep_perm) fun pad7 hp7 => ?_
      refine IRReaches.materialize_uninit_pre (sretPtr + 0x18#64) 8 (by sep_perm) fun pad8 hp8 => ?_
      refine IRReaches.materialize_uninit_pre (sretPtr + 0x20#64) 8 (by sep_perm) fun tail8 ht8 => ?_
      ir_enter; ir_steps; ir_enter; repeat ir_step_mem; ir_steps
      refine Entails.trans ?_ (herr_post (.epochOutOfRange epoch) _ (by unfold Chain.sendKey; simp [hge_s, herr_i, ChainResult.ofError, Bind.bind, Except.bind])
        (by simp [chainSendKeyPhysCost, hge_s, herr_i]) (by simp [chainSendKeySlotsCost, hge_s, herr_i])
        (pack_sendKey_err_oor m.Block sretPtr epoch pad7 pad8 tail8 hsret_bnd hp7 hp8 ht8))
      simp only [ptsToU8, ptsToU64]; sep_cancel
    ir_enter; ir_steps; ir_branch hcs0
    · have hge_send : ¬ epoch < ch.sendEpoch := by have := sub_c_true hcs0; bv_omega
      ir_enter; ir_steps; ir_branch hcc2
      · have herr : ch.epochIdx epoch = .error (.epochOutOfRange epoch) := by
          have := sub_not_c_true hcc2; unfold Chain.epochIdx; simp [show epoch > ch.currentEpoch from this]
        exact IRReaches.conseq (by dsimp only [ChainTailFields]; sep_perm) (hB19 hge_send herr)
      · have hle_cur : epoch ≤ ch.currentEpoch := sub_not_c_false hcc2
        rw [vecDequeChainEpochOwn_eq_exists_cap]; ir_exists cap; rw [vecDequeWithCap_eq_exists_at]
        conv => arg 7; dsimp only [VecDequeAt]
        ir_exists head; ir_exists bufPtr; ir_pure_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
        have hpack_at0 : _ ⊢ VecDequeAt m.Block selfPtr bufPtr cap head ch.links :=
          pure_sepConj_intro_left ⟨hhdr_bnd, hlen_le, hcap_lt63, hhd0, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl
        ir_enter; ir_steps; ir_branch hcs3
        · have hback_ge : ch.links.length ≤ (ch.currentEpoch - epoch).toNat := by
            have h := sub_c_true hcs3; rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
          have herr : ch.epochIdx epoch = .error (.epochOutOfRange epoch) := by
            have hgt : ¬ ch.currentEpoch < epoch := by bv_omega
            unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; simp only [hgt, hback_ge, ↓reduceIte]
          ir_sep_apply (Entails.trans hpack_at0 (pack_vecDequeOwn_of_at m.Block selfPtr bufPtr cap head ch.links))
          exact IRReaches.conseq (by dsimp only [ChainTailFields]; sep_perm) (hB19 hge_send herr)
        · have hback_lt : (ch.currentEpoch - epoch).toNat < ch.links.length := by
            have h := sub_c_false hcs3; rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
          let idx0 := ch.links.length - 1 - (ch.currentEpoch - epoch).toNat; have hidx0_lt : idx0 < ch.links.length := by omega
          have hidx0_ok : ch.epochIdx epoch = .ok idx0 := by
            have hgt : ¬ ch.currentEpoch < epoch := by bv_omega
            have hge : ¬ ch.links.length ≤ (ch.currentEpoch - epoch).toNat := by omega
            unfold Chain.epochIdx; dsimp only [GT.gt, GE.ge]; simp only [hgt, hge, ↓reduceIte]; rfl
          have hphys : mallocPhysCost 35 + mallocPhysCost 32 ≤ physAvail := by simpa [chainSendKeyPhysCost, hge_send, hidx0_ok] using hphys_all
          have hslots : mallocSlotsCost 35 + mallocSlotsCost 32 ≤ slotsAvail := by simpa [chainSendKeySlotsCost, hge_send, hidx0_ok] using hslots_all
          let targetLink := ch.links[idx0]'hidx0_lt; have hget0 : ch.links[idx0]? = some targetLink := List.getElem?_eq_getElem hidx0_lt
          obtain ⟨hnext_len, hctr_ne⟩ := hvalid idx0 targetLink hidx0_ok hget0
          ir_enter; rw [mvn_add_epochIdx hle_cur hback_lt (by omega)]; ir_branch heq4
          · have heq_send : ch.sendEpoch = epoch := beq_iff_eq.mp heq4; have hne_send : (ch.sendEpoch != epoch) = false := by simp [heq_send]
            ir_sep_apply hpack_at0
            refine IRReaches.conseq (by dsimp only [ChainTailFields]; sep_perm)
              (sendKey_derive_ok (ctx := ctx) F m selfPtr sretPtr bufPtr cap head idx0 ch ch targetLink
                epoch padSelf physAvail slotsAvail concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed
                ab hab_bnd64 hself_bnd hsret_bnd hpadSelf hge_send ⟨idx0, hidx0_ok⟩ hidx0_lt hget0 hnext_len hctr_ne ?_ hphys hslots)
            intro send' out hnk; unfold Chain.sendKey
            simp [hge_send, hidx0_ok, hne_send, hget0, hnk, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
          · have hne_send : (ch.sendEpoch != epoch) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp heq4)
            have hB23 : ∀ (head1 rem : Nat), 1 ≤ idx0 → rem = idx0 - 1 →
                IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 23
                  [.i64 selfPtr, .i64 (BitVec.ofNat 64 (ch.links.drop rem).length), .i64 sretPtr]
                  (ptsToUninit (ab 0) 80 ∗ VecDequeAt m.Block selfPtr bufPtr cap head1 (ch.links.drop rem) ∗
                    ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
              intro head1 rem hidx_ge1 hrem_eq; let links1 := ch.links.drop rem
              have hlinks1_gt1 : 1 < links1.length := by dsimp only [links1]; rw [List.length_drop]; omega
              rcases hl1 : links1 with _ | ⟨x0, xs1⟩; · exfalso; rw [hl1] at hlinks1_gt1; simp at hlinks1_gt1
              conv => arg 7; dsimp only [VecDequeAt]
              ir_pure_left ⟨hh1_bnd, hl1_le, hc1_lt63, _, hhd1_pos, hb1_ne, hb1_al, hb1_bnd⟩; have hhd1_lt : head1 < cap := hhd1_pos (by omega)
              obtain ⟨_, Rf0, hex0, hrep0⟩ := vecDequeAt_focus_nth m.Block selfPtr bufPtr cap head1 0 (x0 :: xs1)
                hh1_bnd (by rw [← hl1]; exact hl1_le) hc1_lt63 hhd1_lt hb1_ne hb1_al hb1_bnd rfl
              rw [show ch.links.drop rem = x0 :: xs1 from hl1]; ir_sep_apply hex0
              have hslot0 : (if head1 + 0 < cap then head1 + 0 else head1 + 0 - cap) = head1 := by simp [hhd1_lt]
              let p0 := bufPtr + BitVec.ofNat 64 (head1 * 112); have hp0_bnd : p0.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := head1 * 112) (n2 := 112) (by omega)
              simp only [hslot0]; rw [unfold_epoch_send_next]; ir_pure_left _; ir_exists padS0; ir_pure_left ⟨hdS0_bnd, hpadS0⟩
              ir_exists capN0; ir_exists bufN0; ir_pure_left ⟨hvN0_bnd, hcN0_le, hcN0_lt, hbN0_ne, hbN0_bnd⟩; ir_enter; ir_steps
              rw [show bufPtr + (BitVec.ofNat 64 head1 - (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 head1) (BitVec.ofNat 64 cap)) = true
                  then 0#64 else BitVec.ofNat 64 cap)) * BitVec.zeroExtend 64 112#32 = p0 by
                rw [AtomSep.conditionHolds_CC_subPState, show decide (BitVec.ofNat 64 head1 < BitVec.ofNat 64 cap) = true by rw [decide_eq_true_iff, BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega]
                simp only [ite_true, BitVec.sub_zero]; dsimp only [p0]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]]
              ir_steps; ir_sep_apply (clear_vec_own m.Block p0 bufN0 capN0 x0.send.next hvN0_bnd hcN0_le hcN0_lt hbN0_ne hbN0_bnd)
              have hclr_ep : (SpqrByteVecOwn m.Block p0 .full [] ∗ SpqrByteVecOwn m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
                  ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0 ∗
                  ChainEpochDirOwn m.Block (p0 + 0x38#64) .full x0.recv) ⊢ ChainEpochOwn m.Block p0 .full { x0 with send := x0.send.clearNext } := by
                have hd : (SpqrByteVecOwn m.Block p0 .full [] ∗ SpqrByteVecOwn m.Block (p0 + 0x18#64) .full x0.send.prev.data ∗
                    ptsToU32 (p0 + 0x30#64) .full x0.send.ctr ∗ ptsTo (p0 + 0x34#64) .full padS0) ⊢ ChainEpochDirOwn m.Block p0 .full x0.send.clearNext := by
                  unfold ChainEpochDirOwn ChainEpochDirection.clearNext; dsimp only; apply Entails.trans _ (sepExists_intro _ padS0); exact pure_sepConj_intro_left ⟨hdS0_bnd, hpadS0⟩ (by sep_perm)
                unfold ChainEpochOwn; dsimp only; exact pure_sepConj_intro_left hp0_bnd (Entails.trans (by sep_perm) (sepConj_mono_left _ hd))
              ir_sep_apply hclr_ep; simp only [hslot0] at hrep0; ir_sep_apply (hrep0 { x0 with send := x0.send.clearNext })
              have hclr_eq : (x0 :: xs1).set 0 { x0 with send := x0.send.clearNext } = Chain.clearSendNextPrefix 1 links1 := by rw [hl1]; rfl
              let self1 : Chain := { ch with sendEpoch := epoch, links := Chain.clearSendNextPrefix 1 links1 }; have hidx_sub : idx0 - rem = 1 := by omega
              have hget1 : self1.links[1]? = some targetLink := by
                have htgt := sendKey_target_link_eq (ch := ch) (epoch := epoch) hidx0_lt; simp only [hne_send, ↓reduceIte, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH] at htgt
                have hself1_get : (Chain.clearSendNextPrefix (idx0 - rem) links1)[idx0 - rem]? = ch.links[idx0]? := by simpa [hrem_eq, links1] using htgt.2
                rw [hidx_sub] at hself1_get; exact hself1_get.trans hget0
              rw [hclr_eq, show (x0 :: xs1).length = self1.links.length by dsimp only [self1]; rw [length_clearSendNextPrefix, hl1]]
              refine IRReaches.conseq (by dsimp only [self1, ChainTailFields]; sep_perm)
                (sendKey_derive_ok (ctx := ctx) F m selfPtr sretPtr bufPtr cap head1 1 ch self1 targetLink epoch padSelf physAvail slotsAvail
                  concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed ab hab_bnd64 hself_bnd hsret_bnd hpadSelf hge_send ⟨idx0, hidx0_ok⟩
                  (by dsimp only [self1]; rw [length_clearSendNextPrefix]; omega) hget1 hnext_len hctr_ne ?_ hphys hslots)
              intro send' out hnk; unfold Chain.sendKey
              simp only [hge_send, ↓reduceIte, hidx0_ok, hne_send, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
              dsimp only [self1, links1] at hidx_sub hget1 ⊢; rw [← hrem_eq, hidx_sub, hget1]; dsimp only; rw [hnk]
            ir_enter; ir_steps; ir_branch hcc5
            · have hidx_lt2 : idx0 < 2 := by have h := sub_not_c_true hcc5; rw [BitVec.lt_def] at h; simp only [BitVec.toNat_ofNat] at h; omega
              ir_enter; ir_branch hnz20
              · have hidx1 : idx0 = 1 := by
                  have : idx0 ≠ 0 := fun h0 => by change (BitVec.ofNat 64 idx0 != 0#64) = true at hnz20; simp [h0] at hnz20
                  omega
                ir_sep_apply hpack_at0; refine IRReaches.conseq (by simp only [List.drop_zero]; dsimp only [ChainTailFields]; sep_perm) (hB23 head 0 (by omega) (by omega))
              · have hidx0_z : idx0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by change (BitVec.ofNat 64 idx0 != 0#64) = false at hnz20; simpa using hnz20)
                ir_enter; ir_sep_apply hpack_at0; let self1 : Chain := { ch with sendEpoch := epoch }
                rw [show BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - epoch).toNat) = BitVec.ofNat 64 0 by change BitVec.ofNat 64 idx0 = _; rw [hidx0_z]]
                refine IRReaches.conseq (by dsimp only [self1, ChainTailFields]; sep_perm)
                  (sendKey_derive_ok (ctx := ctx) F m selfPtr sretPtr bufPtr cap head 0 ch self1 targetLink epoch padSelf physAvail slotsAvail
                    concatStackNeed hkdfStackNeed allocStackNeed freeStackNeed ab hab_bnd64 hself_bnd hsret_bnd hpadSelf hge_send ⟨idx0, hidx0_ok⟩
                    (by dsimp only [self1]; omega) (by dsimp only [self1]; simpa [hidx0_z] using hget0) hnext_len hctr_ne ?_ hphys hslots)
                intro send' out hnk; have hget_z : ch.links[0]? = some targetLink := by simpa [hidx0_z] using hget0
                unfold Chain.sendKey; simp [hge_send, hidx0_ok, hne_send, hidx0_z, EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH, Chain.clearSendNextPrefix, hget_z, hnk, self1, ChainResult.ofError, ChainResult.ofPanic, Bind.bind, Except.bind, Pure.pure, Except.pure]
            · have hidx_ge2 : 2 ≤ idx0 := by have h := sub_not_c_false hcc5; rw [BitVec.le_def] at h; simp only [BitVec.toNat_ofNat] at h; omega
              have hpop_loop : ∀ (rem : Nat) (curLinks : List ChainEpoch) (curHead : Nat),
                  1 ≤ rem → rem < curLinks.length → curLinks.length ≤ cap → curHead < cap →
                  (∀ (head1 : Nat), head1 < cap →
                    IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 22
                      [.i64 (BitVec.ofNat 64 (curLinks.drop rem).length), .i64 selfPtr, .i64 sretPtr]
                      (ptsToUninit (ab 0) 80 ∗ VecDequeAt m.Block selfPtr bufPtr cap head1 (curLinks.drop rem) ∗
                        ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost) →
                  IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 9
                    [.i64 (BitVec.ofNat 64 curLinks.length), .i64 (BitVec.ofNat 64 (rem + 1)), .i64 bufPtr, .i64 (BitVec.ofNat 64 cap),
                      .i64 (BitVec.ofNat 64 curHead), .i64 selfPtr, .i64 (BitVec.ofNat 64 curLinks.length), .i64 sretPtr]
                    (ptsToUninit (ab 0) 80 ∗ VecDequeAt m.Block selfPtr bufPtr cap curHead curLinks ∗
                      ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
                intro rem; induction rem with
                | zero => intro _ _ h1; omega
                | succ k ih =>
                  intro curLinks curHead _ hk_lt hcl_le hch_lt hk_cont
                  rcases curLinks with _ | ⟨e, rest⟩; · simp at hk_lt
                  conv => arg 7; dsimp only [VecDequeAt]
                  ir_pure_left _
                  obtain ⟨hhd'_lt, Rpop, hex_pop, hrep_pop⟩ := vecDeque_pop_front m.Block selfPtr bufPtr cap curHead e rest hhdr_bnd hcl_le hcap_lt63 hch_lt hbuf_ne hbuf_al hbuf_bnd
                  ir_sep_apply hex_pop; let head' := if curHead + 1 < cap then curHead + 1 else 0; let frontPtr := bufPtr + BitVec.ofNat 64 (curHead * 112)
                  ir_enter; ir_branch hlen0_9
                  · exfalso; have := (ofNat64_eq_zero_iff (by omega)).mp hlen0_9; simp at this
                  · conv => arg 7; dsimp only [ChainEpochOwn, ChainEpochDirOwn, SpqrByteVecOwn]
                    ir_pure_left _; ir_exists padS; ir_pure_left ⟨_, hpS⟩
                    ir_exists c0; ir_exists p0; ir_pure_left ⟨_, hl0, hc0_lt, hp0_ne, _⟩; ir_exists c1; ir_exists p1; ir_pure_left ⟨_, hl1, hc1_lt, hp1_ne, _⟩
                    ir_exists padR; ir_pure_left ⟨_, hpR⟩
                    ir_exists c2; ir_exists p2; ir_pure_left ⟨_, hl2, hc2_lt, hp2_ne, _⟩; ir_exists c3; ir_exists p3; ir_pure_left ⟨_, hl3, hc3_lt, hp3_ne, _⟩
                    ir_enter
                    rw [show bufPtr + BitVec.ofNat 64 curHead * BitVec.zeroExtend 64 112#32 = frontPtr by dsimp only [frontPtr]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat],
                      show (BitVec.ofNat 64 curHead + 1#64) - (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 curHead + 1#64) (BitVec.ofNat 64 cap)) = true then 0#64 else BitVec.ofNat 64 cap) = BitVec.ofNat 64 head' by
                        rw [AtomSep.conditionHolds_CC_subPState, show BitVec.ofNat 64 curHead + 1#64 = BitVec.ofNat 64 (curHead + 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
                        dsimp only [head']; by_cases hlt : curHead + 1 < cap
                        · simp only [hlt, ite_true, show decide (BitVec.ofNat 64 (curHead + 1) < BitVec.ofNat 64 cap) = true by rw [decide_eq_true_iff, BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega, BitVec.sub_zero]
                        · have hcap_eq : curHead + 1 = cap := by omega
                          have hlt_f : decide (BitVec.ofNat 64 cap < BitVec.ofNat 64 cap) = false := by simp
                          rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), hcap_eq, hlt_f]; simp,
                      show BitVec.ofNat 64 (e :: rest).length - 1#64 = BitVec.ofNat 64 rest.length by
                        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (e :: rest).length < 2 ^ 64)]; change 1 ≤ _; simp)]
                        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (e :: rest).length < 2 ^ 64), Nat.mod_eq_of_lt (by simp at hcl_le; omega : rest.length < 2 ^ 64)]; simp]
                    ir_steps
                    have hB7 : IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 7
                        [.i64 (BitVec.ofNat 64 rest.length), .i64 (BitVec.ofNat 64 (k + 1 + 1)), .i64 selfPtr, .i64 bufPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 head'), .i64 sretPtr]
                        (ptsToUninit (ab 0) 80 ∗ VecDequeAt m.Block selfPtr bufPtr cap head' rest ∗ ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx) tailPost := by
                      have hs1 : (BitVec.ofNat 64 (k + 1 + 1) - 1#64).toNat = k + 1 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
                      have hcs_b8 : (AtomSep.subPState (BitVec.ofNat 64 (k + 1 + 1) - 1#64) 1#64).c = decide (1#64 ≤ BitVec.ofNat 64 (k + 1 + 1) - 1#64) := AtomSep.conditionHolds_CS_subPState _ _
                      ir_enter; ir_enter; ir_branch hls8
                      · have hk0 : k = 0 := by
                          rw [hcs_b8] at hls8; simp only [Bool.not_and, Bool.not_not, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hls8
                          rcases hls8 with hlt | heq
                          · rw [BitVec.le_def, hs1] at hlt; change ¬ 1 ≤ k + 1 at hlt; omega
                          · have := congrArg BitVec.toNat heq; rw [hs1] at this; change k + 1 = 1 at this; omega
                        subst hk0; exact IRReaches.conseq (by simp only [List.drop_succ_cons, List.drop_zero]; sep_perm) (hk_cont head' hhd'_lt)
                      · have hk_pos : 1 ≤ k := by
                          rw [hcs_b8] at hls8; simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff, beq_eq_false_iff_ne] at hls8
                          have hne' : (BitVec.ofNat 64 (k + 1 + 1) - 1#64).toNat ≠ (1#64 : BitVec 64).toNat := fun h => hls8.2 (BitVec.eq_of_toNat_eq h)
                          rw [hs1] at hne'; change k + 1 ≠ 1 at hne'; omega
                        rw [show BitVec.ofNat 64 (k + 1 + 1) - 1#64 = BitVec.ofNat 64 (k + 1) from BitVec.eq_of_toNat_eq (by rw [hs1]; simp [BitVec.toNat_ofNat]; omega)]
                        exact IRReaches.conseq (by sep_perm) (ih rest head' hk_pos (by simp at hk_lt; omega) (by simp at hcl_le; omega) hhd'_lt (fun h1 hh1 => by simpa using hk_cont h1 hh1))
                    let basePre := ptsToUninit (ab 0) 80 ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
                      ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head') ∗ ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 rest.length) ∗
                      ptsToUninit frontPtr 112 ∗ Rpop ∗ ChainTailFields m.Block selfPtr { ch with sendEpoch := epoch } padSelf ∗ ptsToUninit sretPtr 0x28 ∗ m.Heap physAvail slotsAvail ∗ ctx
                    let vBuf (cp : Nat) (bp : BitVec 64) (bs : List (BitVec 8)) := if cp = 0 then emp else ptsTo bp .full bs ∗ ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cp - bs.length) ∗ m.Block bp cp
                    have hB17 : IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 17
                        [.i64 (BitVec.ofNat 64 c3), .i64 (BitVec.ofNat 64 rest.length), .i64 p3, .i64 (BitVec.ofNat 64 (k + 1 + 1)), .i64 selfPtr, .i64 bufPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 head'), .i64 sretPtr]
                        (basePre ∗ vBuf c3 p3 e.recv.prev.data) tailPost := by
                      ir_enter; ir_branch hc3z
                      · simp only [vBuf, (ofNat64_eq_zero_iff (by omega)).mp hc3z, ite_true]; dsimp only [basePre]; ir_sep_apply hrep_pop; exact IRReaches.conseq (by sep_perm) hB7
                      · ir_sep_apply (drop_vec_buf m.Block c3 p3 e.recv.prev.data (fun h0 => by simp [h0] at hc3z) hl3 hc3_lt); ir_enter; dsimp only [basePre]
                        sendkey_free_call m p3 c3 physAvail slotsAvail freeStackNeed hp3_ne; ir_sep_apply hrep_pop; exact IRReaches.conseq (by sep_perm) hB7
                    have hB15 : IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 15
                        [.i64 (BitVec.ofNat 64 c2), .i64 (BitVec.ofNat 64 c3), .i64 p2, .i64 (BitVec.ofNat 64 rest.length), .i64 p3, .i64 (BitVec.ofNat 64 (k + 1 + 1)), .i64 selfPtr, .i64 bufPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 head'), .i64 sretPtr]
                        (basePre ∗ vBuf c2 p2 e.recv.next ∗ vBuf c3 p3 e.recv.prev.data) tailPost := by
                      ir_enter; ir_branch hc2z
                      · simp only [vBuf, (ofNat64_eq_zero_iff (by omega)).mp hc2z, ite_true]; exact IRReaches.conseq (by sep_perm) hB17
                      · ir_sep_apply (drop_vec_buf m.Block c2 p2 e.recv.next (fun h0 => by simp [h0] at hc2z) hl2 hc2_lt); ir_enter; dsimp only [basePre]
                        sendkey_free_call m p2 c2 physAvail slotsAvail freeStackNeed hp2_ne; exact IRReaches.conseq (by dsimp only [basePre]; sep_perm) hB17
                    have hB13 : IRReaches spqrChainSendKeyIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 80 ∗ emp) 13
                        [.i64 (BitVec.ofNat 64 c1), .i64 (BitVec.ofNat 64 c2), .i64 p1, .i64 (BitVec.ofNat 64 c3), .i64 p2, .i64 (BitVec.ofNat 64 rest.length), .i64 p3, .i64 (BitVec.ofNat 64 (k + 1 + 1)), .i64 selfPtr, .i64 bufPtr, .i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 head'), .i64 sretPtr]
                        (basePre ∗ vBuf c1 p1 e.send.prev.data ∗ vBuf c2 p2 e.recv.next ∗ vBuf c3 p3 e.recv.prev.data) tailPost := by
                      ir_enter; ir_branch hc1z
                      · simp only [vBuf, (ofNat64_eq_zero_iff (by omega)).mp hc1z, ite_true]; exact IRReaches.conseq (by sep_perm) hB15
                      · ir_sep_apply (drop_vec_buf m.Block c1 p1 e.send.prev.data (fun h0 => by simp [h0] at hc1z) hl1 hc1_lt); ir_enter; dsimp only [basePre]
                        sendkey_free_call m p1 c1 physAvail slotsAvail freeStackNeed hp1_ne; exact IRReaches.conseq (by dsimp only [basePre]; sep_perm) hB15
                    ir_branch hskip10
                    · exfalso; change ConditionHolds CondCode.EQ (AtomSep.addPState _ _) = true at hskip10; rw [AtomSep.conditionHolds_EQ_addPState, beq_iff_eq] at hskip10
                      have h0 := congrArg BitVec.toNat hskip10; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega
                    · ir_enter; ir_steps; simp only [↓reduceIte]
                      rw [show frontPtr + 56#64 + 24#64 = frontPtr + 0x50#64 from addr_add_nat_add frontPtr 56 24,
                        show frontPtr + 56#64 + 48#64 = frontPtr + 0x68#64 from addr_add_nat_add frontPtr 56 48,
                        show frontPtr + 56#64 + 52#64 = frontPtr + 0x6c#64 from addr_add_nat_add frontPtr 56 52]
                      ir_branch hc0z
                      · have hc00 : c0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp hc0z; subst hc00; simp only [ite_true]
                        ir_sep_apply (drop_vec24_uninit frontPtr p0 0 e.send.next.length); ir_sep_apply (drop_vec24_uninit (frontPtr + 0x18#64) p1 c1 e.send.prev.data.length)
                        ir_sep_apply (drop_vec24_uninit (frontPtr + 0x38#64) p2 c2 e.recv.next.length); ir_sep_apply (drop_vec24_uninit (frontPtr + 0x50#64) p3 c3 e.recv.prev.data.length)
                        ir_sep_apply (uninit_epoch112 frontPtr e.send.ctr e.recv.ctr padS padR hpS hpR); exact IRReaches.conseq (by dsimp only [basePre, vBuf]; sep_perm) hB13
                      · ir_sep_apply (drop_vec_buf m.Block c0 p0 e.send.next (fun h0 => by simp [h0] at hc0z) hl0 hc0_lt); ir_enter; ir_steps
                        sendkey_free_call m p0 c0 physAvail slotsAvail freeStackNeed hp0_ne
                        ir_sep_apply (drop_vec24_uninit frontPtr p0 c0 e.send.next.length); ir_sep_apply (drop_vec24_uninit (frontPtr + 0x18#64) p1 c1 e.send.prev.data.length)
                        ir_sep_apply (drop_vec24_uninit (frontPtr + 0x38#64) p2 c2 e.recv.next.length); ir_sep_apply (drop_vec24_uninit (frontPtr + 0x50#64) p3 c3 e.recv.prev.data.length)
                        ir_sep_apply (uninit_epoch112 frontPtr e.send.ctr e.recv.ctr padS padR hpS hpR); exact IRReaches.conseq (by dsimp only [basePre, vBuf]; sep_perm) hB13
              ir_enter; ir_steps; ir_sep_apply hpack_at0; have hidx_eq : idx0 = (idx0 - 1) + 1 := by omega
              conv => arg 6; rw [show BitVec.ofNat 64 (ch.links.length - 1 - (ch.currentEpoch - epoch).toNat) = BitVec.ofNat 64 ((idx0 - 1) + 1) from congrArg (BitVec.ofNat 64) hidx_eq]
              refine IRReaches.conseq (by dsimp only [ChainTailFields]; sep_perm)
                (hpop_loop (idx0 - 1) ch.links head (by omega) (by omega) hlen_le (hhd_pos (by omega)) fun head1 _ => ?_)
              ir_enter; ir_branch hlen0_22
              · exfalso; have := (ofNat64_eq_zero_iff (by rw [List.length_drop]; omega)).mp hlen0_22; rw [List.length_drop] at this; omega
              · exact IRReaches.conseq (by sep_perm) (hB23 head1 (idx0 - 1) (by omega) rfl)
    · have hlt_send : epoch < ch.sendEpoch := sub_c_false hcs0
      ir_alloca_split sretPtr [8, 1, 7, 8, 8, 8]
      refine IRReaches.materialize_uninit_pre (sretPtr + 9#64) 7 (by sep_perm) fun pad7 hp7 => ?_
      refine IRReaches.materialize_uninit_pre (sretPtr + 0x20#64) 8 (by sep_perm) fun tail8 ht8 => ?_
      ir_enter; ir_steps; ir_enter; repeat ir_step_mem; ir_steps
      refine Entails.trans ?_ (herr_post (.sendKeyEpochDecreased ch.sendEpoch epoch) _ (by unfold Chain.sendKey; simp [hlt_send])
        (by simp [chainSendKeyPhysCost, hlt_send]) (by simp [chainSendKeySlotsCost, hlt_send])
        (pack_sendKey_err_decreased m.Block sretPtr ch.sendEpoch epoch pad7 tail8 hsret_bnd hp7 ht8))
      dsimp only [ChainTailFields]; simp only [ptsToU8, ptsToU64]; sep_cancel
  · cases sretArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases selfArg <;> try exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)
    cases epArg <;> exact IRReaches.conseq (by dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; sep_perm) (IRReaches.pure_left False.elim)

end LibsignalBinary.Proofs.Spqr.ChainSend
