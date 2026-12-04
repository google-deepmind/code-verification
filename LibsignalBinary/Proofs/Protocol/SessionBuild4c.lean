/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd.Proofs.Rt.PanicAbort
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4b -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::unacknowledged_pre_key_message_items` Entry Proofs (`Protocol.SessionBuild4c`, `P067`)

Top-level `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) for
`SessionState::unacknowledged_pre_key_message_items` (`0x26635c`, `82i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac CalleeSavedPreserved
  SepProp SepPersistent Entails Reaches
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left pers_dup bupd_intro
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.RustStd (divergeSpec)
open LibsignalBinary.Proofs.Runtime.Defs (systemTimeAddSym panicWithHookSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPlacement2 ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt RustVecU8Own
  OptProtoChainOwn OptPendingKyberOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  list_len8_expand list_len32_expand
  trunc8_zero zext64_trunc8 trunc32_zext64 trunc16_zext64
  le16_w16 le32_w32 le64_w64 w64_off8 deser_cases vec_slice_borrow
)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (
  sessionUnackItemsAtom sessionStateUnackItemsSym
  OptPreKeyIdAt UnackItemsResultOwn unackEval
  sessionStateUnackItemsU32Spec sessionStateUnackItemsSpec
  reaches_push_past_ctx_regs ofNat64_add_one_ne_zero
  unack_ok_some_tail
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId
)
open LibsignalBinary.Generated.Runtime (
  rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
)

/-! ## 1. `SystemTime::add` Epoch Overflow Panic Helper -/

private theorem conditionHolds_VC_zero_add (y : BitVec 64) :
    ConditionHolds .VC (Carbon.addPState 0#64 y) = true := by
  have hvs : ConditionHolds .VS (Carbon.addPState 0#64 y) = false := by
    dsimp only [ConditionHolds, Carbon.addPState, Carbon.AddWithCarry]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfst : (0#65 + (y.zeroExtend 65 + (0#64 : BitVec 64).zeroExtend 65)).truncate 64 = 0#64 + y :=
      Carbon.AddWithCarry_add_fst 0#64 y
    rw [hfst, BitVec.zero_add, BitVec.zero_add]
    have hlo : -(2 ^ 63 : Int) ≤ y.toInt := by simpa using @BitVec.le_toInt 64 y
    have hhi : y.toInt < (2 ^ 63 : Int) := by simpa using @BitVec.toInt_lt 64 y
    have hssum : (y.signExtend 65 + (0#64 : BitVec 64).signExtend 65).toInt = y.toInt := by
      rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65),
          BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65)]
      have hz : (0#64 : BitVec 64).toInt = 0 := rfl
      rw [hz, Int.add_zero]
      apply Int.bmod_eq_of_le_mul_two <;> omega
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, hssum]
    exact bne_self_eq_false _
  change (!(ConditionHolds .VS (Carbon.addPState 0#64 y))) = true
  rw [hvs]; rfl

private theorem msb_true_of_ge_pow63 {x : BitVec 64} (h : 2 ^ 63 ≤ x.toNat) :
    x.msb = true := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond]
  have hlt := x.isLt
  simp only [decide_eq_true_eq]; split <;> omega

/-- Diverging `AbiSpec` for `<SystemTime as Add<Duration>>::add(UNIX_EPOCH, durSecs)` when
`2 ^ 63 ≤ durSecs.toNat` (invoking `core::option::expect_failed`). -/
@[expose] def systemTimeAddOverflowSpec (durSecs : BitVec 64) (panicStack : Nat) : AbiSpec where
  stackNeed := 256 + panicStack
  pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x2 = durSecs⌝
  post := fun _ _ => ⌜False⌝

@[simp] theorem systemTimeAddOverflowSpec_frameX16 (durSecs : BitVec 64) (panicStack : Nat) :
    (systemTimeAddOverflowSpec durSecs panicStack).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem systemTimeAddOverflowSpec_frameX30 (durSecs : BitVec 64) (panicStack : Nat) :
    (systemTimeAddOverflowSpec durSecs panicStack).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem system_time_add_epoch_overflow_diverge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (durSecs : BitVec 64) (panicStack : Nat) (hge : 2 ^ 63 ≤ durSecs.toNat)
    (rt : RuntimeSatisfiesModule pl) (hpl2 : ProtocolPlacement2 pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr systemTimeAddSym) ctx
      (systemTimeAddOverflowSpec durSecs panicStack) := by
  rw [rt.placement.sym_system_time_add]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl2.ven_system_time_add_expect
  have hexp := rt.rust_panic_wrappers_ok.option_expect_failed_ok panicStack emp hrt hhook
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [systemTimeAddOverflowSpec]
  apply Reaches.assert_pure (φ := rb.x0 = 0#64 ∧ rb.x2 = durSecs) (by sep_frame)
  rintro ⟨hx0, hx2⟩
  have hvc : ConditionHolds .VC (Carbon.addPState 0#64 durSecs) = true :=
    conditionHolds_VC_zero_add durSecs
  have hmsb : durSecs.msb = true := msb_true_of_ge_pow63 hge
  sym_steps 5
  rw [hx0, hx2, hvc, hmsb]
  sym_branch
  sym_stack_alloc 16
  sym_steps
  sym_call hexp
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8,
        w64_off8, le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]))

private theorem optPendingKyberOwn_head_u64 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option DefsLayout.ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr dq opt ⊢
    ∃ₛ w0 : BitVec 64, ∃ₛ rest : SepProp, ptsToU64 ptr dq w0 ∗ rest := by
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro _
    exact Entails.trans (sepExists_intro _ (ptsTo (ptr + 8#64) dq tail))
      (sepExists_intro (fun w => ∃ₛ r, ptsToU64 ptr dq w ∗ r) vecNoneNicheWord)
  | some kp =>
    have hv : RustVecU8Own block ptr dq kp.ciphertext ⊢
        ∃ₛ w0 : BitVec 64, ∃ₛ r1 : SepProp, ptsToU64 ptr dq w0 ∗ r1 := by
      dsimp only [RustVecU8Own]
      apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
      apply pure_sepConj_elim_left; intro _
      exact Entails.trans (sepExists_intro _ _)
        (sepExists_intro (fun w => ∃ₛ r, ptsToU64 ptr dq w ∗ r) (BitVec.ofNat 64 cap))
    dsimp only [OptPendingKyberOwn]
    apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro _
    refine Entails.trans (sepConj_mono_left _ hv) ?_
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro w0
    rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro r1
    rw [Carbon.sepConj_assoc]
    exact Entails.trans (sepExists_intro _ _)
      (sepExists_intro (fun w => ∃ₛ r, ptsToU64 ptr dq w ∗ r) w0)

/-! ## 2. `P067` `SessionState::unacknowledged_pre_key_message_items` (`0x26635c`, `82i`) -/

private def SessionCoreDqFrame (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  ⌜selfPtr.toNat + 0x158 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block selfPtr dq sd.localIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x30#64) dq sd.rootKey ∗
  DefsLayout.VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗
  RustVecU8Own block (selfPtr + 0x60#64) dq sd.aliceBaseKey ∗
  ptsToU32 (selfPtr + 0x148#64) dq sd.sessionVersion ∗
  ptsToU32 (selfPtr + 0x14c#64) dq sd.previousCounter ∗
  ptsToU32 (selfPtr + 0x150#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (selfPtr + 0x154#64) dq sd.localRegistrationId

private def OptPreKeyIdU32Field (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
      ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId
  | some id =>
      ptsToU32 (ptr + 24#64) dq 1#32 ∗ ptsToU32 (ptr + 28#64) dq id

private theorem optPendingPreKeyU32Own_some_eq (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (p : DefsLayout.ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block ptr dq (some p) =
    ∃ₛ padEnd : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
      RustVecU8Own block ptr dq p.baseKey ∗
      OptPreKeyIdU32Field ptr dq p.preKeyId ∗
      ptsToU64 (ptr + 32#64) dq p.timestamp ∗
      ptsToU32 (ptr + 40#64) dq p.signedPreKeyId ∗
      ptsTo (ptr + 44#64) dq padEnd := by
  dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn, OptPreKeyIdU32Field]
  cases p.preKeyId <;> rfl

set_option maxHeartbeats 400000 in
private theorem session_state_unack_items_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hoverflow : ∀ p bk, sd.pendingPreKey = some p → PublicKey.deserialize p.baseKey = .ok bk →
      2 ^ 63 ≤ p.timestamp.toNat →
      432 + panicStack ≤ stackNeed ∧ ProtocolPlacement2 pl ∧
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionUnackItemsAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hro320 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hv48 := hpl.no_veneers sessionUnackItemsAtom.id 0x48
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateUnackItemsU32Spec] at hstack_ge
  have hstack176 : 176 ≤ reqStack := Nat.le_trans hsn hstack_ge
  dsimp only [sessionStateUnackItemsU32Spec]
  have hunpack : SessionStructureU32Own block selfPtr dq sd =
      (SessionCoreDqFrame block selfPtr dq sd ∗
       RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
       OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
       OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
       OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey) := by
    dsimp only [SessionStructureU32Own, DefsLayout.SessionStructureOwn, OptPendingPreKeyU32Own, SessionCoreDqFrame]; sep_perm
  refine Reaches.mono_pre (by rw [hunpack]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hx8, hx0, hsretAl, hsret88⟩
  subst hx8 hx0
  conv in (SessionCoreDqFrame _ _ _ _) => dsimp only [SessionCoreDqFrame]
  sym_open_inv as ⟨hself344⟩
  have hcore_repack :
      (RustVecU8Own block rb.x0 dq sd.localIdentityPublic ∗
       RustVecU8Own block (rb.x0 + 0x18#64) dq sd.remoteIdentityPublic ∗
       RustVecU8Own block (rb.x0 + 0x30#64) dq sd.rootKey ∗
       DefsLayout.VecProtoChainOwn block (rb.x0 + 0x48#64) dq sd.receiverChains ∗
       RustVecU8Own block (rb.x0 + 0x60#64) dq sd.aliceBaseKey ∗
       ptsToU32 (rb.x0 + 0x148#64) dq sd.sessionVersion ∗
       ptsToU32 (rb.x0 + 0x14c#64) dq sd.previousCounter ∗
       ptsToU32 (rb.x0 + 0x150#64) dq sd.remoteRegistrationId ∗
       ptsToU32 (rb.x0 + 0x154#64) dq sd.localRegistrationId) ⊢
      SessionCoreDqFrame block rb.x0 dq sd := by
    dsimp only [SessionCoreDqFrame]; rw [pure_eq_emp hself344, emp_sepConj]; sep_perm
  sep_rw [hcore_repack]
  apply reaches_push_past_ctx_regs
  sym_stack_alloc 176
  stack_frame split (rb.sp - 176#64) [4, 12, 8, 1, 7, 16, 40, 8, 16, 16, 16, 16, 16]
  cases hppk : sd.pendingPreKey with
  | none =>
    rw [show unackEval sd = some none by simp [unackEval, hppk]]
    dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
    sym_open_inv as ⟨ppkTail40, hppk48, hppkTail40⟩
    rw [ptsToUninit_add (addr := rb.x8) (m := 4) (n := 84) (by decide)]
    refine reaches_mat_uninit (rb.x8 + 4#64) 84 (by sep_frame; exact Entails.rfl) fun tail84 ht84 => ?_
    apply reaches_push_past_ctx_regs
    sym_steps to 0x28
    sym_branch heq
    sym_steps
    stack_frame join (rb.sp - 176#64)
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [UnackItemsResultOwn]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail84))
    have hppk_pack : (ptsToU64 (rb.x0 + 0xf8#64) dq vecNoneNicheWord ∗
        ptsTo ((rb.x0 + 0xf8#64) + 8#64) dq ppkTail40) ⊢
        OptPendingPreKeyU32Own block (rb.x0 + 0xf8#64) dq sd.pendingPreKey := by
      rw [hppk]; dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ ppkTail40)
      rw [pure_eq_emp ⟨hppk48, hppkTail40⟩, emp_sepConj]; sep_perm
    sep_rw [hppk_pack]
    rw [hunpack]
    dsimp only [ptsToU32]
    rw [pure_eq_emp ⟨hsret88, ht84⟩, emp_sepConj]
    sep_cancel
  | some p =>
    rw [optPendingPreKeyU32Own_some_eq]
    sym_open_inv as ⟨ppkPad4, hppk48, hppkPad4⟩
    conv in (RustVecU8Own block (rb.x0 + 0xf8#64) dq p.baseKey) => dsimp only [RustVecU8Own]
    sym_open_inv as ⟨capBk, bkPtr, hbkHdr, hbkLe, hbk63, hbkNe, hbkBnd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    obtain ⟨hbk_eq, hbk_slice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hbkLe hbkBnd
    sep_rw [Entails.of_eq hbk_eq]
    have hopk_ex :
        OptPreKeyIdU32Field (rb.x0 + 248#64) dq p.preKeyId ⊢
        ∃ₛ wTag wId : BitVec 32,
          ⌜(ptsTo rb.x8 .full (leBytes32 wTag ++ leBytes32 wId) ⊢
              OptPreKeyIdAt rb.x8 .full p.preKeyId) ∧
            ((ptsToU32 (rb.x0 + 272#64) dq wTag ∗ ptsToU32 (rb.x0 + 276#64) dq wId) ⊢
              OptPreKeyIdU32Field (rb.x0 + 248#64) dq p.preKeyId)⌝ ∗
          ptsToU32 (rb.x0 + 272#64) dq wTag ∗
          ptsToU32 (rb.x0 + 276#64) dq wId := by
      dsimp only [OptPreKeyIdU32Field]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      cases p.preKeyId with
      | none =>
        apply sepExists_elim; intro padId
        apply pure_sepConj_elim_left; intro hpad4
        rcases padId with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | _⟩⟩⟩⟩ <;> simp at hpad4
        have hid32 : leBytes32 (word32OfBytesLE [i0, i1, i2, i3] 0) = [i0, i1, i2, i3] :=
          le32_w32 i0 i1 i2 i3 []
        refine Entails.trans ?_ (sepExists_intro (fun wt => ∃ₛ wi, _) 0#32)
        refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE [i0, i1, i2, i3] 0))
        dsimp only [ptsToU32]; rw [hid32]
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl)
        · exact Entails.rfl
        · dsimp only [OptPreKeyIdAt, ptsToU32]
          refine Entails.trans ?_ (sepExists_intro _ [i0, i1, i2, i3])
          rw [ptsTo_append (by simp), pure_eq_emp ⟨by bv_omega, rfl⟩, emp_sepConj]
          simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
        · refine Entails.trans ?_ (sepExists_intro _ [i0, i1, i2, i3])
          rw [pure_eq_emp (by simp), emp_sepConj]; exact Entails.rfl
      | some id =>
        refine Entails.trans ?_ (sepExists_intro (fun wt => ∃ₛ wi, _) 1#32)
        refine Entails.trans ?_ (sepExists_intro _ id)
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨?_, Entails.rfl⟩ Entails.rfl)
        · exact Entails.rfl
        · dsimp only [OptPreKeyIdAt, ptsToU32]
          rw [ptsTo_append (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
          simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
    sep_rw [hopk_ex]
    apply reaches_push_past_ctx_regs
    apply reaches_push_past_ctx_regs
    sym_open_inv as ⟨wTag, wId, hopk_out, hopk_in⟩
    have hsimd0 : SimdCsEq rb rb := simdCsEq_refl rb
    sym_steps to 0x28
    sym_branch heq
    · exfalso; rw [ofNat64_add_one_ne_zero hbk63] at heq; cases heq
    · sym_steps to 0x48
      have hsp40 : (rb.sp - 176#64 + 48#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
      sym_call (public_key_deserialize_sym_ok (rb.sp - 176#64 + 48#64) bkPtr dq p.baseKey
        hpl hcore hlog hlog_align hlog_bnd)
      have hcs_des := ‹CalleeSavedPreserved _ _›
      have hsimd1 := simdCsEq_step hsimd0 hcs_des
      let bkRem : SepProp :=
        if capBk = 0 then emp
        else if dq = .full then
          ptsToUninit (bkPtr + BitVec.ofNat 64 p.baseKey.length) (capBk - p.baseKey.length) ∗
          block bkPtr capBk
        else emp
      let PpkFrame : SepProp :=
        ptsToU64 (rb.x0 + 248#64) dq (BitVec.ofNat 64 capBk) ∗
        ptsToU64 (rb.x0 + 256#64) dq bkPtr ∗
        ptsToU64 (rb.x0 + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
        ptsTo bkPtr dq p.baseKey ∗
        bkRem ∗
        ptsToU32 (rb.x0 + 272#64) dq wTag ∗
        ptsToU32 (rb.x0 + 276#64) dq wId ∗
        ptsToU32 (rb.x0 + 288#64) dq p.signedPreKeyId ∗
        ptsTo (rb.x0 + 292#64) dq ppkPad4
      have hppk_repack_all :
          (PpkFrame ∗ ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp) ⊢
          OptPendingPreKeyU32Own block (rb.x0 + 0xf8#64) dq sd.pendingPreKey := by
        rw [hppk, optPendingPreKeyU32Own_some_eq]; dsimp only [PpkFrame, bkRem]
        have hvec_bk : (ptsToU64 (rb.x0 + 248#64) dq (BitVec.ofNat 64 capBk) ∗
            ptsToU64 (rb.x0 + 256#64) dq bkPtr ∗
            ptsToU64 (rb.x0 + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
            ptsTo bkPtr dq p.baseKey ∗ bkRem) ⊢
            RustVecU8Own block (rb.x0 + 0xf8#64) dq p.baseKey := by
          dsimp only [RustVecU8Own, bkRem]
          refine Entails.trans ?_ (sepExists_intro _ capBk)
          refine Entails.trans ?_ (sepExists_intro _ bkPtr)
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hbk_eq, pure_eq_emp ⟨hbkHdr, hbkLe, hbk63, hbkNe, hbkBnd⟩, emp_sepConj]; sep_perm
        sep_rw [hvec_bk]; sep_rw [hopk_in]
        refine Entails.trans ?_ (sepExists_intro _ ppkPad4)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [pure_eq_emp ⟨hppk48, hppkPad4⟩, emp_sepConj]; sep_perm
      rcases deser_cases p.baseKey with ⟨bk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
      · rw [hdes]
        by_cases hts63 : p.timestamp.toNat < 2 ^ 63
        · have hwand_ppk :
              (SessionCoreDqFrame block rb.x0 dq sd ∗
               RustVecU8Own block (rb.x0 + 0x78#64) dq sd.pqRatchetState ∗
               OptProtoChainOwn block (rb.x0 + 0x90#64) dq sd.senderChain ∗
               PpkFrame ∗
               ptsToU64 (rb.x0 + 0x118#64) dq p.timestamp) ⊢
              (OptPendingKyberOwn block (rb.x0 + 0x128#64) dq sd.pendingKyberPreKey -∗
               SessionStructureU32Own block rb.x0 dq sd) := by
            apply Carbon.sepImp_intro
            sep_rw [hppk_repack_all]
            rw [hunpack]; sep_perm
          sym_bind_regs rbDes
          have hfold_ppk :
              (ptsToU64 (rb.x0 + 248#64) dq (BitVec.ofNat 64 capBk) ∗
               ptsToU64 (rb.x0 + 256#64) dq bkPtr ∗
               ptsToU64 (rb.x0 + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
               ptsTo bkPtr dq p.baseKey ∗
               bkRem ∗
               ptsTo (rb.x0 + 272#64) dq (leBytes32 wTag) ∗
               ptsTo (rb.x0 + 276#64) dq (leBytes32 wId) ∗
               ptsTo (rb.x0 + 288#64) dq (leBytes32 p.signedPreKeyId) ∗
               ptsTo (rb.x0 + 292#64) dq ppkPad4) ⊢ PpkFrame := by
            dsimp only [PpkFrame, ptsToU32]; sep_perm
          sep_rw [hfold_ppk]
          have htail := unack_ok_some_tail (onExit := onExit) block rb rbDes reqStack dq sd p bk wTag wId
            (SessionCoreDqFrame block rb.x0 dq sd) PpkFrame
            hpl rt hcode hrt hsp (by omega) hstack176 hsretAl hsret88 hts63
            hopk_out hwand_ppk rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd1
          rw [show unackEval sd = some (some (p.preKeyId, sd.pendingKyberPreKey.map (·.preKeyId),
            p.timestamp, 0#32, bk, sd.pendingKyberPreKey.map (·.ciphertext), p.signedPreKeyId)) by
            simp [unackEval, hppk, hdes]]
          cases hpkb : sd.pendingKyberPreKey <;>
            (rw [hpkb] at htail; refine Reaches.mono_pre ?_ htail; sep_perm)
        · obtain ⟨hsn432, hpl2, hhook⟩ := hoverflow p bk hppk hdes (by omega)
          have hvbc := hpl.no_veneers sessionUnackItemsAtom.id 0xbc
          have hstack_ovf : 256 + panicStack ≤ reqStack - 176 := by omega
          have hsp_sub_al : (rb.sp - 176#64).toNat % 16 = 0 := by bv_omega
          dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
          sym_open_inv as ⟨pad7, _, hpad7, _⟩
          rcases list_len32_expand bk.bytes.toList_length with
            ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
             p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hbk_eq⟩
          rw [hbk_eq]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine reaches_mat_uninit (rb.sp - 176#64 + 88#64) 8 (by sep_frame; exact Entails.rfl) fun sc8 hsc8 => ?_
          rcases list_len8_expand hsc8 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
          sep_rw [optPendingKyberOwn_head_u64 block (rb.x0 + 296#64) dq sd.pendingKyberPreKey]
          apply reaches_push_past_ctx_regs
          sym_open_inv as ⟨wKyb0, kybRest⟩
          sym_steps to 0x84
          sym_step; sym_step
          sym_chunk_steps (latch := false) to 0x94; norm_slice
          sym_chunk_steps (latch := false) to 0xa0; norm_slice
          sym_steps to 0xbc
          sym_call (system_time_add_epoch_overflow_diverge p.timestamp panicStack (by omega) rt hpl2 hrt hhook)
          apply Reaches.assert_pure (φ := False) (by sep_frame)
          exact False.elim
      all_goals
        rw [show unackEval sd = none by simp [unackEval, hppk, hdes]]
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]
        sym_open_inv
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have h320_facts : ctx ⊢
            ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat + 39 ≤ 2 ^ 64⌝ ∗
            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded
              lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes := by
          refine Entails.trans (Entails.trans hro320 (Entails.of_eq (pers_dup _)))
            (sepConj_mono ?_ roDataAtomLoaded_noRelocs)
          refine Entails.trans (roDataAtomLoaded_bounds _ _) (Carbon.pure_elim fun ⟨_, hb48⟩ => ?_)
          have hsz39 : lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.size = 39 := by decide
          rw [pure_eq_emp (by omega)]; exact Entails.rfl
        have hctx_dup : ctx ⊢ ctx ∗
            (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat + 39 ≤ 2 ^ 64⌝ ∗
             ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded
               lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes) :=
          Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h320_facts)
        refine Reaches.mono_pre (sepConj_mono_left _ hctx_dup) ?_
        sym_open_inv as ⟨h320_bnd⟩
        rw [ptsToUninit_add (addr := rb.x8) (m := 4) (n := 84) (by decide),
            ptsToUninit_add (addr := rb.x8 + 4#64) (m := 4) (n := 80) (by decide),
            ptsToUninit_add (addr := rb.x8 + 4#64 + 4#64) (m := 16) (n := 64) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_mat_uninit (rb.x8 + 4#64) 4 (by sep_frame; exact Entails.rfl) fun errPad4 hep4 => ?_
        refine reaches_mat_uninit (rb.x8 + 24#64) 64 (by sep_frame; exact Entails.rfl) fun errTail64 het64 => ?_
        apply reaches_push_past_ctx_regs
        apply reaches_push_past_ctx_regs
        sym_steps to 0x54
        sym_step; sym_step
        (try conv in (ptsToU64 (rb.sp - 176#64 + 56#64) _ _) => dsimp only [ptsToU64])
        (try conv in (ptsToU64 (rb.sp - 176#64 + 64#64) _ _) => dsimp only [ptsToU64])
        first
        | (refine reaches_forget_ptsTo (rb.sp - 176#64 + 48#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 49#64) 7 (by sep_frame; exact Entails.rfl) ‹_ = 7› ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 56#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 64#64) 24 (by sep_frame; exact Entails.rfl) ‹_ = 24› ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 16 24 (by decide) (by sep_frame; exact Entails.rfl) ?_)
        | (refine reaches_forget_ptsTo (rb.sp - 176#64 + 48#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 49#64) 7 (by sep_frame; exact Entails.rfl) ‹_ = 7› ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 56#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 58#64) 30 (by sep_frame; exact Entails.rfl) ‹_ = 30› ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 8 2 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 10 30 (by decide) (by sep_frame; exact Entails.rfl) ?_)
        | (refine reaches_forget_ptsTo (rb.sp - 176#64 + 48#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 49#64) 7 (by sep_frame; exact Entails.rfl) ‹_ = 7› ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 56#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 64#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
           refine reaches_forget_ptsTo (rb.sp - 176#64 + 72#64) 16 (by sep_frame; exact Entails.rfl) ‹_ = 16› ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 1 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
           refine reaches_merge_uninit (rb.sp - 176#64 + 48#64) 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_)
        apply reaches_push_past_ctx_regs
        sym_steps
        stack_frame join (rb.sp - 176#64)
        sym_stack_free
        rcases simdCsEq_v8_15 hsimd1 with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
        sym_ret
        refine Entails.trans ?_ (bupd_intro _)
        dsimp only [UnackItemsResultOwn]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun p4 => ∃ₛ t64, ∃ₛ sp, ∃ₛ sb, _) errPad4))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun t64 => ∃ₛ sp, ∃ₛ sb, _) errTail64))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun sp => ∃ₛ sb, _)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id)))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _
          lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes))
        have hid320 : lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId =
            lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id := by decide
        have hlen39 : lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length = 39 := by decide
        rw [hid320, hlen39]
        have hstp_err : ptsTo (rb.x8 + 8#64) .full
            (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) ++
             leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 39#64))) =
            (ptsToU64 (rb.x8 + 8#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) ∗
             ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 39)) := by
          dsimp only [ptsToU64]
          change ptsTo _ .full (_ ++ leBytes64 39#64) = _
          have h := ptsTo_append (addr := rb.x8 + 8#64) (dq := .full)
            (bs1 := leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id))
            (bs2 := leBytes64 39#64) (by simp)
          simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
        rw [hstp_err]
        have hfold_ppk :
            (ptsToU64 (rb.x0 + 248#64) dq (BitVec.ofNat 64 capBk) ∗
             ptsToU64 (rb.x0 + 256#64) dq bkPtr ∗
             ptsToU64 (rb.x0 + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗
             ptsTo bkPtr dq p.baseKey ∗
             bkRem ∗
             ptsTo (rb.x0 + 272#64) dq (leBytes32 wTag) ∗
             ptsTo (rb.x0 + 276#64) dq (leBytes32 wId) ∗
             ptsToU64 (rb.x0 + 280#64) dq p.timestamp ∗
             ptsTo (rb.x0 + 288#64) dq (leBytes32 p.signedPreKeyId) ∗
             ptsTo (rb.x0 + 292#64) dq ppkPad4) ⊢
            OptPendingPreKeyU32Own block (rb.x0 + 0xf8#64) dq sd.pendingPreKey := by
          refine Entails.trans ?_ hppk_repack_all
          dsimp only [PpkFrame, ptsToU32]; sep_perm
        sep_rw [hfold_ppk]
        rw [hunpack]
        dsimp only [ptsToU32]
        rw [pure_eq_emp ⟨hsret88, hep4, het64, h320_ne, by decide, h320_bnd⟩, emp_sepConj]
        sep_cancel

/-- Zero-panic `SessionStructureOwn` contract for `SessionState::unacknowledged_pre_key_message_items`
when a valid deserializable `pendingPreKey` has `timestamp < 2 ^ 63`. -/
theorem session_state_unack_items_ts_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed 0
    (fun p _ hp hdes hge => absurd (hts p hp (by rw [hdes]; rfl)) (by omega))
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_ts_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]
  exact session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_u32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

/-- `SessionStructureOwn` wrapper for `SessionState::unacknowledged_pre_key_message_items` when
`sd.pendingPreKey = none` (`rfl`-identical to `Cli.ExtDepsProtocol2.sessionStateUnackItemsSpec`). -/
theorem session_state_unack_items_none_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hnone : sd.pendingPreKey = none)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    (fun p hp _ => by rw [hnone] at hp; cases hp)
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_none_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hnone : sd.pendingPreKey = none)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed
    (fun p hp _ => by rw [hnone] at hp; cases hp)
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

/-- Full panic-capable `AbiCallOk` contract for `SessionState::unacknowledged_pre_key_message_items`
for arbitrary `sd : ProtoSessionData` (`432 + panicStack ≤ stackNeed`). -/
theorem session_state_unack_items_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hpanic : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true →
      2 ^ 63 ≤ p.timestamp.toNat →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hsn : 432 + panicStack ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack
    (fun p _ hp hdes hge => ⟨hsn, hpl2, hpanic p hp (by rw [hdes]; rfl) hge⟩)
    hpl rt hcore hsess hfmt hrt hlog (by omega) h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hpanic : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true →
      2 ^ 63 ≤ p.timestamp.toNat →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hsn : 432 + panicStack ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]
  exact session_state_unack_items_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack
    hpl hpl2 rt hcore hsess hfmt hrt hlog hpanic hsn h320_ne hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild4c
