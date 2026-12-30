/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import GeneratedLean.VDec.ProtoV5SessionUnackPkmItemsDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::unacknowledged_pre_key_message_items` Entry Proofs (`Protocol.SessionBuild4c`, `P067`)

ProofLib V5 (`MidProg` `wpProgCall`) `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) for
`SessionState::unacknowledged_pre_key_message_items` (`82i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches CodeAtomLoaded RODataAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add sepExists_intro sepExists_elim emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (FnSpecAt atomVeneersLoaded_of_noVeneers)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.RustStd (divergeSpec)
open ProofLib.V4 (Val MemW V4CallSpec SymId CallConvId AllocaId VarId Op envGet)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch FrameChunksAbLayout readCallConvArgs readCallConvRets callConvToCallSig?)
open ProofLib.Core.V5 (MidFn MidProg midAllocaRes progArch wpProgCall wpProgCall_enter wpProgCall_materialize_uninit wpProgOps_call_materialize_uninit wpOps_store_full_pulled_erased wpOps_load_slice_pulled_erased)
open ProofLib.Arm64.V5 (Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt)
open LibsignalBinary.Proofs.Runtime.Defs (systemTimeAddSym systemTimeAddSpec panicWithHookSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPlacement2 ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord PublicKeyAt RustVecU8Own OptProtoChainOwn OptPendingKyberOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn publicKeyDeserializeSym publicKeyDeserializeSpec public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (OptPendingPreKeyU32Own SessionStructureU32Own)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (le32_w32 vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (sessionUnackItemsAtom sessionStateUnackItemsSym OptPreKeyIdAt UnackItemsResultOwn unackEval sessionStateUnackItemsU32Spec sessionStateUnackItemsSpec)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_319Atom)
open LibsignalBinary.Generated.Runtime (rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom)
open GeneratedLean.VDec.ProtoV5SessionUnackPkmItemsDecomp (protoSessionUnackPkmItems_cc protoSessionUnackPkmItems_ccTable protoSessionUnackPkmItems_hints protoSessionUnackPkmItems_l2 protoSessionUnackPkmItems_lowerSoundWith)

/-! ## 1. `SystemTime::add` Epoch Overflow Panic Helper -/

private theorem conditionHolds_VC_zero_add (y : BitVec 64) : ConditionHolds .VC (AtomSep.addPState 0#64 y) = true := by
  simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte]; bv_solve

private theorem msb_true_of_ge_pow63 {x : BitVec 64} (h : 2 ^ 63 ≤ x.toNat) : x.msb = true := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond]; have := x.isLt; simp only [decide_eq_true_eq]; split <;> omega

/-- Diverging `AbiSpec` for `<SystemTime as Add<Duration>>::add(UNIX_EPOCH, durSecs)` when
`2 ^ 63 ≤ durSecs.toNat` (invoking `core::option::expect_failed`). -/
@[expose] def systemTimeAddOverflowSpec (durSecs : BitVec 64) (panicStack : Nat) : AbiSpec where
  stackNeed := 256 + panicStack
  pre := fun rb => ⌜rb.x0 = 0#64 ∧ rb.x2 = durSecs⌝
  post := fun _ _ => ⌜False⌝

#derive_abi_frames systemTimeAddOverflowSpec

theorem system_time_add_epoch_overflow_diverge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (durSecs : BitVec 64) (panicStack : Nat) (hge : 2 ^ 63 ≤ durSecs.toNat)
    (rt : RuntimeSatisfiesModule pl) (hpl2 : ProtocolPlacement2 pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hhook : AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr systemTimeAddSym) ctx
      (systemTimeAddOverflowSpec durSecs panicStack) := by
  rw [rt.placement.sym_system_time_add]
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hpl2.ven_system_time_add_expect
  have hexp := rt.rust_panic_wrappers_ok.option_expect_failed_ok panicStack emp hrt hhook
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [systemTimeAddOverflowSpec]
  apply Reaches.assert_pure (φ := rb.x0 = 0#64 ∧ rb.x2 = durSecs) (by sep_frame); rintro ⟨hx0, hx2⟩
  sym_steps 5; rw [hx0, hx2, conditionHolds_VC_zero_add, msb_true_of_ge_pow63 hge]; sym_branch
  sym_stack_alloc 16; sym_steps; sym_call hexp
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-! ## 2. Layout, Byte-Slice & V5 Helpers -/

private theorem sepEx_l {α} {P : α → SepProp} {Q R : SepProp} (h : ∀ x, (P x ∗ Q) ⊢ R) : (AtomSep.sepExists P ∗ Q) ⊢ R := by rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h
private theorem sepPu_l {φ : Prop} {P Q R : SepProp} (h : φ → (P ∗ Q) ⊢ R) : ((⌜φ⌝ ∗ P) ∗ Q) ⊢ R := by rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left h
private theorem pure_imp {P Q : Prop} (h : P → Q) : (⌜P⌝ : SepProp) ⊢ ⌜Q⌝ := by rw [← AtomSep.sepConj_emp (⌜P⌝), ← AtomSep.sepConj_emp (⌜Q⌝)]; exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left (h hp) Entails.rfl
private theorem sep_unpack_wand {P Q R S T : SepProp} (h1 : P ⊢ Q ∗ R) (h2 : (Q ∗ (Q -∗ T)) ⊢ S) (h3 : R ∗ Q ⊢ T) : P ⊢ S := Entails.trans (Entails.trans h1 (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro h3))) h2

private def SessionCoreDqFrame (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  ⌜selfPtr.toNat + 0x158 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block selfPtr dq sd.localIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x18#64) dq sd.remoteIdentityPublic ∗ RustVecU8Own block (selfPtr + 0x30#64) dq sd.rootKey ∗
  DefsLayout.VecProtoChainOwn block (selfPtr + 0x48#64) dq sd.receiverChains ∗ RustVecU8Own block (selfPtr + 0x60#64) dq sd.aliceBaseKey ∗
  ptsToU32 (selfPtr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (selfPtr + 0x14c#64) dq sd.previousCounter ∗
  ptsToU32 (selfPtr + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (selfPtr + 0x154#64) dq sd.localRegistrationId

private theorem sessionStructureU32Own_eq (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureU32Own block selfPtr dq sd = (SessionCoreDqFrame block selfPtr dq sd ∗ RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
      OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey) := by
  dsimp only [SessionStructureU32Own, DefsLayout.SessionStructureOwn, OptPendingPreKeyU32Own, SessionCoreDqFrame]; sep_perm

private def OptPreKeyIdU32Field (ptr : BitVec 64) (dq : Dfrac) : Option (BitVec 32) → SepProp
  | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 24#64) dq 0#32 ∗ ptsTo (ptr + 28#64) dq padId
  | some id => ptsToU32 (ptr + 24#64) dq 1#32 ∗ ptsToU32 (ptr + 28#64) dq id

private theorem optPendingPreKeyU32Own_some_eq (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (p : DefsLayout.ProtoPendingPreKeyData) :
    OptPendingPreKeyU32Own block ptr dq (some p) =
    ∃ₛ padEnd : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
      RustVecU8Own block ptr dq p.baseKey ∗ OptPreKeyIdU32Field ptr dq p.preKeyId ∗
      ptsToU64 (ptr + 32#64) dq p.timestamp ∗ ptsToU32 (ptr + 40#64) dq p.signedPreKeyId ∗ ptsTo (ptr + 44#64) dq padEnd := by
  dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn, OptPreKeyIdU32Field]; cases p.preKeyId <;> rfl

private theorem optPreKeyIdU32Field_unpack (sretPtr selfPtr : BitVec 64) (dq : Dfrac)
    (opt : Option (BitVec 32)) (hsret : sretPtr.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdU32Field (selfPtr + 248#64) dq opt ⊢ ∃ₛ wTag wId : BitVec 32,
      ⌜((ptsToU32 sretPtr .full wTag ∗ ptsToU32 (sretPtr + 4#64) .full wId) ⊢ OptPreKeyIdAt sretPtr .full opt) ∧
        ((ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId) ⊢ OptPreKeyIdU32Field (selfPtr + 248#64) dq opt)⌝ ∗
      ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId := by
  dsimp only [OptPreKeyIdU32Field]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  cases opt with
  | none =>
    refine sepExists_elim fun padId => pure_sepConj_elim_left fun hpad4 => ?_
    rcases padId with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | _⟩⟩⟩⟩ <;> simp at hpad4
    refine Entails.trans ?_ (Entails.trans (sepExists_intro _ (word32OfBytesLE [i0, i1, i2, i3] 0)) (sepExists_intro (fun wt => ∃ₛ wi, _) 0#32))
    dsimp only [ptsToU32]; rw [le32_w32 i0 i1 i2 i3 []]
    exact pure_sepConj_intro_left ⟨
      by dsimp only [OptPreKeyIdAt, ptsToU32]; exact Entails.trans (by rw [pure_eq_emp ⟨hsret, rfl⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ [i0, i1, i2, i3]),
      Entails.trans (by rw [pure_eq_emp (by simp), emp_sepConj]; exact Entails.rfl) (sepExists_intro _ [i0, i1, i2, i3])⟩ Entails.rfl
  | some id =>
    refine Entails.trans ?_ (Entails.trans (sepExists_intro _ id) (sepExists_intro (fun wt => ∃ₛ wi, _) 1#32))
    exact pure_sepConj_intro_left ⟨by dsimp only [OptPreKeyIdAt]; rw [pure_eq_emp hsret, emp_sepConj]; exact Entails.rfl, Entails.rfl⟩ Entails.rfl

private theorem optPendingKyber_peek (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (opt : Option DefsLayout.ProtoPendingKyberData) :
    OptPendingKyberOwn block (selfPtr + 0x128#64) dq opt ⊢ ∃ₛ kybW0 : BitVec 64,
      ⌜(opt = none → kybW0 = vecNoneNicheWord) ∧ (∀ kp, opt = some kp → ∃ c < 2 ^ 63, kybW0 = BitVec.ofNat 64 c)⌝ ∗
      ptsToU64 (selfPtr + 0x128#64) dq kybW0 ∗ (ptsToU64 (selfPtr + 0x128#64) dq kybW0 -∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq opt) := by
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]
    refine sepExists_elim fun t24 => pure_sepConj_elim_left fun ht24 => Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    rw [pure_eq_emp ⟨fun _ => rfl, fun _ h => nomatch h⟩, emp_sepConj]
    exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro (Entails.trans (by rw [pure_eq_emp ht24, emp_sepConj]; sep_perm) (sepExists_intro _ t24)))
  | some kp =>
    dsimp only [OptPendingKyberOwn, RustVecU8Own]
    refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun hpad4 => sepEx_l fun capCt => sepEx_l fun ctPtr => sepPu_l fun hct =>
      Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capCt))
    rw [pure_eq_emp (⟨(fun h => nomatch h), (fun _ _ => ⟨capCt, hct.2.2.1, rfl⟩)⟩ :
      (some kp = none → _) ∧ (∀ kp' : DefsLayout.ProtoPendingKyberData, some kp = some kp' → _)), emp_sepConj]
    refine Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro (Entails.trans ?_ (sepExists_intro _ pad4))))
    rw [pure_eq_emp hpad4, emp_sepConj]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (Entails.trans (sepExists_intro _ ctPtr) (sepExists_intro (fun _ => ∃ₛ _, _) capCt)))
    rw [pure_eq_emp hct, emp_sepConj]; sep_perm

private def RustVecFields (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64) (rest : SepProp) : SepProp :=
  ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
  ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ rest

private theorem rustVecFields_repack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) (rest : SepProp) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
     ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ rest ∗
     (RustVecFields ptr dq bs cap bufPtr rest -∗ RustVecU8Own block ptr dq bs)) ⊢ RustVecU8Own block ptr dq bs :=
  Entails.trans (by dsimp only [RustVecFields]; sep_perm) (AtomSep.sepImp_mp (RustVecFields ptr dq bs cap bufPtr rest) _)

private theorem rustVecU8Own_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr dq bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ rest : SepProp,
      ⌜cap < 2 ^ 63 ∧ bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
      ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr dq bs ∗ rest ∗
      (RustVecFields ptr dq bs cap bufPtr rest -∗ RustVecU8Own block ptr dq bs) := by
  dsimp only [RustVecU8Own]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hHdr, hLe, h63, hNe, hBnd⟩ => ?_
  obtain ⟨hEq, hSlice⟩ := vec_slice_borrow (block := block) (dq := dq) hLe hBnd; rw [hEq]
  let r : SepProp := if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ r)
    (Entails.trans (sepExists_intro (fun _ => ∃ₛ _, _) bufPtr) (sepExists_intro (fun _ => ∃ₛ _ _, _) cap)))
  rw [pure_eq_emp ⟨h63, by omega, hNe, hSlice⟩, emp_sepConj]
  refine sep_unpack_wand (Q := RustVecFields ptr dq bs cap bufPtr r) (R := emp)
    (by rw [AtomSep.sepConj_emp]; dsimp only [RustVecFields, r]; sep_perm)
    (by (conv_lhs => arg 1; dsimp only [RustVecFields]); simp only [AtomSep.sepConj_assoc]; exact Entails.rfl) ?_
  rw [emp_sepConj]; dsimp only [RustVecFields, r]
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ bufPtr) (sepExists_intro (fun _ => ∃ₛ _, _) cap))
  rw [hEq, pure_eq_emp ⟨hHdr, hLe, h63, hNe, hBnd⟩, emp_sepConj]; sep_perm

private def PpkSomeFields (selfPtr : BitVec 64) (dq : Dfrac)
    (p : DefsLayout.ProtoPendingPreKeyData) (capBk : Nat) (bkPtr : BitVec 64) (wTag wId : BitVec 32) : SepProp :=
  ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
  ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
  ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId ∗
  ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId

private theorem ppkSomeFields_repack (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (p : DefsLayout.ProtoPendingPreKeyData) (capBk : Nat) (bkPtr : BitVec 64) (wTag wId : BitVec 32) :
    (ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
     ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
     ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId ∗
     ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
     (PpkSomeFields selfPtr dq p capBk bkPtr wTag wId -∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p))) ⊢
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) :=
  Entails.trans (by dsimp only [PpkSomeFields]; sep_perm) (AtomSep.sepImp_mp (PpkSomeFields selfPtr dq p capBk bkPtr wTag wId) _)

private theorem optPendingPreKeyU32Own_some_unpack (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (p : DefsLayout.ProtoPendingPreKeyData) (hsret : sretPtr.toNat + 8 ≤ 2 ^ 64) :
    OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p) ⊢ ∃ₛ capBk : Nat, ∃ₛ bkPtr : BitVec 64, ∃ₛ wTag wId : BitVec 32,
      ⌜capBk < 2 ^ 63 ∧ p.baseKey.length < 2 ^ 63 ∧ bkPtr.toNat + p.baseKey.length ≤ 2 ^ 64 ∧
        ((ptsToU32 sretPtr .full wTag ∗ ptsToU32 (sretPtr + 4#64) .full wId) ⊢ OptPreKeyIdAt sretPtr .full p.preKeyId)⌝ ∗
      ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
      ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
      ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId ∗
      ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
      (PpkSomeFields selfPtr dq p capBk bkPtr wTag wId -∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p)) := by
  rw [optPendingPreKeyU32Own_some_eq]
  refine sepExists_elim fun ppkPad4 => pure_sepConj_elim_left fun ⟨hppk48, hppkPad4⟩ => ?_
  sep_rw [rustVecU8Own_unpack block (selfPtr + 0xf8#64) dq p.baseKey]
  refine sepEx_l fun capBk => sepEx_l fun bkPtr => sepEx_l fun vecRest => sepPu_l fun ⟨hbk63, hbkLen63, _, hbkSliceBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [optPreKeyIdU32Field_unpack sretPtr selfPtr dq p.preKeyId hsret]
  refine sepEx_l fun wTag => sepEx_l fun wId => sepPu_l fun ⟨hopk_out, hopk_in⟩ => ?_
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ wId) (Entails.trans (sepExists_intro (fun _ => ∃ₛ _, _) wTag)
    (Entails.trans (sepExists_intro (fun _ => ∃ₛ _ _, _) bkPtr) (sepExists_intro (fun _ => ∃ₛ _ _ _, _) capBk))))
  rw [pure_eq_emp ⟨hbk63, hbkLen63, hbkSliceBnd, hopk_out⟩, emp_sepConj]
  refine sep_unpack_wand (Q := PpkSomeFields selfPtr dq p capBk bkPtr wTag wId)
    (R := vecRest ∗ (RustVecFields (selfPtr + 248#64) dq p.baseKey capBk bkPtr vecRest -∗ RustVecU8Own block (selfPtr + 248#64) dq p.baseKey) ∗ ptsTo (selfPtr + 292#64) dq ppkPad4)
    (by dsimp only [PpkSomeFields]; sep_perm)
    (by (conv_lhs => arg 1; dsimp only [PpkSomeFields]); simp only [AtomSep.sepConj_assoc]; exact Entails.rfl) ?_
  dsimp only [PpkSomeFields]
  have hv := rustVecFields_repack block (selfPtr + 248#64) dq p.baseKey capBk bkPtr vecRest
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv; sep_rw [hv, hopk_in]
  refine Entails.trans ?_ (sepExists_intro _ ppkPad4); rw [pure_eq_emp ⟨hppk48, hppkPad4⟩, emp_sepConj]; sep_perm

private def KybSomeFields (selfPtr : BitVec 64) (dq : Dfrac)
    (kp : DefsLayout.ProtoPendingKyberData) (ctPtr : BitVec 64) (kybRest : SepProp) : SepProp :=
  ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
  ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ ptsTo ctPtr dq kp.ciphertext ∗ kybRest

private theorem kybSomeFields_repack (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (kp : DefsLayout.ProtoPendingKyberData) (ctPtr : BitVec 64) (kybRest : SepProp) :
    (ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
     ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ ptsTo ctPtr dq kp.ciphertext ∗ kybRest ∗
     (KybSomeFields selfPtr dq kp ctPtr kybRest -∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some kp))) ⊢
    OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some kp) :=
  Entails.trans (by dsimp only [KybSomeFields]; sep_perm) (AtomSep.sepImp_mp (KybSomeFields selfPtr dq kp ctPtr kybRest) _)

private theorem optPendingKyberOwn_some_unpack (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (kp : DefsLayout.ProtoPendingKyberData) :
    OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some kp) ⊢ ∃ₛ ctPtr : BitVec 64, ∃ₛ kybRest : SepProp,
      ⌜kp.ciphertext.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + kp.ciphertext.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
      ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ ptsTo ctPtr dq kp.ciphertext ∗ kybRest ∗
      (KybSomeFields selfPtr dq kp ctPtr kybRest -∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some kp)) := by
  dsimp only [OptPendingKyberOwn]
  refine sepExists_elim fun kybPad4 => pure_sepConj_elim_left fun ⟨hkyb32, hkybPad4⟩ => ?_
  sep_rw [rustVecU8Own_unpack block (selfPtr + 0x128#64) dq kp.ciphertext]
  refine sepEx_l fun capCt => sepEx_l fun ctPtr => sepEx_l fun vecRest => sepPu_l fun ⟨_, hctLen63, hctNe, hctSliceBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let kr : SepProp := ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 capCt) ∗ vecRest ∗ ptsTo (selfPtr + 324#64) dq kybPad4 ∗
    (RustVecFields (selfPtr + 296#64) dq kp.ciphertext capCt ctPtr vecRest -∗ RustVecU8Own block (selfPtr + 296#64) dq kp.ciphertext)
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ kr) (sepExists_intro (fun _ => ∃ₛ _, _) ctPtr))
  rw [pure_eq_emp ⟨hctLen63, hctNe, hctSliceBnd⟩, emp_sepConj]
  refine sep_unpack_wand (Q := KybSomeFields selfPtr dq kp ctPtr kr) (R := emp)
    (by rw [AtomSep.sepConj_emp]; dsimp only [KybSomeFields, kr]; sep_perm)
    (by (conv_lhs => arg 1; dsimp only [KybSomeFields]); simp only [AtomSep.sepConj_assoc]; exact Entails.rfl) ?_
  rw [emp_sepConj]; dsimp only [KybSomeFields, kr]
  have hv := rustVecFields_repack block (selfPtr + 296#64) dq kp.ciphertext capCt ctPtr vecRest
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv; sep_rw [hv]
  refine Entails.trans ?_ (sepExists_intro _ kybPad4); rw [pure_eq_emp ⟨hkyb32, hkybPad4⟩, emp_sepConj]; sep_perm

private theorem pu_sp {a b : BitVec 64} {k : Nat} {R : SepProp} (m n : Nat)
    (hr : ptsToUninit b n = R) (h : m + n = k := by decide)
    (hab : a + BitVec.ofNat 64 m = b := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hk : k ≤ 2 ^ 64 := by decide) : ptsToUninit a k = (ptsToUninit a m ∗ R) := by
  rw [← h, ptsToUninit_add (by omega), hab, hr]

private theorem uninit40_peek (dst : BitVec 64) {pad7 b1 b2 : List (BitVec 8)} (n1 n2 : Nat)
    (hp7 : pad7.length = 7) (hb1 : b1.length = n1) (hb2 : b2.length = n2) (h : n1 + n2 = 32) :
    (ptsToU8 dst .full 1#8 ∗ ptsTo (dst + 1#64) .full pad7 ∗ ptsTo (dst + 8#64) .full b1 ∗ ptsTo (dst + 8#64 + BitVec.ofNat 64 n1) .full b2) ⊢
      ptsToU8 dst .full 1#8 ∗ (ptsToU8 dst .full 1#8 -∗ |==> ptsToUninit dst 40) := by
  refine Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
  dsimp only [ptsToU8]
  sep_rw [AtomSep.ptsTo_uninit_of_full dst [1#8], AtomSep.ptsTo_uninit_of_full (dst + 1#64) pad7,
    AtomSep.ptsTo_uninit_of_full (dst + 8#64) b1, AtomSep.ptsTo_uninit_of_full (dst + 8#64 + BitVec.ofNat 64 n1) b2]
  simp only [List.length_singleton, hp7, hb1, hb2]
  rw [show ptsToUninit dst 40 = (ptsToUninit dst 1 ∗ ptsToUninit (dst + 1#64) 7 ∗ ptsToUninit (dst + 8#64) n1 ∗ ptsToUninit (dst + 8#64 + BitVec.ofNat 64 n1) n2) by
    refine pu_sp 1 39 (pu_sp 7 32 (b := dst + 8#64) ?_); rw [show (32 : Nat) = n1 + n2 from h.symm, ptsToUninit_add (by omega)]]
  exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem curvePubKeyResultOwn_err_peek (dst : BitVec 64) (err : CryptoGames.LibsignalSession.SignalProtocolError) :
    CurvePubKeyResultOwn dst .full (.error err) ⊢ ptsToU8 dst .full 1#8 ∗ (ptsToU8 dst .full 1#8 -∗ |==> ptsToUninit dst 40) := by
  dsimp only [CurvePubKeyResultOwn]
  cases err with
  | noKeyTypeIdentifier =>
    refine sepExists_elim fun pad7 => sepExists_elim fun t24 => pure_sepConj_elim_left fun ⟨_, hp7, ht24⟩ =>
      Entails.trans (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
        (uninit40_peek dst 8 24 hp7 (b1 := leBytes64 0#64) (by simp) ht24 rfl)
  | badKeyType t =>
    refine sepExists_elim fun pad7 => sepExists_elim fun t30 => pure_sepConj_elim_left fun ⟨_, hp7, ht30⟩ =>
      Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (uninit40_peek dst 2 30 hp7 (b1 := [1#8, t]) rfl ht30 rfl)
  | badKeyLength n =>
    refine sepExists_elim fun pad7 => sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, hp7, ht16⟩ => ?_
    have h16 : (ptsToU64 (dst + 8#64) .full 2#64 ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 n)) =
        ptsTo (dst + 8#64) .full (leBytes64 2#64 ++ leBytes64 (BitVec.ofNat 64 n)) := by rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, BitVec.add_assoc]; rfl
    exact Entails.trans (by rw [← h16]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (uninit40_peek dst 16 16 hp7 (b1 := leBytes64 2#64 ++ leBytes64 (BitVec.ofNat 64 n)) (by simp) ht16 rfl)
  | _ => rw [← AtomSep.sepConj_emp (⌜False⌝)]; exact pure_sepConj_elim_left False.elim

private theorem wpOps_load_slice_off {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre F : SepProp} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} (hPull : Pre = (ptsTo base dq bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hBound : off + w.bytes ≤ bs.length)
    (hCont : Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg ab (fun o _ => onExit o) rest (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext cfg ab (fun o _ => onExit o) (.load w addrVar :: rest) env k :=
  wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hPull hAddr hBound hCont

private theorem wpOps_store_writeSlice {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre F : SepProp} {base : BitVec 64}
    {bs : List (BitVec 8)} {off n : Nat} {v : Val} (hLen : bs.length = n) (hPull : Pre = (ptsTo base .full bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hVal : envGet env valVar = v)
    (hBound : off + w.bytes ≤ n) (h64 : n ≤ 2 ^ 64)
    (hCont : (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)).length = n →
      (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)) ∗ F) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
      ext cfg ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k := by
  have hSplit : ∀ patch : List (BitVec 8), patch.length = w.bytes →
      ptsTo base .full (bs.take off ++ (patch ++ bs.drop (off + w.bytes))) =
      (ptsTo (base + BitVec.ofNat 64 off) .full patch ∗ ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes))) := by
    intro patch hp; rw [ptsTo_append (by list_solve), ptsTo_append (by list_solve),
      show (bs.take off).length = off by list_solve, hp, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm
  refine wpOps_store_full_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    (a := base + BitVec.ofNat 64 off) (oldBs := (bs.drop off).take w.bytes) (v := v)
    (F := ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes)) ∗ F)
    (by change Pre = (ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take w.bytes) ∗ _)
        conv_lhs => rw [hPull, show bs = bs.take off ++ ((bs.drop off).take w.bytes ++ bs.drop (off + w.bytes)) by list_solve, hSplit _ (by list_solve)]
        sep_perm) hAddr hVal (by list_solve) ?_
  change (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ∗ ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes)) ∗ F) ⊢ _
  rw [show (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ∗ ptsTo base .full (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes)) ∗ F) = (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)) ∗ F) by
    rw [show AtomSep.Pure.writeSlice bs off (Val.encodeLE w v) = bs.take off ++ (Val.encodeLE w v ++ bs.drop (off + w.bytes)) by
      rw [AtomSep.Pure.writeSlice, Val.encodeLE_length, List.append_assoc], hSplit _ (Val.encodeLE_length w v)]; sep_perm]
  exact hCont (by rw [AtomSep.Pure.writeSlice_length (by rw [Val.encodeLE_length]; omega), hLen])

local macro "v5_load_slice " base:term ", " bs:term ", " off:term : tactic => `(tactic| (
  refine wpOps_load_slice_off (base := $base) (dq := .full) (bs := $bs) (off := $off) (by first | rfl | sep_perm) ?_ ?_ ?_
  · simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]; rfl
  · simp only [MemW.bytes]; omega))

local macro "v5_store_slice " base:term ", " off:term ", " n:term ", " v:term ", " hlen:term ", " hnext:ident : tactic => `(tactic| (
  refine wpOps_store_writeSlice (base := $base) (off := $off) (n := $n) (v := $v) $hlen (by first | rfl | sep_perm) ?_ rfl (by decide) (by decide) fun $hnext => ?_
  · simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]; rfl))

private theorem ptsTo_bvInsertBits32 (addr : BitVec 64) (lo hi : BitVec 32) :
    ptsTo addr .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64))) =
      (ptsToU32 addr .full lo ∗ ptsToU32 (addr + 4#64) .full hi) := by
  have h : leBytes64 (ProofLib.V4.bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) = leBytes32 lo ++ leBytes32 hi := by
    simp only [leBytes64, leBytes32, ProofLib.V4.bvInsertBits, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩
  rw [h, ptsTo_append (by simp)]; rfl

private theorem le64_w64_eq {xs : List (BitVec 8)} (h : xs.length = 8) : leBytes64 (word64OfBytesLE xs 0) = xs := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]
private theorem le32_w32_eq {xs : List (BitVec 8)} (h : xs.length = 4) : leBytes32 (word32OfBytesLE xs 0) = xs := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

private theorem writeSlice_buf8_reads (buf8 pk : List (BitVec 8)) (hb : buf8.length = 8) (hpk : pk.length = 32) :
    let b2 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice buf8 0 (leBytes32 (word32OfBytesLE (pk.take 4) 0))) 3 (leBytes32 (word32OfBytesLE ((pk.drop 3).take 4) 0))
    b2.length = 8 ∧ b2.take 4 = pk.take 4 ∧ (b2.drop 3).take 4 = (pk.drop 3).take 4 := ⟨by list_solve, by list_solve, by list_solve⟩

private theorem writeSlice_buf12_read (buf12 pk : List (BitVec 8)) (hb : buf12.length = 12) (hpk : pk.length = 32) :
    let b2 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice buf12 4 (leBytes32 (word32OfBytesLE (pk.take 4) 0))) 7 (leBytes32 (word32OfBytesLE ((pk.drop 3).take 4) 0))
    b2.length = 12 ∧ b2.take 8 = buf12.take 4 ++ pk.take 4 := ⟨by list_solve, by list_solve⟩

private theorem writeSlice_out36_eq (out36 buf12 pk : List (BitVec 8)) (ho : out36.length = 36) (hb : buf12.length = 12) (hpk : pk.length = 32) :
    let w1 := AtomSep.Pure.writeSlice out36 0 (leBytes64 (word64OfBytesLE (buf12.take 4 ++ pk.take 4) 0))
    let w2 := AtomSep.Pure.writeSlice w1 7 (leBytes32 (word32OfBytesLE ((pk.drop 3).take 4) 0))
    let w3 := AtomSep.Pure.writeSlice w2 11 (leBytes64 (word64OfBytesLE ((pk.drop 7).take 8) 0))
    let w4 := AtomSep.Pure.writeSlice w3 19 (leBytes64 (word64OfBytesLE ((pk.drop 15).take 8) 0))
    let w5 := AtomSep.Pure.writeSlice w4 35 [pk[31]'(by omega)]
    AtomSep.Pure.writeSlice w5 27 (leBytes64 (word64OfBytesLE ((pk.drop 23).take 8) 0)) = buf12.take 4 ++ pk := by
  dsimp only
  rw [le64_w64_eq (by simp [hb, hpk]), le32_w32_eq (by simp [hpk]), le64_w64_eq (by simp [hpk]), le64_w64_eq (by simp [hpk]), le64_w64_eq (by simp [hpk]),
    show [pk[31]'(by omega)] = pk.drop 31 by rw [List.drop_eq_getElem_cons (by omega : 31 < pk.length), List.drop_eq_nil_of_le (by omega)],
    show AtomSep.Pure.writeSlice out36 0 (buf12.take 4 ++ pk.take 4) = (buf12.take 4 ++ pk.take 4) ++ out36.drop 8 by list_solve,
    show AtomSep.Pure.writeSlice ((buf12.take 4 ++ pk.take 4) ++ out36.drop 8) 7 ((pk.drop 3).take 4) = (buf12.take 4 ++ pk.take 7) ++ out36.drop 11 by list_solve,
    show AtomSep.Pure.writeSlice ((buf12.take 4 ++ pk.take 7) ++ out36.drop 11) 11 ((pk.drop 7).take 8) = (buf12.take 4 ++ pk.take 15) ++ out36.drop 19 by list_solve,
    show AtomSep.Pure.writeSlice ((buf12.take 4 ++ pk.take 15) ++ out36.drop 19) 19 ((pk.drop 15).take 8) = (buf12.take 4 ++ pk.take 23) ++ out36.drop 27 by list_solve,
    show AtomSep.Pure.writeSlice ((buf12.take 4 ++ pk.take 23) ++ out36.drop 27) 35 (pk.drop 31) = (buf12.take 4 ++ pk.take 23) ++ ((out36.drop 27).take 8 ++ pk.drop 31) by list_solve,
    AtomSep.Pure.writeSlice, show ((pk.drop 23).take 8).length = 8 by simp [hpk],
    show (buf12.take 4 ++ pk.take 23 ++ ((out36.drop 27).take 8 ++ pk.drop 31)).take 27 = buf12.take 4 ++ pk.take 23 by list_solve,
    show (buf12.take 4 ++ pk.take 23 ++ ((out36.drop 27).take 8 ++ pk.drop 31)).drop (27 + 8) = pk.drop 31 by list_solve]
  simp only [List.append_assoc]
  rw [show (pk.drop 23).take 8 ++ pk.drop 31 = pk.drop 23 by rw [show pk.drop 31 = (pk.drop 23).drop 8 by rw [List.drop_drop], List.take_append_drop], List.take_append_drop]

private theorem ab96_split_ok (a : BitVec 64) :
    ptsToUninit a 96 = (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 12 ∗ ptsToUninit (a + 16#64) 8 ∗
      ptsToUninit (a + 24#64) 1 ∗ ptsToUninit (a + 25#64) 23 ∗ ptsToUninit (a + 48#64) 40 ∗ ptsToUninit (a + 88#64) 8) :=
  pu_sp 4 92 <| pu_sp 12 80 <| pu_sp 8 72 <| pu_sp 1 71 <| pu_sp 23 48 <| pu_sp 40 8 rfl

private theorem reclaim_ab96 (a : BitVec 64) {b12 b8 : List (BitVec 8)} (hb12 : b12.length = 12) (hb8 : b8.length = 8)
    (v16 : BitVec 64) (v24 : BitVec 8) :
    (ptsToUninit a 4 ∗ ptsTo (a + 4#64) .full b12 ∗ ptsToU64 (a + 16#64) .full v16 ∗ ptsToU8 (a + 24#64) .full v24 ∗
     ptsToUninit (a + 25#64) 23 ∗ ptsToUninit (a + 48#64) 40 ∗ ptsTo (a + 88#64) .full b8) ⊢ |==> ptsToUninit a 96 := by
  dsimp only [ptsToU64, ptsToU8]
  sep_rw [AtomSep.ptsTo_uninit_of_full (a + 4#64) b12, AtomSep.ptsTo_uninit_of_full (a + 16#64) (leBytes64 v16),
    AtomSep.ptsTo_uninit_of_full (a + 24#64) [v24], AtomSep.ptsTo_uninit_of_full (a + 88#64) b8]
  simp only [hb12, AtomSep.Pure.leBytes64_length, List.length_singleton, hb8]
  rw [ab96_split_ok a]; exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem ofNat64_add1_ne_zero {c : Nat} (h : c < 2 ^ 63) : (BitVec.ofNat 64 c + 1#64 == 0#64) = false := by
  have hlt : BitVec.ofNat 64 c < 0x8000000000000000#64 := by simp [BitVec.lt_def]; omega
  revert hlt; generalize BitVec.ofNat 64 c = x; intro hlt; bv_solve

/-! ## 3. ProofLib V5 (`MidProg`) Linking & Hoisted Block Proofs -/

private def unackSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr publicKeyDeserializeSym | 1 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id
  | 2 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_319Atom.id | 3 => pl.symAddr systemTimeAddSym
  | 4 => pl.atomAddr sessionUnackItemsAtom.id | _ => 0#64

private def unackStackOf (mcs : Nat) : SymId → Nat | 3 => mcs | 4 => 176 + mcs | _ => 0

private def unackMidFn : MidFn :=
  ⟨protoSessionUnackPkmItems_l2, 0, FrameChunksAbLayout protoSessionUnackPkmItems_hints.frameSize protoSessionUnackPkmItems_hints.chunks⟩

private def unackProg : MidProg := MidProg.empty.add 4 unackMidFn

private theorem unack_allocas_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic protoSessionUnackPkmItems_l2.allocas ab = (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) := by
  rw [show protoSessionUnackPkmItems_l2.allocas = [{ size := 96, align := 16 }] from rfl]
  dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
  change (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ emp) = _; rw [AtomSep.sepConj_emp]

private theorem unack_enter_alloca {R Q : SepProp} (ab : AllocaId → BitVec 64)
    (h : (ab 0).toNat + 96 ≤ 2 ^ 64 → (ptsToUninit (ab 0) 96 ∗ R) ⊢ Q) :
    AtomSep.IPM.IpmLogic.sepConj R (midAllocaRes arm64V4Arch.logic unackMidFn.fn.allocas ab) ⊢ Q := by
  change (R ∗ midAllocaRes arm64V4Arch.logic protoSessionUnackPkmItems_l2.allocas ab) ⊢ Q
  rw [unack_allocas_eq ab, AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem unack_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx) (mcs : Nat) (hSym : ext.symAddr = unackSymAddr pl) (hCc : ext.callConvs = protoSessionUnackPkmItems_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (unackStackOf mcs) .sysv) (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) :
    Arm64ProgLinked onExit ctx unackProg ext (unackStackOf mcs) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionUnackItemsAtom pl := Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded sessionUnackItemsAtom pl := by
    rw [← AtomSep.sepConj_emp ctx]
    exact Entails.trans (AtomSep.sepConj_mono Entails.rfl (atomVeneersLoaded_of_noVeneers (hpl.no_veneers sessionUnackItemsAtom.id))) (by sep_cancel)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCc]; rfl) fun envCtx hEnvSym _ _ hEnvCalls => ?_
  rw [hSym]; refine protoSessionUnackPkmItems_lowerSoundWith onExit pl ctx envCtx mcs (fun d => unackStackOf mcs d.sym) hcode hven ?_ ?_ ?_
  · intro d hd; simp only [protoSessionUnackPkmItems_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl; exact Nat.zero_le _; exact le_rfl
  · intro desc calleeCc sig spec hd hLk hSig hCall
    simp only [protoSessionUnackPkmItems_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> refine ⟨rfl, ?_⟩
    · simpa only [hSym, unackSymAddr, publicKeyDeserializeSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 0 1 calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall
    · simpa only [hSym, unackSymAddr, systemTimeAddSym, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 3 2 calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall
  · intro desc hd; simp only [protoSessionUnackPkmItems_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp only [hEnvSym, hSym, unackSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl

private def deserV4Spec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre | [.int .w64 slicePtr, .int .w64 lenW, .int .w64 sretPtr] =>
        ⌜lenW = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dq bs
      | _ => ⌜False⌝
  post | [.int .w64 slicePtr, _, .int .w64 sretPtr], [] => ptsTo slicePtr dq bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs)
       | _, _ => ⌜False⌝

private theorem deser_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? (protoSessionUnackPkmItems_ccTable.lookup 1 |>.get (by rfl)) 0 .sysv = some sig)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr publicKeyDeserializeSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (deserV4Spec dq bs)) := by
  let spec : AbiSpec := ⟨0, fun rb => (publicKeyDeserializeSpec rb.x8 rb.x0 dq bs).pre rb, fun rb rb' => (publicKeyDeserializeSpec rb.x8 rb.x0 dq bs).post rb rb'⟩
  have hok : AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx spec := fun rb req hsp hge =>
    public_key_deserialize_sym_ok rb.x8 rb.x0 dq bs hpl hcore hlog hlog_align hlog_bnd rb req hsp hge
  refine abiCallOk_seam_fnSpecAt hSig le_rfl (fun rb => ?_) (fun _ _ => Entails.rfl) hok
  dsimp only [deserV4Spec, spec, publicKeyDeserializeSpec, readCallConvArgs]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => by rw [pure_eq_emp ⟨rfl, rfl, h1, h2, h3, h4⟩, emp_sepConj]; exact Entails.rfl

private def sysTimeV4Spec (ts : BitVec 64) : V4CallSpec SepProp where
  cc := 2
  pre | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 _] => ⌜x0 = 0#64 ∧ x1.truncate 32 = 0#32 ∧ x2 = ts ∧ x3.truncate 32 = 0#32⌝ | _ => ⌜False⌝
  post | _, [.int .w64 r0, .int .w64 r1] => ⌜ts.toNat < 2 ^ 63 ∧ r0 = ts ∧ r1.truncate 32 = 0#32⌝ | _, _ => ⌜False⌝

private theorem sysTime_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ts : BitVec 64) (panicStack : Nat) {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? (protoSessionUnackPkmItems_ccTable.lookup 2 |>.get (by rfl)) (if 2 ^ 63 ≤ ts.toNat then 256 + panicStack else 0) .sysv = some sig)
    (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hovf : 2 ^ 63 ≤ ts.toNat → ProtocolPlacement2 pl ∧ AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr systemTimeAddSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (sysTimeV4Spec ts)) := by
  by_cases hge : 2 ^ 63 ≤ ts.toNat
  · obtain ⟨hpl2, hhook⟩ := hovf hge; simp only [hge, ↓reduceIte] at hSig
    refine abiCallOk_seam_fnSpecAt hSig le_rfl (fun _ => by exact pure_imp fun ⟨h0, _, h2, _⟩ => ⟨h0, h2⟩) (fun _ _ => ?_)
      (system_time_add_epoch_overflow_diverge ts panicStack hge rt hpl2 hrt hhook)
    dsimp only [sysTimeV4Spec, systemTimeAddOverflowSpec, readCallConvArgs, readCallConvRets]
    rw [← AtomSep.sepConj_emp (⌜False⌝)]; exact pure_sepConj_elim_left False.elim
  · have hlt : ts.toNat < 2 ^ 63 := by omega
    simp only [hge, ↓reduceIte] at hSig
    refine abiCallOk_seam_fnSpecAt hSig le_rfl (fun _ => by
        exact pure_imp fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2, h3, by change 0 < 1000000000; omega, by change 0 < 1000000000; omega, hlt, by
          rw [show (0#64 : BitVec 64).toInt = 0 from rfl]; simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, show 0 < 1000000000 by decide, ↓reduceIte]; omega⟩)
      (fun _ _ => ?_) (rt.system_time_add_ok ⟨0#64, 0#32⟩ ts 0#32 hrt)
    dsimp only [sysTimeV4Spec, systemTimeAddSpec, Runtime.Defs.systemTimeAddPure, readCallConvArgs, readCallConvRets, List.map, Arm64Loc.readMachineRegs]
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, show 0 < 1000000000 by decide, ↓reduceIte, BitVec.zero_add]
    exact pure_imp fun ⟨hr0, hr1⟩ => ⟨hlt, hr0, hr1⟩

private def unackV4Spec (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : V4CallSpec SepProp where
  cc := 0
  pre | [.int .w64 sretVal, .int .w64 selfVal] => ⌜sretVal = sretPtr ∧ selfVal = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd
      | _ => ⌜False⌝
  post _ _ := (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd 0).post default default

private theorem unack_abiCallOk_of_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed mcs : Nat) (ext : Arm64EnvCtx) (hSym : ext.symAddr = unackSymAddr pl) (hCc : ext.callConvs = protoSessionUnackPkmItems_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (unackStackOf mcs) .sysv) (hpl : ProtocolPlacementCore pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hStack : 176 + mcs ≤ stackNeed)
    (hWp : sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x58 ≤ 2 ^ 64 →
      (ctx ∗ ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd) ⊢
      wpProgCall arm64V4Arch .erased unackProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        4 0 [.int .w64 sretPtr, .int .w64 selfPtr] (fun _ => (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd 0).post default default)) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) := by
  have hOk0 : AbiCallOk onExit (ext.symAddr 4) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoSessionUnackPkmItems_cc (176 + mcs) (unackV4Spec block sretPtr selfPtr dq sd)) .sysv := by
    refine abiCallOk_of_wpProgCall_ctx (ccId := 0) (tp := 0#64) (unack_linked ext mcs hSym hCc hExt hpl hsess) (by rw [hCc]; rfl) rfl fun args => ?_
    dsimp only [unackV4Spec]; split
    · rename_i sretVal selfVal
      refine Entails.trans (show _ ⊢ (⌜sretVal = sretPtr ∧ selfVal = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
          (ctx ∗ ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd)) by sep_perm)
        (pure_sepConj_elim_left fun ⟨hsret, hself, hal, hbnd⟩ => by subst sretVal selfVal; exact hWp hal hbnd)
    · exact Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_sepConj_elim_left False.elim)
  rw [hSym] at hOk0; intro rb reqStack hsp hstack_ge
  refine AtomSep.Reaches.mono_pre ?_ (hOk0 rb reqStack hsp (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, sessionStateUnackItemsU32Spec] at hstack_ge ⊢; omega))
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, unackV4Spec, sessionStateUnackItemsU32Spec, readCallConvArgs, protoSessionUnackPkmItems_cc, List.map, Arm64Loc.readMachineRegs]; sep_perm

private abbrev unackRetPost (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun _ => |==> (midAllocaRes arm64V4Arch.logic protoSessionUnackPkmItems_l2.allocas ab ∗
    (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd 0).post default default)

private abbrev unackWpBlock (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (ab : AllocaId → BitVec 64) :
    ProofLib.V4.BlockId → List Val → SepProp :=
  ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased unackProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } protoSessionUnackPkmItems_l2 ab
    (unackRetPost block sretPtr selfPtr dq sd ab) (unackRetPost block sretPtr selfPtr dq sd ab) (fun o _ => onExit o)

private def KyberCtOut (sretPtr : BitVec 64) : Option (BitVec 64 × List (BitVec 8)) → SepProp
  | none => ∃ₛ tail8, ⌜tail8.length = 8⌝ ∗ ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗ ptsTo (sretPtr + 0x48#64) .full tail8
  | some (p', bs') => ⌜p' ≠ 0#64 ∧ bs'.length < 2 ^ 63 ∧ p'.toNat + bs'.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (sretPtr + 0x40#64) .full p' ∗ ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 bs'.length)

private structure UnackOkBuf (sretPtr : BitVec 64) (ab : AllocaId → BitVec 64)
    (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey) (wTag wId : BitVec 32) where
  out36 : List (BitVec 8)
  padEnd4 : List (BitVec 8)
  buf12 : List (BitVec 8)
  buf8 : List (BitVec 8)
  pk : List (BitVec 8)
  hprops : sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ (ab 0).toNat + 96 ≤ 2 ^ 64 ∧ out36.length = 36 ∧ padEnd4.length = 4 ∧
    buf12.length = 12 ∧ pk.length = 32 ∧ bk.bytes.toList = pk ∧ buf8.length = 8 ∧ buf8.take 4 = pk.take 4 ∧ (buf8.drop 3).take 4 = (pk.drop 3).take 4
  hopk_out : (ptsToU32 sretPtr .full wTag ∗ ptsToU32 (sretPtr + 4#64) .full wId) ⊢ OptPreKeyIdAt sretPtr .full p.preKeyId

private def SretOkRes (sretPtr : BitVec 64) (out36 padEnd4 : List (BitVec 8)) : SepProp :=
  ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
  ptsToUninit (sretPtr + 24#64) 4 ∗ ptsTo (sretPtr + 28#64) .full out36 ∗ ptsToUninit (sretPtr + 64#64) 8 ∗
  ptsToUninit (sretPtr + 72#64) 8 ∗ ptsToUninit (sretPtr + 80#64) 4 ∗ ptsTo (sretPtr + 84#64) .full padEnd4

private def SretErrRes (sretPtr : BitVec 64) (ep4 et64 : List (BitVec 8)) : SepProp :=
  ptsToUninit sretPtr 4 ∗ ptsTo (sretPtr + 4#64) .full ep4 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗ ptsTo (sretPtr + 24#64) .full et64

private def Ab96Res (ab : AllocaId → BitVec 64) (buf12 buf8 : List (BitVec 8)) : SepProp :=
  ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full buf12 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
  ptsToUninit (ab 0 + 24#64) 1 ∗ ptsToUninit (ab 0 + 25#64) 23 ∗ ptsTo (ab 0 + 88#64) .full buf8

private def UnackDeserOkRes (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey)
    (capBk : Nat) (bkPtr : BitVec 64) (buf12 buf8 desPad7 : List (BitVec 8)) (wTag wId : BitVec 32) : SepProp :=
  SessionCoreDqFrame block selfPtr dq sd ∗ RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey ∗
  ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
  ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
  ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId ∗
  ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
  (PpkSomeFields selfPtr dq p capBk bkPtr wTag wId -∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq (some p)) ∗
  Ab96Res ab buf12 buf8 ∗ ptsToU8 (ab 0 + 48#64) .full 0#8 ∗ ptsTo (ab 0 + 49#64) .full bk.bytes.toList ∗ ptsTo (ab 0 + 81#64) .full desPad7

private def UnackOkBuf.res {sretPtr ab p bk wTag wId} (b : UnackOkBuf sretPtr ab p bk wTag wId) : SepProp :=
  SretOkRes sretPtr b.out36 b.padEnd4 ∗ ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full b.buf12 ∗
  ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE ((b.pk.drop 23).take 8) 0) ∗
  ptsToU8 (ab 0 + 24#64) .full (b.pk[31]'(by have := b.hprops.2.2.2.2.2.1; omega)) ∗
  ptsToUninit (ab 0 + 25#64) 23 ∗ ptsToUninit (ab 0 + 48#64) 40 ∗ ptsTo (ab 0 + 88#64) .full b.buf8

private theorem block7_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey) (wTag wId : BitVec 32)
    (b : UnackOkBuf sretPtr ab p bk wTag wId) (kpkTag kpkId ctPtr ctLen nsVal : BitVec 64) (hns : nsVal.truncate 32 = 0#32)
    (kpkOpt : Option (BitVec 32)) (ctOpt : Option (BitVec 64 × List (BitVec 8))) (extraPost : SepProp)
    (hkpk_out : (ptsToU32 (sretPtr + 8#64) .full (kpkTag.truncate 32) ∗ ptsToU32 (sretPtr + 12#64) .full (kpkId.truncate 32)) ⊢ OptPreKeyIdAt (sretPtr + 8#64) .full kpkOpt)
    (hct_out : (ptsToU64 (sretPtr + 0x40#64) .full ctPtr ∗ ptsToU64 (sretPtr + 0x48#64) .full ctLen) ⊢ KyberCtOut sretPtr ctOpt)
    (hfinish : (UnackItemsResultOwn sretPtr (some (some ⟨p.preKeyId, kpkOpt, p.timestamp, 0#32, bk, ctOpt, p.signedPreKeyId⟩)) ∗ extraPost) ⊢
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd 0).post default default) :
    (b.res ∗ extraPost) ⊢ unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 7
      [.int .w64 ctPtr, .int .w64 p.timestamp, .int .w64 sretPtr, .int .w64 (ab 0 + 96#64),
       .int .w64 (BitVec.zeroExtend 64 p.signedPreKeyId), .int .w64 (BitVec.zeroExtend 64 wTag), .int .w64 (BitVec.zeroExtend 64 wId),
       .int .w64 nsVal, .int .w64 (word64OfBytesLE ((b.pk.drop 15).take 8) 0),
       .int .w64 (word64OfBytesLE ((b.pk.drop 7).take 8) 0), .int .w64 ctLen, .int .w64 kpkId, .int .w64 kpkTag] := by
  rcases b with ⟨out36, padEnd4, buf12, buf8, pk, ⟨hsret88, hab96, ho36, hpe4, hbuf12, hpk, hpk_eq, hbuf8_len, hbuf8_0, hbuf8_3⟩, hopk_out⟩
  dsimp only [UnackOkBuf.res, SretOkRes]; prog_enter; prog_steps
  v5_load_slice ab 0 + 88#64, buf8, 3; prog_steps
  v5_store_slice ab 0 + 4#64, 4, 12, Val.decodeLE .w32 (buf8.take 4), hbuf12, hb12_1
  v5_store_slice ab 0 + 4#64, 7, 12, Val.decodeLE .w32 ((buf8.drop 3).take 4), hb12_1, hb12_2
  obtain ⟨hb12_len, hb12_t8⟩ := writeSlice_buf12_read buf12 pk hbuf12 hpk
  simp only [hbuf8_0, hbuf8_3, Val.decodeLE, Val.encodeLE, Val.asInt, ↓reduceDIte] at hb12_len hb12_t8 ⊢
  v5_load_slice ab 0 + 4#64, _, 0; prog_steps
  rw [show List.take 0 out36 ++ Val.encodeLE MemW.w64 (Val.decodeLE MemW.w64 (List.take MemW.w64.bytes (List.drop 0 _))) ++ List.drop (0 + 8) out36 =
      AtomSep.Pure.writeSlice out36 0 (Val.encodeLE .w64 (Val.decodeLE .w64 (buf12.take 4 ++ pk.take 4))) by
    rw [List.drop_zero, MemW.bytes, hb12_t8, AtomSep.Pure.writeSlice, Val.encodeLE_length]]
  have hs1 : (AtomSep.Pure.writeSlice out36 0 (Val.encodeLE .w64 (Val.decodeLE .w64 (buf12.take 4 ++ pk.take 4)))).length = 36 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [Val.encodeLE_length, ho36]; decide), ho36]
  v5_store_slice sretPtr + 28#64, 7, 36, Val.int .w32 (word32OfBytesLE ((pk.drop 3).take 4) 0), hs1, hs2; prog_steps
  v5_store_slice sretPtr + 28#64, 11, 36, Val.int .w64 (word64OfBytesLE ((pk.drop 7).take 8) 0), hs2, hs3
  v5_store_slice sretPtr + 28#64, 19, 36, Val.int .w64 (word64OfBytesLE ((pk.drop 15).take 8) 0), hs3, hs4
  v5_store_slice sretPtr + 28#64, 35, 36, Val.int .w8 (pk[31]'(by omega)), hs4, hs5
  v5_store_slice sretPtr + 28#64, 27, 36, Val.int .w64 (word64OfBytesLE ((pk.drop 23).take 8) 0), hs5, hs6; prog_steps
  simp only [Val.decodeLE, Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
  rw [writeSlice_out36_eq out36 buf12 pk ho36 hbuf12 hpk,
    show ptsTo (sretPtr + 28#64) .full (buf12.take 4 ++ pk) = (ptsTo (sretPtr + 28#64) .full (buf12.take 4) ∗ ptsTo (sretPtr + 32#64) .full pk) by
      rw [ptsTo_append (by simp [hbuf12, hpk]), show (buf12.take 4).length = 4 by simp [hbuf12], BitVec.add_assoc]; rfl,
    hns, ptsTo_bvInsertBits32 sretPtr wTag wId, ptsTo_bvInsertBits32 (sretPtr + 8#64) (kpkTag.truncate 32) (kpkId.truncate 32)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpk_at : ptsTo (sretPtr + 32#64) .full pk ⊢ PublicKeyAt (sretPtr + 0x20#64) .full bk := by dsimp only [PublicKeyAt]; rw [hpk_eq, pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hrec := reclaim_ab96 (ab 0) hb12_len hbuf8_len (word64OfBytesLE ((pk.drop 23).take 8) 0) (pk[31]'(by omega))
  dsimp only [unackRetPost]; rw [unack_allocas_eq ab, pure_eq_emp hab96, emp_sepConj]
  have hu_pack : (OptPreKeyIdAt sretPtr .full p.preKeyId ∗ OptPreKeyIdAt (sretPtr + 8#64) .full kpkOpt ∗ ptsToU64 (sretPtr + 0x10#64) .full p.timestamp ∗
      ptsToU32 (sretPtr + 0x18#64) .full 0#32 ∗ ptsTo (sretPtr + 0x1c#64) .full (buf12.take 4) ∗ PublicKeyAt (sretPtr + 0x20#64) .full bk ∗
      KyberCtOut sretPtr ctOpt ∗ ptsToU32 (sretPtr + 0x50#64) .full p.signedPreKeyId ∗ ptsTo (sretPtr + 0x54#64) .full padEnd4) ⊢
      UnackItemsResultOwn sretPtr (some (some ⟨p.preKeyId, kpkOpt, p.timestamp, 0#32, bk, ctOpt, p.signedPreKeyId⟩)) := by
    dsimp only [UnackItemsResultOwn, KyberCtOut]
    refine Entails.trans ?_ (Entails.trans (sepExists_intro _ padEnd4) (sepExists_intro (fun _ => ∃ₛ _, _) (buf12.take 4)))
    rw [pure_eq_emp ⟨hsret88, by simp [hbuf12], hpe4⟩, emp_sepConj]; cases ctOpt with | none => dsimp only; sep_perm | some pv => cases pv; dsimp only; sep_perm
  change _ ⊢ |==> (ptsToUninit (ab 0) 96 ∗ _)
  sep_rw [hopk_out, hkpk_out, hct_out, hpk_at, hrec, hu_pack, hfinish]; exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem block6_none_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey)
    (hppk : sd.pendingPreKey = some p) (hdes : PublicKey.deserialize p.baseKey = .ok bk) (hkyb : sd.pendingKyberPreKey = none)
    (wTag wId : BitVec 32) (b : UnackOkBuf sretPtr ab p bk wTag wId) (nsVal : BitVec 64) (hns : nsVal.truncate 32 = 0#32) :
    (b.res ∗ SessionStructureU32Own block selfPtr dq sd) ⊢ unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 6
      [.int .w64 p.timestamp, .int .w64 sretPtr, .int .w64 (ab 0 + 96#64), .int .w64 (BitVec.zeroExtend 64 p.signedPreKeyId),
       .int .w64 (BitVec.zeroExtend 64 wTag), .int .w64 (BitVec.zeroExtend 64 wId), .int .w64 nsVal,
       .int .w64 (word64OfBytesLE ((b.pk.drop 15).take 8) 0), .int .w64 (word64OfBytesLE ((b.pk.drop 7).take 8) 0)] := by
  prog_enter
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch arm64V4Arch .erased unackProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) fun u_ct hu_ct => ?_; rcases u_ct with ⟨w1, u_ct⟩ | _ | _ <;> cases hu_ct
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := progArch arm64V4Arch .erased unackProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) fun u_kpk hu_kpk => ?_; rcases u_kpk with ⟨w2, u_kpk⟩ | _ | _ <;> cases hu_kpk; prog_steps 2
  refine block7_ok block sretPtr selfPtr dq sd ab p bk wTag wId b 0#64 u_kpk 0#64 u_ct nsVal hns none none (SessionStructureU32Own block selfPtr dq sd) ?_ ?_ ?_
  · dsimp only [OptPreKeyIdAt, ptsToU32]; exact Entails.trans (by rw [pure_eq_emp ⟨by have := b.hprops.1; bv_omega, by simp⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) (sepExists_intro _ (leBytes32 (u_kpk.truncate 32)))
  · dsimp only [KyberCtOut, ptsToU64]; exact Entails.trans (by rw [pure_eq_emp (by simp), emp_sepConj]; sep_perm) (sepExists_intro _ (leBytes64 u_ct))
  · dsimp only [sessionStateUnackItemsU32Spec]; rw [show unackEval sd = some (some (p.preKeyId, none, p.timestamp, 0#32, bk, none, p.signedPreKeyId)) by simp [unackEval, hppk, hdes, hkyb]]; exact Entails.rfl

private theorem block5_some_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey) (kp : DefsLayout.ProtoPendingKyberData)
    (hppk : sd.pendingPreKey = some p) (hdes : PublicKey.deserialize p.baseKey = .ok bk)
    (hkyb : sd.pendingKyberPreKey = some kp) (wTag wId : BitVec 32)
    (b : UnackOkBuf sretPtr ab p bk wTag wId) (nsVal : BitVec 64) (hns : nsVal.truncate 32 = 0#32) :
    (b.res ∗ SessionStructureU32Own block selfPtr dq sd) ⊢ unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 5
      [.int .w64 p.timestamp, .int .w64 sretPtr, .int .w64 (ab 0 + 96#64), .int .w64 selfPtr,
       .int .w64 (BitVec.zeroExtend 64 p.signedPreKeyId), .int .w64 (BitVec.zeroExtend 64 wTag), .int .w64 (BitVec.zeroExtend 64 wId),
       .int .w64 nsVal, .int .w64 (word64OfBytesLE ((b.pk.drop 15).take 8) 0), .int .w64 (word64OfBytesLE ((b.pk.drop 7).take 8) 0)] := by
  rw [sessionStructureU32Own_eq, hkyb]; sep_rw [optPendingKyberOwn_some_unpack block selfPtr dq kp]
  refine sepEx_l fun ctPtr => sepEx_l fun kybRest => sepPu_l fun ⟨hctLen63, hctNe, hctSliceBnd⟩ => ?_; prog_enter; prog_steps 8
  let ctRest : SepProp := SessionCoreDqFrame block selfPtr dq sd ∗ RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
    OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
    ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
    ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ kybRest ∗ (KybSomeFields selfPtr dq kp ctPtr kybRest -∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq (some kp))
  have hrestore : (ptsTo ctPtr dq kp.ciphertext ∗ ctRest) ⊢ SessionStructureU32Own block selfPtr dq sd := by
    rw [sessionStructureU32Own_eq, hkyb]; dsimp only [ctRest]; sep_rw [kybSomeFields_repack block selfPtr dq kp ctPtr kybRest]; sep_perm
  refine Entails.trans ?_ (block7_ok block sretPtr selfPtr dq sd ab p bk wTag wId b
    1#64 (BitVec.zeroExtend 64 kp.preKeyId) ctPtr (BitVec.ofNat 64 kp.ciphertext.length) nsVal hns
    (some kp.preKeyId) (some (ctPtr, kp.ciphertext)) (ptsTo ctPtr dq kp.ciphertext ∗ ctRest) ?_ ?_ ?_)
  · dsimp only [ctRest]; sep_perm
  · dsimp only [OptPreKeyIdAt]
    rw [show BitVec.truncate 32 1#64 = 1#32 from rfl, show BitVec.truncate 32 (BitVec.zeroExtend 64 kp.preKeyId) = kp.preKeyId by bv_solve,
      pure_eq_emp (by have := b.hprops.1; bv_omega), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  · dsimp only [KyberCtOut]; rw [pure_eq_emp ⟨hctNe, hctLen63, hctSliceBnd⟩, emp_sepConj]; sep_perm
  · dsimp only [sessionStateUnackItemsU32Spec]
    rw [show unackEval sd = some (some (p.preKeyId, some kp.preKeyId, p.timestamp, 0#32, bk, some kp.ciphertext, p.signedPreKeyId)) by simp [unackEval, hppk, hdes, hkyb]]
    refine Entails.trans ?_ (Entails.trans (sepExists_intro _ ctRest) (Entails.trans (sepExists_intro (fun _ => ∃ₛ _, _) dq) (sepExists_intro (fun _ => ∃ₛ _ _, _) ctPtr)))
    rw [← emp_sepConj (UnackItemsResultOwn _ _ ∗ _)]
    sep_rw [AtomSep.sepImp_intro (P := emp) (Q := ptsTo ctPtr dq kp.ciphertext ∗ ctRest) (by rw [emp_sepConj]; exact hrestore)]; sep_perm

/-! ## 4. Main `SessionState::unacknowledged_pre_key_message_items` Proof -/

private theorem sret88_split_err (a : BitVec 64) :
    ptsToUninit a 88 = (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 4 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 64) :=
  pu_sp 4 84 <| pu_sp 4 80 <| pu_sp 8 72 <| pu_sp 8 64 rfl

private theorem sret88_split_ok (a : BitVec 64) :
    ptsToUninit a 88 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 4 ∗
      ptsToUninit (a + 28#64) 36 ∗ ptsToUninit (a + 64#64) 8 ∗ ptsToUninit (a + 72#64) 8 ∗ ptsToUninit (a + 80#64) 4 ∗ ptsToUninit (a + 84#64) 4) :=
  pu_sp 8 80 <| pu_sp 8 72 <| pu_sp 8 64 <| pu_sp 4 60 <| pu_sp 36 24 <| pu_sp 8 16 <| pu_sp 8 8 <| pu_sp 4 4 rfl

private theorem curveOk_to_uninit40 (dst : BitVec 64) {pk pad7 : List (BitVec 8)} (hpk : pk.length = 32) (hp7 : pad7.length = 7) :
    (ptsToU8 dst .full 0#8 ∗ ptsTo (dst + 1#64) .full pk ∗ ptsTo (dst + 33#64) .full pad7) ⊢ |==> ptsToUninit dst 40 := by
  dsimp only [ptsToU8]
  sep_rw [AtomSep.ptsTo_uninit_of_full dst [0#8], AtomSep.ptsTo_uninit_of_full (dst + 1#64) pk, AtomSep.ptsTo_uninit_of_full (dst + 33#64) pad7]
  simp only [List.length_singleton, hpk, hp7]
  rw [show ptsToUninit dst 40 = (ptsToUninit dst 1 ∗ ptsToUninit (dst + 1#64) 32 ∗ ptsToUninit (dst + 33#64) 7) from pu_sp 1 39 <| pu_sp 32 7 rfl]
  exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem pull_front (P : SepProp) : P ⊢ P := Entails.rfl

private theorem elim_uninit_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → SepProp} (addr : BitVec 64) (len : Nat) {Pre R : SepProp}
    (hPull : Pre = (ptsToUninit addr len ∗ R))
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ wpProgCall arm64V4Arch .erased P ext cfg (fun o _ => onExit o) sym cc args k) :
    Pre ⊢ wpProgCall arm64V4Arch .erased P ext cfg (fun o _ => onExit o) sym cc args k := by
  rw [hPull]; exact wpProgCall_materialize_uninit arm64V4Arch .erased P ext cfg (fun o _ => onExit o) sym cc args k addr len R h

private theorem reclaim_ab96_err (a : BitVec 64) {b12 b8 : List (BitVec 8)} (hb12 : b12.length = 12) (hb8 : b8.length = 8) :
    (ptsToUninit a 4 ∗ ptsTo (a + 4#64) .full b12 ∗ ptsToUninit (a + 16#64) 8 ∗ ptsToUninit (a + 24#64) 1 ∗
     ptsToUninit (a + 25#64) 23 ∗ ptsToU8 (a + 48#64) .full 1#8 ∗
     (ptsToU8 (a + 48#64) .full 1#8 -∗ |==> ptsToUninit (a + 48#64) 40) ∗ ptsTo (a + 88#64) .full b8) ⊢ |==> ptsToUninit a 96 := by
  sep_rw [AtomSep.sepImp_mp (ptsToU8 (a + 48#64) .full 1#8) (|==> ptsToUninit (a + 48#64) 40),
    AtomSep.ptsTo_uninit_of_full (a + 4#64) b12, AtomSep.ptsTo_uninit_of_full (a + 88#64) b8]
  simp only [hb12, hb8]; rw [ab96_split_ok a]; exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem block2_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (err : CryptoGames.LibsignalSession.SignalProtocolError)
    (hppk : sd.pendingPreKey = some p) (hdes : PublicKey.deserialize p.baseKey = .error err)
    (hSym : ext.symAddr = unackSymAddr pl) (hsret88 : sretPtr.toNat + 0x58 ≤ 2 ^ 64) (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64)
    (h320_bnd : (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat + 39 ≤ 2 ^ 64)
    {ep4 et64 buf12 buf8 : List (BitVec 8)} (hep4 : ep4.length = 4) (het64 : et64.length = 64) (hbuf12 : buf12.length = 12) (hbuf8 : buf8.length = 8) :
    (ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes ∗
     SretErrRes sretPtr ep4 et64 ∗ SessionStructureU32Own block selfPtr dq sd ∗ Ab96Res ab buf12 buf8 ∗
     ptsToU8 (ab 0 + 48#64) .full 1#8 ∗ (ptsToU8 (ab 0 + 48#64) .full 1#8 -∗ |==> ptsToUninit (ab 0 + 48#64) 40)) ⊢
    unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 2 [.int .w64 sretPtr] := by
  dsimp only [SretErrRes, Ab96Res]; prog_enter; prog_steps
  dsimp only [unackRetPost]; rw [unack_allocas_eq ab, pure_eq_emp hab96, emp_sepConj]
  sep_rw [reclaim_ab96_err (ab 0) hbuf12 hbuf8]; refine Entails.trans ?_ (bupd_intro _)
  dsimp only [sessionStateUnackItemsU32Spec, ptsToU32, ptsToU64, progArch, ProofLib.Core.V5.midArch, arm64V4Arch, Val.encodeLE]
  rw [hSym]; dsimp only [unackSymAddr]; rw [show unackEval sd = none by simp [unackEval, hppk, hdes]]; dsimp only [UnackItemsResultOwn]
  have h320_len : lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length = 39 := rfl
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono_left _
    (Entails.trans (sepExists_intro _ lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes)
      (Entails.trans (sepExists_intro (fun _ => ∃ₛ _, _) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id))
        (Entails.trans (sepExists_intro (fun _ => ∃ₛ _ _, _) et64) (sepExists_intro (fun _ => ∃ₛ _ _ _, _) ep4))))))
  rw [pure_eq_emp ⟨hsret88, hep4, het64, h320_ne, by omega, by rw [h320_len]; exact h320_bnd⟩, emp_sepConj, h320_len]; sep_perm

private theorem block4_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (ab : AllocaId → BitVec 64) (p : DefsLayout.ProtoPendingPreKeyData) (bk : PublicKey)
    (hppk : sd.pendingPreKey = some p) (hdes : PublicKey.deserialize p.baseKey = .ok bk)
    (hSysCall : ext.calls 3 2 (sysTimeV4Spec p.timestamp)) (capBk : Nat) (bkPtr : BitVec 64) (wTag wId : BitVec 32)
    (hsret88 : sretPtr.toNat + 0x58 ≤ 2 ^ 64) (hab96 : (ab 0).toNat + 96 ≤ 2 ^ 64)
    {out36 padEnd4 buf12 buf8 desPad7 : List (BitVec 8)}
    (ho36 : out36.length = 36) (hpe4 : padEnd4.length = 4) (hbuf12 : buf12.length = 12) (hbuf8 : buf8.length = 8) (hdesPad7 : desPad7.length = 7)
    (hopk_out : (ptsToU32 sretPtr .full wTag ∗ ptsToU32 (sretPtr + 4#64) .full wId) ⊢ OptPreKeyIdAt sretPtr .full p.preKeyId) :
    (SretOkRes sretPtr out36 padEnd4 ∗ UnackDeserOkRes block selfPtr dq sd ab p bk capBk bkPtr buf12 buf8 desPad7 wTag wId) ⊢
    unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 4
      [.int .w64 sretPtr, .int .w64 (ab 0 + 96#64), .int .w64 selfPtr,
       .int .w64 (BitVec.zeroExtend 64 p.signedPreKeyId), .int .w64 (BitVec.zeroExtend 64 wTag), .int .w64 (BitVec.zeroExtend 64 wId)] := by
  dsimp only [UnackDeserOkRes, Ab96Res]
  obtain ⟨pk, hpk_eq, hpk32⟩ : ∃ pk : List (BitVec 8), bk.bytes.toList = pk ∧ pk.length = 32 := ⟨bk.bytes.toList, rfl, bk.bytes.toList_length⟩
  rw [hpk_eq]; prog_enter; prog_steps_block
  v5_load_slice ab 0 + 49#64, pk, 3; prog_steps_block
  v5_load_slice ab 0 + 49#64, pk, 7; prog_steps_block
  v5_load_slice ab 0 + 49#64, pk, 15; prog_steps_block
  rw [show List.take 0 buf8 ++ Val.encodeLE MemW.w32 (Val.decodeLE MemW.w32 (List.take 4 (List.drop 0 pk))) ++ List.drop (0 + 4) buf8 =
      AtomSep.Pure.writeSlice buf8 0 (Val.encodeLE .w32 (Val.decodeLE .w32 (pk.take 4))) by
    simp only [AtomSep.Pure.writeSlice, Val.encodeLE_length, List.drop_zero, MemW.bytes]]
  have hb8_1 : (AtomSep.Pure.writeSlice buf8 0 (Val.encodeLE .w32 (Val.decodeLE .w32 (pk.take 4)))).length = 8 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [Val.encodeLE_length, hbuf8]; decide), hbuf8]
  v5_load_slice ab 0 + 49#64, pk, 31; prog_steps_block
  v5_store_slice ab 0 + 88#64, 3, 8, Val.decodeLE .w32 ((pk.drop 3).take 4), hb8_1, hb8_2; prog_steps_block
  v5_load_slice ab 0 + 49#64, pk, 23
  sep_rw [optPendingKyber_peek block selfPtr dq sd.pendingKyberPreKey]
  refine sepEx_l fun kybW0 => sepPu_l fun ⟨hkyb_none_w, hkyb_some_w⟩ => ?_; prog_steps_block
  have hb8' := writeSlice_buf8_reads buf8 pk hbuf8 hpk32
  simp only [Val.decodeLE, Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte] at hb8' ⊢
  rw [show (List.take 1 (List.drop 31 pk)).getD 0 0#8 = pk[31]'(by omega) by rw [List.drop_eq_getElem_cons (by omega : 31 < pk.length)]; rfl]
  refine ProofLib.Arm64.V5.arm64WpProgOps_call_ext_bupd (spec := sysTimeV4Spec p.timestamp) rfl hSysCall (by
      sep_rw [curveOk_to_uninit40 (ab 0 + 48#64) hpk32 hdesPad7]; refine Entails.trans ?_ (bupd_intro _)
      change _ ⊢ ⌜0#64 = 0#64 ∧ BitVec.truncate 32 0#64 = 0#32 ∧ p.timestamp = p.timestamp ∧ BitVec.truncate 32 0#64 = 0#32⌝ ∗ _
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl⟩ Entails.rfl) fun rets => ?_
  dsimp only [sysTimeV4Spec]; split
  · rename_i r0Val r1Val
    refine pure_sepConj_elim_left fun ⟨_, hr0_ts, hr1_ns⟩ => ?_
    subst r0Val; sep_rw [ppkSomeFields_repack block selfPtr dq p capBk bkPtr wTag wId]; rw [← hppk]
    sep_rw [AtomSep.sepImp_mp (ptsToU64 (selfPtr + 0x128#64) dq kybW0) (OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey)]
    let okBuf : UnackOkBuf sretPtr ab p bk wTag wId := ⟨out36, padEnd4, buf12, _, pk, ⟨hsret88, hab96, ho36, hpe4, hbuf12, hpk32, hpk_eq, hb8'.1, hb8'.2.1, hb8'.2.2⟩, hopk_out⟩
    cases hkyb : sd.pendingKyberPreKey with
    | none =>
      rw [hkyb_none_w hkyb]; prog_steps_block; prog_branch
      refine Entails.trans ?_ (block6_none_ok block sretPtr selfPtr dq sd ab p bk hppk hdes hkyb wTag wId okBuf r1Val hr1_ns)
      rw [sessionStructureU32Own_eq, hkyb]; dsimp only [okBuf, UnackOkBuf.res, ptsToU64, ptsToU8]; sep_cancel
    | some kp =>
      obtain ⟨cKyb, hcKyb63, hcKybEq⟩ := hkyb_some_w kp hkyb
      rw [hcKybEq]; prog_steps_block; rw [ofNat64_add1_ne_zero hcKyb63]; prog_branch
      refine Entails.trans ?_ (block5_some_ok block sretPtr selfPtr dq sd ab p bk kp hppk hdes hkyb wTag wId okBuf r1Val hr1_ns)
      rw [sessionStructureU32Own_eq, hkyb]; dsimp only [okBuf, UnackOkBuf.res, ptsToU64, ptsToU8]; sep_cancel
  · exact pure_sepConj_elim_left False.elim

private theorem unack_some_to_deser {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (p : DefsLayout.ProtoPendingPreKeyData) (extra : SepProp) (hppk : sd.pendingPreKey = some p)
    (hsret8 : sretPtr.toNat + 8 ≤ 2 ^ 64) (hDesCall : ext.calls 0 1 (deserV4Spec dq p.baseKey))
    (hErr : ∀ err, PublicKey.deserialize p.baseKey = .error err → ∀ ab buf12 buf8, (ab 0).toNat + 96 ≤ 2 ^ 64 →
      buf12.length = 12 → buf8.length = 8 →
      (extra ∗ SessionStructureU32Own block selfPtr dq sd ∗ Ab96Res ab buf12 buf8 ∗
       ptsToU8 (ab 0 + 48#64) .full 1#8 ∗ (ptsToU8 (ab 0 + 48#64) .full 1#8 -∗ |==> ptsToUninit (ab 0 + 48#64) 40)) ⊢
      unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 2 [.int .w64 sretPtr])
    (hOk : ∀ bk, PublicKey.deserialize p.baseKey = .ok bk → ∀ ab capBk bkPtr wTag wId buf12 buf8 desPad7,
      (ab 0).toNat + 96 ≤ 2 ^ 64 → buf12.length = 12 → buf8.length = 8 → desPad7.length = 7 →
      ((ptsToU32 sretPtr .full wTag ∗ ptsToU32 (sretPtr + 4#64) .full wId) ⊢ OptPreKeyIdAt sretPtr .full p.preKeyId) →
      (extra ∗ UnackDeserOkRes block selfPtr dq sd ab p bk capBk bkPtr buf12 buf8 desPad7 wTag wId) ⊢
      unackWpBlock onExit ext block sretPtr selfPtr dq sd ab 4
        [.int .w64 sretPtr, .int .w64 (ab 0 + 96#64), .int .w64 selfPtr,
         .int .w64 (BitVec.zeroExtend 64 p.signedPreKeyId), .int .w64 (BitVec.zeroExtend 64 wTag), .int .w64 (BitVec.zeroExtend 64 wId)]) :
    (extra ∗ SessionStructureU32Own block selfPtr dq sd) ⊢
    wpProgCall arm64V4Arch .erased unackProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 4 0 [.int .w64 sretPtr, .int .w64 selfPtr]
      (fun _ => (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd 0).post default default) := by
  rw [sessionStructureU32Own_eq, hppk]; sep_rw [optPendingPreKeyU32Own_some_unpack block sretPtr selfPtr dq p hsret8]
  refine sepEx_l fun capBk => sepEx_l fun bkPtr => sepEx_l fun wTag => sepEx_l fun wId => sepPu_l fun ⟨hbk63, hbkLen63, hbkSliceBnd, hopk_out⟩ => ?_
  refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => unack_enter_alloca ab fun hab96 => ?_
  rw [ab96_split_ok (ab 0)]; prog_enter; prog_steps_block; rw [ofNat64_add1_ne_zero hbk63]; prog_branch; prog_enter; prog_steps_block
  sep_rw [pull_front (ptsToUninit (ab 0 + 4#64) 12)]
  refine wpProgOps_call_materialize_uninit (A := arm64V4Arch) (ab 0 + 4#64) 12 fun buf12 hbuf12 => ?_
  refine elim_uninit_call (ab 0 + 88#64) 8 (by change (_ ∗ _) = _; sep_perm) fun buf8 hbuf8 => ?_
  refine ProofLib.Core.V5.wpProgCall_ext (A := arm64V4Arch) (spec := deserV4Spec dq p.baseKey) rfl hDesCall (by
      change _ ⊢ (⌜BitVec.ofNat 64 p.baseKey.length = BitVec.ofNat 64 p.baseKey.length ∧ p.baseKey.length < 2 ^ 63 ∧
        (ab 0 + 48#64).toNat + 40 ≤ 2 ^ 64 ∧ bkPtr.toNat + p.baseKey.length ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0 + 48#64) 40 ∗ ptsTo bkPtr dq p.baseKey) ∗ _
      rw [pure_eq_emp ⟨rfl, hbkLen63, by bv_omega, hbkSliceBnd⟩, emp_sepConj]; sep_perm) fun rets => ?_
  change ((deserV4Spec dq p.baseKey).post [.int .w64 bkPtr, .int .w64 (BitVec.ofNat 64 p.baseKey.length), .int .w64 (ab 0 + 48#64)] rets ∗ _) ⊢ _
  cases rets with
  | cons _ _ => dsimp only [deserV4Spec]; exact pure_sepConj_elim_left False.elim
  | nil =>
    dsimp only [deserV4Spec]
    cases hdes : PublicKey.deserialize p.baseKey with
    | error err =>
      sep_rw [curvePubKeyResultOwn_err_peek (ab 0 + 48#64) err]; prog_steps 4
      sep_rw [ppkSomeFields_repack block selfPtr dq p capBk bkPtr wTag wId]; rw [← hppk]
      exact Entails.trans (by rw [sessionStructureU32Own_eq]; dsimp only [Ab96Res]; sep_perm) (hErr err hdes ab buf12 buf8 hab96 hbuf12 hbuf8)
    | ok bk =>
      sep_rw [pull_front (CurvePubKeyResultOwn (ab 0 + 48#64) .full (.ok bk))]; dsimp only [CurvePubKeyResultOwn]
      refine sepEx_l fun desPad7 => sepPu_l fun ⟨_, hdesPad7⟩ => ?_; prog_steps 4
      sep_rw [pull_front (PublicKeyAt (ab 0 + 48#64 + 1#64) .full bk)]; dsimp only [PublicKeyAt]
      refine sepPu_l fun _ => ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.trans (by dsimp only [UnackDeserOkRes, Ab96Res]; sep_perm) (hOk bk hdes ab capBk bkPtr wTag wId buf12 buf8 desPad7 hab96 hbuf12 hbuf8 hdesPad7 hopk_out)

private theorem session_state_unack_items_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hoverflow : ∀ p bk, sd.pendingPreKey = some p → PublicKey.deserialize p.baseKey = .ok bk → 2 ^ 63 ≤ p.timestamp.toNat →
      432 + panicStack ≤ stackNeed ∧ ProtocolPlacement2 pl ∧ AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hsn : 176 ≤ stackNeed)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) := by
  cases hppk : sd.pendingPreKey with
  | none =>
    let ext := Arm64EnvCtx.empty (unackSymAddr pl) protoSessionUnackPkmItems_ccTable
    refine unack_abiCallOk_of_wp block sretPtr selfPtr dq sd stackNeed 0 ext rfl rfl (arm64ExtSound_empty _ _ _) hpl hsess hsn fun _ hsret88 => ?_
    refine Entails.trans (show (ctx ∗ _) ⊢ (ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd) by sep_cancel) ?_
    rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 84) (by decide)]
    refine elim_uninit_call (sretPtr + 4#64) 84 (by sep_perm) fun tail84 ht84 => ?_
    rw [sessionStructureU32Own_eq, hppk]; sep_rw [pull_front (OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq none)]
    dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
    refine sepEx_l fun ppkTail40 => sepPu_l fun ⟨hppk48, hppkTail40⟩ => ?_
    refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab _ => unack_enter_alloca ab fun hab96 => ?_
    prog_enter; prog_steps; rw [show (vecNoneNicheWord + 1#64 == 0#64) = true from rfl]; simp only [↓reduceIte]; prog_enter; prog_steps
    change _ ⊢ |==> (midAllocaRes arm64V4Arch.logic protoSessionUnackPkmItems_l2.allocas ab ∗ _)
    rw [unack_allocas_eq ab, pure_eq_emp hab96, emp_sepConj]; refine Entails.trans ?_ (bupd_intro _)
    dsimp only [sessionStateUnackItemsU32Spec]; rw [show unackEval sd = some none by simp [unackEval, hppk]]
    dsimp only [UnackItemsResultOwn, Val.encodeLE, ptsToU32]
    have hppk_pack : (ptsToU64 (selfPtr + 0xf8#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 0xf8#64 + 8#64) dq ppkTail40) ⊢
        OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey := by
      rw [hppk]; dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
      exact Entails.trans (by rw [pure_eq_emp ⟨hppk48, hppkTail40⟩, emp_sepConj]; sep_perm) (sepExists_intro _ ppkTail40)
    sep_rw [hppk_pack]; rw [sessionStructureU32Own_eq]
    exact Entails.trans (by rw [pure_eq_emp ⟨hsret88, ht84⟩, emp_sepConj]; sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail84)))
  | some p =>
    cases hdes : PublicKey.deserialize p.baseKey with
    | error err =>
      have hro320 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom pl := Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
      have h320_pts : ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat + 39 ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes := by
        conv_lhs => rw [AtomSep.pers_dup ctx]
        exact AtomSep.sepConj_mono (Entails.trans (Entails.trans hro320 (roDataAtomLoaded_bounds _ _))
          (pure_imp fun h => by have := h.2; change _ + 39 ≤ 2 ^ 64; omega)) (Entails.trans hro320 (roDataAtomLoaded_noRelocs rfl))
      let ext := (Arm64EnvCtx.empty (unackSymAddr pl) protoSessionUnackPkmItems_ccTable).withCall 0 1 (deserV4Spec dq p.baseKey)
      refine unack_abiCallOk_of_wp block sretPtr selfPtr dq sd stackNeed 0 ext rfl rfl
        (arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) rfl rfl (deser_fnSpecAt dq p.baseKey rfl hpl hcore hlog hlog_align hlog_bnd)) hpl hsess hsn fun _ hsret88 => ?_
      refine Entails.trans (AtomSep.sepConj_mono h320_pts Entails.rfl) ?_; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun h320_bnd => ?_
      rw [sret88_split_err sretPtr]
      refine elim_uninit_call (sretPtr + 4#64) 4 (by sep_perm) fun ep4 hep4 => ?_
      refine elim_uninit_call (sretPtr + 24#64) 64 (by sep_perm) fun et64 het64 => ?_
      exact Entails.trans (by dsimp only [SretErrRes]; sep_perm) (unack_some_to_deser (ext := ext) block sretPtr selfPtr dq sd p
        (ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes ∗ SretErrRes sretPtr ep4 et64)
        hppk (by omega) (Or.inl ⟨rfl, rfl, rfl⟩)
        (fun err' hdes' ab buf12 buf8 hab96 hbuf12 hbuf8 => Entails.trans (by sep_perm)
          (block2_err_ok block sretPtr selfPtr dq sd ab p err' hppk hdes' rfl hsret88 hab96 h320_ne h320_bnd hep4 het64 hbuf12 hbuf8))
        (fun _ hdes' => by rw [hdes] at hdes'; cases hdes'))
    | ok bk =>
      let mcs := if 2 ^ 63 ≤ p.timestamp.toNat then 256 + panicStack else 0
      have hStack : 176 + mcs ≤ stackNeed := if h : 2 ^ 63 ≤ p.timestamp.toNat then by simp only [mcs, h, ↓reduceIte]; have := (hoverflow p bk hppk hdes h).1; omega else by simp only [mcs, h, ↓reduceIte]; omega
      let ext := ((Arm64EnvCtx.empty (unackSymAddr pl) protoSessionUnackPkmItems_ccTable).withCall 0 1 (deserV4Spec dq p.baseKey)).withCall 3 2 (sysTimeV4Spec p.timestamp)
      refine unack_abiCallOk_of_wp block sretPtr selfPtr dq sd stackNeed mcs ext rfl rfl
        (arm64ExtSound_withCall (arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) rfl rfl (deser_fnSpecAt dq p.baseKey rfl hpl hcore hlog hlog_align hlog_bnd))
          rfl rfl (sysTime_fnSpecAt p.timestamp panicStack rfl rt hrt fun hge => let ⟨_, hpl2, hhook⟩ := hoverflow p bk hppk hdes hge; ⟨hpl2, hhook⟩))
        hpl hsess hStack fun _ hsret88 => ?_
      refine Entails.trans (show (ctx ∗ _) ⊢ (ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd) by sep_cancel) ?_
      rw [sret88_split_ok sretPtr]
      refine elim_uninit_call (sretPtr + 28#64) 36 (by sep_perm) fun out36 ho36 => ?_
      refine elim_uninit_call (sretPtr + 84#64) 4 (by sep_perm) fun padEnd4 hpe4 => ?_
      exact Entails.trans (by dsimp only [SretOkRes]; sep_perm) (unack_some_to_deser (ext := ext) block sretPtr selfPtr dq sd p (SretOkRes sretPtr out36 padEnd4)
        hppk (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ hdes' => by rw [hdes] at hdes'; cases hdes')
        (fun bk' hdes' ab capBk bkPtr wTag wId buf12 buf8 desPad7 hab96 hbuf12 hbuf8 hdesPad7 hopk_out =>
          block4_ok block sretPtr selfPtr dq sd ab p bk' hppk hdes' (Or.inl ⟨rfl, rfl, rfl⟩) capBk bkPtr wTag wId hsret88 hab96 ho36 hpe4 hbuf12 hbuf8 hdesPad7 hopk_out))

/-! ## 5. Public Entry Theorems -/

/-- Zero-panic `SessionStructureOwn` contract for `SessionState::unacknowledged_pre_key_message_items`
when a valid deserializable `pendingPreKey` has `timestamp < 2 ^ 63`. -/
theorem session_state_unack_items_ts_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed 0 (fun p _ hp hdes hge => absurd (hts p hp (by rw [hdes]; rfl)) (by omega)) hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_ts_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]; exact session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_u32_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hts : ∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true → p.timestamp.toNat < 2 ^ 63)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_none_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hnone : sd.pendingPreKey = none)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed (fun p hp _ => by rw [hnone] at hp; cases hp) hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_none_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hnone : sd.pendingPreKey = none)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed := by omega)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64 := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd stackNeed) :=
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed (fun p hp _ => by rw [hnone] at hp; cases hp) hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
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
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack (fun p _ hp hdes hge => ⟨hsn, hpl2, hpanic p hp (by rw [hdes]; rfl) hge⟩) hpl rt hcore hsess hfmt hrt hlog (by omega) h320_ne hlog_align hlog_bnd

theorem session_state_unack_items_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hpl2 : ProtocolPlacement2 pl)
    (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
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
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]; exact session_state_unack_items_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack hpl hpl2 rt hcore hsess hfmt hrt hlog hpanic hsn h320_ne hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild4c
