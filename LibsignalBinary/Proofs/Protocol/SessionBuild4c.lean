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
import GeneratedLean.VDec.ProtoSessionUnackPkmItemsDecomp
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::unacknowledged_pre_key_message_items` Entry Proofs (`Protocol.SessionBuild4c`, `P067`)

VDec `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) for
`SessionState::unacknowledged_pre_key_message_items` (`0x26635c`, `82i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim sepConj_mono sepConj_mono_left
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.RustStd (divergeSpec)
open LibsignalBinary.Proofs.Runtime.Defs (systemTimeAddSym systemTimeAddSpec panicWithHookSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPlacement2 ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt RustVecU8Own
  OptProtoChainOwn OptPendingKyberOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  list_len32_expand le32_w32 le64_w64 deser_cases vec_slice_borrow
)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (
  sessionUnackItemsAtom sessionStateUnackItemsSym
  OptPreKeyIdAt UnackItemsResultOwn unackEval
  sessionStateUnackItemsU32Spec sessionStateUnackItemsSpec
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom
)
open LibsignalBinary.Generated.Runtime (
  rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
)
open GeneratedLean.VDec.ProtoSessionUnackPkmItemsDecomp (
  protoSessionUnackPkmItemsMachCFG protoSessionUnackPkmItemsHints protoSessionUnackPkmItemsIR
  protoSessionUnackPkmItems_decompiled protoSessionUnackPkmItems_all64
)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. `SystemTime::add` Epoch Overflow Panic Helper -/

private theorem conditionHolds_VC_zero_add (y : BitVec 64) :
    ConditionHolds .VC (AtomSep.addPState 0#64 y) = true := by
  have hvs : ConditionHolds .VS (AtomSep.addPState 0#64 y) = false := by
    dsimp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfst : (0#65 + (y.zeroExtend 65 + (0#64 : BitVec 64).zeroExtend 65)).truncate 64 = 0#64 + y :=
      AtomSep.AddWithCarry_add_fst 0#64 y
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
  change (!(ConditionHolds .VS (AtomSep.addPState 0#64 y))) = true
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
  have hvc : ConditionHolds .VC (AtomSep.addPState 0#64 durSecs) = true :=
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

/-! ## 2. Layout & Byte-Realignment Helpers -/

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

private theorem pack_u32_pair_eq (w0 w1 : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 w0 ||| BitVec.zeroExtend 64 w1 <<< 32) =
      leBytes32 w0 ++ leBytes32 w1 := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve, by bv_solve⟩

private theorem addPState_eq_ofNat64_add1 {cap : Nat} (h63 : cap < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 cap) 1#64).z) = false := by
  have hgen : ∀ x : BitVec 64, x < 0x8000000000000000#64 → (AtomSep.addPState x 1#64).z = false := by
    intro x hx; simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte]; bv_solve
  exact hgen _ (by simp [BitVec.lt_def]; omega)

private theorem ptsTo_split_k {dq : Dfrac} (a : BitVec 64) {bs : List (BitVec 8)} (k : Nat) (hk : k ≤ bs.length)
    (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo a dq bs = (ptsTo a dq (bs.take k) ∗ ptsTo (a + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp [hk]; omega), List.length_take_of_le hk]

private theorem le32_w32_slice {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem le64_w64_slice {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem bk32_split5 (a : BitVec 64) {bk : List (BitVec 8)} (h32 : bk.length = 32) :
    ptsTo a .full bk =
      (ptsTo a .full (bk.take 3) ∗ ptsTo (a + 3#64) .full ((bk.drop 3).take 4) ∗
       ptsTo (a + 7#64) .full ((bk.drop 7).take 16) ∗
       ptsTo (a + 23#64) .full ((bk.drop 23).take 8) ∗
       ptsTo (a + 31#64) .full [bk.getD 31 0#8]) := by
  rw [ptsTo_split_k a 3 (by omega) (by omega), ptsTo_split_k (a + 3#64) 4 (by simp [h32]) (by simp [h32]),
    ptsTo_split_k (a + 3#64 + 4#64) 16 (by simp [h32]) (by simp [h32]),
    ptsTo_split_k (a + 3#64 + 4#64 + 16#64) 8 (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
  have hd31 : bk.drop 31 = [bk.getD 31 0#8] := by
    obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,
      b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,rfl⟩ := list_len32_expand h32
    rfl
  rw [hd31]

/-! ## 3. VDec Proof of `SessionState::unacknowledged_pre_key_message_items` -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private theorem session_state_unack_items_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed panicStack : Nat)
    (hoverflow : ∀ p bk, sd.pendingPreKey = some p → PublicKey.deserialize p.baseKey = .ok bk →
      2 ^ 63 ≤ p.timestamp.toNat →
      432 + panicStack ≤ stackNeed ∧ ProtocolPlacement2 pl ∧
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 176 ≤ stackNeed)
    (h320_ne : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id ≠ 0#64)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx
      (sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionUnackItemsAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro320 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have h320_pts : ctx ⊢ ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat +
      lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes := by
    conv_lhs => rw [AtomSep.pers_dup ctx]
    refine AtomSep.sepConj_mono (Entails.trans (Entails.trans hro320 (roDataAtomLoaded_bounds _ _)) ?_)
      (Entails.trans hro320 (roDataAtomLoaded_noRelocs rfl))
    rw [← AtomSep.sepConj_emp (⌜_⌝), ← AtomSep.sepConj_emp (⌜_ + lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length ≤ 2 ^ 64⌝)]
    exact AtomSep.pure_sepConj_elim_left fun h =>
      AtomSep.pure_sepConj_intro_left (by have := h.2; change _ + 39 ≤ 2 ^ 64; omega) Entails.rfl
  have h320_len : lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length = 39 := rfl
  let isOvf : Prop := ∃ p bk, sd.pendingPreKey = some p ∧ PublicKey.deserialize p.baseKey = .ok bk ∧ 2 ^ 63 ≤ p.timestamp.toNat
  let mcs : Nat := @ite _ isOvf (Classical.propDecidable _) (256 + panicStack) 0
  have hmcs_le : 176 + mcs ≤ stackNeed := by
    dsimp only [mcs]; split
    · rename_i h; obtain ⟨p, bk, hp, hdes, hge⟩ := h; have := (hoverflow p bk hp hdes hge).1; omega
    · exact hsn
  let roPts : SepProp := ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes
  let roMem : SepProp := ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat +
      lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length ≤ 2 ^ 64⌝ ∗ roPts
  let baseSpec := sessionStateUnackItemsU32Spec block sretPtr selfPtr dq sd (176 + mcs)
  let spec0 : AbiSpec := { stackNeed := 176 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
  have hspec0 : AbiCallOk onExit (pl.atomAddr sessionUnackItemsAtom.id) ctx spec0 := by
    let callees := calleeEnvOfList pl protoSessionUnackPkmItemsMachCFG.symSigs
      [ fun s => ∃ dst ptr bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec dst ptr dq bs),
        fun s => (∃ ts, s = abiCallSpec 5 2 (systemTimeAddSpec ⟨0#64, 0#32⟩ ts 0#32)) ∨
          (∃ p bk, sd.pendingPreKey = some p ∧ PublicKey.deserialize p.baseKey = .ok bk ∧
            2 ^ 63 ≤ p.timestamp.toNat ∧ s = abiCallSpec 5 2 (systemTimeAddOverflowSpec p.timestamp panicStack)),
        fun _ => False,
        fun _ => False ]
    have hsym2 : callees.symAddr 2 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id := by
      simp only [callees, calleeEnvOfList, protoSessionUnackPkmItemsMachCFG, VDec.Lift.symAddrOfSigs,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
    refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
      sessionUnackItemsAtom protoSessionUnackPkmItemsMachCFG protoSessionUnackPkmItemsHints protoSessionUnackPkmItemsIR
      callees spec0 1 0 mcs hcode protoSessionUnackPkmItems_decompiled protoSessionUnackPkmItems_all64
      rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
      (calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
            cases h; exact calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers sessionUnackItemsAtom.id r.offset)
              fun _ ⟨dst, ptr, bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [publicKeyDeserializeSpec]; omega,
                public_key_deserialize_sym_ok dst ptr dq bs hpl hcore hlog hlog_align hlog_bnd⟩
        | 1 => by
            cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionUnackItemsAtom.id r.offset)
              fun _ hor => by
                rcases hor with ⟨ts, hs⟩ | ⟨p, bk, hp, hdes, hge, hs⟩
                · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [systemTimeAddSpec]; omega,
                    rt.system_time_add_ok ⟨0#64, 0#32⟩ ts 0#32 hrt⟩
                · obtain ⟨_, hpl2, hhook⟩ := hoverflow p bk hp hdes hge
                  have hovf : isOvf := ⟨p, bk, hp, hdes, hge⟩
                  exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                    by dsimp [systemTimeAddOverflowSpec, mcs]; simp only [hovf, ↓reduceIte]; omega,
                    system_time_add_epoch_overflow_diverge p.timestamp panicStack hge rt hpl2 hrt hhook⟩
        | 2 => by cases h; exact calleeEntryOk_data
        | 3 => by cases h; exact calleeEntryOk_data
        | _ + 4 => by cases h)
      ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    intro ab args hab
    have ⟨_, hab0_bnd⟩ := hab.1 0 92 rfl
    have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hab0_92 : (ab 0).toNat + 92 ≤ 2 ^ 64 := by omega
    rcases hpack : VDec.Lift.packArgsSret 1 args with _ | rb0
    · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 1 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    rename_i sretVal selfVal
    change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x8 := sretVal, x0 := selfVal } ∗ ptsToUninit (ab 0) 92 ∗ emp) _
    ir_sep_apply (show spec0.pre { x8 := sretVal, x0 := selfVal } ⊢
        ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id).toNat +
          lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes.length ≤ 2 ^ 64⌝ ∗ roPts ∗
        ⌜sretVal = sretPtr ∧ selfVal = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 88 ∗ SessionStructureU32Own block selfPtr dq sd from by
      dsimp only [spec0, baseSpec, sessionStateUnackItemsU32Spec, roMem]; sep_perm)
    ir_pure_left h320_bnd
    ir_pure_left ⟨hx8, hx0, hsretAl, hsret88⟩; subst sretVal selfVal
    have hunpack : SessionStructureU32Own block selfPtr dq sd =
        (SessionCoreDqFrame block selfPtr dq sd ∗
         RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
         OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
         OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
         OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey) := by
      dsimp only [SessionStructureU32Own, DefsLayout.SessionStructureOwn, OptPendingPreKeyU32Own, SessionCoreDqFrame]; sep_perm
    ir_sep_apply (Entails.of_eq hunpack)
    let post := fun rv : List VDec.IR.Val =>
      (abiCallSpecSret 1 0 spec0).post [.i64 sretPtr, .i64 selfPtr] rv ∗
        VDec.IR.allocasUninit ab protoSessionUnackPkmItemsIR.allocas 0
    cases hppk : sd.pendingPreKey with
    | none =>
      dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
      ir_exists ppkTail40; ir_pure_left ⟨hppk48, hppkTail40⟩
      ir_enter; ir_steps; ir_branch heq; swap; · exfalso; revert heq; decide
      refine VDec.IR.IRReaches.bupd_post ?_
      have hsp88 : ptsToUninit sretPtr 88 = (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 84) :=
        ptsToUninit_add (addr := sretPtr) (m := 4) (n := 84) (by decide)
      ir_sep_apply (Entails.of_eq hsp88)
      ir_materialize_uninit (sretPtr + 4#64) tail84 ht84
      ir_enter; ir_steps; ir_enter
      dsimp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec, sessionStateUnackItemsU32Spec,
        VDec.IR.allocasUninit, protoSessionUnackPkmItemsIR]
      simp only [show unackEval sd = some none by simp [unackEval, hppk], UnackItemsResultOwn]
      have hppk_pack : (ptsToU64 (selfPtr + 0xf8#64) dq vecNoneNicheWord ∗
          ptsTo (selfPtr + 0xf8#64 + 8#64) dq ppkTail40) ⊢ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey := by
        rw [hppk]; dsimp only [OptPendingPreKeyU32Own, DefsLayout.OptPendingPreKeyOwn]
        refine Entails.trans ?_ (sepExists_intro _ ppkTail40); rw [pure_eq_emp ⟨hppk48, hppkTail40⟩, emp_sepConj]; sep_perm
      sep_rw [hppk_pack]; rw [hunpack]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail84)))
      rw [pure_eq_emp ⟨hsret88, ht84⟩, emp_sepConj]; sep_cancel
    | some p =>
      rw [optPendingPreKeyU32Own_some_eq]
      ir_exists ppkPad4; ir_pure_left ⟨hppk48, hppkPad4⟩
      conv in (RustVecU8Own block _ dq p.baseKey) => dsimp only [RustVecU8Own]
      ir_exists capBk; ir_exists bkPtr; ir_pure_left ⟨hbkHdr, hbkLe, hbk63, hbkNe, hbkBnd⟩
      obtain ⟨hbk_eq, hbkSliceBnd⟩ := vec_slice_borrow (block := block) (dq := dq) hbkLe hbkBnd
      rw [hbk_eq]
      have hopk_ex : OptPreKeyIdU32Field (selfPtr + 248#64) dq p.preKeyId ⊢
          ∃ₛ wTag wId : BitVec 32,
            ⌜(ptsTo sretPtr .full (leBytes32 wTag ++ leBytes32 wId) ⊢ OptPreKeyIdAt sretPtr .full p.preKeyId) ∧
              ((ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId) ⊢
                OptPreKeyIdU32Field (selfPtr + 248#64) dq p.preKeyId)⌝ ∗
            ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId := by
        dsimp only [OptPreKeyIdU32Field]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        cases p.preKeyId with
        | none =>
          refine sepExists_elim fun padId => pure_sepConj_elim_left fun hpad4 => ?_
          rcases padId with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | _⟩⟩⟩⟩ <;> simp at hpad4
          refine Entails.trans ?_ (sepExists_intro (fun wt => ∃ₛ wi, _) 0#32)
          refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE [i0, i1, i2, i3] 0))
          dsimp only [ptsToU32]; rw [le32_w32 i0 i1 i2 i3 []]
          refine Entails.trans ?_ (pure_sepConj_intro_left ⟨?_, ?_⟩ Entails.rfl)
          · exact Entails.rfl
          · dsimp only [OptPreKeyIdAt, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ [i0, i1, i2, i3])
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
      ir_sep_apply hopk_ex; ir_exists wTag; ir_exists wId; ir_pure_left ⟨hopk_out, hopk_in⟩
      ir_enter; ir_steps; ir_branch heq
      · exfalso; rw [addPState_eq_ofNat64_add1 hbk63] at heq; exact Bool.noConfusion heq
      ir_enter
      have hsp92 : ptsToUninit (ab 0) 92 =
          (ptsToUninit (ab 0) 11 ∗ ptsToUninit (ab 0 + 11#64) 1 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
           ptsToUninit (ab 0 + 20#64) 1 ∗ ptsToUninit (ab 0 + 21#64) 23 ∗ ptsToUninit (ab 0 + 44#64) 40 ∗
           ptsToUninit (ab 0 + 84#64) 7 ∗ ptsToUninit (ab 0 + 91#64) 1) := by
        rw [ptsToUninit_add (addr := ab 0) (m := 11) (n := 81) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64) (m := 1) (n := 80) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64 + 1#64) (m := 8) (n := 72) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64 + 1#64 + 8#64) (m := 1) (n := 71) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64 + 1#64 + 8#64 + 1#64) (m := 23) (n := 48) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64 + 1#64 + 8#64 + 1#64 + 23#64) (m := 40) (n := 8) (by decide),
          ptsToUninit_add (addr := ab 0 + 11#64 + 1#64 + 8#64 + 1#64 + 23#64 + 40#64) (m := 7) (n := 1) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_apply (Entails.of_eq hsp92)
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      ir_call (abiCallSpecSret 2 0 (publicKeyDeserializeSpec (ab 0 + 44#64) bkPtr dq p.baseKey))
      · have hppk_repack :
            (ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
             ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
             (if capBk = 0 then emp else if dq = .full then ptsToUninit (bkPtr + BitVec.ofNat 64 p.baseKey.length) (capBk - p.baseKey.length) ∗ block bkPtr capBk else emp) ∗
             ptsToU32 (selfPtr + 272#64) dq wTag ∗ ptsToU32 (selfPtr + 276#64) dq wId ∗
             ptsToU64 (selfPtr + 280#64) dq p.timestamp ∗ ptsToU32 (selfPtr + 288#64) dq p.signedPreKeyId ∗
             ptsTo (selfPtr + 292#64) dq ppkPad4) ⊢ OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey := by
          rw [hppk, optPendingPreKeyU32Own_some_eq]
          have hvec_bk : (ptsToU64 (selfPtr + 248#64) dq (BitVec.ofNat 64 capBk) ∗ ptsToU64 (selfPtr + 256#64) dq bkPtr ∗
              ptsToU64 (selfPtr + 264#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ ptsTo bkPtr dq p.baseKey ∗
              (if capBk = 0 then emp else if dq = .full then ptsToUninit (bkPtr + BitVec.ofNat 64 p.baseKey.length) (capBk - p.baseKey.length) ∗ block bkPtr capBk else emp)) ⊢
              RustVecU8Own block (selfPtr + 0xf8#64) dq p.baseKey := by
            dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ capBk); refine Entails.trans ?_ (sepExists_intro _ bkPtr)
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hbk_eq, pure_eq_emp ⟨hbkHdr, hbkLe, hbk63, hbkNe, hbkBnd⟩, emp_sepConj]; sep_perm
          sep_rw [hvec_bk, hopk_in]; refine Entails.trans ?_ (sepExists_intro _ ppkPad4)
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨hppk48, hppkPad4⟩, emp_sepConj]; sep_perm
        have hjoin92 : (ptsToUninit (ab 0) 11 ∗ ptsToUninit (ab 0 + 11#64) 1 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
            ptsToUninit (ab 0 + 20#64) 1 ∗ ptsToUninit (ab 0 + 21#64) 23 ∗ ptsToUninit (ab 0 + 44#64) 40 ∗
            ptsToUninit (ab 0 + 84#64) 7 ∗ ptsToUninit (ab 0 + 91#64) 1) ⊢ ptsToUninit (ab 0) 92 := Entails.of_eq hsp92.symm
        have herr_end : ∀ (err : CryptoGames.LibsignalSession.SignalProtocolError),
            PublicKey.deserialize p.baseKey = .error err →
            VDec.IR.IRReaches protoSessionUnackPkmItemsIR callees ab post 2 [.i64 sretPtr]
              (ptsToUninit sretPtr 88 ∗ ptsToUninit (ab 0) 92 ∗
               SessionStructureU32Own block selfPtr dq sd ∗ roPts)
              (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr] 0) := by
          intro err hdes
          refine VDec.IR.IRReaches.bupd_post ?_
          have hsp_e : ptsToUninit sretPtr 88 = (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 4 ∗
              ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 64) := by
            rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 84) (by decide),
              ptsToUninit_add (addr := sretPtr + 4#64) (m := 4) (n := 80) (by decide),
              ptsToUninit_add (addr := sretPtr + 4#64 + 4#64) (m := 16) (n := 64) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_apply (Entails.of_eq hsp_e)
          ir_materialize_uninit (sretPtr + 4#64) ep4 hep4
          ir_materialize_uninit (sretPtr + 24#64) et64 het64
          ir_enter; rw [hsym2]; ir_steps; ir_enter
          dsimp only [post, abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec, sessionStateUnackItemsU32Spec,
            VDec.IR.allocasUninit, protoSessionUnackPkmItemsIR]
          simp only [show unackEval sd = none by simp [unackEval, hppk, hdes], UnackItemsResultOwn, roPts,
            BitVec.add_assoc, show BitVec.zeroExtend 64 39#32 = 39#64 from rfl]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun _ => ∃ₛ _ _ _, _) ep4)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun _ => ∃ₛ _ _, _) et64)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun _ => ∃ₛ _, _) (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.id))))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ lanon_c518ed943afc4d1f65a73b0e5cb56628_320Atom.bytes)))
          rw [h320_len, pure_eq_emp ⟨hsret88, hep4, het64, h320_ne, by decide, h320_bnd⟩, emp_sepConj]; sep_cancel
        rcases deser_cases p.baseKey with ⟨bk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
        · rw [hdes]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
          ir_exists desPad7; ir_pure_left ⟨_, hdesPad7⟩; ir_pure_left _
          ir_steps; ir_branch hb0; swap; · exfalso; revert hb0; decide
          ir_enter
          ir_materialize_uninit (ab 0) s0 hs0
          ir_materialize_uninit (ab 0 + 84#64) s84 hs84
          obtain ⟨pk, hpk_eq, hpk32⟩ : ∃ pk : List (BitVec 8), bk.bytes.toList = pk ∧ pk.length = 32 :=
            ⟨bk.bytes.toList, rfl, bk.bytes.toList_length⟩
          rw [hpk_eq]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 45#64) 4 (by omega : 4 ≤ pk.length)))
          ir_steps
          ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 45#64) 4 (by omega : 4 ≤ pk.length)).symm)
          ir_sep_apply (Entails.of_eq (bk32_split5 (ab 0 + 45#64) hpk32))
          have hpk_views : (ptsTo (ab 0 + 48#64) .full ((pk.drop 3).take 4) ∗
              ptsTo (ab 0 + 68#64) .full ((pk.drop 23).take 8) ∗
              ptsTo (ab 0 + 76#64) .full [pk.getD 31 0#8]) =
              (ptsToU32 (ab 0 + 48#64) .full (word32OfBytesLE ((pk.drop 3).take 4) 0) ∗
               ptsToU64 (ab 0 + 68#64) .full (word64OfBytesLE ((pk.drop 23).take 8) 0) ∗
               ptsToU8 (ab 0 + 76#64) .full (pk.getD 31 0#8)) := by
            dsimp only [ptsToU32, ptsToU64, ptsToU8]
            rw [le32_w32_slice (by simp [hpk32]), le64_w64_slice (by simp [hpk32])]
          ir_sep_apply (Entails.of_eq hpk_views)
          ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 84#64) 4 (by omega : 4 ≤ s84.length)))
          simp only [BitVec.add_assoc]
          ir_steps
          have h84_j : (ptsToU32 (ab 0 + 84#64) .full (word32OfBytesLE (pk.take 4) 0) ∗
              ptsTo (ab 0 + 88#64) .full (s84.drop 4)) ⊢
              |==> (ptsTo (ab 0 + 84#64) .full (pk.take 3) ∗ ptsToUninit (ab 0 + 87#64) 4) := by
            dsimp only [ptsToU32]; rw [le32_w32_slice (by simp [hpk32])]
            have h1 := (ptsTo_append (addr := ab 0 + 84#64) (dq := .full) (bs1 := pk.take 4) (bs2 := s84.drop 4) (by simp [hpk32, hs84])).symm
            rw [show (pk.take 4).length = 4 by simp [hpk32]] at h1
            have h2 := ptsTo_split_k (dq := .full) (ab 0 + 84#64) (bs := pk.take 4 ++ s84.drop 4) 3 (by simp [hpk32, hs84]) (by simp [hpk32, hs84])
            rw [List.take_append_of_le_length (by simp [hpk32]), List.take_take, Nat.min_eq_left (by decide),
              List.drop_append_of_le_length (by simp [hpk32]), List.drop_take] at h2
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 ⊢
            rw [h1, h2]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 87#64) ((pk.drop 3).take 1 ++ s84.drop 4)]
            rw [show ((pk.drop 3).take 1 ++ s84.drop 4).length = 4 by simp [hpk32, hs84]]
            exact Entails.trans (by sep_perm) (bupd_intro _)
          ir_sep_rw [h84_j]
          have hkyb_peek : OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey ⊢
              ∃ₛ kybW0 : BitVec 64,
                ⌜(sd.pendingKyberPreKey = none → kybW0 = vecNoneNicheWord) ∧
                  (∀ kp, sd.pendingKyberPreKey = some kp → ∃ c < 2 ^ 63, kybW0 = BitVec.ofNat 64 c)⌝ ∗
                ptsToU64 (selfPtr + 0x128#64) dq kybW0 ∗
                (ptsToU64 (selfPtr + 0x128#64) dq kybW0 -∗ OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey) := by
            cases hkp : sd.pendingKyberPreKey with
            | none =>
              dsimp only [OptPendingKyberOwn]
              refine sepExists_elim fun t24 => pure_sepConj_elim_left fun ht24 => ?_
              refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
              rw [pure_eq_emp ⟨fun _ => rfl, fun _ h => nomatch h⟩, emp_sepConj]
              refine AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_)
              refine Entails.trans ?_ (sepExists_intro _ t24)
              rw [pure_eq_emp ht24, emp_sepConj]; sep_perm
            | some kp =>
              dsimp only [OptPendingKyberOwn, RustVecU8Own]
              refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun hpad4 => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun capCt => ?_
              rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ctPtr => ?_
              rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hct => ?_
              refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capCt))
              have hkp_p : (some kp = none → BitVec.ofNat 64 capCt = vecNoneNicheWord) ∧
                  (∀ kp' : DefsLayout.ProtoPendingKyberData, some kp = some kp' → ∃ c < 2 ^ 63, BitVec.ofNat 64 capCt = BitVec.ofNat 64 c) :=
                ⟨(fun h => nomatch h), (fun _ _ => ⟨capCt, hct.2.2.1, rfl⟩)⟩
              rw [pure_eq_emp hkp_p, emp_sepConj]
              refine Entails.trans (by sep_perm) (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
              refine Entails.trans ?_ (sepExists_intro _ pad4)
              rw [pure_eq_emp hpad4, emp_sepConj]
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun _ => ∃ₛ _, _) capCt))
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ ctPtr))
              rw [pure_eq_emp hct, emp_sepConj]; sep_perm
          ir_sep_apply hkyb_peek; ir_exists kybW0; ir_pure_left ⟨hkyb_none_w, hkyb_some_w⟩
          ir_steps
          by_cases hts63 : 2 ^ 63 ≤ p.timestamp.toNat
          · ir_call (abiCallSpec 5 2 (systemTimeAddOverflowSpec p.timestamp panicStack))
            · ir_pure_left hfalse; exact False.elim hfalse
            · exact Or.inr ⟨p, bk, hppk, hdes, hts63, rfl⟩
          · ir_call (abiCallSpec 5 2 (systemTimeAddSpec ⟨0#64, 0#32⟩ p.timestamp 0#32))
            · simp only [Runtime.Defs.systemTimeAddPure, show (0#32 : BitVec 32).toNat = 0 from rfl,
                Nat.add_zero, show 0 < 1000000000 by decide, ↓reduceIte, BitVec.zero_add]
              ir_pure_left ⟨hr0_ts, hr1_ns⟩; rw [hr0_ts]
              simp only [show ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b by intro; bv_solve]
              ir_sep_apply (Entails.of_eq hpk_views.symm)
              have hrejoin_pk : (ptsTo (ab 0 + 45#64) .full (pk.take 3) ∗ ptsTo (ab 0 + 48#64) .full ((pk.drop 3).take 4) ∗
                  ptsTo (ab 0 + 52#64) .full ((pk.drop 7).take 16) ∗ ptsTo (ab 0 + 68#64) .full ((pk.drop 23).take 8) ∗
                  ptsTo (ab 0 + 76#64) .full [pk.getD 31 0#8]) ⊢ ptsTo (ab 0 + 45#64) .full pk :=
                Entails.of_eq (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using (bk32_split5 (ab 0 + 45#64) hpk32).symm)
              ir_sep_apply hrejoin_pk
              have hrejoin_84 : (ptsTo (ab 0 + 84#64) .full (pk.take 3) ∗
                  ptsToU32 (ab 0 + 87#64) .full (word32OfBytesLE ((pk.drop 3).take 4) 0)) ⊢
                  ptsTo (ab 0 + 84#64) .full (pk.take 7) := by
                dsimp only [ptsToU32]; rw [le32_w32_slice (by simp [hpk32])]
                have h := (ptsTo_append (addr := ab 0 + 84#64) (dq := .full) (bs1 := pk.take 3) (bs2 := (pk.drop 3).take 4) (by simp [hpk32])).symm
                rw [show (pk.take 3).length = 3 by simp [hpk32], show pk.take 3 ++ (pk.drop 3).take 4 = pk.take 7 by
                  conv_rhs => rw [show (7 : Nat) = 3 + 4 by rfl, List.take_add]] at h
                simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.of_eq h
              ir_sep_apply hrejoin_84
              have hclean_ab_des : (ptsToU8 (ab 0 + 44#64) .full 0#8 ∗ ptsTo (ab 0 + 45#64) .full pk ∗
                  ptsTo (ab 0 + 77#64) .full desPad7) ⊢ |==> ptsToUninit (ab 0 + 44#64) 40 := by
                dsimp only [ptsToU8]
                sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 44#64) [0#8],
                  AtomSep.ptsTo_uninit_of_full (ab 0 + 45#64) pk,
                  AtomSep.ptsTo_uninit_of_full (ab 0 + 77#64) desPad7]
                simp only [List.length_singleton, hpk32, hdesPad7]
                rw [ptsToUninit_add (addr := ab 0 + 44#64) (m := 1) (n := 39) (by decide),
                  ptsToUninit_add (addr := ab 0 + 44#64 + 1#64) (m := 32) (n := 7) (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
              ir_sep_rw [hclean_ab_des]; ir_sep_apply hppk_repack
              have hblk7_finish : ∀ (kpkTag kpkId ctPtr ctLen nsVal : BitVec 64) (hns : BitVec.truncate 32 nsVal = 0#32) (kpkOpt : Option (BitVec 32))
                  (ctOpt : Option (BitVec 64 × List (BitVec 8))) (extraPost : SepProp),
                  (ptsTo (sretPtr + 8#64) .full (leBytes32 (kpkTag.truncate 32) ++ leBytes32 (kpkId.truncate 32)) ⊢
                    OptPreKeyIdAt (sretPtr + 8#64) .full kpkOpt) →
                  (ptsToU64 (sretPtr + 0x40#64) .full ctPtr ∗ ptsToU64 (sretPtr + 0x48#64) .full ctLen ⊢
                    match ctOpt with
                    | none => ∃ₛ tail8, ⌜tail8.length = 8⌝ ∗ ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗ ptsTo (sretPtr + 0x48#64) .full tail8
                    | some (p', bs') => ⌜p' ≠ 0#64 ∧ bs'.length < 2 ^ 63 ∧ p'.toNat + bs'.length ≤ 2 ^ 64⌝ ∗
                        ptsToU64 (sretPtr + 0x40#64) .full p' ∗ ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 bs'.length)) →
                  ((UnackItemsResultOwn sretPtr (some (some ⟨p.preKeyId, kpkOpt, p.timestamp, 0#32, bk, ctOpt, p.signedPreKeyId⟩)) ∗ extraPost) ⊢
                    (abiCallSpecSret 1 0 spec0).post [.i64 sretPtr, .i64 selfPtr] []) →
                  VDec.IR.IRReaches protoSessionUnackPkmItemsIR callees ab post 7
                    [.i64 sretPtr, .i64 kpkTag, .i64 kpkId,
                     .i64 (BitVec.zeroExtend 64 wTag), .i64 (BitVec.zeroExtend 64 wId),
                     .i64 p.timestamp, .i64 nsVal,
                     .i64 (word64OfBytesLE ((pk.drop 7).take 16) 0),
                     .i64 (word64OfBytesLE ((pk.drop 7).take 16) 8),
                     .i64 ctPtr, .i64 ctLen,
                     .i64 (BitVec.zeroExtend 64 p.signedPreKeyId)]
                    (ptsToUninit sretPtr 88 ∗ ptsTo (ab 0) .full s0 ∗ ptsToUninit (ab 0 + 11#64) 1 ∗
                     ptsToU64 (ab 0 + 12#64) .full (word64OfBytesLE ((pk.drop 23).take 8) 0) ∗
                     ptsToU8 (ab 0 + 20#64) .full (pk.getD 31 0#8) ∗
                     ptsToUninit (ab 0 + 21#64) 23 ∗ ptsToUninit (ab 0 + 44#64) 40 ∗
                     ptsTo (ab 0 + 84#64) .full (pk.take 7) ∗
                     ptsToUninit (ab 0 + 91#64) 1 ∗ extraPost)
                    (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr] 0) := by
                intro kpkTag kpkId ctPtr ctLen nsVal hns kpkOpt ctOpt extraPost hkpk_out hct_out hfinish
                refine VDec.IR.IRReaches.bupd_post ?_
                have hsp_ok : ptsToUninit sretPtr 88 =
                    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
                     ptsToUninit (sretPtr + 24#64) 4 ∗ ptsToUninit (sretPtr + 28#64) 36 ∗
                     ptsToUninit (sretPtr + 64#64) 16 ∗ ptsToUninit (sretPtr + 80#64) 4 ∗ ptsToUninit (sretPtr + 84#64) 4) := by
                  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 80) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64) (m := 8) (n := 72) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64 + 8#64) (m := 8) (n := 64) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64 + 8#64 + 8#64) (m := 4) (n := 60) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64 + 8#64 + 8#64 + 4#64) (m := 36) (n := 24) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64 + 8#64 + 8#64 + 4#64 + 36#64) (m := 16) (n := 8) (by decide),
                    ptsToUninit_add (addr := sretPtr + 8#64 + 8#64 + 8#64 + 4#64 + 36#64 + 16#64) (m := 4) (n := 4) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_apply (Entails.of_eq hsp_ok)
                ir_materialize_uninit (sretPtr + 28#64) out36 ho36
                ir_materialize_uninit (sretPtr + 84#64) padEnd4 hpe4
                ir_enter
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 84#64) (bs := pk.take 7) 4 (by simp [hpk32]) (by simp [hpk32])))
                have h84_u32 : ptsTo (ab 0 + 84#64) .full ((pk.take 7).take 4) =
                    ptsToU32 (ab 0 + 84#64) .full (word32OfBytesLE ((pk.take 7).take 4) 0) := by
                  dsimp only [ptsToU32]; rw [le32_w32_slice (by simp [hpk32])]
                ir_sep_apply (Entails.of_eq h84_u32)
                simp only [BitVec.add_assoc]; ir_steps
                ir_sep_apply (Entails.of_eq h84_u32.symm)
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 84#64) (bs := pk.take 7) 4 (by simp [hpk32]) (by simp [hpk32])).symm)
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 84#64) (bs := pk.take 7) 3 (by simp [hpk32]) (by simp [hpk32])))
                have h87_u32 : ptsTo (ab 0 + 87#64) .full ((pk.take 7).drop 3) =
                    ptsToU32 (ab 0 + 87#64) .full (word32OfBytesLE ((pk.take 7).drop 3) 0) := by
                  dsimp only [ptsToU32]; rw [le32_w32_slice (by simp [hpk32])]
                ir_sep_apply (Entails.of_eq h87_u32)
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0) (bs := s0) 4 (by omega) (by omega)))
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (ab 0 + 4#64) (bs := s0.drop 4) 4 (by simp [hs0]) (by simp [hs0])))
                ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 4#64) ((s0.drop 4).take 4)]
                rw [show ((s0.drop 4).take 4).length = 4 by simp [hs0]]
                simp only [BitVec.add_assoc, show BitVec.ofInt 64 92 + 18446744073709551611#64 = 87#64 by decide]
                ir_steps
                ir_sep_apply (Entails.of_eq h87_u32.symm)
                have hs0_j1 : (ptsTo (ab 0) .full (s0.take 4) ∗
                    ptsToU32 (ab 0 + 4#64) .full (word32OfBytesLE ((pk.take 7).take 4) 0) ∗
                    ptsTo (ab 0 + 8#64) .full ((s0.drop 4).drop 4)) ⊢
                    |==> (ptsTo (ab 0) .full (s0.take 4 ++ pk.take 3) ∗ ptsToUninit (ab 0 + 7#64) 4) := by
                  dsimp only [ptsToU32]; rw [List.take_take, Nat.min_eq_left (by decide), le32_w32_slice (by simp [hpk32]), List.drop_drop]
                  have h1 := (ptsTo_append (addr := ab 0) (dq := .full) (bs1 := s0.take 4) (bs2 := pk.take 4) (by simp [hs0, hpk32])).symm
                  have h2 := (ptsTo_append (addr := ab 0) (dq := .full) (bs1 := s0.take 4 ++ pk.take 4) (bs2 := s0.drop 8) (by simp [hs0, hpk32])).symm
                  rw [show (s0.take 4).length = 4 by simp [hs0]] at h1
                  rw [show (s0.take 4 ++ pk.take 4).length = 8 by simp [hs0, hpk32]] at h2
                  have h3 := ptsTo_split_k (dq := .full) (ab 0) (bs := (s0.take 4 ++ pk.take 4) ++ s0.drop 8) 7 (by simp [hs0, hpk32]) (by simp [hs0, hpk32])
                  rw [List.take_append_of_le_length (by simp [hs0, hpk32]), List.take_append, show (s0.take 4).length = 4 by simp [hs0],
                    List.take_of_length_le (by simp [hs0] : (s0.take 4).length ≤ 7), List.take_take,
                    List.drop_append_of_le_length (by simp [hs0, hpk32]), List.drop_append, show (s0.take 4).length = 4 by simp [hs0],
                    List.drop_of_length_le (by simp [hs0] : (s0.take 4).length ≤ 7), List.nil_append, List.drop_take] at h3
                  simp only [Nat.reduceSub, Nat.min_eq_left (by decide : 3 ≤ 4)] at h1 h2 h3 ⊢
                  sep_rw [Entails.of_eq h1, Entails.of_eq h2, Entails.of_eq h3,
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 7#64) ((pk.drop 3).take 1 ++ s0.drop 8)]
                  rw [show ((pk.drop 3).take 1 ++ s0.drop 8).length = 4 by simp [hpk32, hs0]]
                  exact Entails.trans (by sep_perm) (bupd_intro _)
                ir_sep_rw [hs0_j1]; ir_steps
                have hs0_j2 : (ptsTo (ab 0) .full (s0.take 4 ++ pk.take 3) ∗
                    ptsToU32 (ab 0 + 7#64) .full (word32OfBytesLE ((pk.take 7).drop 3) 0)) ⊢
                    ptsTo (ab 0) .full (s0.take 4 ++ pk.take 4) ∗ ptsTo (ab 0 + 8#64) .full ((pk.drop 4).take 3) := by
                  dsimp only [ptsToU32]; rw [List.drop_take, show 7 - 3 = 4 by rfl, le32_w32_slice (by simp [hpk32])]
                  have h1 := (ptsTo_append (addr := ab 0) (dq := .full) (bs1 := s0.take 4 ++ pk.take 3) (bs2 := (pk.drop 3).take 4) (by simp [hs0, hpk32])).symm
                  rw [show (s0.take 4 ++ pk.take 3).length = 7 by simp [hs0, hpk32], List.append_assoc,
                    show pk.take 3 ++ (pk.drop 3).take 4 = pk.take 7 by conv_rhs => rw [show (7 : Nat) = 3 + 4 by rfl, List.take_add]] at h1
                  have h2 := ptsTo_split_k (dq := .full) (ab 0) (bs := s0.take 4 ++ pk.take 7) 8 (by simp [hs0, hpk32]) (by simp [hs0, hpk32])
                  rw [List.take_append, show (s0.take 4).length = 4 by simp [hs0],
                    List.take_of_length_le (by simp [hs0] : (s0.take 4).length ≤ 8), List.take_take,
                    List.drop_append, show (s0.take 4).length = 4 by simp [hs0],
                    List.drop_of_length_le (by simp [hs0] : (s0.take 4).length ≤ 8), List.nil_append, List.drop_take] at h2
                  simp only [Nat.reduceSub, Nat.min_eq_left (by decide : 4 ≤ 7)] at h1 h2 ⊢
                  rw [h1, h2]; exact Entails.rfl
                ir_sep_apply hs0_j2
                ir_sep_apply (Entails.of_eq (ptsTo_split_k (sretPtr + 28#64) 8 (by omega : 8 ≤ out36.length)))
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
                have ho36_j : (ptsToU64 (sretPtr + 28#64) .full (word64OfBytesLE (s0.take 4 ++ pk.take 4) 0) ∗
                    ptsTo (sretPtr + 36#64) .full (out36.drop 8)) ⊢
                    ptsTo (sretPtr + 28#64) .full (s0.take 4) ∗ ptsTo (sretPtr + 32#64) .full (pk.take 3) ∗
                    ptsTo (sretPtr + 35#64) .full ((pk.drop 3).take 1 ++ (out36.drop 8).take 3) ∗
                    ptsTo (sretPtr + 39#64) .full ((out36.drop 11).take 8) ∗
                    ptsTo (sretPtr + 47#64) .full ((out36.drop 19).take 8) ∗
                    ptsTo (sretPtr + 55#64) .full ((out36.drop 27).take 8) ∗
                    ptsTo (sretPtr + 63#64) .full (out36.drop 35) := by
                  dsimp only [ptsToU64]; rw [le64_w64_slice (by simp [hs0, hpk32])]
                  have h1 := (ptsTo_append (addr := sretPtr + 28#64) (dq := .full) (bs1 := s0.take 4 ++ pk.take 4) (bs2 := out36.drop 8) (by simp [hs0, hpk32, ho36])).symm
                  rw [show (s0.take 4 ++ pk.take 4).length = 8 by simp [hs0, hpk32]] at h1
                  have h2 := ptsTo_split_k (dq := .full) (sretPtr + 28#64) (bs := (s0.take 4 ++ pk.take 4) ++ out36.drop 8) 4 (by simp [hs0, hpk32, ho36]) (by simp [hs0, hpk32, ho36])
                  rw [List.append_assoc, List.take_append_of_le_length (by simp [hs0]), List.take_take, Nat.min_self,
                    List.drop_append_of_le_length (by simp [hs0]), List.drop_of_length_le (l := s0.take 4) (by simp [hs0]), List.nil_append] at h2
                  have h3 := ptsTo_split_k (dq := .full) (sretPtr + 32#64) (bs := pk.take 4 ++ out36.drop 8) 3 (by simp [hpk32, ho36]) (by simp [hpk32, ho36])
                  rw [List.take_append_of_le_length (by simp [hpk32]), List.take_take, Nat.min_eq_left (by decide),
                    List.drop_append_of_le_length (by simp [hpk32]), List.drop_take] at h3
                  have h4 := ptsTo_split_k (dq := .full) (sretPtr + 35#64) (bs := (pk.drop 3).take 1 ++ out36.drop 8) 4 (by simp [hpk32, ho36]) (by simp [hpk32, ho36])
                  rw [List.take_append, show ((pk.drop 3).take 1).length = 1 by simp [hpk32],
                    List.take_of_length_le (by simp [hpk32] : ((pk.drop 3).take 1).length ≤ 4),
                    List.drop_append, show ((pk.drop 3).take 1).length = 1 by simp [hpk32],
                    List.drop_of_length_le (by simp [hpk32] : ((pk.drop 3).take 1).length ≤ 4), List.nil_append, List.drop_drop] at h4
                  have h5 := ptsTo_split_k (dq := .full) (sretPtr + 39#64) (bs := out36.drop 11) 8 (by simp [ho36]) (by simp [ho36])
                  have h6 := ptsTo_split_k (dq := .full) (sretPtr + 47#64) (bs := out36.drop 19) 8 (by simp [ho36]) (by simp [ho36])
                  have h7 := ptsTo_split_k (dq := .full) (sretPtr + 55#64) (bs := out36.drop 27) 8 (by simp [ho36]) (by simp [ho36])
                  simp only [List.drop_drop, Nat.reduceSub, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 ⊢
                  rw [h1, List.append_assoc, h2, h3, h4, h5, h6, h7]; sep_perm
                ir_sep_apply ho36_j; ir_steps; ir_enter
                dsimp only [post, VDec.IR.allocasUninit]
                have hpack_u64 : ∀ (addr : BitVec 64) (lo hi : BitVec 32),
                    ptsToU64 addr .full (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
                    ptsTo addr .full (leBytes32 lo ++ leBytes32 hi) := by
                  intro addr lo hi; dsimp only [ptsToU64]; rw [pack_u32_pair_eq]
                simp only [show ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x by intro; bv_solve,
                  show ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b by intro; bv_solve,
                  hns, hpack_u64, BitVec.add_assoc]
                have hpk_out : (ptsTo (sretPtr + 32#64) .full (pk.take 3) ∗
                    ptsTo (sretPtr + 35#64) .full (leBytes32 (word32OfBytesLE ((pk.take 7).drop 3) 0)) ∗
                    ptsTo (sretPtr + 39#64) .full (leBytes64 (word64OfBytesLE ((pk.drop 7).take 16) 0)) ∗
                    ptsTo (sretPtr + 47#64) .full (leBytes64 (word64OfBytesLE ((pk.drop 7).take 16) 8)) ∗
                    ptsTo (sretPtr + 55#64) .full (leBytes64 (word64OfBytesLE ((pk.drop 23).take 8) 0)) ∗
                    ptsTo (sretPtr + 63#64) .full [pk.getD 31 0#8]) ⊢ PublicKeyAt (sretPtr + 0x20#64) .full bk := by
                  dsimp only [PublicKeyAt]
                  have h16_0 : leBytes64 (word64OfBytesLE ((pk.drop 7).take 16) 0) = ((pk.drop 7).take 16).take 8 := by
                    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hpk32]), List.drop_zero]
                  have h16_8 : leBytes64 (word64OfBytesLE ((pk.drop 7).take 16) 8) = ((pk.drop 7).take 16).drop 8 := by
                    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hpk32]), List.take_of_length_le (by simp [hpk32])]
                  rw [List.drop_take, show 7 - 3 = 4 by rfl, le32_w32_slice (by simp [hpk32]),
                    h16_0, h16_8, le64_w64_slice (by simp [hpk32])]
                  have h16 := (ptsTo_append (addr := sretPtr + 39#64) (dq := .full) (bs1 := ((pk.drop 7).take 16).take 8) (bs2 := ((pk.drop 7).take 16).drop 8) (by simp [hpk32])).symm
                  rw [show (((pk.drop 7).take 16).take 8).length = 8 by simp [hpk32], List.take_append_drop] at h16
                  have hbk_eq := (bk32_split5 (sretPtr + 0x20#64) hpk32).symm
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16 hbk_eq ⊢
                  sep_rw [Entails.of_eq h16, Entails.of_eq hbk_eq]
                  rw [hpk_eq, pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
                have hclean_ab_end : (ptsTo (ab 0) .full (s0.take 4 ++ pk.take 4) ∗
                    ptsTo (ab 0 + 8#64) .full ((pk.drop 4).take 3) ∗ ptsToUninit (ab 0 + 11#64) 1 ∗
                    ptsToU64 (ab 0 + 12#64) .full (word64OfBytesLE ((pk.drop 23).take 8) 0) ∗
                    ptsToU8 (ab 0 + 20#64) .full (pk.getD 31 0#8) ∗
                    ptsToUninit (ab 0 + 21#64) 23 ∗ ptsToUninit (ab 0 + 44#64) 40 ∗
                    ptsTo (ab 0 + 84#64) .full ((pk.take 7).take 3) ∗
                    ptsTo (ab 0 + 87#64) .full ((pk.take 7).drop 3) ∗
                    ptsToUninit (ab 0 + 91#64) 1) ⊢ |==> ptsToUninit (ab 0) 92 := by
                  dsimp only [ptsToU64, ptsToU8]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (s0.take 4 ++ pk.take 4),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 8#64) ((pk.drop 4).take 3),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 12#64) (leBytes64 (word64OfBytesLE ((pk.drop 23).take 8) 0)),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 20#64) [pk.getD 31 0#8],
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 84#64) ((pk.take 7).take 3),
                    AtomSep.ptsTo_uninit_of_full (ab 0 + 87#64) ((pk.take 7).drop 3)]
                  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton,
                    AtomSep.Pure.leBytes64_length, hs0, hpk32]
                  have hm11 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 3) ⊢ ptsToUninit (ab 0) 11 :=
                    Entails.of_eq (ptsToUninit_add (addr := ab 0) (m := 8) (n := 3) (by decide)).symm
                  have hm7 : (ptsToUninit (ab 0 + 84#64) 3 ∗ ptsToUninit (ab 0 + 87#64) 4) ⊢ ptsToUninit (ab 0 + 84#64) 7 :=
                    Entails.of_eq (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsToUninit_add (addr := ab 0 + 84#64) (m := 3) (n := 4) (by decide)).symm)
                  sep_rw [hm11, hm7, hjoin92]; exact bupd_intro _
                have hu_pack : (OptPreKeyIdAt sretPtr .full p.preKeyId ∗ OptPreKeyIdAt (sretPtr + 8#64) .full kpkOpt ∗
                    ptsToU64 (sretPtr + 0x10#64) .full p.timestamp ∗ ptsToU32 (sretPtr + 0x18#64) .full 0#32 ∗
                    ptsTo (sretPtr + 0x1c#64) .full (s0.take 4) ∗ PublicKeyAt (sretPtr + 0x20#64) .full bk ∗
                    (match (generalizing := false) ctOpt with
                     | none => ∃ₛ tail8, ⌜tail8.length = 8⌝ ∗ ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗ ptsTo (sretPtr + 0x48#64) .full tail8
                     | some (p', bs') => ⌜p' ≠ 0#64 ∧ bs'.length < 2 ^ 63 ∧ p'.toNat + bs'.length ≤ 2 ^ 64⌝ ∗
                         ptsToU64 (sretPtr + 0x40#64) .full p' ∗ ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 bs'.length)) ∗
                    ptsToU32 (sretPtr + 0x50#64) .full p.signedPreKeyId ∗ ptsTo (sretPtr + 0x54#64) .full padEnd4) ⊢
                    UnackItemsResultOwn sretPtr (some (some ⟨p.preKeyId, kpkOpt, p.timestamp, 0#32, bk, ctOpt, p.signedPreKeyId⟩)) := by
                  dsimp only [UnackItemsResultOwn]
                  refine Entails.trans ?_ (sepExists_intro (fun _ => ∃ₛ _, _) (s0.take 4))
                  refine Entails.trans ?_ (sepExists_intro _ padEnd4)
                  rw [pure_eq_emp ⟨hsret88, by simp [hs0], hpe4⟩, emp_sepConj]
                  cases ctOpt with
                  | none => dsimp only; sep_perm
                  | some pv => cases pv; dsimp only; sep_perm
                sep_rw [hopk_out, hkpk_out, hct_out, hpk_out, hclean_ab_end, hu_pack, hfinish]
                exact Entails.trans (by dsimp only [protoSessionUnackPkmItemsIR, VDec.IR.allocasUninit]; sep_cancel) (bupd_intro _)
              ir_sep_apply (AtomSep.sepImp_mp_symm (ptsToU64 (selfPtr + 0x128#64) dq kybW0)
                (OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey))
              cases hkyb : sd.pendingKyberPreKey with
              | none =>
                dsimp only [OptPendingKyberOwn]
                ir_exists kybTail24; ir_pure_left ⟨hkyb32, hkybTail24⟩
                ir_steps; ir_branch hkeq
                swap; · exfalso; rw [hkyb_none_w hkyb] at hkeq; revert hkeq; decide
                ir_enter; ir_undef u_kpk; ir_undef u_ct
                have hkyb_pack : (ptsToU64 (selfPtr + 0x128#64) dq vecNoneNicheWord ∗ ptsTo (selfPtr + 0x128#64 + 8#64) dq kybTail24) ⊢
                    OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey := by
                  rw [hkyb]; dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ kybTail24)
                  rw [pure_eq_emp ⟨hkyb32, hkybTail24⟩, emp_sepConj]; sep_perm
                ir_sep_apply hkyb_pack
                refine (hblk7_finish _ _ _ _ _ hr1_ns none none (SessionStructureU32Own block selfPtr dq sd ∗ roPts) ?_ ?_ ?_).conseq ?_
                · dsimp only [OptPreKeyIdAt, ptsToU32]
                  refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (BitVec.truncate 32 u_kpk)))
                  rw [ptsTo_append (by simp), pure_eq_emp ⟨by bv_omega, by simp⟩, emp_sepConj]
                  simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
                · refine Entails.trans ?_ (sepExists_intro _ (leBytes64 u_ct))
                  rw [pure_eq_emp (by simp), emp_sepConj]
                  dsimp only [ptsToU64]; sep_perm
                · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec, sessionStateUnackItemsU32Spec,
                    show unackEval sd = some (some (p.preKeyId, none, p.timestamp, 0#32, bk, none, p.signedPreKeyId)) by
                      simp [unackEval, hppk, hdes, hkyb]]
                  sep_cancel
                · rw [hunpack]; sep_perm
              | some kp =>
                dsimp only [OptPendingKyberOwn]
                ir_exists kybPad4; ir_pure_left ⟨hkyb32, hkybPad4⟩
                conv in (RustVecU8Own block _ dq kp.ciphertext) => dsimp only [RustVecU8Own]
                ir_exists capCt; ir_exists ctPtr; ir_pure_left ⟨hctHdr, hctLe, hct63, hctNe, hctBnd⟩
                obtain ⟨hct_eq, hctSliceBnd⟩ := vec_slice_borrow (block := block) (dq := dq) hctLe hctBnd
                rw [hct_eq]; ir_steps
                ir_branch hkeq
                · exfalso; obtain ⟨c, hc63, hcw⟩ := hkyb_some_w kp hkyb; rw [hcw, addPState_eq_ofNat64_add1 hc63] at hkeq; exact Bool.noConfusion hkeq
                ir_enter
                simp only [show selfPtr + ((296 : BitVec 64) + 8#64) = selfPtr + 304#64 by bv_solve,
                  show selfPtr + ((296 : BitVec 64) + 16#64) = selfPtr + 312#64 by bv_solve,
                  show selfPtr + ((296 : BitVec 64) + 24#64) = selfPtr + 320#64 by bv_solve,
                  show selfPtr + ((296 : BitVec 64) + 28#64) = selfPtr + 324#64 by bv_solve, BitVec.add_assoc]
                have hct_pair : (ptsToU64 (selfPtr + 304#64) dq ctPtr ∗
                    ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length)) =
                    ptsTo (selfPtr + 304#64) dq (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) := by
                  dsimp only [ptsToU64]
                  simpa [BitVec.add_assoc, BitVec.reduceAdd] using
                    (ptsTo_append (addr := selfPtr + 304#64) (dq := dq) (bs1 := leBytes64 ctPtr)
                      (bs2 := leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) (by simp)).symm
                ir_sep_apply (Entails.of_eq hct_pair)
                ir_steps
                let ctRest : SepProp :=
                  SessionCoreDqFrame block selfPtr dq sd ∗
                  RustVecU8Own block (selfPtr + 0x78#64) dq sd.pqRatchetState ∗
                  OptProtoChainOwn block (selfPtr + 0x90#64) dq sd.senderChain ∗
                  OptPendingPreKeyU32Own block (selfPtr + 0xf8#64) dq sd.pendingPreKey ∗
                  ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 capCt) ∗
                  ptsTo (selfPtr + 304#64) dq (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) ∗
                  (if capCt = 0 then emp else if dq = .full then ptsToUninit (ctPtr + BitVec.ofNat 64 kp.ciphertext.length) (capCt - kp.ciphertext.length) ∗ block ctPtr capCt else emp) ∗
                  ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ ptsTo (selfPtr + 324#64) dq kybPad4
                have hrestore : (ptsTo ctPtr dq kp.ciphertext ∗ ctRest) ⊢ SessionStructureU32Own block selfPtr dq sd := by
                  rw [hunpack]; dsimp only [ctRest]
                  rw [← hct_pair]
                  have hkyb_pack : (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 capCt) ∗
                      ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
                      ptsTo ctPtr dq kp.ciphertext ∗
                      (if capCt = 0 then emp else if dq = .full then ptsToUninit (ctPtr + BitVec.ofNat 64 kp.ciphertext.length) (capCt - kp.ciphertext.length) ∗ block ctPtr capCt else emp) ∗
                      ptsToU32 (selfPtr + 320#64) dq kp.preKeyId ∗ ptsTo (selfPtr + 324#64) dq kybPad4) ⊢
                      OptPendingKyberOwn block (selfPtr + 0x128#64) dq sd.pendingKyberPreKey := by
                    rw [hkyb]; dsimp only [OptPendingKyberOwn]
                    refine Entails.trans ?_ (sepExists_intro _ kybPad4)
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨hkyb32, hkybPad4⟩, emp_sepConj]
                    have hv : (ptsToU64 (selfPtr + 296#64) dq (BitVec.ofNat 64 capCt) ∗
                        ptsToU64 (selfPtr + 304#64) dq ctPtr ∗ ptsToU64 (selfPtr + 312#64) dq (BitVec.ofNat 64 kp.ciphertext.length) ∗
                        ptsTo ctPtr dq kp.ciphertext ∗
                        (if capCt = 0 then emp else if dq = .full then ptsToUninit (ctPtr + BitVec.ofNat 64 kp.ciphertext.length) (capCt - kp.ciphertext.length) ∗ block ctPtr capCt else emp)) ⊢
                        RustVecU8Own block (selfPtr + 296#64) dq kp.ciphertext := by
                      dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ capCt); refine Entails.trans ?_ (sepExists_intro _ ctPtr)
                      simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hct_eq, pure_eq_emp ⟨hctHdr, hctLe, hct63, hctNe, hctBnd⟩, emp_sepConj]; sep_perm
                    sep_rw [hv]; sep_perm
                  sep_rw [hkyb_pack]; sep_perm
                rw [show word64OfBytesLE (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) 0 =
                      word64OfBytesLE (leBytes64 ctPtr) 0 from rfl,
                  AtomSep.word64OfBytesLE_leBytes64,
                  AtomSep.word64OfBytesLE_append_leBytes64_eight]
                refine (hblk7_finish _ _ _ _ _ hr1_ns (some kp.preKeyId) (some (ctPtr, kp.ciphertext))
                  (ptsTo ctPtr dq kp.ciphertext ∗ ctRest ∗ roPts) ?_ ?_ ?_).conseq ?_
                · dsimp only [OptPreKeyIdAt, ptsToU32]
                  rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 1#32) = 1#32 from rfl,
                    show BitVec.truncate 32 (BitVec.zeroExtend 64 kp.preKeyId) = kp.preKeyId by bv_solve,
                    ptsTo_append (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
                  simpa [BitVec.add_assoc, BitVec.reduceAdd] using Entails.rfl
                · dsimp only
                  rw [AtomSep.word64OfBytesLE_leBytes64, pure_eq_emp ⟨hctNe, by omega, hctSliceBnd⟩, emp_sepConj]; sep_perm
                · simp only [abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec, sessionStateUnackItemsU32Spec,
                    show unackEval sd = some (some (p.preKeyId, some kp.preKeyId, p.timestamp, 0#32, bk, some kp.ciphertext, p.signedPreKeyId)) by
                      simp [unackEval, hppk, hdes, hkyb]]
                  refine Entails.trans ?_ (sepExists_intro (fun _ => ∃ₛ _ _, _) ctPtr)
                  refine Entails.trans ?_ (sepExists_intro (fun _ => ∃ₛ _, _) dq)
                  refine Entails.trans ?_ (sepExists_intro _ ctRest)
                  have hwand : emp ⊢ ((ptsTo ctPtr dq kp.ciphertext ∗ ctRest) -∗ SessionStructureU32Own block selfPtr dq sd) :=
                    AtomSep.sepImp_intro (by rw [emp_sepConj]; exact hrestore)
                  rw [← emp_sepConj roPts]; sep_rw [hwand]; sep_cancel
                · dsimp only [ctRest]; sep_perm
            · exact Or.inl ⟨p.timestamp, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, by change 0 < 1000000000; omega, by change 0 < 1000000000; omega,
                ⟨by omega, by rw [show (0#64 : BitVec 64).toInt = 0 from rfl]; simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, show 0 < 1000000000 by decide, ↓reduceIte]; omega⟩⟩
        · rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists ep7; ir_exists et24; ir_pure_left ⟨_, hep7, het24⟩
          ir_steps; ir_branch hb0; · exfalso; revert hb0; decide
          have hcl40 : (ptsToU8 (ab 0 + 44#64) .full 1#8 ∗ ptsTo (ab 0 + 45#64) .full ep7 ∗
              ptsToU64 (ab 0 + 52#64) .full 0#64 ∗ ptsTo (ab 0 + 60#64) .full et24) ⊢ |==> ptsToUninit (ab 0 + 44#64) 40 := by
            dsimp only [ptsToU8, ptsToU64]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 44#64) [1#8], AtomSep.ptsTo_uninit_of_full (ab 0 + 45#64) ep7,
              AtomSep.ptsTo_uninit_of_full (ab 0 + 52#64) (leBytes64 0#64), AtomSep.ptsTo_uninit_of_full (ab 0 + 60#64) et24]
            simp only [List.length_singleton, hep7, AtomSep.Pure.leBytes64_length, het24]
            rw [ptsToUninit_add (addr := ab 0 + 44#64) (m := 1) (n := 39) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64) (m := 7) (n := 32) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64 + 7#64) (m := 8) (n := 24) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
          ir_sep_rw [hcl40]; ir_sep_apply hjoin92; ir_sep_apply hppk_repack
          exact VDec.IR.IRReaches.conseq (by rw [hunpack]; sep_perm) (herr_end .noKeyTypeIdentifier hdes)
        · rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists ep7; ir_exists et30; ir_pure_left ⟨_, hep7, het30⟩
          ir_steps; ir_branch hb0; · exfalso; revert hb0; decide
          have hcl40 : (ptsToU8 (ab 0 + 44#64) .full 1#8 ∗ ptsTo (ab 0 + 45#64) .full ep7 ∗
              ptsTo (ab 0 + 52#64) .full [1#8, t] ∗ ptsTo (ab 0 + 54#64) .full et30) ⊢ |==> ptsToUninit (ab 0 + 44#64) 40 := by
            dsimp only [ptsToU8]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 44#64) [1#8], AtomSep.ptsTo_uninit_of_full (ab 0 + 45#64) ep7,
              AtomSep.ptsTo_uninit_of_full (ab 0 + 52#64) [1#8, t], AtomSep.ptsTo_uninit_of_full (ab 0 + 54#64) et30]
            simp only [List.length_cons, List.length_nil, hep7, het30]
            rw [ptsToUninit_add (addr := ab 0 + 44#64) (m := 1) (n := 39) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64) (m := 7) (n := 32) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64 + 7#64) (m := 2) (n := 30) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
          ir_sep_rw [hcl40]; ir_sep_apply hjoin92; ir_sep_apply hppk_repack
          exact VDec.IR.IRReaches.conseq (by rw [hunpack]; sep_perm) (herr_end (.badKeyType t) hdes)
        · rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists ep7; ir_exists et16; ir_pure_left ⟨_, hep7, het16⟩
          ir_steps; ir_branch hb0; · exfalso; revert hb0; decide
          have hcl40 : (ptsToU8 (ab 0 + 44#64) .full 1#8 ∗ ptsTo (ab 0 + 45#64) .full ep7 ∗
              ptsToU64 (ab 0 + 52#64) .full 2#64 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 n) ∗
              ptsTo (ab 0 + 68#64) .full et16) ⊢ |==> ptsToUninit (ab 0 + 44#64) 40 := by
            dsimp only [ptsToU8, ptsToU64]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 44#64) [1#8], AtomSep.ptsTo_uninit_of_full (ab 0 + 45#64) ep7,
              AtomSep.ptsTo_uninit_of_full (ab 0 + 52#64) (leBytes64 2#64), AtomSep.ptsTo_uninit_of_full (ab 0 + 60#64) (leBytes64 (BitVec.ofNat 64 n)),
              AtomSep.ptsTo_uninit_of_full (ab 0 + 68#64) et16]
            simp only [List.length_singleton, hep7, AtomSep.Pure.leBytes64_length, het16]
            rw [ptsToUninit_add (addr := ab 0 + 44#64) (m := 1) (n := 39) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64) (m := 7) (n := 32) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64 + 7#64) (m := 8) (n := 24) (by decide),
              ptsToUninit_add (addr := ab 0 + 44#64 + 1#64 + 7#64 + 8#64) (m := 8) (n := 16) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
          ir_sep_rw [hcl40]; ir_sep_apply hjoin92; ir_sep_apply hppk_repack
          exact VDec.IR.IRReaches.conseq (by rw [hunpack]; sep_perm) (herr_end (.badKeyLength n) hdes)
      · exact ⟨ab 0 + 44#64, bkPtr, p.baseKey, rfl⟩
      · exact ⟨rfl, rfl, rfl, by omega, by bv_omega, hbkSliceBnd⟩
  intro rb reqStack hsp hstack_ge
  have h1 := hspec0 rb reqStack hsp (by dsimp only [spec0, sessionStateUnackItemsU32Spec] at hstack_ge ⊢; omega)
  refine AtomSep.Reaches.mono_pre ?_ h1
  dsimp only [spec0, baseSpec, roMem, roPts, sessionStateUnackItemsU32Spec]
  have hctx_dup : ctx ⊢ ctx ∗ roMem := by
    conv_lhs => rw [AtomSep.pers_dup ctx]
    exact AtomSep.sepConj_mono Entails.rfl h320_pts
  sep_rw [hctx_dup]; dsimp only [roMem, roPts]; sep_perm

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
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed 0
    (fun p _ hp hdes hge => absurd (hts p hp (by rw [hdes]; rfl)) (by omega))
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]
  exact session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed
    hts hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  session_state_unack_items_ts_atom_ok block sretPtr selfPtr dq sd stackNeed
    (fun p hp _ => by rw [hnone] at hp; cases hp)
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd stackNeed
    (fun p hp _ => by rw [hnone] at hp; cases hp)
    hpl rt hcore hsess hfmt hrt hlog hsn h320_ne hlog_align hlog_bnd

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
  session_state_unack_items_core_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack
    (fun p _ hp hdes hge => ⟨hsn, hpl2, hpanic p hp (by rw [hdes]; rfl) hge⟩)
    hpl rt hcore hsess hfmt hrt hlog (by omega) h320_ne hlog_align hlog_bnd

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
  rw [show pl.symAddr sessionStateUnackItemsSym = _ from hpl.sym_15]
  exact session_state_unack_items_atom_ok block sretPtr selfPtr dq sd stackNeed panicStack
    hpl hpl2 rt hcore hsess hfmt hrt hlog hpanic hsn h320_ne hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild4c
