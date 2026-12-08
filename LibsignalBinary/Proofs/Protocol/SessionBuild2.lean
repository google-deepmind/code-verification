/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoSessionLocalIkDecomp
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-! # `SessionState::local_identity_key` VDec Proof (`Protocol.SessionBuild2`, `P069`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches CodeAtomLoaded
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own PublicKeyAt IdentityKeyAt
  ProtoSessionData SessionStructureOwn VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey LocalIkResultOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionLocalIkAtom sessionStateLocalIkSym sessionStateLocalIkSpec
  LocalIkExactResultOwn sessionStateLocalIkExactSpec
  deser_cases vec_slice_borrow dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_308AtomId
)
open GeneratedLean.VDec.ProtoSessionLocalIkDecomp (
  protoSessionLocalIkMachCFG protoSessionLocalIkHints protoSessionLocalIkIR
  protoSessionLocalIk_decompiled protoSessionLocalIk_all64
)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

private theorem take1_drop_eq_getD {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    (bs.drop k).take 1 = [bs.getD k 0#8] := by
  cases h0 : bs.drop k with
  | nil => have := congrArg List.length h0; simp at this; omega
  | cons x xs =>
    have hget : bs[k]? = some x := by
      have := List.getElem?_drop (i := k) (j := 0) (xs := bs)
      simp only [Nat.add_zero, h0, List.getElem?_cons_zero] at this; exact this.symm
    simp [List.getD_eq_getElem?_getD, hget]

private theorem split32_pk (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU8 (p + 8#64) .full (bs.getD 8 0#8) ∗
       ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗
       ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE bs 15) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
       ptsToU8 (p + 31#64) .full (bs.getD 31 0#8)) := by
  have h8 : bs.take 8 = leBytes64 (word64OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have h1a : (bs.drop 8).take 1 = [bs.getD 8 0#8] := take1_drop_eq_getD (by omega)
  have h4 : (bs.drop 9).take 4 = leBytes32 (word32OfBytesLE bs 9) :=
    (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm
  have h2 : (bs.drop 13).take 2 = leBytes16 (word16OfBytesLE bs 13) :=
    (AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)).symm
  have h8b : (bs.drop 15).take 8 = leBytes64 (word64OfBytesLE bs 15) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm
  have h8c : (bs.drop 23).take 8 = leBytes64 (word64OfBytesLE bs 23) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm
  have h1b : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h])]; exact take1_drop_eq_getD (by omega)
  have step : ∀ k m : Nat, bs.drop k = (bs.drop k).take m ++ bs.drop (k + m) := fun k m => by
    conv_lhs => rw [← List.take_append_drop m (bs.drop k), List.drop_drop]
  have hcat : bs = bs.take 8 ++ ((bs.drop 8).take 1 ++ ((bs.drop 9).take 4 ++
      ((bs.drop 13).take 2 ++ ((bs.drop 15).take 8 ++ ((bs.drop 23).take 8 ++ bs.drop 31))))) := by
    rw [← step 23 8, ← step 15 8, ← step 13 2, ← step 9 4, ← step 8 1, List.take_append_drop]
  conv_lhs => rw [hcat, h8, h1a, h4, h2, h8b, h8c, h1b]
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp), List.length_singleton,
      ptsTo_append (by simp), AtomSep.Pure.leBytes32_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes16_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU8, ptsToU16, ptsToU32, ptsToU64]

private theorem clean_err_prefix16 (a : BitVec 64) (b0 b8 b9 : BitVec 8) (p7 p6 : List (BitVec 8))
    (hp7 : p7.length = 7) (hp6 : p6.length = 6) :
    (ptsToU8 a .full b0 ∗ ptsTo (a + 1#64) .full p7 ∗ ptsToU8 (a + 8#64) .full b8 ∗
     ptsToU8 (a + 9#64) .full b9 ∗ ptsTo (a + 10#64) .full p6) ⊢ |==> ptsToUninit a 16 := by
  dsimp only [ptsToU8]
  sep_rw [AtomSep.ptsTo_uninit_of_full a [b0], AtomSep.ptsTo_uninit_of_full (a + 1#64) p7,
    AtomSep.ptsTo_uninit_of_full (a + 8#64) [b8], AtomSep.ptsTo_uninit_of_full (a + 9#64) [b9],
    AtomSep.ptsTo_uninit_of_full (a + 10#64) p6]
  simp only [List.length_singleton, hp7, hp6]
  rw [ptsToUninit_add (addr := a) (m := 1) (n := 15) (by decide), ptsToUninit_add (addr := a + 1#64) (m := 7) (n := 8) (by decide),
    ptsToUninit_add (addr := a + 1#64 + 7#64) (m := 1) (n := 7) (by decide), ptsToUninit_add (addr := a + 1#64 + 7#64 + 1#64) (m := 1) (n := 6) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)

set_option maxHeartbeats 400000 in
theorem session_state_local_ik_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  let spec0 := sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd 112
  refine AbiCallOk.conseq (spec := spec0) hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded sessionLocalIkAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  let callees := calleeEnvOfList pl protoSessionLocalIkMachCFG.symSigs [
    fun s => ∃ dst ptr, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec dst ptr dq sd.localIdentityPublic),
    fun s => ∃ ptr tag pl40, tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ s = abiCallSpec 1 1 (dropGlueSpeCopySpec ptr tag pl40),
    fun _ => False ]
  have hsym2 : callees.symAddr 2 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_308Atom.id := by
    simp only [callees, calleeEnvOfList, protoSessionLocalIkMachCFG, VDec.Lift.symAddrOfSigs,
      List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    sessionLocalIkAtom protoSessionLocalIkMachCFG protoSessionLocalIkHints protoSessionLocalIkIR
    callees spec0 1 0 32 hcode protoSessionLocalIk_decompiled protoSessionLocalIk_all64 rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers sessionLocalIkAtom.id r.offset)
          fun _ ⟨dst, ptr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyDeserializeSpec]; omega,
            public_key_try_from_sym_ok dst ptr dq sd.localIdentityPublic hpl hcore hlog hlog_align hlog_bnd⟩
      | 1 => by
        cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionLocalIkAtom.id r.offset)
          fun _ ⟨ptr, tag, pl40, hle, hcp, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueSpeCopySpec]; omega,
            drop_glue_spe_copy_le27_atom_ok ptr tag pl40 hdrop⟩
      | 2 => by cases h; exact calleeEntryOk_data
      | _ + 3 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
  intro ab args hab
  have hmain : ∀ sret self : BitVec 64,
      IRReaches protoSessionLocalIkIR callees ab
        (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 self] 0 rv ∗
          VDec.IR.allocasUninit ab protoSessionLocalIkIR.allocas 0)
        0 [.i64 sret, .i64 self]
        (spec0.pre { x8 := sret, x0 := self } ∗ VDec.IR.allocasUninit ab protoSessionLocalIkIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 self] 0) := by
    intro sret self
    rw [show protoSessionLocalIkIR.allocas = [48, 8] from rfl]
    dsimp only [spec0, sessionStateLocalIkExactSpec, VDec.IR.allocasUninit, SessionStructureOwn]
    have ⟨_, hab0_bnd⟩ := hab.1 0 48 rfl
    have ⟨_, hab1_bnd⟩ := hab.1 1 8 rfl
    have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hab0_48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := by omega
    ir_pure_left ⟨hx8, hx0, hsretAl, hsret56, hlen63⟩; subst hx8 hx0
    ir_pure_left hself344
    conv in (RustVecU8Own block self dq sd.localIdentityPublic) => dsimp only [RustVecU8Own]
    ir_exists capL; ir_exists bufL; ir_pure_left ⟨hh24, hleL, hc63L, hneL, hbndL⟩
    obtain ⟨hbuf_eq, hslice_bnd⟩ := vec_slice_borrow (block := block) (dq := dq) hleL hbndL
    rw [hbuf_eq]
    have hrepack_self :
        (ptsToU64 self dq (BitVec.ofNat 64 capL) ∗ ptsToU64 (self + 8#64) dq bufL ∗
         ptsToU64 (self + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
         ptsTo bufL dq sd.localIdentityPublic ∗
         (if capL = 0 then emp else if dq = .full then
            ptsToUninit (bufL + BitVec.ofNat 64 sd.localIdentityPublic.length) (capL - sd.localIdentityPublic.length) ∗ block bufL capL
          else emp) ∗
         RustVecU8Own block (self + 0x18#64) dq sd.remoteIdentityPublic ∗
         RustVecU8Own block (self + 0x30#64) dq sd.rootKey ∗
         VecProtoChainOwn block (self + 0x48#64) dq sd.receiverChains ∗
         RustVecU8Own block (self + 0x60#64) dq sd.aliceBaseKey ∗
         RustVecU8Own block (self + 0x78#64) dq sd.pqRatchetState ∗
         OptProtoChainOwn block (self + 0x90#64) dq sd.senderChain ∗
         OptPendingPreKeyOwn block (self + 0xf8#64) dq sd.pendingPreKey ∗
         OptPendingKyberOwn block (self + 0x128#64) dq sd.pendingKyberPreKey ∗
         ptsToU32 (self + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (self + 0x14c#64) dq sd.previousCounter ∗
         ptsToU32 (self + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (self + 0x154#64) dq sd.localRegistrationId) ⊢
        SessionStructureOwn block self dq sd := by
      dsimp only [SessionStructureOwn]; rw [pure_eq_emp hself344, AtomSep.emp_sepConj]
      have hv : (ptsToU64 self dq (BitVec.ofNat 64 capL) ∗ ptsToU64 (self + 8#64) dq bufL ∗
          ptsToU64 (self + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ptsTo bufL dq sd.localIdentityPublic ∗
          (if capL = 0 then emp else if dq = .full then
            ptsToUninit (bufL + BitVec.ofNat 64 sd.localIdentityPublic.length) (capL - sd.localIdentityPublic.length) ∗ block bufL capL
           else emp)) ⊢ RustVecU8Own block self dq sd.localIdentityPublic := by
        dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ capL)
        refine Entails.trans ?_ (sepExists_intro _ bufL)
        rw [hbuf_eq, pure_eq_emp ⟨hh24, hleL, hc63L, hneL, hbndL⟩, AtomSep.emp_sepConj]; sep_perm
      sep_rw [hv]; sep_perm
    ir_sep_apply (Entails.of_eq (ptsToUninit_add (addr := ab 0) (m := 40) (n := 8) (by decide)))
    ir_enter; ir_steps
    ir_call (abiCallSpecSret 2 0 (publicKeyDeserializeSpec (ab 0) bufL dq sd.localIdentityPublic))
    · ir_sep_apply hrepack_self
      let post := fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 self] 0 rv ∗
        (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 1) 8 ∗ emp)
      have herr9 : ∀ (err : SignalProtocolError) (tag : Nat) (mid24 : List (BitVec 8)) (w0 w1 : BitVec 64),
          decodeIdentityKey sd.localIdentityPublic = .error err →
          tag ≤ 27 → isSpeCopyTag tag = true → mid24.length = 24 →
          IRReaches protoSessionLocalIkIR callees ab post 9
            [.i64 w0, .i64 w1, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 sret]
            (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full mid24 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
             ptsToUninit (ab 1) 8 ∗ ptsToUninit sret 56 ∗ SessionStructureOwn block self dq sd)
            (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 self] 0) := by
        intro err tag mid24 w0 w1 hdec hle hcp hmid24
        refine IRReaches.bupd_post ?_
        ir_enter
        ir_materialize_uninit (ab 0 + 40#64) tail8 htail8
        ir_steps
        have hpl40 : (ptsTo (ab 0 + 8#64) .full (leBytes64 (w1 ||| w0 &&& 255#64)) ∗
            ptsTo (ab 0 + 16#64) .full mid24 ∗ ptsTo (ab 0 + 40#64) .full tail8) ⊢
            ptsTo (ab 0 + 8#64) .full (leBytes64 (w1 ||| w0 &&& 255#64) ++ (mid24 ++ tail8)) := by
          have h2 := (ptsTo_append (addr := ab 0 + 16#64) (dq := .full) (bs1 := mid24) (bs2 := tail8) (by simp [hmid24, htail8])).symm
          rw [hmid24, show (ab 0 + 16#64) + BitVec.ofNat 64 24 = ab 0 + 40#64 by bv_omega] at h2
          have h1 := (ptsTo_append (addr := ab 0 + 8#64) (dq := .full) (bs1 := leBytes64 (w1 ||| w0 &&& 255#64))
            (bs2 := mid24 ++ tail8) (by simp [hmid24, htail8])).symm
          rw [AtomSep.Pure.leBytes64_length, show (ab 0 + 8#64) + BitVec.ofNat 64 8 = ab 0 + 16#64 by bv_omega] at h1
          rw [← h1, ← h2]; sep_perm
        ir_sep_apply hpl40
        ir_call (abiCallSpec 1 1 (dropGlueSpeCopySpec (ab 0) tag (leBytes64 (w1 ||| w0 &&& 255#64) ++ (mid24 ++ tail8))))
        · have hsp_err : ptsToUninit sret 56 = (ptsToUninit sret 1 ∗ ptsToUninit (sret + 1#64) 7 ∗
              ptsToUninit (sret + 8#64) 16 ∗ ptsToUninit (sret + 24#64) 32) := by
            rw [ptsToUninit_add (addr := sret) (m := 1) (n := 55) (by decide),
              ptsToUninit_add (addr := sret + 1#64) (m := 7) (n := 48) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 7#64) (m := 16) (n := 32) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_apply (Entails.of_eq hsp_err)
          ir_materialize_uninit (sret + 1#64) outPad7 houtPad7
          ir_materialize_uninit (sret + 24#64) outTail32 houtTail32
          ir_steps; rw [hsym2]
          simp only [post, VDec.Lift.abiCallPostSret, spec0, sessionStateLocalIkExactSpec, hdec, LocalIkExactResultOwn]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun p7 => ∃ₛ t32, _) outPad7)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ outTail32)))
          rw [pure_eq_emp ⟨hsret56, houtPad7, houtTail32⟩, AtomSep.emp_sepConj]
          simp only [BitVec.add_assoc, ptsToU8, ptsToU64]; sep_perm
        · exact ⟨ab 0, tag, _, hle, hcp, rfl⟩
        · exact ⟨rfl, hab0_48, hle, hcp, by simp [hmid24, htail8]⟩
      rcases deser_cases sd.localIdentityPublic with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
      · have hdec : decodeIdentityKey sd.localIdentityPublic = .ok ⟨pk⟩ := by simp [decodeIdentityKey, hdes]; rfl
        rw [hdes]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
        ir_exists pad7; ir_pure_left ⟨_, hpad7⟩; ir_pure_left _
        rw [split32_pk (ab 0 + 1#64) pk.bytes.toList pk.bytes.toList_length]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_steps
        ir_branch htag
        · refine IRReaches.bupd_post ?_
          ir_enter
          have hsp_ab1 : ptsToUninit (ab 1) 8 = (ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 2 ∗ ptsToUninit (ab 1 + 6#64) 2) := by
            rw [ptsToUninit_add (addr := ab 1) (m := 4) (n := 4) (by decide),
              ptsToUninit_add (addr := ab 1 + 4#64) (m := 2) (n := 2) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hsp_ok : ptsToUninit sret 56 = (ptsToUninit sret 1 ∗ ptsToUninit (sret + 1#64) 8 ∗
              ptsToUninit (sret + 9#64) 1 ∗ ptsToUninit (sret + 10#64) 4 ∗ ptsToUninit (sret + 14#64) 2 ∗
              ptsToUninit (sret + 16#64) 16 ∗ ptsToUninit (sret + 32#64) 1 ∗ ptsToUninit (sret + 33#64) 23) := by
            rw [ptsToUninit_add (addr := sret) (m := 1) (n := 55) (by decide),
              ptsToUninit_add (addr := sret + 1#64) (m := 8) (n := 47) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 8#64) (m := 1) (n := 46) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64) (m := 4) (n := 42) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64) (m := 2) (n := 40) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64 + 2#64) (m := 16) (n := 24) (by decide),
              ptsToUninit_add (addr := sret + 1#64 + 8#64 + 1#64 + 4#64 + 2#64 + 16#64) (m := 1) (n := 23) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_apply (Entails.of_eq hsp_ab1)
          ir_sep_apply (Entails.of_eq hsp_ok)
          ir_materialize_uninit (sret + 33#64) pad23 hpad23
          ir_steps
          simp only [VDec.Lift.abiCallPostSret, hdec, LocalIkExactResultOwn, IdentityKeyAt, PublicKeyAt,
            BitVec.add_assoc,
            show ∀ x : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x by intro; bv_solve,
            show ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b by intro; bv_solve,
            show ∀ b : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b by intro; bv_solve,
            show BitVec.truncate 8 0#32 = 0#8 from rfl]
          have hout_pk :
              (ptsToU64 (sret + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
               ptsToU8 (sret + 9#64) .full (pk.bytes.toList.getD 8 0#8) ∗
               ptsToU32 (sret + 10#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
               ptsToU16 (sret + 14#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
               ptsToU64 (sret + 16#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
               ptsToU64 (sret + 24#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
               ptsToU8 (sret + 32#64) .full (pk.bytes.toList.getD 31 0#8)) ⊢
              ptsTo (sret + 1#64) .full pk.bytes.toList := by
            rw [split32_pk (sret + 1#64) pk.bytes.toList pk.bytes.toList_length]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
          have hcl_ab0 : (ptsToU8 (ab 0) .full 0#8 ∗ ptsToU64 (ab 0 + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
              ptsToU8 (ab 0 + 9#64) .full (pk.bytes.toList.getD 8 0#8) ∗ ptsToU32 (ab 0 + 10#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
              ptsToU16 (ab 0 + 14#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗ ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
              ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗ ptsToU8 (ab 0 + 32#64) .full (pk.bytes.toList.getD 31 0#8) ∗
              ptsTo (ab 0 + 33#64) .full pad7 ∗ ptsToUninit (ab 0 + 40#64) 8) ⊢ |==> ptsToUninit (ab 0) 48 := by
            have hp32 := (split32_pk (ab 0 + 1#64) pk.bytes.toList pk.bytes.toList_length).symm
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp32
            dsimp only [ptsToU8]
            sep_rw [Entails.of_eq hp32, AtomSep.ptsTo_uninit_of_full (ab 0) [0#8],
              AtomSep.ptsTo_uninit_of_full (ab 0 + 1#64) pk.bytes.toList, AtomSep.ptsTo_uninit_of_full (ab 0 + 33#64) pad7]
            simp only [List.length_singleton, pk.bytes.toList_length, hpad7]
            rw [ptsToUninit_add (addr := ab 0) (m := 1) (n := 47) (by decide),
              ptsToUninit_add (addr := ab 0 + 1#64) (m := 32) (n := 15) (by decide),
              ptsToUninit_add (addr := ab 0 + 1#64 + 32#64) (m := 7) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
          have hcl_ab1 : (ptsToU32 (ab 1) .full (word32OfBytesLE pk.bytes.toList 9) ∗
              ptsToU16 (ab 1 + 4#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗ ptsToUninit (ab 1 + 6#64) 2) ⊢
              |==> ptsToUninit (ab 1) 8 := by
            dsimp only [ptsToU32, ptsToU16]
            sep_rw [AtomSep.ptsTo_uninit_of_full (ab 1) (leBytes32 (word32OfBytesLE pk.bytes.toList 9)),
              AtomSep.ptsTo_uninit_of_full (ab 1 + 4#64) (leBytes16 (word16OfBytesLE pk.bytes.toList 13))]
            simp only [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes16_length]
            rw [ptsToUninit_add (addr := ab 1) (m := 4) (n := 4) (by decide),
              ptsToUninit_add (addr := ab 1 + 4#64) (m := 2) (n := 2) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
          sep_rw [hout_pk, hcl_ab0, hcl_ab1]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ pad23)))
          rw [pure_eq_emp ⟨hsret56, hpad23⟩, pure_eq_emp (by bv_omega : (sret + 1#64).toNat + 32 ≤ 2 ^ 64), AtomSep.emp_sepConj]
          dsimp only [SessionStructureOwn]; sep_perm
        · exfalso; revert htag; decide
      · have hdec : decodeIdentityKey sd.localIdentityPublic = .error .noKeyTypeIdentifier := by simp [decodeIdentityKey, hdes]; rfl
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hpad7, htail24⟩
        have h0s : ptsToU64 (ab 0 + 8#64) .full 0#64 = (ptsToU8 (ab 0 + 8#64) .full 0#8 ∗ ptsToU8 (ab 0 + 9#64) .full 0#8 ∗ ptsTo (ab 0 + 10#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
          have h0 : leBytes64 0#64 = [0#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
          dsimp only [ptsToU64, ptsToU8]; rw [h0, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]; simp [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h0s]; ir_steps
        ir_branch h1; · exfalso; revert h1; decide
        ir_enter; ir_steps; ir_branch h2; · exfalso; revert h2; decide
        ir_enter; ir_branch h3; · exfalso; revert h3; decide
        ir_enter
        ir_sep_rw [clean_err_prefix16 (ab 0) 1#8 0#8 0#8 pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] hpad7 rfl]
        exact IRReaches.conseq (by sep_perm) (herr9 .noKeyTypeIdentifier 7 tail24 _ _ hdec (by decide) (by decide) htail24)
      · have hdec : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyType t) := by simp [decodeIdentityKey, hdes]; rfl
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hpad7, htail30⟩
        have h89 : ptsTo (ab 0 + 8#64) .full [1#8, t] = (ptsToU8 (ab 0 + 8#64) .full 1#8 ∗ ptsToU8 (ab 0 + 9#64) .full t) := by
          change ptsTo _ .full ([1#8] ++ [t]) = _; rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
        have h30 : ptsTo (ab 0 + 10#64) .full tail30 = (ptsTo (ab 0 + 10#64) .full (tail30.take 6) ∗ ptsTo (ab 0 + 16#64) .full (tail30.drop 6)) := by
          conv_lhs => rw [← List.take_append_drop 6 tail30]
          have h := ptsTo_append (addr := ab 0 + 10#64) (dq := .full) (bs1 := tail30.take 6) (bs2 := tail30.drop 6) (by simp [htail30])
          rwa [show (tail30.take 6).length = 6 by simp [htail30], show (ab 0 + 10#64) + 6#64 = ab 0 + 16#64 by bv_omega] at h
        rw [h89, h30]; ir_steps
        ir_branch h1; · exfalso; revert h1; decide
        ir_enter; ir_steps; ir_branch h2; · exfalso; revert h2; decide
        ir_enter; ir_branch h3
        · ir_enter
          ir_sep_rw [clean_err_prefix16 (ab 0) 1#8 1#8 t pad7 (tail30.take 6) hpad7 (by simp [htail30])]
          exact IRReaches.conseq (by sep_perm) (herr9 (.badKeyType t) 8 (tail30.drop 6) _ _ hdec (by decide) (by decide) (by simp [htail30]))
        · exfalso; revert h3; decide
      · have hdec : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyLength n) := by simp [decodeIdentityKey, hdes]; rfl
        rw [hdes]; dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hpad7, htail16⟩
        have h2s : ptsToU64 (ab 0 + 8#64) .full 2#64 = (ptsToU8 (ab 0 + 8#64) .full 2#8 ∗ ptsToU8 (ab 0 + 9#64) .full 0#8 ∗ ptsTo (ab 0 + 10#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
          have h2 : leBytes64 2#64 = [2#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
          dsimp only [ptsToU64, ptsToU8]; rw [h2, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]; simp [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h2s]; ir_steps
        ir_branch h1; · exfalso; revert h1; decide
        ir_enter; ir_steps; ir_branch h2
        · ir_enter; ir_branch h3; · exfalso; revert h3; decide
          ir_enter; ir_steps
          have hm24 : (ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 n) ∗ ptsTo (ab 0 + 24#64) .full tail16) ⊢
              ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 n) ++ tail16) := by
            have h := (ptsTo_append (addr := ab 0 + 16#64) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (by simp [htail16])).symm
            rw [AtomSep.Pure.leBytes64_length, show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 by bv_omega] at h; exact Entails.of_eq h
          ir_sep_apply hm24
          ir_sep_rw [clean_err_prefix16 (ab 0) 1#8 2#8 0#8 pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] hpad7 rfl]
          exact IRReaches.conseq (by sep_perm) (herr9 (.badKeyLength n) 9 (leBytes64 (BitVec.ofNat 64 n) ++ tail16) _ _ hdec (by decide) (by decide) (by simp [htail16]))
        · exfalso; revert h2; decide
    · exact ⟨ab 0, bufL, rfl⟩
    · exact ⟨rfl, rfl, rfl, hlen63, by omega, hslice_bnd⟩
  cases hpack : VDec.Lift.packArgsSret 1 args with
  | none =>
    change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 1 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  | some _ =>
    rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    exact hmain _ _

theorem session_state_local_ik_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_exact_atom_ok block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

theorem session_state_local_ik_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionLocalIkAtom.id) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rcases hok with ⟨ik, hik⟩
  have hex := session_state_local_ik_exact_atom_ok (onExit := onExit) block sretPtr selfPtr dq sd stackNeed
    hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hex rb cap hsp hcap))
  · dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, hsretAl, h3, h4⟩
  · intro pc'; dsimp only [sessionStateLocalIkSpec, sessionStateLocalIkExactSpec]
    rw [hik]; dsimp only [LocalIkExactResultOwn, LocalIkResultOwn]; exact Entails.rfl

theorem session_state_local_ik_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat)
    (hok : ∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik)
    (hsretAl : sretPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hsn : 112 ≤ stackNeed := by omega)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd stackNeed) := by
  rw [show pl.symAddr sessionStateLocalIkSym = _ from hpl.sym_08]
  exact session_state_local_ik_atom_ok block sretPtr selfPtr dq sd stackNeed
    hok hsretAl hpl hcore hsess hdrop hlog hsn hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild2
