/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoSessionSetUnackPkmDecomp
import ProofLib.VDec
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `SessionState::set_unacknowledged_pre_key_message` (`Protocol.SessionBuild4a`, `P068`)

VDec `0-sorry` `AbiCallOk` contracts for `SessionState::set_unacknowledged_pre_key_message`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero sepExists_intro emp_sepConj bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal TimespecMemOwn DurationResultOwn subTimespecDiff durationSinceOkSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt RustVecU8Own
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  SessionCoreFrame dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_messageAtom
)
open GeneratedLean.VDec.ProtoSessionSetUnackPkmDecomp (
  protoSessionSetUnackPkmMachCFG protoSessionSetUnackPkmHints protoSessionSetUnackPkmIR
  protoSessionSetUnackPkm_decompiled protoSessionSetUnackPkm_all64
)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Symbol, Budget Constants, & `AbiSpec`s -/

abbrev sessionSetUnackAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_messageAtom

@[expose] def sessionStateSetUnackPreKeyMsgSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_message"

@[expose] def sessionStateSetUnackPhysNeed : Nat := 2 * mallocPhysCost 33
@[expose] def sessionStateSetUnackSlotsNeed : Nat := 2 * mallocSlotsCost 33

@[expose] def sessionStateSetUnackPreKeyMsgSecsSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      (match opkId with
       | none => rb.x1.truncate 32 = 0#32
       | some id => rb.x1.truncate 32 = 1#32 ∧ rb.x2.truncate 32 = id) ∧
      rb.x3.truncate 32 = spkId ∧ rb.x4 = baseKeyPtr ∧
      rb.x5 = tvSec ∧ rb.x6.truncate 32 = tvNsec ∧
      tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let ppk : ProtoPendingPreKeyData :=
      { baseKey := baseKey.serialize
        preKeyId := opkId
        timestamp := tvSec
        signedPreKeyId := spkId }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureU32Own block selfPtr .full { sd with pendingPreKey := some ppk } ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      heap pa sa

#derive_abi_frames sessionStateSetUnackPreKeyMsgSecsSpec

@[expose] def sessionStateSetUnackPreKeyMsgSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      (match opkId with
       | none => rb.x1.truncate 32 = 0#32
       | some id => rb.x1.truncate 32 = 1#32 ∧ rb.x2.truncate 32 = id) ∧
      rb.x3.truncate 32 = spkId ∧ rb.x4 = baseKeyPtr ∧
      rb.x5 = tvSec ∧ rb.x6.truncate 32 = tvNsec ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let tsMillis : BitVec 64 := tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64
    let ppk : ProtoPendingPreKeyData :=
      { baseKey := baseKey.serialize
        preKeyId := opkId
        timestamp := tsMillis
        signedPreKeyId := spkId }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      heap pa sa

#derive_abi_frames sessionStateSetUnackPreKeyMsgSpec

/-! ## 2. Pure Timestamp & Layout Helpers -/

private theorem timespec_ge_epoch {tvSec : BitVec 64} {tvNsec : BitVec 32}
    (hsec : tvSec.toNat < 2 ^ 63) :
    TimespecVal.Ge ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ ∧
      (⟨tvSec, tvNsec⟩ : TimespecVal).sec.toInt - (⟨0#64, 0#32⟩ : TimespecVal).sec.toInt <
        (2 ^ 64 - 1 : Int) := by
  have h2 : 2 * tvSec.toNat < 2 ^ 64 := by omega
  have hti : tvSec.toInt = (tvSec.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [h2, ↓reduceIte]
  have hz : (0#64 : BitVec 64).toInt = 0 := rfl
  refine ⟨?_, by rw [hti, hz]; omega⟩
  dsimp only [TimespecVal.Ge]
  by_cases h0 : tvSec.toNat = 0
  · right; exact ⟨BitVec.eq_of_toNat_eq (by simpa using h0), Nat.zero_le _⟩
  · left; rw [hz, hti]; omega

private theorem subTimespecDiff_epoch {tvSec : BitVec 64} {tvNsec : BitVec 32}
    (hsec : tvSec.toNat < 2 ^ 63) :
    subTimespecDiff ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ = (tvSec, tvNsec) := by
  have h2 : 2 * tvSec.toNat < 2 ^ 64 := by omega
  have hti : tvSec.toInt = (tvSec.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [h2, ↓reduceIte]
  dsimp only [subTimespecDiff]
  simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_le, ↓reduceIte, hti,
    show (0#64 : BitVec 64).toInt = 0 from rfl, Int.sub_zero,
    Int.toNat_natCast, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem subPState_lt_one_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap) 1#64).n !=
      (AtomSep.subPState (BitVec.ofNat 64 cap) 1#64).v) = false := by
  have hgen : ∀ x : BitVec 64, 1#64 ≤ x → x < 0x8000000000000000#64 →
      ((AtomSep.subPState x 1#64).n != (AtomSep.subPState x 1#64).v) = false := by
    intro x h1' h2'; simp only [AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]; bv_solve
  exact hgen _ (by simp [BitVec.le_def]; omega) (by simp [BitVec.lt_def]; omega)

private theorem sessionStructure_unpack_ppk (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd =
      (SessionCoreFrame block p sd ∗
       RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
       OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗
       OptPendingPreKeyOwn block (p + 0xf8#64) .full sd.pendingPreKey ∗
       OptPendingKyberOwn block (p + 0x128#64) .full sd.pendingKyberPreKey) := by
  dsimp only [SessionStructureOwn, SessionCoreFrame]; sep_perm

private theorem sessionStructureU32_pack_ppk (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) :
    (SessionCoreFrame block p sd ∗
     RustVecU8Own block (p + 0x78#64) .full sd.pqRatchetState ∗
     OptProtoChainOwn block (p + 0x90#64) .full sd.senderChain ∗
     OptPendingPreKeyU32Own block (p + 0xf8#64) .full (some ppk) ∗
     OptPendingKyberOwn block (p + 0x128#64) .full sd.pendingKyberPreKey) ⊢
    SessionStructureU32Own block p .full { sd with pendingPreKey := some ppk } := by
  dsimp only [SessionStructureU32Own, SessionStructureOwn, OptPendingPreKeyU32Own, SessionCoreFrame]
  sep_perm

/-! ## 3. VDec Proof of `SessionState::set_unacknowledged_pre_key_message` -/

set_option maxHeartbeats 800000 in
theorem session_state_set_unack_secs_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr sessionSetUnackAtom.id) ctx
      (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
        sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionSetUnackAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let mcs := max 144 (max (32 + m.mallocStackNeed) m.freeStackNeed)
  let spec0 := sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
    sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed (144 + mcs)
  refine AbiCallOk.conseq (spec := spec0) (by dsimp [spec0, sessionStateSetUnackPreKeyMsgSecsSpec, mcs]; exact hsn) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  let callees := calleeEnvOfList pl protoSessionSetUnackPkmMachCFG.symSigs
    [ fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
      fun s => ∃ ptr sz pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed),
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun s => ∃ ptr dq pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m ptr dq pk pa sa),
      fun s => ∃ sp sr tSelf tEar, s = abiCallSpecSret 3 0 (durationSinceOkSpec sp sr .full tSelf tEar),
      fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec .full bs) ]
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    sessionSetUnackAtom protoSessionSetUnackPkmMachCFG protoSessionSetUnackPkmHints protoSessionSetUnackPkmIR
    callees spec0 7 0 mcs hcode
    protoSessionSetUnackPkm_decompiled protoSessionSetUnackPkm_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec, mcs]; omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
      | 1 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ ⟨ptr, sz, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec, mcs]; omega, dealloc_no_refund_in_runtime_ctx m ptr sz pa sa hpl hrt hm⟩
      | 2 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec, mcs]; omega, hshim⟩
      | 3 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ ⟨ptr, dq, pk, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec, mcs]; omega, public_key_serialize_sym_ok m ptr dq pk pa sa hpl rt hcore hrt hm⟩
      | 4 => by
          cases h; exact calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ ⟨sp, sr, tS, tE, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [durationSinceOkSpec, mcs]; omega, rt.duration_since_ok_ok sp sr .full tS tE hrt⟩
      | 5 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionSetUnackAtom.id r.offset)
            fun _ ⟨bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec, mcs]; omega, memcpy_in_rt .full bs hpl hrt⟩
      | _ + 6 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
  intro ab args hab
  have ⟨hab0_ne, hab0_bnd⟩ := hab.1 0 40 rfl
  have hab0_m16 := hab.2 0 8 rfl
  have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hab0_40 : (ab 0).toNat + 40 ≤ 2 ^ 64 := by omega
  rcases hpack : VDec.Lift.packArgsAux {} 0 7 args with _ | rb0
  · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 7 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | ⟨v2, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r2 with _ | ⟨v3, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r3 with _ | ⟨v4, r4⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v4 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r4 with _ | ⟨v5, r5⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v5 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r5 with _ | ⟨v6, r6⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v6 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r6 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rename_i x0Val x1Val x2Val x3Val x4Val x5Val x6Val
  change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x0 := x0Val, x1 := x1Val, x2 := x2Val, x3 := x3Val, x4 := x4Val, x5 := x5Val, x6 := x6Val } ∗ ptsToUninit (ab 0) 40 ∗ emp) _
  ir_sep_apply (show spec0.pre { x0 := x0Val, x1 := x1Val, x2 := x2Val, x3 := x3Val, x4 := x4Val, x5 := x5Val, x6 := x6Val } ⊢
      ⌜x0Val = selfPtr ∧
        (match opkId with | none => BitVec.truncate 32 x1Val = 0#32 | some id => BitVec.truncate 32 x1Val = 1#32 ∧ BitVec.truncate 32 x2Val = id) ∧
        BitVec.truncate 32 x3Val = spkId ∧ x4Val = baseKeyPtr ∧ x5Val = tvSec ∧ BitVec.truncate 32 x6Val = tvNsec ∧
        tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      SessionStructureOwn m.Block selfPtr .full sd ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap physAvail slotsAvail from by
    dsimp only [spec0, sessionStateSetUnackPreKeyMsgSecsSpec]; exact Entails.rfl)
  ir_pure_left ⟨hx0, hopk, hx3, hx4, hx5, hx6, hsec63, hnsec, hpAvail, hsAvail⟩
  subst x0Val x4Val x5Val
  dsimp only [sessionStateSetUnackPhysNeed, sessionStateSetUnackSlotsNeed] at hpn hsln
  have hbk33 : baseKey.serialize.length = 33 := by simp [PublicKey.serialize, baseKey.bytes.toList_length]
  let pa1 := physAvail - mallocPhysCost 33; let sa1 := slotsAvail - mallocSlotsCost 33
  let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
  have hsp40 : ptsToUninit (ab 0) 40 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 24) := by
    rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 8#64) (m := 4) (n := 28) (by decide),
      ptsToUninit_add (addr := ab 0 + 8#64 + 4#64) (m := 4) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_apply (Entails.of_eq hsp40)
  ir_enter; ir_steps
  ir_call (abiCallSpec 1 2 (publicKeySerializeSpec m baseKeyPtr dqBk baseKey physAvail slotsAvail))
  · let tmpBuf := r0
    dsimp only [BoxSliceRegsOwn]; simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte]
    ir_pure_left ⟨_, htmpNe, htmpBnd, htmpLen⟩; rw [htmpLen]; ir_steps
    ir_branch hb63; swap; · exfalso; revert hb63; decide
    ir_enter; ir_branch hlen0; · exfalso; revert hlen0; decide
    ir_enter
    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps
      ir_call (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed))
      · let newBuf := r0
        rw [show (33#64 : BitVec 64).toNat = 33 from rfl]
        ir_pure_left ⟨hnewNe, _, hnewBnd⟩; ir_steps
        ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hnewNe hoom
        ir_enter; ir_steps
        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full baseKey.serialize))
        · ir_steps
          have hts_eq : (ptsToU64 (ab 0) .full tvSec ∗ ptsToU32 (ab 0 + 8#64) .full (BitVec.truncate 32 x6Val)) =
              TimespecMemOwn (ab 0) .full ⟨tvSec, tvNsec⟩ := by
            rw [hx6]; dsimp only [TimespecMemOwn, ptsToU64, ptsToU32]
          ir_sep_apply (Entails.of_eq hts_eq)
          obtain ⟨hge_ep, hdiff_ep⟩ := timespec_ge_epoch (tvNsec := tvNsec) hsec63
          ir_call (abiCallSpecSret 3 0 (durationSinceOkSpec (ab 0) (ab 0 + 16#64) .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩))
          · rw [subTimespecDiff_epoch hsec63]; dsimp only [DurationResultOwn, TimespecMemOwn]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_sep_apply (Entails.of_eq (ptsToU64_pair_eq (ab 0 + 16#64) 0#64 tvSec))
            ir_steps
            ir_sep_rw [AtomSep.ptsTo_uninit_of_full tmpBuf baseKey.serialize]
            simp only [hbk33]
            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block tmpBuf 33 pa2 sa2 m.freeStackNeed))
            · ir_sep_apply (Entails.of_eq (sessionStructure_unpack_ppk m.Block selfPtr sd))
              have hself344_extract : SessionCoreFrame m.Block selfPtr sd ⊢ ⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionCoreFrame m.Block selfPtr sd := by
                dsimp only [SessionCoreFrame]; sep_cancel
              ir_sep_apply hself344_extract; ir_pure_left hself344
              let post := fun rv : List VDec.IR.Val =>
                (abiCallSpec 7 0 spec0).post [.i64 selfPtr, .i64 x1Val, .i64 x2Val, .i64 x3Val, .i64 baseKeyPtr, .i64 tvSec, .i64 x6Val] rv ∗
                VDec.IR.allocasUninit ab protoSessionSetUnackPkmIR.allocas 0
              have hclean_ab0 : (ptsToU64 (ab 0) .full tvSec ∗ ptsToU32 (ab 0 + 8#64) .full tvNsec ∗
                  ptsToUninit (ab 0 + 12#64) 4 ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 0#64 ++ leBytes64 tvSec) ∗
                  ptsToU32 (ab 0 + 32#64) .full tvNsec ∗ ptsToUninit (ab 0 + 36#64) 4) ⊢ |==> ptsToUninit (ab 0) 40 := by
                dsimp only [ptsToU64, ptsToU32]
                sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (leBytes64 tvSec),
                  AtomSep.ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes32 tvNsec),
                  AtomSep.ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 0#64 ++ leBytes64 tvSec),
                  AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) (leBytes32 tvNsec)]
                simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, List.length_append]
                rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 32) (by decide),
                  ptsToUninit_add (addr := ab 0 + 8#64) (m := 4) (n := 28) (by decide),
                  ptsToUninit_add (addr := ab 0 + 8#64 + 4#64) (m := 4) (n := 24) (by decide),
                  ptsToUninit_add (addr := ab 0 + 8#64 + 4#64 + 4#64) (m := 16) (n := 8) (by decide),
                  ptsToUninit_add (addr := ab 0 + 8#64 + 4#64 + 4#64 + 16#64) (m := 4) (n := 4) (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
              ir_sep_rw [hclean_ab0]
              have hblk7 : ∀ newBuf : BitVec 64, newBuf ≠ 0#64 → newBuf.toNat + 33 ≤ 2 ^ 64 →
                  VDec.IR.IRReaches protoSessionSetUnackPkmIR callees ab post 7
                    [.i64 0#64, .i64 selfPtr, .i64 33#64, .i64 newBuf, .i64 tvSec,
                     .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1Val)),
                     .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x2Val)),
                     .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x3Val))]
                    (ptsToUninit (selfPtr + 0xf8#64) 48 ∗ ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33 ∗
                     SessionCoreFrame m.Block selfPtr sd ∗ RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗
                     OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗
                     OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
                     PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap pa2 sa2 ∗ ptsToUninit (ab 0) 40)
                    (tailPost := VDec.Lift.abiCallPost spec0 [.i64 selfPtr, .i64 x1Val, .i64 x2Val, .i64 x3Val, .i64 baseKeyPtr, .i64 tvSec, .i64 x6Val] 0) := by
                intro newBuf hnewNe' hnewBnd'
                refine VDec.IR.IRReaches.bupd_post ?_
                have hsp48 : ptsToUninit (selfPtr + 0xf8#64) 48 = (ptsToUninit (selfPtr + 0xf8#64) 44 ∗ ptsToUninit (selfPtr + 292#64) 4) := by
                  rw [ptsToUninit_add (addr := selfPtr + 0xf8#64) (m := 44) (n := 4) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_apply (Entails.of_eq hsp48)
                ir_materialize_uninit (selfPtr + 292#64) padEnd4 hpe4
                ir_enter; ir_steps
                dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, VDec.IR.allocasUninit, protoSessionSetUnackPkmIR,
                  spec0, sessionStateSetUnackPreKeyMsgSecsSpec]
                have hcsel0 : (if ConditionHolds .NE (AtomSep.subPState (BitVec.truncate 32 0#64) 0#32) = true then 0#64 else tvSec) = tvSec := by
                  have : ConditionHolds .NE (AtomSep.subPState (BitVec.truncate 32 0#64) 0#32) = false := by decide
                  rw [this]; rfl
                have htr : ∀ x : BitVec 64, BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = BitVec.truncate 32 x := by
                  intro; bv_solve
                have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 spkId) = spkId := by bv_solve
                simp only [hcsel0, htr, hx3, htr32, BitVec.ofNat_eq_ofNat, BitVec.add_assoc]
                have hvec_bk : (ptsToU64 (selfPtr + 248#64) .full 33#64 ∗ ptsToU64 (selfPtr + 256#64) .full newBuf ∗
                    ptsToU64 (selfPtr + 264#64) .full 33#64 ∗ ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33) ⊢
                    RustVecU8Own m.Block (selfPtr + 248#64) .full baseKey.serialize := by
                  dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ 33); refine Entails.trans ?_ (sepExists_intro _ newBuf)
                  simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
                  rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 33, by decide, hnewNe', hnewBnd'⟩, emp_sepConj]; sep_perm
                have hppk_pack : (RustVecU8Own m.Block (selfPtr + 248#64) .full baseKey.serialize ∗
                    ptsToU32 (selfPtr + 272#64) .full (BitVec.truncate 32 x1Val) ∗ ptsToU32 (selfPtr + 276#64) .full (BitVec.truncate 32 x2Val) ∗
                    ptsToU64 (selfPtr + 280#64) .full tvSec ∗ ptsToU32 (selfPtr + 288#64) .full spkId ∗ ptsTo (selfPtr + 292#64) .full padEnd4) ⊢
                    OptPendingPreKeyU32Own m.Block (selfPtr + 0xf8#64) .full
                      (some { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := tvSec, signedPreKeyId := spkId }) := by
                  dsimp only [OptPendingPreKeyU32Own]; refine Entails.trans ?_ (sepExists_intro _ padEnd4)
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hpe4⟩, emp_sepConj]
                  cases opkId with
                  | none =>
                    dsimp only at hopk ⊢; rw [hopk]
                    have hid_ex : (ptsToU32 (selfPtr + 272#64) .full 0#32 ∗ ptsToU32 (selfPtr + 276#64) .full (BitVec.truncate 32 x2Val)) ⊢
                        ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (selfPtr + 272#64) .full 0#32 ∗ ptsTo (selfPtr + 276#64) .full padId := by
                      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (BitVec.truncate 32 x2Val)))
                      rw [pure_eq_emp (by simp), emp_sepConj]; dsimp only [ptsToU32]; sep_perm
                    sep_rw [hid_ex]; sep_perm
                  | some id => rcases hopk with ⟨ht1, hid_eq⟩; dsimp only; rw [ht1, hid_eq]; sep_perm
                sep_rw [hvec_bk, hppk_pack,
                  sessionStructureU32_pack_ppk m.Block selfPtr sd
                    { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := tvSec, signedPreKeyId := spkId }]
                refine Entails.trans ?_ (bupd_intro _)
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro (fun pa => ∃ₛ sa, _) pa2))
                refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ sa2))
                rw [pure_eq_emp ⟨by dsimp only [pa2, pa1]; omega, by dsimp only [sa2, sa1]; omega⟩, emp_sepConj]
                sep_cancel
              have hw0 : word64OfBytesLE (leBytes64 0#64 ++ leBytes64 tvSec) 0 = 0#64 :=
                AtomSep.word64OfBytesLE_leBytes64 0#64
              have hw8 : word64OfBytesLE (leBytes64 0#64 ++ leBytes64 tvSec) 8 = tvSec := by
                rw [AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64]
              cases hppk_old : sd.pendingPreKey with
              | none =>
                dsimp only [OptPendingPreKeyOwn]
                ir_exists oldTail40; ir_pure_left ⟨hppk48, holdTail40⟩; ir_steps
                ir_branch hlt; swap; · exfalso; revert hlt; decide
                have hfr48 : (ptsToU64 (selfPtr + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (selfPtr + 0xf8#64 + 8#64) .full oldTail40) ⊢ |==> ptsToUninit (selfPtr + 0xf8#64) 48 := by
                  dsimp only [ptsToU64]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (selfPtr + 0xf8#64) (leBytes64 vecNoneNicheWord),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 0xf8#64 + 8#64) oldTail40]
                  simp only [AtomSep.Pure.leBytes64_length, holdTail40]
                  rw [ptsToUninit_add (addr := selfPtr + 0xf8#64) (m := 8) (n := 40) (by decide)]
                  exact Entails.trans (by sep_perm) (bupd_intro _)
                ir_sep_rw [hfr48]
                simp only [BitVec.ofNat_eq_ofNat, hw0, hw8]
                exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk7 _ hnewNe hnewBnd.2)
              | some oldP =>
                dsimp only [OptPendingPreKeyOwn]
                ir_exists oldPadEnd; ir_pure_left ⟨hppk48, holdPadEnd⟩
                conv in (RustVecU8Own m.Block _ .full oldP.baseKey) => dsimp only [RustVecU8Own]
                ir_exists oldCap; ir_exists oldBuf; ir_pure_left ⟨_, holdLe, hold63, holdNe, holdBnd⟩
                have hfr_tail16 : (ptsToU64 (selfPtr + 248#64 + 32#64) .full oldP.timestamp ∗
                    ptsToU32 (selfPtr + 248#64 + 40#64) .full oldP.signedPreKeyId ∗
                    ptsTo (selfPtr + 248#64 + 44#64) .full oldPadEnd) ⊢ |==> ptsToUninit (selfPtr + 248#64 + 32#64) 16 := by
                  dsimp only [ptsToU64, ptsToU32]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 32#64) (leBytes64 oldP.timestamp),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 40#64) (leBytes32 oldP.signedPreKeyId),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 44#64) oldPadEnd]
                  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, holdPadEnd]
                  rw [ptsToUninit_add (addr := selfPtr + 248#64 + 32#64) (m := 8) (n := 8) (by decide),
                    ptsToUninit_add (addr := selfPtr + 248#64 + 32#64 + 8#64) (m := 4) (n := 4) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
                have hfr_id_none : ∀ b4 : List (BitVec 8), b4.length = 4 →
                    (ptsToU32 (selfPtr + 248#64 + 24#64) .full 0#32 ∗ ptsTo (selfPtr + 248#64 + 28#64) .full b4) ⊢
                      |==> ptsToUninit (selfPtr + 248#64 + 24#64) 8 := by
                  intro b4 hb4; dsimp only [ptsToU32]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 24#64) (leBytes32 0#32),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 28#64) b4]
                  simp only [AtomSep.Pure.leBytes32_length, hb4]
                  rw [ptsToUninit_add (addr := selfPtr + 248#64 + 24#64) (m := 4) (n := 4) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
                have hfr_id_some : ∀ id : BitVec 32,
                    (ptsToU32 (selfPtr + 248#64 + 24#64) .full 1#32 ∗ ptsToU32 (selfPtr + 248#64 + 28#64) .full id) ⊢
                      |==> ptsToUninit (selfPtr + 248#64 + 24#64) 8 := by
                  intro id; dsimp only [ptsToU32]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 24#64) (leBytes32 1#32),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 28#64) (leBytes32 id)]
                  simp only [AtomSep.Pure.leBytes32_length]
                  rw [ptsToUninit_add (addr := selfPtr + 248#64 + 24#64) (m := 4) (n := 4) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
                have hfr_hdr48 : (ptsToU64 (selfPtr + 248#64) .full (BitVec.ofNat 64 oldCap) ∗
                    ptsToU64 (selfPtr + 248#64 + 8#64) .full oldBuf ∗
                    ptsToU64 (selfPtr + 248#64 + 16#64) .full (BitVec.ofNat 64 oldP.baseKey.length) ∗
                    ptsToUninit (selfPtr + 248#64 + 24#64) 8 ∗ ptsToUninit (selfPtr + 248#64 + 32#64) 16) ⊢ |==> ptsToUninit (selfPtr + 248#64) 48 := by
                  dsimp only [ptsToU64]
                  sep_rw [AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64) (leBytes64 (BitVec.ofNat 64 oldCap)),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 8#64) (leBytes64 oldBuf),
                    AtomSep.ptsTo_uninit_of_full (selfPtr + 248#64 + 16#64) (leBytes64 (BitVec.ofNat 64 oldP.baseKey.length))]
                  simp only [AtomSep.Pure.leBytes64_length]
                  rw [ptsToUninit_add (addr := selfPtr + 248#64) (m := 8) (n := 40) (by decide),
                    ptsToUninit_add (addr := selfPtr + 248#64 + 8#64) (m := 8) (n := 32) (by decide),
                    ptsToUninit_add (addr := selfPtr + 248#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
                    ptsToUninit_add (addr := selfPtr + 248#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (bupd_intro _)
                simp only [BitVec.ofNat_eq_ofNat] at hfr_tail16 hfr_id_none hfr_id_some hfr_hdr48 ⊢
                ir_sep_rw [hfr_tail16]
                cases oldP.preKeyId <;> (dsimp only; first | (ir_exists b4; ir_pure_left hb4; ir_sep_rw [hfr_id_none b4 hb4]) | (rename_i oldId; ir_sep_rw [hfr_id_some oldId]))
                all_goals
                  ir_steps
                  by_cases hc0 : oldCap = 0
                  · subst hc0; simp only [↓reduceIte]
                    ir_branch hlt; swap; · exfalso; revert hlt; decide
                    ir_sep_rw [hfr_hdr48]; simp only [BitVec.ofNat_eq_ofNat, hw0, hw8]
                    exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk7 _ hnewNe hnewBnd.2)
                  · simp only [hc0, ↓reduceIte]
                    ir_branch hlt
                    · exfalso; rw [subPState_lt_one_false (by omega) hold63] at hlt; exact Bool.noConfusion hlt
                    · ir_enter; simp only [BitVec.add_assoc]; ir_steps
                      ir_sep_rw [AtomSep.ptsTo_uninit_of_full oldBuf oldP.baseKey]
                      have hmb : (ptsToUninit oldBuf oldP.baseKey.length ∗ ptsToUninit (oldBuf + BitVec.ofNat 64 oldP.baseKey.length) (oldCap - oldP.baseKey.length)) ⊢ ptsToUninit oldBuf oldCap := by
                        conv_rhs => rw [show oldCap = oldP.baseKey.length + (oldCap - oldP.baseKey.length) by omega, ptsToUninit_add (by omega)]
                        exact Entails.rfl
                      ir_sep_apply hmb
                      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block oldBuf oldCap pa2 sa2 m.freeStackNeed))
                      · ir_steps; ir_sep_rw [hfr_hdr48]; simp only [BitVec.ofNat_eq_ofNat, hw0, hw8]
                        exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk7 _ hnewNe hnewBnd.2)
                      · exact ⟨oldBuf, oldCap, pa2, sa2, rfl⟩
            · exact ⟨_, 33, pa2, sa2, rfl⟩
          · exact ⟨ab 0, ab 0 + 16#64, ⟨tvSec, tvNsec⟩, ⟨0#64, 0#32⟩, rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl, hab0_ne, by omega, by omega, by bv_omega, by bv_omega, by bv_omega, hnsec, by change 0 < 1000000000; omega, hge_ep, hdiff_ep⟩
        · exact ⟨baseKey.serialize, rfl⟩
        · exact ⟨by simpa using hbk33, by change _ + 33 ≤ 2 ^ 64; omega, by change _ + 33 ≤ 2 ^ 64; omega⟩
      · exact ⟨pa1, sa1, rfl⟩
      · exact ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 33 ≤ pa1; dsimp [pa1]; omega, by change mallocSlotsCost 33 ≤ sa1; dsimp [sa1]; omega⟩
    · exact rfl
  · exact ⟨baseKeyPtr, dqBk, baseKey, physAvail, slotsAvail, rfl⟩
  · exact ⟨by bv_solve, by omega, by omega⟩

theorem session_state_set_unack_secs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) ctx
      (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
        sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateSetUnackPreKeyMsgSym = _ from hpl.sym_12]
  exact session_state_set_unack_secs_atom_ok m selfPtr baseKeyPtr dqBk sd opkId spkId baseKey
    tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl rt hcore hsess hrt hm hpn hsln hsn

theorem session_state_set_unack_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hsec : tvSec.toNat < 2 ^ 63) (hnsec : tvNsec.toNat < 1000000000)
    (hts_eq : tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64 = tvSec)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr sessionSetUnackAtom.id) ctx
      (sessionStateSetUnackPreKeyMsgSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
        sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hsecs := session_state_set_unack_secs_atom_ok m selfPtr baseKeyPtr dqBk sd opkId spkId
    baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl rt hcore hsess hrt hm hpn hsln hsn
  refine AbiCallOk.conseq (Nat.le_refl stackNeed) (fun rb => ?_) (fun _ _ => ?_) hsecs
  · dsimp only [sessionStateSetUnackPreKeyMsgSpec, sessionStateSetUnackPreKeyMsgSecsSpec]
    sep_cancel
    rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, hsec, hnsec, h7, h8⟩
  · dsimp only [sessionStateSetUnackPreKeyMsgSpec, sessionStateSetUnackPreKeyMsgSecsSpec]
    rw [hts_eq]
    refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
    dsimp only [SessionStructureU32Own]; sep_frame

theorem session_state_set_unack_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hsec : tvSec.toNat < 2 ^ 63) (hnsec : tvNsec.toNat < 1000000000)
    (hts_eq : tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64 = tvSec)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) ctx
      (sessionStateSetUnackPreKeyMsgSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
        sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateSetUnackPreKeyMsgSym = _ from hpl.sym_12]
  exact session_state_set_unack_atom_ok m selfPtr baseKeyPtr dqBk sd opkId spkId baseKey
    tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed
    hsec hnsec hts_eq hpl rt hcore hsess hrt hm hpn hsln hsn

end LibsignalBinary.Proofs.Protocol.SessionBuild4a
