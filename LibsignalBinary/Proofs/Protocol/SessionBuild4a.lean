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
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `SessionState::set_unacknowledged_pre_key_message` (`Protocol.SessionBuild4a`, `P068`)

Proves `0-sorry` `AbiCallOk` contracts for [LibsignalBinary](../../../README.md):
- `session_state_set_unack_secs_atom_ok` / `session_state_set_unack_secs_sym_ok`: general
  `duration_since(UNIX_EPOCH).unwrap_or_default().as_secs()` contract producing
  `SessionStructureU32Own` for any `tvSec.toNat < 2 ^ 63` and `tvNsec.toNat < 1000000000`.
- `session_state_set_unack_atom_ok` / `session_state_set_unack_sym_ok`: `rfl`-identical to
  `Cli.ExtDepsProtocol2.sessionStateSetUnackPreKeyMsgSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepConj_assoc emp_sepConj sepConj_emp bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal TimespecMemOwn DurationResultOwn subTimespecDiff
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
  BoxSliceRegsOwn public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ptsToU64_pair_eq SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
  alloc_u8_pure memcpy_u8_pure memcpy_in_rt ze64_trunc32
  reloc_hdr24 reloc_ppk_tail reaches_forget_reloc
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  SessionCoreFrame reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_messageAtom
)

/-! ## 1. Symbol, Budget Constants, & `AbiSpec`s -/

abbrev sessionSetUnackAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_messageAtom

@[expose] def sessionStateSetUnackPreKeyMsgSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_message"

@[expose] def sessionStateSetUnackPhysNeed : Nat := 2 * mallocPhysCost 33
@[expose] def sessionStateSetUnackSlotsNeed : Nat := 2 * mallocSlotsCost 33

/-- General `as_secs()` contract for `SessionState::set_unacknowledged_pre_key_message`,
producing `SessionStructureU32Own` (whose `pendingPreKey` discriminant is a 4-byte `u32`). -/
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

@[simp] theorem sessionStateSetUnackPreKeyMsgSecsSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSecsSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateSetUnackPreKeyMsgSecsSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSecsSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::set_unacknowledged_pre_key_message` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionStateSetUnackPreKeyMsgSpec`). -/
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

@[simp] theorem sessionStateSetUnackPreKeyMsgSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateSetUnackPreKeyMsgSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure Timestamp & Layout Helpers -/

private theorem reaches_push_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem mov_w_eq (x : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
    BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, ze64_trunc32]

private theorem timespec_ge_epoch {tvSec : BitVec 64} {tvNsec : BitVec 32}
    (hsec : tvSec.toNat < 2 ^ 63) :
    TimespecVal.Ge ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ ∧
      (⟨tvSec, tvNsec⟩ : TimespecVal).sec.toInt - (⟨0#64, 0#32⟩ : TimespecVal).sec.toInt <
        (2 ^ 64 - 1 : Int) := by
  have h2 : 2 * tvSec.toNat < 2 ^ 64 := by omega
  have hti : tvSec.toInt = (tvSec.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [h2, ↓reduceIte]
  have hz : (0#64 : BitVec 64).toInt = 0 := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [TimespecVal.Ge]
    by_cases h0 : tvSec.toNat = 0
    · right
      refine ⟨BitVec.eq_of_toNat_eq (by simpa using h0), Nat.zero_le _⟩
    · left; rw [hz, hti]; omega
  · rw [hti, hz]; omega

private theorem subTimespecDiff_epoch {tvSec : BitVec 64} {tvNsec : BitVec 32}
    (hsec : tvSec.toNat < 2 ^ 63) :
    subTimespecDiff ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ = (tvSec, tvNsec) := by
  have h2 : 2 * tvSec.toNat < 2 ^ 64 := by omega
  have hti : tvSec.toInt = (tvSec.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [h2, ↓reduceIte]
  have hz : (0#64 : BitVec 64).toInt = 0 := rfl
  have hz32 : (0#32 : BitVec 32).toNat = 0 := rfl
  dsimp only [subTimespecDiff]
  simp only [hz32, Nat.zero_le, ↓reduceIte, hti, hz, Int.sub_zero,
    Int.toNat_natCast, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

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

/-! ## 3. `P068` `SessionState::set_unacknowledged_pre_key_message` (`0x266198`, `78i`) -/

set_option maxHeartbeats 400000 in
private theorem set_unack_write_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb rbW : MachineRegs) (reqStack : Nat)
    (dqBk : Dfrac) (sd : ProtoSessionData) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (baseKey : PublicKey) (tvNsec : BitVec 32)
    (newBuf : BitVec 64) (physAvail slotsAvail physNeed slotsNeed pa2 sa2 : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded sessionSetUnackAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bnd : 144 ≤ rb.sp.toNat)
    (hstack_need : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ reqStack)
    (hself344 : rb.x0.toNat + 344 ≤ 2 ^ 64)
    (hopk : match opkId with
      | none => BitVec.truncate 32 rb.x1 = 0#32
      | some id => BitVec.truncate 32 rb.x1 = 1#32 ∧ BitVec.truncate 32 rb.x2 = id)
    (hx3 : BitVec.truncate 32 rb.x3 = spkId)
    (hbk33 : baseKey.serialize.length = 33)
    (hnewNe : newBuf ≠ 0#64) (hnewBnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hpa_out : physAvail - physNeed ≤ pa2) (hsa_out : slotsAvail - slotsNeed ≤ sa2)
    (es : rbW.sp = rb.sp - 144#64)
    (e29 : rbW.x29 = rb.sp - 144#64 + 48#64)
    (e19 : rbW.x19 = BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x3))
    (e20 : rbW.x20 = rb.x0)
    (e21 : rbW.x21 = BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2))
    (e22 : rbW.x22 = BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x1))
    (e23 : rbW.x23 = 33#64)
    (e24 : rbW.x24 = newBuf)
    (e26 : rbW.x26 = 0#64)
    (e27 : rbW.x27 = rb.x5)
    (e28 : rbW.x28 = rb.x28)
    (hsimdW : SimdCsEq rb rbW) :
    Reaches onExit (pl.atomAddr sessionSetUnackAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rbW ∗
       StackBelow (rb.sp - 144#64) (reqStack - 144) ∗
       ptsToUninit (rb.sp - 144#64) 8 ∗
       ptsToU64 (rb.sp - 144#64 + 8#64) .full rb.x5 ∗
       ptsToU32 (rb.sp - 144#64 + 16#64) .full tvNsec ∗
       ptsToUninit (rb.sp - 144#64 + 20#64) 4 ∗
       ptsToU64 (rb.sp - 144#64 + 24#64) .full 0#64 ∗
       ptsToU64 (rb.sp - 144#64 + 32#64) .full rb.x5 ∗
       ptsToU32 (rb.sp - 144#64 + 40#64) .full tvNsec ∗
       ptsToUninit (rb.sp - 144#64 + 44#64) 4 ∗
       ptsTo (rb.sp - 144#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo (rb.sp - 144#64 + 64#64) .full (leBytes64 rb.x27) ∗
       ptsToUninit (rb.sp - 144#64 + 72#64) 8 ∗
       ptsTo (rb.sp - 144#64 + 80#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo (rb.sp - 144#64 + 96#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo (rb.sp - 144#64 + 112#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo (rb.sp - 144#64 + 128#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
       ptsToUninit (rb.x0 + 0xf8#64) 48 ∗
       ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33 ∗
       SessionCoreFrame m.Block rb.x0 sd ∗
       RustVecU8Own m.Block (rb.x0 + 0x78#64) .full sd.pqRatchetState ∗
       OptProtoChainOwn m.Block (rb.x0 + 0x90#64) .full sd.senderChain ∗
       OptPendingKyberOwn m.Block (rb.x0 + 0x128#64) .full sd.pendingKyberPreKey ∗
       PublicKeyAt rb.x4 dqBk baseKey ∗
       m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        (let ppk : ProtoPendingPreKeyData :=
          { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := rb.x5, signedPreKeyId := spkId }
         ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureU32Own m.Block rb.x0 .full { sd with pendingPreKey := some ppk } ∗
          PublicKeyAt rb.x4 dqBk baseKey ∗ m.Heap pa sa)) := by
  have hrW : rbW = { rbW with
      sp := rb.sp - 144#64, x29 := rb.sp - 144#64 + 48#64,
      x19 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x3), x20 := rb.x0,
      x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2),
      x22 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x1),
      x23 := 33#64, x24 := newBuf, x26 := 0#64, x27 := rb.x5, x28 := rb.x28 } := by
    cases rbW; subst_vars; rfl
  conv in (regsOwn rbW) => rw [hrW]
  rw [ptsToUninit_add (addr := rb.x0 + 0xf8#64) (m := 44) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb.x0 + 292#64) 4 (by sep_frame; exact Entails.rfl) fun padEnd4 hpe4 => ?_
  apply reaches_push_past_ctx_regs
  sym_steps to 0xec
  dsimp only [ptsToU64, ptsToU32]
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 16#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 16#64) 4 4 (by decide)
    (by rw [show (rb.sp - 144#64 + 16#64) + 4#64 = rb.sp - 144#64 + 20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 24#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 32#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 144#64 + 40#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 24#64) 8 8 (by decide)
    (by rw [show (rb.sp - 144#64 + 24#64) + 8#64 = rb.sp - 144#64 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 24#64) 16 4 (by decide)
    (by rw [show (rb.sp - 144#64 + 24#64) + 16#64 = rb.sp - 144#64 + 40#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb.sp - 144#64 + 24#64) 20 4 (by decide)
    (by rw [show (rb.sp - 144#64 + 24#64) + 20#64 = rb.sp - 144#64 + 44#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  apply reaches_push_past_ctx_regs
  apply reaches_push_past_ctx_regs
  apply reaches_push_past_ctx_regs
  sym_steps
  stack_frame join (rb.sp - 144#64)
  sym_stack_free
  have hsimdEnd : SimdCsEq rb _ := simdCsEq_v8_15 hsimdW
  rcases hsimdEnd with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa2)
  rw [← ptsToU64_pair_eq (rb.x0 + 248#64) 33#64 newBuf]
  simp only [hx3, BitVec.add_assoc, BitVec.reduceAdd]
  have hvec_bk : (ptsToU64 (rb.x0 + 248#64) .full 33#64 ∗
      ptsToU64 (rb.x0 + 256#64) .full newBuf ∗
      ptsToU64 (rb.x0 + 264#64) .full 33#64 ∗
      ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33) ⊢
      RustVecU8Own m.Block (rb.x0 + 248#64) .full baseKey.serialize := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 33)
    refine Entails.trans ?_ (sepExists_intro _ newBuf)
    simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 33, by decide, hnewNe, hnewBnd⟩, emp_sepConj]
    sep_perm
  sep_rw [hvec_bk]
  have hppk_pack :
      (RustVecU8Own m.Block (rb.x0 + 248#64) .full baseKey.serialize ∗
       ptsTo (rb.x0 + 272#64) .full (leBytes32 (BitVec.truncate 32 rb.x1)) ∗
       ptsTo (rb.x0 + 276#64) .full (leBytes32 (BitVec.truncate 32 rb.x2)) ∗
       ptsTo (rb.x0 + 280#64) .full (leBytes64 rb.x5) ∗
       ptsTo (rb.x0 + 288#64) .full (leBytes32 spkId) ∗
       ptsTo (rb.x0 + 292#64) .full padEnd4) ⊢
      OptPendingPreKeyU32Own m.Block (rb.x0 + 0xf8#64) .full
        (some { baseKey := baseKey.serialize, preKeyId := opkId,
                timestamp := rb.x5, signedPreKeyId := spkId }) := by
    dsimp only [OptPendingPreKeyU32Own]
    refine Entails.trans ?_ (sepExists_intro _ padEnd4)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpe4⟩, emp_sepConj]
    cases opkId with
    | none =>
      dsimp only at hopk ⊢; rw [hopk]
      have hid_ex : (ptsTo (rb.x0 + 272#64) .full (leBytes32 0#32) ∗
          ptsTo (rb.x0 + 276#64) .full (leBytes32 (BitVec.truncate 32 rb.x2))) ⊢
          ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
            ptsToU32 (rb.x0 + 272#64) .full 0#32 ∗ ptsTo (rb.x0 + 276#64) .full padId := by
        refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (BitVec.truncate 32 rb.x2)))
        rw [pure_eq_emp (by simp), emp_sepConj]; dsimp only [ptsToU32]; sep_perm
      sep_rw [hid_ex]; dsimp only [ptsToU64, ptsToU32]; sep_perm
    | some id =>
      rcases hopk with ⟨ht1, hid_eq⟩
      dsimp only; rw [ht1, hid_eq]; dsimp only [ptsToU32, ptsToU64]; sep_perm
  have hfull_pack := sessionStructureU32_pack_ppk m.Block rb.x0 sd
    { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := rb.x5, signedPreKeyId := spkId }
  sep_rw [hppk_pack]
  sep_rw [hfull_pack]
  sep_cancel

set_option maxHeartbeats 400000 in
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
  have hv3c := hpl.no_veneers sessionSetUnackAtom.id 0x3c
  have hv60 := hpl.no_veneers sessionSetUnackAtom.id 0x60
  have hv70 := hpl.no_veneers sessionSetUnackAtom.id 0x70
  have hv88 := hpl.no_veneers sessionSetUnackAtom.id 0x88
  have hv9c := hpl.no_veneers sessionSetUnackAtom.id 0x9c
  have hvb0 := hpl.no_veneers sessionSetUnackAtom.id 0xb0
  have hvc8 := hpl.no_veneers sessionSetUnackAtom.id 0xc8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  dsimp only [sessionStateSetUnackPhysNeed, sessionStateSetUnackSlotsNeed] at hpn hsln
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateSetUnackPreKeyMsgSecsSpec] at hstack_ge
  have hstack_need : 144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ reqStack :=
    Nat.le_trans hsn hstack_ge
  dsimp only [sessionStateSetUnackPreKeyMsgSecsSpec]
  refine Reaches.mono_pre (by rw [sessionStructure_unpack_ppk]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hx0, hopk, hx3, hx4, hx5, hx6, hsec63, hnsec, hpa_in, hsa_in⟩
  subst hx0 hx4 hx5
  conv in (SessionCoreFrame _ _ _) => dsimp only [SessionCoreFrame]
  sym_open_inv as ⟨hself344⟩
  have hself_repack :
      (RustVecU8Own m.Block rb.x0 .full sd.localIdentityPublic ∗
       RustVecU8Own m.Block (rb.x0 + 0x18#64) .full sd.remoteIdentityPublic ∗
       RustVecU8Own m.Block (rb.x0 + 0x30#64) .full sd.rootKey ∗
       DefsLayout.VecProtoChainOwn m.Block (rb.x0 + 0x48#64) .full sd.receiverChains ∗
       RustVecU8Own m.Block (rb.x0 + 0x60#64) .full sd.aliceBaseKey ∗
       ptsToU32 (rb.x0 + 0x148#64) .full sd.sessionVersion ∗
       ptsToU32 (rb.x0 + 0x14c#64) .full sd.previousCounter ∗
       ptsToU32 (rb.x0 + 0x150#64) .full sd.remoteRegistrationId ∗
       ptsToU32 (rb.x0 + 0x154#64) .full sd.localRegistrationId) ⊢
      SessionCoreFrame m.Block rb.x0 sd := by
    dsimp only [SessionCoreFrame]; rw [pure_eq_emp hself344, emp_sepConj]; sep_perm
  sep_rw [hself_repack]
  have hsimd0 : SimdCsEq rb rb := simdCsEq_refl rb
  sym_stack_alloc 144
  stack_frame split (rb.sp - 144#64) [8, 8, 8, 24, 16, 8, 8, 16, 16, 16, 16]
  sym_steps to 0x3c
  -- 1. `PublicKey::serialize`
  have hp1 : mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail := ⟨by omega, by omega⟩
  sym_call (public_key_serialize_sym_ok m rb.x4 dqBk baseKey physAvail slotsAvail hpl rt hcore hrt hm)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hsimd1 := simdCsEq_step hsimd0 hcs1
  let pa1 := physAvail - mallocPhysCost 33
  let sa1 := slotsAvail - mallocSlotsCost 33
  have hbk33 : baseKey.serialize.length = 33 := by
    simp [PublicKey.serialize, baseKey.bytes.toList_length]
  dsimp only [BoxSliceRegsOwn]; simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, htmpNe, htmpBnd, htmpLenReg⟩
  let tmpBuf := rb_ret.x0
  rw [htmpLenReg]
  sym_steps to 0x60
  -- 2. `__rust_no_alloc_shim` + `__rust_alloc(33, 1)` + `memcpy`
  sym_call hshim
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hsimd2 := simdCsEq_step hsimd1 hcs2
  sym_steps to 0x70
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (n := 33) (pa := pa1) (sa := sa1)
    (by decide) (by decide) (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega)
  sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
  have hcs3 := ‹CalleeSavedPreserved _ _›
  have hsimd3 := simdCsEq_step hsimd2 hcs3
  let newBuf := rb_ret.x0
  sym_branch hoom
  · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let pa2 := pa1 - mallocPhysCost 33
    let sa2 := sa1 - mallocSlotsCost 33
    refine reaches_strip_alloc_pure (o := newBuf) (n := 33) (by sep_frame; exact Entails.rfl)
      fun hnewNe _ hnewBnd => ?_
    have hmc_dst : rb_ret.x0.toNat ≤ 18446744073709551583 := by
      dsimp only [newBuf] at hnewBnd; omega
    have hmc_src : tmpBuf.toNat ≤ 18446744073709551583 := by
      dsimp only [tmpBuf] at htmpBnd ⊢; omega
    sym_steps to 0x88
    obtain ⟨_, _, _⟩ := memcpy_u8_pure (n := 33) (dst := newBuf) (src := tmpBuf)
      (by decide) hnewBnd htmpBnd
    sym_call (memcpy_in_rt .full baseKey.serialize hpl hrt)
    have hcs4 := ‹CalleeSavedPreserved _ _›
    have hsimd4 := simdCsEq_step hsimd3 hcs4
    -- 3. `SystemTime::duration_since(&tSelf, UNIX_EPOCH)`
    sym_steps to 0x9c
    have hts_mem : (ptsTo (rb.sp - 144#64 + 8#64) .full (leBytes64 rb.x5) ∗
        ptsTo (rb.sp - 144#64 + 16#64) .full (leBytes32 (BitVec.truncate 32 rb.x6))) =
        TimespecMemOwn (rb.sp - 144#64 + 8#64) .full ⟨rb.x5, tvNsec⟩ := by
      rw [hx6]; dsimp only [TimespecMemOwn, ptsToU64, ptsToU32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hts_mem]
    apply reaches_push_past_ctx_regs
    obtain ⟨hge_ep, hdiff_ep⟩ := timespec_ge_epoch (tvNsec := tvNsec) hsec63
    have hsp8_ne : rb.sp - 144#64 + 8#64 ≠ 0#64 := by bv_omega
    have hsp8_al : (rb.sp - 144#64 + 8#64).toNat % 8 = 0 := by bv_omega
    have hsp8_bnd : (rb.sp - 144#64 + 8#64).toNat + 12 ≤ 2 ^ 64 := by bv_omega
    have hsp24_ne : rb.sp - 144#64 + 24#64 ≠ 0#64 := by bv_omega
    have hsp24_al : (rb.sp - 144#64 + 24#64).toNat % 8 = 0 := by bv_omega
    have hsp24_bnd : (rb.sp - 144#64 + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have hwf_self : (⟨rb.x5, tvNsec⟩ : TimespecVal).WellFormed := hnsec
    have hwf_ep : (⟨0#64, 0#32⟩ : TimespecVal).WellFormed := by change 0 < 1000000000; omega
    sym_call (rt.duration_since_ok_ok (rb.sp - 144#64 + 8#64) (rb.sp - 144#64 + 24#64)
      .full ⟨rb.x5, tvNsec⟩ ⟨0#64, 0#32⟩ hrt)
    have hcs5 := ‹CalleeSavedPreserved _ _›
    have hsimd5 := simdCsEq_step hsimd4 hcs5
    rw [subTimespecDiff_epoch hsec63]
    dsimp only [DurationResultOwn, TimespecMemOwn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- 4. Dealloc temporary `Box<[u8]>` (`tmpBuf`, `33` B)
    sym_steps to 0xb0
    refine reaches_forget_ptsTo tmpBuf 33 (by sep_frame; exact Entails.rfl) hbk33 ?_
    apply reaches_push_past_ctx_regs
    sym_call (dealloc_no_refund_in_runtime_ctx m tmpBuf 33 pa2 sa2 hpl hrt hm)
    have hcs6 := ‹CalleeSavedPreserved _ _›
    have hsimd6 := simdCsEq_step hsimd5 hcs6
    have hpa_out : physAvail - physNeed ≤ pa2 := by dsimp only [pa2, pa1]; omega
    have hsa_out : slotsAvail - slotsNeed ≤ sa2 := by dsimp only [sa2, sa1]; omega
    -- 5. Drop old `sd.pendingPreKey` at `+0x0b4..+0x0cc` and invoke `set_unack_write_tail`
    cases hppk_old : sd.pendingPreKey with
    | none =>
      dsimp only [OptPendingPreKeyOwn]
      sym_open_inv as ⟨oldTail40, hppk48, holdTail40⟩
      sym_steps to 0xcc
      refine reaches_forget_ptsTo (rb.x0 + 0xf8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (rb.x0 + 0x100#64) 40 (by sep_frame; exact Entails.rfl) holdTail40 ?_
      refine reaches_merge_uninit (rb.x0 + 0xf8#64) 8 40 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      apply reaches_push_past_ctx_regs
      sym_bind_regs rbW
      exact Reaches.mono_pre (by sep_perm)
        (set_unack_write_tail m rb rbW reqStack dqBk sd opkId spkId baseKey tvNsec newBuf
          physAvail slotsAvail physNeed slotsNeed pa2 sa2 hcode hsp (by omega) hstack_need
          hself344 (by cases opkId <;> exact hopk) hx3 hbk33 hnewNe hnewBnd hpa_out hsa_out
          rfl rfl (mov_w_eq rb.x3) rfl (mov_w_eq rb.x2) (mov_w_eq rb.x1)
          rfl rfl rfl rfl rfl (simdCsEq_upd hsimd6 rfl))
    | some oldP =>
      dsimp only [OptPendingPreKeyOwn]
      sym_open_inv as ⟨padEnd, hppk48, hpe_old⟩
      conv in (RustVecU8Own m.Block (rb.x0 + 0xf8#64) .full oldP.baseKey) => dsimp only [RustVecU8Own]
      sym_open_inv as ⟨cap, bufPtr, hhdr_old, hle_old, hc63_old, hne_old, hbnd_old⟩
      have hp24 : (rb.x0 + 0xf8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have hpt24 : ((rb.x0 + 0xf8#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have h100 : (rb.x0 + 0xf8#64) + 8#64 = rb.x0 + 0x100#64 := by bv_omega
      have htail_rel := reloc_ppk_tail .full oldP padEnd hpe_old
      sym_steps to 0xbc
      sym_branch hold_lt
      · have hold0 : cap = 0 := (slt_one_eq_true_iff hc63_old).mp hold_lt
        subst hold0; simp only [↓reduceIte]
        refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb.x0 + 0xf8#64) hp24
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_reloc htail_rel ((rb.x0 + 0xf8#64) + 24#64) hpt24
          (by cases oldP.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
        refine reaches_merge_uninit (rb.x0 + 0xf8#64) 24 24 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        apply reaches_push_past_ctx_regs
        sym_bind_regs rbW
        exact Reaches.mono_pre (by sep_perm)
          (set_unack_write_tail m rb rbW reqStack dqBk sd opkId spkId baseKey tvNsec newBuf
            physAvail slotsAvail physNeed slotsNeed pa2 sa2 hcode hsp (by omega) hstack_need
            hself344 (by cases opkId <;> exact hopk) hx3 hbk33 hnewNe hnewBnd hpa_out hsa_out
            rfl rfl (mov_w_eq rb.x3) rfl (mov_w_eq rb.x2) (mov_w_eq rb.x1)
            rfl rfl rfl rfl rfl (simdCsEq_upd hsimd6 rfl))
      · have hold_ne0 : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hold_lt
        simp only [hold_ne0, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap oldP.baseKey hle_old
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        apply reaches_push_past_ctx_regs
        rw [h100]; sym_steps to 0xc8
        sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa2 sa2 hpl hrt hm)
        have hcs7 := ‹CalleeSavedPreserved _ _›
        have hsimd7 := simdCsEq_step hsimd6 hcs7
        rw [← h100]
        refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb.x0 + 0xf8#64) hp24
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_reloc htail_rel ((rb.x0 + 0xf8#64) + 24#64) hpt24
          (by cases oldP.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
        refine reaches_merge_uninit (rb.x0 + 0xf8#64) 24 24 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        apply reaches_push_past_ctx_regs
        sym_bind_regs rbW
        exact Reaches.mono_pre (by sep_perm)
          (set_unack_write_tail m rb rbW reqStack dqBk sd opkId spkId baseKey tvNsec newBuf
            physAvail slotsAvail physNeed slotsNeed pa2 sa2 hcode hsp (by omega) hstack_need
            hself344 (by cases opkId <;> exact hopk) hx3 hbk33 hnewNe hnewBnd hpa_out hsa_out
            rfl rfl (mov_w_eq rb.x3) rfl (mov_w_eq rb.x2) (mov_w_eq rb.x1)
            rfl rfl rfl rfl rfl (simdCsEq_upd hsimd7 rfl))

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
    refine Carbon.sepExists_mono fun pa => Carbon.sepExists_mono fun sa => ?_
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
