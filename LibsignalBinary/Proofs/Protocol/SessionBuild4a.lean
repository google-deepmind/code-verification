/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SessionSetUnackPkmDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `SessionState::set_unacknowledged_pre_key_message` (`Protocol.SessionBuild4a`, `P068`)

ProofLib V5 `0-sorry` `AbiCallOk` contracts for `SessionState::set_unacknowledged_pre_key_message`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero sepExists_intro emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord PublicKeyAt RustVecU8Own
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  OptPendingPreKeyU32Own SessionStructureU32Own
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState34set_unacknowledged_pre_key_messageAtom
)

public section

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

end

/-! ## 2. Pure Timestamp, Layout, & V5 Linking Helpers -/

open AtomSep (MachineRegs)
open AtomSep.ABI.V2 (
  FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Defs (
  TimespecVal TimespecMemOwn DurationResultOwn subTimespecDiff durationSinceOkSpec
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  SessionCoreFrame dealloc_no_refund_in_runtime_ctx
)
open GeneratedLean.VDec.ProtoV5SessionSetUnackPkmDecomp (
  protoSessionSetUnackPkm_ccTable protoSessionSetUnackPkm_hints protoSessionSetUnackPkm_l2
  protoSessionSetUnackPkm_lowerSoundWith
)
open ProofLib.V4 (V4CallSpec Val CallConv AllocaId SymId)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv aapcs64Sret
  FrameChunksAbLayout readCallConvArgs readCallConvRets callConvToCallSig?
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall_enter midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCall_abiCallOk_gpr
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  mkV4SretSpec aapcs64GprVals
)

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

private theorem leBytes64_bvInsertBits_32 (a b : BitVec 32) :
    leBytes64 (ProofLib.V4.bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) =
    leBytes32 a ++ leBytes32 b := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold ProofLib.V4.bvInsertBits; bv_solve)

private theorem slt_one_false_of_pos {n : Nat} (hpos : n ≠ 0) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 1#64 = false := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  have h2 : 2 * (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by omega
  have hti : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [h2, ↓reduceIte]; rw [htn]
  have h1 : (1#64 : BitVec 64).toInt = 1 := rfl
  simp only [BitVec.slt, hti, h1, decide_eq_false_iff_not]; omega

private def ppkRawSlots (p : BitVec 64) : SepProp :=
  ∃ₛ (b0 b8 b16 b24 b32 b40 b44 : List (BitVec 8)),
    ⌜b0.length = 8 ∧ b8.length = 8 ∧ b16.length = 8 ∧ b24.length = 8 ∧
      b32.length = 8 ∧ b40.length = 4 ∧ b44.length = 4⌝ ∗
    ptsTo p .full b0 ∗ ptsTo (p + 8#64) .full b8 ∗ ptsTo (p + 16#64) .full b16 ∗
    ptsTo (p + 24#64) .full b24 ∗ ptsTo (p + 32#64) .full b32 ∗
    ptsTo (p + 40#64) .full b40 ∗ ptsTo (p + 44#64) .full b44

private theorem ppkRawSlots_intro {p : BitVec 64} {b0 b8 b16 b24 b32 b40 b44 : List (BitVec 8)}
    (h : b0.length = 8 ∧ b8.length = 8 ∧ b16.length = 8 ∧ b24.length = 8 ∧
      b32.length = 8 ∧ b40.length = 4 ∧ b44.length = 4) :
    (ptsTo p .full b0 ∗ ptsTo (p + 8#64) .full b8 ∗ ptsTo (p + 16#64) .full b16 ∗
     ptsTo (p + 24#64) .full b24 ∗ ptsTo (p + 32#64) .full b32 ∗
     ptsTo (p + 40#64) .full b40 ∗ ptsTo (p + 44#64) .full b44) ⊢ ppkRawSlots p := by
  dsimp only [ppkRawSlots]
  refine Entails.trans ?_ (sepExists_intro _ b0); refine Entails.trans ?_ (sepExists_intro _ b8)
  refine Entails.trans ?_ (sepExists_intro _ b16); refine Entails.trans ?_ (sepExists_intro _ b24)
  refine Entails.trans ?_ (sepExists_intro _ b32); refine Entails.trans ?_ (sepExists_intro _ b40)
  refine Entails.trans ?_ (sepExists_intro _ b44)
  rw [pure_eq_emp h, emp_sepConj]; sep_perm

private theorem ppkRawSlots_of_none (p : BitVec 64) (tail40 : List (BitVec 8)) (h40 : tail40.length = 40) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail40) ⊢ ppkRawSlots p := by
  dsimp only [ptsToU64]
  have hs (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
      ptsTo a .full bs ⊢ (ptsTo a .full (bs.take n) ∗ ptsTo (a + BitVec.ofNat 64 n) .full (bs.drop n)) := by
    have hlen : (bs.take n).length = n := by simp [hn]
    conv_lhs => rw [← List.take_append_drop n bs, AtomSep.ptsTo_append (by simp; omega), hlen]
    exact Entails.rfl
  sep_rw [hs (p + 8#64) tail40 8 (by omega) (by omega)]
  sep_rw [hs (p + 8#64 + 8#64) (tail40.drop 8) 8 (by simp [h40]) (by simp [h40])]
  sep_rw [hs (p + 8#64 + 8#64 + 8#64) ((tail40.drop 8).drop 8) 8 (by simp [h40]) (by simp [h40])]
  sep_rw [hs (p + 8#64 + 8#64 + 8#64 + 8#64) (((tail40.drop 8).drop 8).drop 8) 8 (by simp [h40]) (by simp [h40])]
  sep_rw [hs (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) ((((tail40.drop 8).drop 8).drop 8).drop 8) 4 (by simp [h40]) (by simp [h40])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  refine Entails.trans (by sep_perm)
    (ppkRawSlots_intro (b0 := leBytes64 vecNoneNicheWord) (b8 := tail40.take 8)
      (b16 := (tail40.drop 8).take 8) (b24 := (tail40.drop 16).take 8)
      (b32 := (tail40.drop 24).take 8) (b40 := (tail40.drop 32).take 4) (b44 := tail40.drop 36)
      ⟨by simp, by simp [h40], by simp [h40], by simp [h40], by simp [h40], by simp [h40], by simp [h40]⟩)

private theorem optPreKeyId_to_ptsTo8 (p : BitVec 64) (optId : Option (BitVec 32)) :
    (match optId with
     | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId
     | some id => ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full id) ⊢
    ∃ₛ b8 : List (BitVec 8), ⌜b8.length = 8⌝ ∗ ptsTo (p + 24#64) .full b8 := by
  cases optId with
  | none =>
    ipm enter as [exists padId, [pure h4, h0, hp]]; ipm exit
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 0#32 ++ padId))
    rw [pure_eq_emp (by simp [h4]), emp_sepConj, AtomSep.ptsTo_append (by simp [h4])]
    dsimp only [ptsToU32]; rw [show (leBytes32 0#32).length = 4 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  | some id =>
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 1#32 ++ leBytes32 id))
    rw [pure_eq_emp (by simp), emp_sepConj, AtomSep.ptsTo_append (by simp)]
    dsimp only [ptsToU32]; rw [show (leBytes32 1#32).length = 4 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem ppkRawSlots_of_fields (p : BitVec 64) (w0 w8 w16 : BitVec 64)
    (b24 : List (BitVec 8)) (hb24 : b24.length = 8) (w32 : BitVec 64) (w40 : BitVec 32)
    (b44 : List (BitVec 8)) (hb44 : b44.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
     ptsTo (p + 24#64) .full b24 ∗ ptsToU64 (p + 32#64) .full w32 ∗
     ptsToU32 (p + 40#64) .full w40 ∗ ptsTo (p + 44#64) .full b44) ⊢ ppkRawSlots p := by
  dsimp only [ptsToU64, ptsToU32]
  exact ppkRawSlots_intro ⟨by simp, by simp, by simp, hb24, by simp, by simp, hb44⟩

private theorem fnSpecAt_of_forall_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {sig : AtomSep.ABI.V2.CallSig} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hfl : sig.flavor = .sysv := by rfl)
    (h : ∀ rb : MachineRegs, ∃ abi : AbiSpec,
      abi.stackNeed ≤ stackNeed ∧
      (v4Spec.pre (readCallConvArgs cc rb) ⊢ abi.pre rb) ∧
      (∀ rb', abi.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) ∧
      AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  have hfl' : (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec).sig.flavor = .sysv := hfl
  rw [hfl', ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  obtain ⟨abi, hst, hpre, hpost, hok⟩ := h rb
  have hreach := (AbiCallOk.def_iff.mp hok) rb stackNeed hsp hst
  refine AtomSep.Reaches.conseq ?_ (fun pc' => ?_) hreach
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; sep_rw [hpre]; sep_perm
  · dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
    sep_cancel
    refine AtomSep.sepExists_mono fun rb' => ?_
    sep_rw [hpost rb']; sep_perm

private def setUnackSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 1 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr "_RNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_since"
  | 6 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 7 => pl.atomAddr sessionSetUnackAtom.id
  | _ => 0#64

private def setUnackStackOf (mcs : Nat) : SymId → Nat
  | 7 => 144 + mcs
  | _ => mcs

private def setUnackProg : MidProg :=
  MidProg.add MidProg.empty 7
    { fn := protoSessionSetUnackPkm_l2
      cc := 0
      abPred := FrameChunksAbLayout protoSessionSetUnackPkm_hints.frameSize protoSessionSetUnackPkm_hints.chunks }

private def setUnackExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : Arm64EnvCtx :=
  let pa1 := physAvail - mallocPhysCost 33
  let sa1 := slotsAvail - mallocSlotsCost 33
  let pa2 := pa1 - mallocPhysCost 33
  let sa2 := sa1 - mallocSlotsCost 33
  let e0 := Arm64EnvCtx.empty (setUnackSymAddr pl) protoSessionSetUnackPkm_ccTable
  let e1 := e0.withCall 0 1 (mkV4GprSpec 1 1 2
    (fun | [x0] => ⌜x0 = baseKeyPtr ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
            PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun | _, [r0, r1] => PublicKeyAt baseKeyPtr dqBk baseKey ∗
            BoxSliceRegsOwn m.Block r0 r1 baseKey.serialize ∗ m.Heap pa1 sa1
         | _, _ => ⌜False⌝))
  let e2 := e1.withCall 2 3 (mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp))
  let e3 := e2.withCall 3 4 (mkV4GprSpec 4 2 1
    (fun | [x0, x1] => ⌜x0 = 33#64 ∧ x1 = 1#64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗ m.Heap pa1 sa1
         | _ => ⌜False⌝)
    (fun | [x0, _], [r0] =>
            ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit r0 x0.toNat ∗ m.Block r0 x0.toNat ∗
            m.Heap (pa1 - mallocPhysCost x0.toNat) (sa1 - mallocSlotsCost x0.toNat)
         | _, _ => ⌜False⌝))
  let e4 := e3.withCall 4 5 (mkV4GprSpec 5 3 1
    (fun | [dst, src, len] =>
            ⌜len.toNat = baseKey.serialize.length ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst baseKey.serialize.length ∗ ptsTo src .full baseKey.serialize
         | _ => ⌜False⌝)
    (fun | [dst, src, _], [r0] => ⌜r0 = dst⌝ ∗ ptsTo dst .full baseKey.serialize ∗ ptsTo src .full baseKey.serialize
         | _, _ => ⌜False⌝))
  let e5 := e4.withCall 5 6 (mkV4SretSpec 6 3
    (fun | srPtr, [spPtr, eSec, eNsec] =>
            ⌜eSec = 0#64 ∧ eNsec.truncate 32 = 0#32 ∧ spPtr ≠ 0#64 ∧ srPtr ≠ 0#64 ∧
              spPtr.toNat + 12 ≤ 2 ^ 64 ∧ srPtr.toNat + 24 ≤ 2 ^ 64 ∧
              spPtr.toNat % 8 = 0 ∧ srPtr.toNat % 8 = 0 ∧ tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000⌝ ∗
            TimespecMemOwn spPtr .full ⟨tvSec, tvNsec⟩ ∗ ptsToUninit srPtr 24
         | _, _ => ⌜False⌝)
    (fun | srPtr, [spPtr, _, _] => (durationSinceOkSpec spPtr srPtr .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩).post {} {}
         | _, _ => ⌜False⌝))
  e5.withCall 6 7 (mkV4GprSpec 7 3 0
    (fun | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ m.Block ptr sz.toNat ∗ m.Heap pa2 sa2
         | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa2 sa2))

private def setUnackAb0Res (ab0 tvSec : BitVec 64) (tvNsec : BitVec 32) : SepProp :=
  ptsToUninit ab0 8 ∗ ptsToU64 (ab0 + 8#64) .full tvSec ∗
  ptsToU32 (ab0 + 16#64) .full tvNsec ∗ ptsToUninit (ab0 + 20#64) 4 ∗
  ptsToU64 (ab0 + 24#64) .full 0#64 ∗ ptsToU64 (ab0 + 32#64) .full tvSec ∗
  ptsToU32 (ab0 + 40#64) .full tvNsec ∗ ptsToUninit (ab0 + 44#64) 4

section SetUnackPrivate

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (baseKeyPtr : BitVec 64) (dqBk : Dfrac)
  (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
  (physAvail slotsAvail physNeed slotsNeed : Nat)

private theorem setUnackExt_sound
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed) (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed) :
    let mcs := max 144 (max (32 + m.mallocStackNeed) m.freeStackNeed)
    Arm64ExtSound onExit ctx
      (setUnackExt m baseKeyPtr dqBk baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed)
      (setUnackStackOf mcs) .sysv := by
  intro mcs
  dsimp only [setUnackExt]
  let pa1 := physAvail - mallocPhysCost 33; let sa1 := slotsAvail - mallocSlotsCost 33
  let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
  refine arm64ExtSound_withCall (sig := .c 3 0 mcs .sysv) ?_ rfl rfl ?_
  · refine arm64ExtSound_withCall (sig := ProofLib.Arm64.V4.aapcs64SretCallSig 3 mcs .sysv) ?_ rfl rfl ?_
    · refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (by change 0 ≤ mcs; omega)
        (fun rb => by
          rw [show aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] from rfl]
          dsimp only [memcpyUninitSpec]
          ipm enter as [pure hmc, hU, hS]
          rcases hmc with ⟨hlen, hb1, hb2⟩; rw [← hlen]; ipm exit; sep_cancel)
        (fun rb rb' => by
          rw [show aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] from rfl,
            show aapcs64GprVals 1 rb' = [rb'.x0] from rfl]
          dsimp only [memcpyUninitSpec]; sep_perm)
        (memcpy_in_rt .full baseKey.serialize hpl hrt)
      refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (by change m.mallocStackNeed ≤ mcs; omega)
        (fun rb => by
          rw [show aapcs64GprVals 2 rb = [rb.x0, rb.x1] from rfl]
          dsimp only [rdlAllocSpec]
          sep_cancel; rcases hpure with ⟨hx0, hx1, hpa, hsa⟩; rw [hx0, hx1]
          dsimp only [sessionStateSetUnackPhysNeed, sessionStateSetUnackSlotsNeed] at hpn hsln
          exact ⟨by decide, by decide, by decide, by decide,
            by change mallocPhysCost 33 ≤ pa1; dsimp only [pa1]; omega,
            by change mallocSlotsCost 33 ≤ sa1; dsimp only [sa1]; omega⟩)
        (fun rb rb' => by
          rw [show aapcs64GprVals 2 rb = [rb.x0, rb.x1] from rfl,
            show aapcs64GprVals 1 rb' = [rb'.x0] from rfl]
          dsimp only [rdlAllocSpec]; sep_cancel)
        (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
      refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (by change 0 ≤ mcs; omega)
        (fun rb => by dsimp [aapcs64GprVals, rustNoAllocShimSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp [aapcs64GprVals, rustNoAllocShimSpec]; exact Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
      refine arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _) rfl
        (by change 32 + m.mallocStackNeed ≤ mcs; omega)
        (fun rb => by
          rw [show aapcs64GprVals 1 rb = [rb.x0] from rfl]
          dsimp only [publicKeySerializeSpec]
          sep_cancel; rcases hpure with ⟨hx0, hpa, hsa⟩
          dsimp only [sessionStateSetUnackPhysNeed, sessionStateSetUnackSlotsNeed] at hpn hsln
          exact ⟨hx0, by omega, by omega⟩)
        (fun rb rb' => by dsimp [aapcs64GprVals, publicKeySerializeSpec]; exact Entails.rfl)
        (public_key_serialize_sym_ok m baseKeyPtr dqBk baseKey physAvail slotsAvail hpl rt hcore hrt hm)
    · refine fnSpecAt_of_forall_abiCallOk (cc := aapcs64Sret 3) (stackNeed := mcs) rfl rfl fun rb => ?_
      refine ⟨durationSinceOkSpec rb.x0 rb.x8 .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩,
        by dsimp only [durationSinceOkSpec, mcs]; omega,
        by
          rw [show readCallConvArgs (aapcs64Sret 3) rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x8] from rfl]
          dsimp [mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, durationSinceOkSpec]
          sep_cancel; rcases hpure with ⟨he1, he2, hne, hsrNe, hb1, hb2, ha1, ha2, hsec, hns⟩
          obtain ⟨hge, hdiff⟩ := timespec_ge_epoch (tvNsec := tvNsec) hsec
          exact ⟨rfl, he1, he2, rfl, hne, ha1, hb1, hsrNe, ha2, hb2, hns, by change 0 < 1000000000; omega, hge, hdiff⟩,
        fun _ => Entails.rfl,
        rt.duration_since_ok_ok rb.x0 rb.x8 .full ⟨tvSec, tvNsec⟩ ⟨0#64, 0#32⟩ hrt⟩
  · refine fnSpecAt_of_forall_abiCallOk (cc := aapcs64CallConv 3 0 0 0 false) (stackNeed := mcs) rfl rfl fun rb => ?_
    refine ⟨freeBlockNoRefundSpec m.Heap m.Block rb.x0 rb.x1.toNat pa2 sa2 m.freeStackNeed,
      by change m.freeStackNeed ≤ mcs; omega,
      by
        rw [show readCallConvArgs (aapcs64CallConv 3 0 0 0 false) rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
        dsimp [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, freeBlockNoRefundSpec]; sep_cancel,
      fun _ => Entails.rfl,
      dealloc_no_refund_in_runtime_ctx m rb.x0 rb.x1.toNat pa2 sa2 hpl hrt hm⟩

private theorem setUnackProg_linked
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateSetUnackPhysNeed ≤ physNeed) (hsln : sessionStateSetUnackSlotsNeed ≤ slotsNeed) :
    let mcs := max 144 (max (32 + m.mallocStackNeed) m.freeStackNeed)
    Arm64ProgLinked onExit ctx setUnackProg
      (setUnackExt m baseKeyPtr dqBk baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed)
      (setUnackStackOf mcs) .sysv := by
  intro mcs
  have hcode : ctx ⊢ CodeAtomLoaded sessionSetUnackAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionSetUnackAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers sessionSetUnackAtom.id))
  have hExt := setUnackExt_sound m baseKeyPtr dqBk baseKey tvSec tvNsec
    physAvail slotsAvail physNeed slotsNeed hpl rt hcore hrt hm hpn hsln
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym hInd hCc hEnvCalls
  refine protoSessionSetUnackPkm_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs) hcode hven
    (fun _ _ => Nat.le_refl mcs) ?_
  intro desc calleeCc sig spec hmem hlu hsig hcall
  have hsym_eq : pl.isUndefWeakTarget desc.target = false ∧
      pl.resolveTarget desc.target desc.addend =
        (setUnackExt m baseKeyPtr dqBk baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed).symAddr desc.sym ∧
      setUnackStackOf mcs desc.sym = mcs ∧ desc.flavor = .sysv := by
    dsimp only [protoSessionSetUnackPkm_hints] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, setUnackExt,
        Arm64EnvCtx.withCall, Arm64EnvCtx.empty, setUnackSymAddr], rfl, rfl⟩
  refine ⟨hsym_eq.1, ?_⟩
  rw [hsym_eq.2.1]
  exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hlu
    (by rw [hsym_eq.2.2.1, ← hsym_eq.2.2.2]; exact hsig) hcall

private theorem setUnack_blk7_wp
    (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (selfPtr newBuf x1Val x2Val x3Val : BitVec 64)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32) (stackNeed pa2 sa2 : Nat)
    (habBnd : (ab 0).toNat + 48 ≤ 2 ^ 64) (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hbk33 : baseKey.serialize.length = 33) (hnewNe : newBuf ≠ 0#64) (hnewBnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hopk : match (generalizing := false) opkId with
      | none => BitVec.truncate 32 x1Val = 0#32
      | some id => BitVec.truncate 32 x1Val = 1#32 ∧ BitVec.truncate 32 x2Val = id)
    (hx3 : BitVec.truncate 32 x3Val = spkId)
    (hpa2 : physAvail - physNeed ≤ pa2) (hsa2 : slotsAvail - slotsNeed ≤ sa2) :
    let postRet : List Val → SepProp := fun rets =>
      |==> (midAllocaRes arm64V4Arch.logic protoSessionSetUnackPkm_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
            sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed).post {} {})
    (ppkRawSlots (selfPtr + 248#64) ∗ ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33 ∗
     SessionCoreFrame m.Block selfPtr sd ∗
     RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗
     OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗
     OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
     PublicKeyAt baseKeyPtr dqBk baseKey ∗ m.Heap pa2 sa2 ∗ setUnackAb0Res (ab 0) tvSec tvNsec) ⊢
    ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased setUnackProg ext { tlsBase := 0#64 } fun o _ => onExit o)
      .erased ext { tlsBase := 0#64 } protoSessionSetUnackPkm_l2 ab postRet postRet (fun o _ => onExit o) 7
      [.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x3Val)), .int .w64 selfPtr,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x2Val)),
       .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1Val)),
       .int .w64 33#64, .int .w64 newBuf, .int .w64 0#64, .int .w64 tvSec] := by
  intro postRet
  dsimp only [ppkRawSlots]
  ipm enter as [[exists b0, exists b8, exists b16, exists b24, exists b32, exists b40, exists b44,
    [pure hbl, h0, h8, h16, h24, h32, h40, h44]], hRest]
  rcases hbl with ⟨hb0, hb8, hb16, hb24, hb32, hb40, hb44⟩
  ipm exit
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps
  dsimp only [postRet, setUnackAb0Res, ProofLib.Arm64.V4.Bridges.matchGprList,
    sessionStateSetUnackPreKeyMsgSecsSpec]
  prog_reclaim
  have hvec_bk : (ptsTo (selfPtr + 248#64) .full (leBytes64 33#64) ∗
      ptsTo (selfPtr + 256#64) .full (leBytes64 newBuf) ∗ ptsTo (selfPtr + 264#64) .full (leBytes64 33#64) ∗
      ptsTo newBuf .full baseKey.serialize ∗ m.Block newBuf 33) ⊢
      RustVecU8Own m.Block (selfPtr + 248#64) .full baseKey.serialize := by
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ 33)
    refine Entails.trans ?_ (sepExists_intro _ newBuf)
    simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 33, by decide, hnewNe, hnewBnd⟩, emp_sepConj]; sep_perm
  have hppk_pack : (RustVecU8Own m.Block (selfPtr + 248#64) .full baseKey.serialize ∗
      ptsTo (selfPtr + 272#64) .full (leBytes64 (ProofLib.V4.bvInsertBits 32 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 x1Val)) (BitVec.zeroExtend 64 (BitVec.truncate 32 x2Val)))) ∗
      ptsTo (selfPtr + 280#64) .full (leBytes64 tvSec) ∗
      ptsTo (selfPtr + 288#64) .full (leBytes32 (BitVec.truncate 32 x3Val)) ∗
      ptsTo (selfPtr + 292#64) .full b44) ⊢
      OptPendingPreKeyU32Own m.Block (selfPtr + 0xf8#64) .full
        (some { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := tvSec, signedPreKeyId := spkId }) := by
    rw [leBytes64_bvInsertBits_32, AtomSep.ptsTo_append (by simp),
      show (leBytes32 (BitVec.truncate 32 x1Val)).length = 4 from rfl, hx3]
    dsimp only [OptPendingPreKeyU32Own, ptsToU64, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ b44)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hb44⟩, emp_sepConj]
    cases opkId with
    | none =>
      dsimp only at hopk ⊢; rw [hopk]
      have hid_ex : (ptsTo (selfPtr + 272#64) .full (leBytes32 0#32) ∗
          ptsTo (selfPtr + 276#64) .full (leBytes32 (BitVec.truncate 32 x2Val))) ⊢
          ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
            ptsTo (selfPtr + 272#64) .full (leBytes32 0#32) ∗ ptsTo (selfPtr + 276#64) .full padId := by
        refine Entails.trans ?_ (sepExists_intro _ (leBytes32 (BitVec.truncate 32 x2Val)))
        rw [pure_eq_emp (by simp), emp_sepConj]; sep_perm
      sep_rw [hid_ex]; sep_perm
    | some id =>
      rcases hopk with ⟨ht1, hid_eq⟩; dsimp only; rw [ht1, hid_eq]; sep_perm
  dsimp only [Val.encodeLE]
  sep_rw [hvec_bk, hppk_pack,
    sessionStructureU32_pack_ppk m.Block selfPtr sd
      { baseKey := baseKey.serialize, preKeyId := opkId, timestamp := tvSec, signedPreKeyId := spkId }]
  refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa2)
  rw [pure_eq_emp ⟨hpa2, hsa2⟩, emp_sepConj]; sep_cancel

end SetUnackPrivate

private theorem elim_bupd_wpOps {Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q] {P : SepProp}
    (h : P ⊢ |==> Q) : P ⊢ Q := by
  refine Entails.trans ?_ hE.elim_bupd
  change P ⊢ |==> _; exact h

/-! ## 3. ProofLib V5 Proof of `SessionState::set_unacknowledged_pre_key_message` -/

public section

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
  let mcs := max 144 (max (32 + m.mallocStackNeed) m.freeStackNeed)
  let pa2 := physAvail - mallocPhysCost 33 - mallocPhysCost 33
  let sa2 := slotsAvail - mallocSlotsCost 33 - mallocSlotsCost 33
  let ext := setUnackExt m baseKeyPtr dqBk baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed
  have hLinked := setUnackProg_linked m baseKeyPtr dqBk baseKey tvSec tvNsec
    physAvail slotsAvail physNeed slotsNeed hpl rt hcore hsess hrt hm hpn hsln
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 7) (ccId := 0) (nArgs := 7) (nRets := 0)
    hLinked rfl (by dsimp [setUnackStackOf, sessionStateSetUnackPreKeyMsgSecsSpec, mcs]; exact hsn)
    (fun | [x0, x1, x2, x3, x4, x5, x6] =>
            (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
              sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed).pre
              { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6 }
         | _ => ⌜False⌝)
    (fun _ _ =>
      (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
        sd opkId spkId baseKey tvSec tvNsec physAvail slotsAvail physNeed slotsNeed stackNeed).post {} {})
    (fun rb => by dsimp [aapcs64GprVals, sessionStateSetUnackPreKeyMsgSecsSpec]; exact Entails.rfl)
    (fun rb rb' => by dsimp [aapcs64GprVals, sessionStateSetUnackPreKeyMsgSecsSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  match xs, hlen with
  | [x0Val, x1Val, x2Val, x3Val, x4Val, x5Val, x6Val], _ =>
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine wpProgCall_enter (A := arm64V4Arch) rfl rfl fun ab hab => ?_
    dsimp only [List.map, sessionStateSetUnackPreKeyMsgSecsSpec, ProofLib.Arm64.V4.FrameChunksAbLayout] at hab ⊢
    have hab0_m16 : (ab 0).toNat % 16 = 0 := by
      rcases hab with ⟨sp0, hsp16, rfl⟩; change (sp0 + (-144#64)).toNat % 16 = 0; bv_omega
    prog_alloca_split (ab 0) into [8, 8, 4, 4, 24]
    ipm enter as [[pure hpre, hSess, hPk, hHeap], [pure habBnd, [hA0, hA8, hA16, hA20, hA24], drop]]
    rcases hpre with ⟨hx0, hopk, hx3, hx4, hx5, hx6, hsec63, hnsec, hpAvail, hsAvail⟩
    subst x0Val x4Val x5Val
    dsimp only [sessionStateSetUnackPhysNeed, sessionStateSetUnackSlotsNeed] at hpn hsln
    have hbk33 : baseKey.serialize.length = 33 := by simp [PublicKey.serialize, baseKey.bytes.toList_length]
    ipm exit
    prog_enter; prog_steps_block
    prog_ext_call! => (tmpBuf, tmpLen)
    dsimp only [BoxSliceRegsOwn]; simp only [hbk33, show ¬(33 = 0) by decide, ↓reduceIte]
    ipm enter as [[hPk, [pure hbox, hTmpBuf, hTmpBlk], hHeap], hRest]
    rcases hbox with ⟨_, htmpNe, htmpBnd, htmpLen⟩
    ipm exit
    rw [htmpLen]; prog_steps
    prog_ext_call! => _
    prog_steps
    prog_ext_call! => newBuf
    rw [show (33#64 : BitVec 64).toNat = 33 from rfl]
    ipm enter as [[pure hnew, hNewUninit, hNewBlk, hHeap], hRest]
    rcases hnew with ⟨hnewNe, _, hnewBnd⟩
    ipm have hNewUninit' consuming hNewUninit by
      (show ptsToUninit newBuf 33 ⊢ ptsToUninit newBuf baseKey.serialize.length by rw [hbk33]; exact Entails.rfl)
    ipm exit
    prog_steps; prog_branch_false; prog_steps
    prog_ext_call! => _mc
    · exact ⟨by simpa using hbk33.symm, by change _ + 33 ≤ 2 ^ 64; omega, by change _ + 33 ≤ 2 ^ 64; omega⟩
    · prog_steps
      have hts_pack :
          (ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 tvSec)) ∗
           ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w32 (.int .w32 (BitVec.truncate 32 x6Val)))) ⊢
          TimespecMemOwn (ab 0 + 8#64) .full ⟨tvSec, tvNsec⟩ := by
        rw [hx6]; dsimp only [TimespecMemOwn, ptsToU64, ptsToU32, Val.encodeLE]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      sep_rw [hts_pack]
      prog_ext_call! => _
      · exact ⟨rfl, by decide, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, hsec63, hnsec⟩
      · rw [subTimespecDiff_epoch hsec63]
        dsimp only [DurationResultOwn, TimespecMemOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps
        refine elim_bupd_wpOps ?_
        have htmp_u : ptsTo tmpBuf .full baseKey.serialize ⊢ |==> ptsToUninit tmpBuf (33#64 : BitVec 64).toNat := by
          rw [show (33#64 : BitVec 64).toNat = baseKey.serialize.length from hbk33.symm]
          exact AtomSep.ptsTo_uninit_of_full tmpBuf baseKey.serialize
        sep_rw [htmp_u]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
        sep_rw [show m.Block tmpBuf 33 ⊢ m.Block tmpBuf (33#64 : BitVec 64).toNat from Entails.rfl,
          show m.Heap (physAvail - mallocPhysCost 33 - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33 - mallocSlotsCost 33) ⊢ m.Heap pa2 sa2 from Entails.rfl]
        prog_ext_call! => _
        sep_rw [Entails.of_eq (sessionStructure_unpack_ppk m.Block selfPtr sd),
          show SessionCoreFrame m.Block selfPtr sd ⊢ ⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionCoreFrame m.Block selfPtr sd from by
            dsimp only [SessionCoreFrame]; sep_cancel]
        ipm enter as [pure hself344, hRest]; ipm exit
        have hblk7 := setUnack_blk7_wp m baseKeyPtr dqBk baseKey tvSec tvNsec
          physAvail slotsAvail physNeed slotsNeed ext ab selfPtr newBuf x1Val x2Val x3Val
          sd opkId spkId stackNeed pa2 sa2 habBnd hself344 hbk33 hnewNe hnewBnd.2 hopk hx3
          (by dsimp only [pa2]; omega) (by dsimp only [sa2]; omega)
        cases hppk_old : sd.pendingPreKey with
        | none =>
          dsimp only [OptPendingPreKeyOwn]
          ipm enter as [_, hCore, hPq, hSc, [exists oldTail40, [pure hopt, hNiche, hTail40]], hRest]
          rcases hopt with ⟨hppk48, holdTail40⟩; ipm exit
          prog_steps_block; dsimp only [vecNoneNicheWord]
          simp only [show (18446744073709551615#64 : BitVec 64).slt 1#64 = true from by decide, ↓reduceIte]
          sep_rw [ppkRawSlots_of_none (selfPtr + 248#64) oldTail40 holdTail40]
          exact Entails.trans (by dsimp only [setUnackAb0Res]; sep_cancel) hblk7
        | some oldP =>
          dsimp only [OptPendingPreKeyOwn]
          ipm enter as [_, hCore, hPq, hSc, [exists oldPadEnd, [pure hopt, hOldVec, hOldId, hOldTs, hOldSpk, hOldPad]], hRest]
          rcases hopt with ⟨hppk48, holdPadEnd⟩
          ipm have [exists oldCap, exists oldBuf, [pure hvec, hCap, hPtr, hLen, hData]] from hyp hOldVec
          rcases hvec with ⟨_, holdLe, hold63, holdNe, holdBnd⟩
          ipm have [exists b24, [pure hb24, hB24]] consuming hOldId by
            (optPreKeyId_to_ptsTo8 (selfPtr + 0xf8#64) oldP.preKeyId)
          ipm exit
          prog_steps_block
          by_cases hc0 : oldCap = 0
          · subst hc0
            simp only [show (BitVec.ofNat 64 0).slt 1#64 = true from by decide, ↓reduceIte]
            sep_rw [ppkRawSlots_of_fields (selfPtr + 248#64) (BitVec.ofNat 64 0) oldBuf
              (BitVec.ofNat 64 oldP.baseKey.length) b24 hb24 oldP.timestamp oldP.signedPreKeyId oldPadEnd holdPadEnd]
            exact Entails.trans (by dsimp only [setUnackAb0Res]; sep_cancel) hblk7
          · simp only [hc0, slt_one_false_of_pos hc0 hold63, Bool.false_eq_true, ↓reduceIte]
            prog_enter; prog_steps; refine elim_bupd_wpOps ?_
            have hcap_eq : (BitVec.ofNat 64 oldCap).toNat = oldCap := by simp; omega
            have hmb : (ptsTo oldBuf .full oldP.baseKey ∗
                ptsToUninit (oldBuf + BitVec.ofNat 64 oldP.baseKey.length) (oldCap - oldP.baseKey.length)) ⊢
                |==> ptsToUninit oldBuf (BitVec.ofNat 64 oldCap).toNat := by
              rw [hcap_eq]; sep_rw [AtomSep.ptsTo_uninit_of_full oldBuf oldP.baseKey]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              conv_rhs => rw [show oldCap = oldP.baseKey.length + (oldCap - oldP.baseKey.length) by omega,
                ptsToUninit_add (by omega)]
              exact Entails.rfl
            sep_rw [hmb]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
            sep_rw [show m.Block oldBuf oldCap ⊢ m.Block oldBuf (BitVec.ofNat 64 oldCap).toNat from by rw [hcap_eq]; exact Entails.rfl]
            prog_ext_call! => _
            dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, List.map]
            sep_rw [ppkRawSlots_of_fields (selfPtr + 248#64) (BitVec.ofNat 64 oldCap) oldBuf
              (BitVec.ofNat 64 oldP.baseKey.length) b24 hb24 oldP.timestamp oldP.signedPreKeyId oldPadEnd holdPadEnd]
            exact Entails.trans (by dsimp only [setUnackAb0Res]; sep_cancel) hblk7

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

end

end LibsignalBinary.Proofs.Protocol.SessionBuild4a
