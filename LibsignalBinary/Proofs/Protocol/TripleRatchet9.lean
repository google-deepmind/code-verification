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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp

/-!
# `OutgoingTripleRatchet::from_session_state` VDec Proof (`Protocol.TripleRatchet9`, `P118`)

Verifies `P118` (`OutgoingTripleRatchet::from_session_state`) directly on its decompiled
`LowIR` (`GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp`) via `ProofLib.VDec`,
exposing `otr_from_session_state_of_exact_remote_ik_atom_ok`, `otr_from_session_state_atom_ok`,
`otr_from_session_state_sym_ok`, and `otr_from_session_state_of_remote_ik_spec_sym_ok` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_mono
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym
  ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey RemoteIkResultOwn sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_deserialize_sym_ok public_key_try_from_sym_ok
)
open VerifiedLibraries.Common (clampScalarBytes)
open CryptoGames.LibsignalSession (PublicKey SenderChain)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSpeAtom freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ptsToU64_pair_eq ofNat64_add_one_ne_zero pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym list_len8_expand list_len32_expand
  zext64_trunc8 trunc32_zext64 le16_w16 le32_w32 le64_w64 w64_off8
  deser_cases vec_slice_borrow dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  otrFromSessionStateAtom otrFromSessionStateSym
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoSenderChainDecode protoChainKeyDecode protoSessionVersion protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  otrExtract otrSessionAfter otrFromPhysNeed otrFromSlotsNeed otrFromStackNeed
  otrFromSessionStateSpec cst16_off120_extract cst16_off120_le128 pack_otr_err20
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Generated.Protocol (
  cst16_off120Atom cst16_off120AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom
)
open VDec.IR (
  AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit
)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPostSret FrameLayout
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open GeneratedLean.VDec.OutgoingTripleRatchetFromSessDecomp (
  outgoingTripleRatchetFromSessMachCFG outgoingTripleRatchetFromSessHints
  outgoingTripleRatchetFromSessIR outgoingTripleRatchetFromSess_decompiled
  outgoingTripleRatchetFromSess_all64
)

/-! ## 1. `CalleeEnv`, `wpOps` Call Wrappers, & Alloca Bounds -/

private def otrCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : CalleeEnv :=
  calleeEnvOfList pl outgoingTripleRatchetFromSessMachCFG.symSigs [
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => ∃ remSret,
      s = abiCallSpecSret 1 0
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176),
    fun s => ∃ sretPtr slicePtr dqSlice bs,
      s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ sretPtr slicePtr dqSlice bs,
      s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ selfPtr tag payload40,
      s = abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev otrTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp :=
  abiCallPostSret
    ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd pa sa pn sln sn).frame
      (ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes))
    [.i64 sretPtr, .i64 statePtr] 0

private abbrev otrPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp := fun rv =>
  otrTailPost m sretPtr statePtr sd pa sa pn sln sn rv ∗
  allocasUninit ab outgoingTripleRatchetFromSessIR.allocas 0

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
      outgoingTripleRatchetFromSessHints.layout.allocaOffs ab) :
    (ab 0).toNat + 196 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 196 rfl).2 (by decide)

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
      outgoingTripleRatchetFromSessHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 196) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h196 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ab0_140_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
      outgoingTripleRatchetFromSessHints.layout.allocaOffs ab) :
    (ab 0 + 140#64).toNat % 8 = 0 := by
  have h196 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 92 % 16 :=
    hab.toMod16Ok.mod16 (i := 0) (off := 92) rfl
  have h140 : (140#64 : BitVec 64).toNat = 140 := rfl
  have hlt : (ab 0).toNat + 140 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, h140, Nat.mod_eq_of_lt hlt]; omega

private theorem wpOps_reclaim_uninit {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {ops : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (addr : BitVec 64) (n : Nat) {bs : List (BitVec 8)}
    (hpull : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (hnext : VDec.IR.wpOps callees ab ops env (ptsToUninit addr n ∗ R) k) :
    VDec.IR.wpOps callees ab ops env P k :=
  VDec.IR.wpOps.conseq
    (Entails.trans hpull
      (Entails.trans (sepConj_mono_left R (by rw [← hlen]; exact ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ _)))
    (VDec.IR.wpOps.bupd hnext)

private theorem ir_reclaim_uninit {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost : List VDec.IR.Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List VDec.IR.Val} {P R : SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hlen : bs.length = n)
    (hpull : P ⊢ ptsTo addr .full bs ∗ R)
    (hnext : IRReaches fn callees ab post bid args (ptsToUninit addr n ∗ R) (tailPost := tailPost)) :
    IRReaches fn callees ab post bid args P (tailPost := tailPost) :=
  IRReaches.bupd
    (Entails.trans hpull
      (Entails.trans (sepConj_mono_left R (by rw [← hlen]; exact ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ _)))
    hnext

private theorem wpOps_forget_vec_data {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {ops : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64)
    (hpull : P ⊢ ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ R)
    (hnext : VDec.IR.wpOps callees ab ops env (ptsToUninit buf cap ∗ R) k) :
    VDec.IR.wpOps callees ab ops env P k := by
  have hf : (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf bs)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
        Nat.add_sub_of_le hle]
    exact Entails.rfl
  exact VDec.IR.wpOps.conseq
    (Entails.trans (Entails.trans hpull (Entails.of_eq (sepConj_assoc _ _ _).symm))
      (Entails.trans (sepConj_mono_left R hf) (bupd_frame_r _ _)))
    (VDec.IR.wpOps.bupd hnext)

private theorem wpOps_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (a0 a1 a2 : Nat) (ptr : BitVec 64) (req pa sa : Nat)
    (ha0 : VDec.IR.envGet env a0 = .i64 ptr)
    (ha1 : VDec.IR.envGet env a1 = .i64 (BitVec.ofNat 64 req))
    (ha2 : VDec.IR.envGet env a2 = .i64 1#64)
    (hptr : ptr ≠ 0#64)
    (hpull : P ⊢ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R)
    (hnext : VDec.IR.wpOps (otrCallees m statePtr sd) ab rest env (m.Heap pa sa ∗ R) k) :
    VDec.IR.wpOps (otrCallees m statePtr sd) ab (.call 0 [a0, a1, a2] 0 :: rest) env P k := by
  refine VDec.IR.wpOps_call0
    (spec := abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
    ⟨ptr, req, pa, sa, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [a0, a1, a2] = [.i64 ptr, .i64 (BitVec.ofNat 64 req), .i64 1#64] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPre_3]; dsimp only [freeBlockNoRefundSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, hptr⟩, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [a0, a1, a2] = [.i64 ptr, .i64 (BitVec.ofNat 64 req), .i64 1#64] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPost_0]; dsimp only [freeBlockNoRefundSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem wpOps_call_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (symId : Nat) (hsym : symId = 2 ∨ symId = 3)
    (aSret aPtr aLen : Nat) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (ha0 : VDec.IR.envGet env aSret = .i64 sretPtr)
    (ha1 : VDec.IR.envGet env aPtr = .i64 slicePtr)
    (ha2 : VDec.IR.envGet env aLen = .i64 (BitVec.ofNat 64 bs.length))
    (hpure : bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs ∗ R)
    (hnext : VDec.IR.wpOps (otrCallees m statePtr sd) ab rest env
      (ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) ∗ R) k) :
    VDec.IR.wpOps (otrCallees m statePtr sd) ab (.call symId [aSret, aPtr, aLen] 0 :: rest) env P k := by
  have hcall : (otrCallees m statePtr sd).hasCall symId
      (abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) := by
    rcases hsym with rfl | rfl <;> exact ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
  refine VDec.IR.wpOps_call0 hcall
    (by
      have hargs : VDec.IR.envGetList env [aSret, aPtr, aLen] =
          [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPreSret_2]
      dsimp only [publicKeyDeserializeSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, rfl, rfl, hpure⟩, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [aSret, aPtr, aLen] =
          [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPostSret_0]
      dsimp only [publicKeyDeserializeSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem wpOps_call_remoteIk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (aSret aSelf : Nat) (remSret : BitVec 64)
    (ha0 : VDec.IR.envGet env aSret = .i64 remSret)
    (ha1 : VDec.IR.envGet env aSelf = .i64 statePtr)
    (hpure : remSret.toNat % 8 = 0 ∧ remSret.toNat + 56 ≤ 2 ^ 64 ∧
      (otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63)
    (hpull : P ⊢ ptsToUninit remSret 56 ∗ SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ R)
    (hnext : VDec.IR.wpOps (otrCallees m statePtr sd) ab rest env
      (RemoteIkExactResultOwn pl remSret .full
          (if (otrSessionAfter sd).remoteIdentityPublic.isEmpty then .ok none
           else (decodeIdentityKey (otrSessionAfter sd).remoteIdentityPublic).map some) ∗
        SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗ R) k) :
    VDec.IR.wpOps (otrCallees m statePtr sd) ab (.call 1 [aSret, aSelf] 0 :: rest) env P k := by
  refine VDec.IR.wpOps_call0
    (spec := abiCallSpecSret 1 0
      (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    ⟨remSret, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [aSret, aSelf] = [.i64 remSret, .i64 statePtr] := by
        simp [VDec.IR.envGetList, ha0, ha1]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPreSret_1]
      dsimp only [sessionStateRemoteIkExactSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, rfl, hpure⟩, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [aSret, aSelf] = [.i64 remSret, .i64 statePtr] := by
        simp [VDec.IR.envGetList, ha0, ha1]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPostSret_0]
      dsimp only [sessionStateRemoteIkExactSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem wpOps_call_dropSpe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (a0 : Nat) (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8))
    (ha0 : VDec.IR.envGet env a0 = .i64 selfPtr)
    (hpure : selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40)
    (hpull : P ⊢ ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (selfPtr + 8#64) .full payload40 ∗ R)
    (hnext : ∀ r0 : BitVec 64,
      VDec.IR.wpOps (otrCallees m statePtr sd) ab rest (.i64 r0 :: env)
        (ptsToUninit selfPtr 48 ∗ R) k) :
    VDec.IR.wpOps (otrCallees m statePtr sd) ab (.call 4 [a0] 1 :: rest) env P k := by
  refine VDec.IR.wpOps_call1 (spec := abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40))
    ⟨selfPtr, tag, payload40, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 selfPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPre_1]; dsimp only [dropGlueSpeCopySpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, hpure⟩, emp_sepConj]; sep_perm)
    fun r0 => by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 selfPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPost_1]; dsimp only [dropGlueSpeCopySpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) (hnext r0)

/-! ## 2. Session Framing & Byte-Packing Helpers -/

private def OtrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem session_otr_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
      RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
      OtrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, OtrSessRest]; sep_perm

private theorem session_otr_close (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (pq' : List (BitVec 8))
    (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x78#64) .full pq' ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
      OtrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with pqRatchetState := pq' } := by
  dsimp only [SessionStructureOwn, OtrSessRest]
  rw [pure_eq_emp hsd344, emp_sepConj]; sep_perm

private theorem pack_empty_vec_u8 (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
    RustVecU8Own block hdrPtr .full [] := by
  dsimp only [RustVecU8Own, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte]
  rw [pure_eq_emp ⟨hhdr24, by omega, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]; sep_perm

private theorem clamp_lo_byte (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0xfffffff8#32) = b &&& 248#8 := by
  revert b; decide

private theorem join_pts (p p2 : BitVec 64) (a b : List (BitVec 8))
    (hp : p2 = p + BitVec.ofNat 64 a.length) (hlen : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p .full a ∗ ptsTo p2 .full b) ⊢ ptsTo p .full (a ++ b) := by
  subst hp; rw [ptsTo_append hlen]; exact Entails.rfl

private theorem ptsTo_take_drop (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hn : n ≤ bs.length) (h2 : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hn]

private theorem len_le64 (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
private theorem len_le32 (w : BitVec 32) : (leBytes32 w).length = 4 := by simp [leBytes32]
private theorem len_le16 (w : BitVec 16) : (leBytes16 w).length = 2 := by simp [leBytes16]

local macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (
      subst h
      clear hi
      repeat (first
        | rw [BitVec.getLsbD_append]
        | simp [-BitVec.getLsbD_eq_getElem,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth]))))

private theorem ptsToU64_split_u32 (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      ptsToU32 p dq (BitVec.truncate 32 w) ∗ ptsToU32 (p + 4#64) dq (BitVec.truncate 32 (w >>> 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  have h : leBytes64 w = leBytes32 (BitVec.truncate 32 w) ++ leBytes32 (BitVec.truncate 32 (w >>> 32)) := by
    dsimp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
          (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))
  rw [h, ptsTo_append (by simp), len_le32]

private theorem rustVecU8Own_full_eq (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr .full bs =
      (∃ₛ cap buf, ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        if cap = 0 then emp else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  unfold RustVecU8Own; simp only [↓reduceIte]

private theorem rustVecU8Own_len_lt (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr dq bs ⊢ ⌜bs.length < 2 ^ 63⌝ ∗ RustVecU8Own block ptr dq bs := by
  unfold RustVecU8Own
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun buf =>
    AtomSep.pure_sepConj_elim_left fun h =>
      AtomSep.pure_sepConj_intro_left (by omega) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  exact AtomSep.pure_sepConj_intro_left h Entails.rfl

private def OtrPrevRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem session_prev_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ OtrPrevRest block ptr sd := by
  dsimp only [SessionStructureOwn, OtrPrevRest]; sep_perm

private theorem session_prev_close (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗ OtrPrevRest block ptr sd) ⊢
      SessionStructureOwn block ptr .full sd := by
  dsimp only [SessionStructureOwn, OtrPrevRest]; sep_perm

private theorem le16_eq (b0 b1 : BitVec 8) :
    leBytes16 (word16OfBytesLE [b0, b1] 0) = [b0, b1] :=
  le16_w16 b0 b1 []

private theorem le32_eq (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] :=
  le32_w32 b0 b1 b2 b3 []

private theorem le64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  le64_w64 b0 b1 b2 b3 b4 b5 b6 b7 []

private theorem ptsTo_split_7b_lo (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] =
      ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      ptsTo (p + 4#64) .full [b4, b5, b6] := by
  dsimp only [ptsToU32]; rw [le32_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ [b4, b5, b6]) = _
  rw [ptsTo_append (by simp)]; rfl

private theorem ptsTo_split_7b_hi (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] =
      ptsTo p .full [b0, b1, b2] ∗
      ptsToU32 (p + 3#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) := by
  dsimp only [ptsToU32]; rw [le32_eq]
  change ptsTo p .full ([b0, b1, b2] ++ [b3, b4, b5, b6]) = _
  rw [ptsTo_append (by simp)]; rfl

private theorem ptsTo_split_sr (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU8]; rw [le64_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3, b4, b5, b6] ++ ([b7, b8, b9, b10, b11, b12, b13, b14] ++
    ([b15, b16, b17, b18, b19, b20, b21, b22] ++ ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_split_sk (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU8 p .full b0 ∗
      ptsToU32 (p + 1#64) .full (word32OfBytesLE [b1, b2, b3, b4] 0) ∗
      AtomSep.ptsToU16 (p + 5#64) .full (word16OfBytesLE [b5, b6] 0) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]; rw [le32_eq, le16_eq, le64_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0] ++ ([b1, b2, b3, b4] ++ ([b5, b6] ++ ([b7, b8, b9, b10, b11, b12, b13, b14] ++
    ([b15, b16, b17, b18, b19, b20, b21, b22] ++ ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_split_ck (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE [b4, b5] 0) ∗
      ptsToU8 (p + 6#64) .full b6 ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]; rw [le32_eq, le16_eq, le64_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5] ++ ([b6] ++ ([b7, b8, b9, b10, b11, b12, b13, b14] ++
    ([b15, b16, b17, b18, b19, b20, b21, b22] ++ ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_split_loc (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE [b4, b5] 0) ∗
      ptsToU8 (p + 6#64) .full b6 ∗
      ptsToU8 (p + 7#64) .full b7 ∗
      ptsToU8 (p + 8#64) .full b8 ∗
      ptsToU32 (p + 9#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
      AtomSep.ptsToU16 (p + 13#64) .full (word16OfBytesLE [b13, b14] 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]
  rw [le32_eq, le16_eq, le32_eq, le16_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5] ++ ([b6] ++ ([b7] ++ ([b8] ++
    ([b9, b10, b11, b12] ++ ([b13, b14] ++ ([b15, b16, b17, b18, b19, b20, b21, b22] ++
      ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31]))))))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_split_rem (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE [b4, b5] 0) ∗
      ptsToU64 (p + 6#64) .full (word64OfBytesLE [b6, b7, b8, b9, b10, b11, b12, b13] 0) ∗
      ptsToU64 (p + 14#64) .full (word64OfBytesLE [b14, b15, b16, b17, b18, b19, b20, b21] 0) ∗
      ptsToU64 (p + 22#64) .full (word64OfBytesLE [b22, b23, b24, b25, b26, b27, b28, b29] 0) ∗
      AtomSep.ptsToU16 (p + 30#64) .full (word16OfBytesLE [b30, b31] 0) := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16]
  rw [le32_eq, le16_eq, le64_eq, le64_eq, le64_eq, le16_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5] ++ ([b6, b7, b8, b9, b10, b11, b12, b13] ++
    ([b14, b15, b16, b17, b18, b19, b20, b21] ++ ([b22, b23, b24, b25, b26, b27, b28, b29] ++ [b30, b31]))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_reslice_ck11 (p : BitVec 64)
    (b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (AtomSep.ptsToU16 p .full (word16OfBytesLE [b4, b5] 0) ∗
      ptsToU8 (p + 2#64) .full b6 ∗
      ptsToU64 (p + 3#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0)) =
    ptsToU64 p .full (word64OfBytesLE [b4, b5, b6, b7, b8, b9, b10, b11] 0) ∗
      ptsTo (p + 8#64) .full [b12, b13, b14] := by
  dsimp only [ptsToU64, AtomSep.ptsToU16, ptsToU8]
  rw [le16_eq, le64_eq, le64_eq]
  have hL : ptsTo p .full ([b4, b5] ++ ([b6] ++ [b7, b8, b9, b10, b11, b12, b13, b14])) =
      ptsTo p .full [b4, b5] ∗ ptsTo (p + 2#64) .full [b6] ∗ ptsTo (p + 3#64) .full [b7, b8, b9, b10, b11, b12, b13, b14] := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl
  have hR : ptsTo p .full ([b4, b5, b6, b7, b8, b9, b10, b11] ++ [b12, b13, b14]) =
      ptsTo p .full [b4, b5, b6, b7, b8, b9, b10, b11] ∗ ptsTo (p + 8#64) .full [b12, b13, b14] := by
    rw [ptsTo_append (by simp)]; rfl
  rw [← hL, ← hR]; rfl

private theorem ptsTo_split_u64_b8 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      ptsToU8 p .full (BitVec.truncate 8 w) ∗
      ptsToU8 (p + 1#64) .full (BitVec.truncate 8 (w >>> 8)) ∗
      ptsTo (p + 2#64) .full ((leBytes64 w).drop 2) := by
  dsimp only [ptsToU64, ptsToU8]
  have h : leBytes64 w = [BitVec.truncate 8 w] ++ ([BitVec.truncate 8 (w >>> 8)] ++ (leBytes64 w).drop 2) := by
    dsimp only [leBytes64, List.drop, List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)
  rw [h, ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_reslice_b36 (p : BitVec 64) (w0 w1 w2 : BitVec 64) (w3 : BitVec 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ AtomSep.ptsToU16 (p + 24#64) .full w3) ⊢
    ∃ₛ u0 : BitVec 32, ∃ₛ u1 : BitVec 16, ∃ₛ u2 u3 : BitVec 64, ∃ₛ tail4 : List (BitVec 8),
      ⌜tail4.length = 4⌝ ∗
      ptsToU32 p .full u0 ∗ AtomSep.ptsToU16 (p + 4#64) .full u1 ∗
      ptsToU64 (p + 6#64) .full u2 ∗ ptsToU64 (p + 14#64) .full u3 ∗
      ptsTo (p + 22#64) .full tail4 := by
  let bs := leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes16 w3
  have hbs : bs.length = 26 := by simp [bs]
  have h1 : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ AtomSep.ptsToU16 (p + 24#64) .full w3) ⊢
      ptsTo p .full bs := by
    dsimp only [bs, ptsToU64, AtomSep.ptsToU16]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_append, len_le64]; sep_perm
  refine Entails.trans h1 ?_
  rcases (show ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25] by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | ⟨b24, _ | ⟨b25, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hbs; done)
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, rfl⟩) with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, hbs_eq⟩
  rw [hbs_eq]
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE [b0, b1, b2, b3] 0))
  refine Entails.trans ?_ (sepExists_intro _ (word16OfBytesLE [b4, b5] 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE [b6, b7, b8, b9, b10, b11, b12, b13] 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE [b14, b15, b16, b17, b18, b19, b20, b21] 0))
  refine Entails.trans ?_ (sepExists_intro _ [b22, b23, b24, b25])
  rw [pure_eq_emp (show [b22, b23, b24, b25].length = 4 from rfl), emp_sepConj]
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16]
  rw [le32_eq, le16_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5] ++ ([b6, b7, b8, b9, b10, b11, b12, b13] ++
    ([b14, b15, b16, b17, b18, b19, b20, b21] ++ [b22, b23, b24, b25])))) ⊢ _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]
  exact Entails.rfl

private theorem load_cst120_eq :
    Arm64.leBytes128 (Arm64.word128OfBytesLE cst16_off120Atom.bytes 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) :=
  cst16_off120_le128

/-! ## 3. Shared Error Exits (`B11`, `B34`, `B17..B32`) -/

private theorem otr_ret_12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) (P : SepProp)
    (hp : P ⊢ OutgoingTripleRatchetResultOwn m.Block sretPtr .full (otrExtract sd) ∗
      SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
      m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes ∗
      ptsToUninit (ab 0) 196) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn) 12 [] P
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  refine Entails.trans hp ?_
  dsimp only [otrPost, otrTailPost, abiCallPostSret, AbiSpec.frame, otrFromSessionStateSpec,
    outgoingTripleRatchetFromSessIR, allocasUninit]
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (sepExists_intro (fun pa' => ∃ₛ sa', _) pa)))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (sepExists_intro _ sa)))
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

private theorem otr_err_11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pa sa pn sln sn : Nat)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = sd)
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      11 [.i64 sretPtr, .v128 (Arm64.word128OfBytesLE cst16_off120Atom.bytes 0)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗
        ptsToUninit (sretPtr + 0x38#64) 144 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 196)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_materialize_uninit (sretPtr + 0x38#64), tail144, htail144
  ir_steps
  rw [load_cst120_eq]
  have hpack := pack_otr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := payload40) (tail144 := tail144) r hsret200 hpl40 htail144
  ir_sep_apply hpack
  exact otr_ret_12 m ab sretPtr statePtr sd pa sa pn sln sn _ (by rw [hextr, hafter]; sep_perm)

private theorem clamp_lo_b (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) &&& 4294967288#32)) =
      b &&& 248#8 := by
  revert b; decide

private theorem clamp_hi_b (b : BitVec 8) :
    BitVec.truncate 8
      (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)))) 0 5) =
      (b &&& 127#8) ||| 64#8 := by
  revert b; decide

private theorem clampScalarBytes_32
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    clampScalarBytes [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    [b0 &&& 248#8, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, (b31 &&& 127#8) ||| 64#8] := by
  simp [clampScalarBytes]

private theorem ptsTo_split_loc_out (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE [b4, b5] 0) ∗
      ptsToU8 (p + 6#64) .full b6 ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]
  rw [le32_eq, le16_eq, le64_eq, le64_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5] ++ ([b6] ++ ([b7, b8, b9, b10, b11, b12, b13, b14] ++
    ([b15, b16, b17, b18, b19, b20, b21, b22] ++ ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem ptsTo_split_ck_out (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =
    ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
      ptsToU64 (p + 4#64) .full (word64OfBytesLE [b4, b5, b6, b7, b8, b9, b10, b11] 0) ∗
      AtomSep.ptsToU16 (p + 12#64) .full (word16OfBytesLE [b12, b13] 0) ∗
      ptsToU8 (p + 14#64) .full b14 ∗
      ptsToU32 (p + 15#64) .full (word32OfBytesLE [b15, b16, b17, b18] 0) ∗
      ptsToU8 (p + 19#64) .full b19 ∗
      AtomSep.ptsToU16 (p + 20#64) .full (word16OfBytesLE [b20, b21] 0) ∗
      ptsToU8 (p + 22#64) .full b22 ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
      ptsToU8 (p + 31#64) .full b31 := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16, ptsToU8]
  rw [le32_eq, le64_eq, le16_eq, le32_eq, le16_eq, le64_eq]
  change ptsTo p .full ([b0, b1, b2, b3] ++ ([b4, b5, b6, b7, b8, b9, b10, b11] ++
    ([b12, b13] ++ ([b14] ++ ([b15, b16, b17, b18] ++ ([b19] ++ ([b20, b21] ++
      ([b22] ++ ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31]))))))))) = _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl

private theorem le64_pack_loc7_14 (l7 l8 l9 l10 l11 l12 l13 l14 : BitVec 8) :
    leBytes64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 l7) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 l8) <<< 8 |||
        (BitVec.zeroExtend 64 (word32OfBytesLE [l9, l10, l11, l12] 0) <<< 16 |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [l13, l14] 0)) <<< 48)) =
      leBytes64 (word64OfBytesLE [l7, l8, l9, l10, l11, l12, l13, l14] 0) := by
  rw [le64_eq]; dsimp only [leBytes64]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

private theorem le16_loc45 (l4 l5 l6 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [l4, l5] 0) |||
        BitVec.zeroExtend 32 l6 <<< 16)) =
      leBytes16 (word16OfBytesLE [l4, l5] 0) := by
  rw [le16_eq]; dsimp only [leBytes16]
  exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)

private theorem trunc8_loc6 (l0 l1 l2 l3 l4 l5 l6 : BitVec 8) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 64 (word32OfBytesLE [l0, l1, l2, l3] 0) |||
          BitVec.zeroExtend 64
              (BitVec.zeroExtend 32 (word16OfBytesLE [l4, l5] 0) ||| BitVec.zeroExtend 32 l6 <<< 16) <<< 32) >>> 48) =
      l6 := by
  bv8_eq

private theorem le32_loc03 (l0 l1 l2 l3 l4 l5 l6 : BitVec 8) :
    leBytes32 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (word32OfBytesLE [l0, l1, l2, l3] 0) |||
        BitVec.zeroExtend 64
          (BitVec.zeroExtend 32 (word16OfBytesLE [l4, l5] 0) ||| BitVec.zeroExtend 32 l6 <<< 16) <<< 32)) =
      leBytes32 (word32OfBytesLE [l0, l1, l2, l3] 0) := by
  rw [le32_eq]; dsimp only [leBytes32]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

private theorem le16_lsr40 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> (40 % 64))) =
      leBytes16 (word16OfBytesLE [b5, b6] 0) := by
  rw [le16_eq]; dsimp only [leBytes16]
  exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)

private theorem trunc8_lsr16_lsr40 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> (40 % 64)) >>> 16) =
      b7 := by
  bv8_eq

private theorem le32_trunc32_w64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes32 (BitVec.truncate 32 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0)) =
      leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) := by
  rw [le32_eq]; dsimp only [leBytes32]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

private theorem trunc8_lsr32_w64_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 8 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> 32) = b4 := by
  bv8_eq

private theorem trunc32_pack_lo (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

private theorem trunc32_pack_hi (a b : BitVec 32) :
    BitVec.truncate 32 ((BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) >>> 32) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

private theorem trunc8_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b := by bv_omega

private theorem trunc16_zext32 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 w) = w := by bv_omega

private theorem trunc8_zext64_ver (v : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 v) = BitVec.ofNat 8 v.toNat := by bv_omega

private theorem otr_allocas_uninit_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab outgoingTripleRatchetFromSessIR.allocas 0 = ptsToUninit (ab 0) 196 := by
  simp [outgoingTripleRatchetFromSessIR, allocasUninit, sepConj_emp]

private theorem otr_symAddr_8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) :
    (otrCallees m statePtr sd).symAddr 8 = pl.atomAddr cst16_off120AtomId := by
  simp [otrCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, outgoingTripleRatchetFromSessMachCFG]

private theorem otr_err_10 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pa sa pn sln sn : Nat) (w1 w2 : BitVec 64)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = sd) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      10 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 196)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_alloca_split sretPtr, [16, 16, 24, 144]
  ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
  have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full w1 ∗
      ptsToU64 (sretPtr + 0x10#64 + 8#64) .full w2 ∗
      ptsTo (sretPtr + 32#64) .full pad24) ⊢
      ptsTo (sretPtr + 0x10#64) .full ((leBytes64 w1 ++ leBytes64 w2) ++ pad24) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (by simp [hpad24]), ptsTo_append (by simp)]
    simp only [List.length_append, len_le64, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  ir_sep_apply hjoin
  exact IRReaches.conseq (by sep_perm)
    (otr_err_11 m ab sretPtr statePtr sd r pa sa pn sln sn hsret200 hextr hafter
      ((leBytes64 w1 ++ leBytes64 w2) ++ pad24) (by simp [hpad24]))

private theorem otr_err_15 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pa sa pn sln sn : Nat) (w1 : BitVec 64)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = sd) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      15 [.i64 sretPtr, .i64 w1]
      (ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 196)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_alloca_split sretPtr, [16, 8, 2, 1, 4, 1, 24, 144]
  ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
  let pl40 := leBytes64 w1 ++ leBytes16 (BitVec.truncate 16 0x18#32) ++
    [BitVec.truncate 8 0#32] ++ leBytes32 0#32 ++ [BitVec.truncate 8 0#32] ++ pad24
  have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full w1 ∗
      AtomSep.ptsToU16 (sretPtr + 0x18#64) .full (BitVec.truncate 16 0x18#32) ∗
      ptsToU8 (sretPtr + 0x1a#64) .full (BitVec.truncate 8 0#32) ∗
      ptsToU32 (sretPtr + 0x1b#64) .full 0#32 ∗
      ptsToU8 (sretPtr + 0x1f#64) .full (BitVec.truncate 8 0#32) ∗
      ptsTo (sretPtr + 32#64) .full pad24) ⊢
      ptsTo (sretPtr + 0x10#64) .full pl40 := by
    dsimp only [pl40, ptsToU64, AtomSep.ptsToU16, ptsToU32, ptsToU8]
    rw [ptsTo_append (by simp [hpad24]), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil,
      len_le64, len_le32, len_le16, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  ir_sep_apply hjoin
  exact IRReaches.conseq (by sep_perm)
    (otr_err_11 m ab sretPtr statePtr sd r pa sa pn sln sn hsret200 hextr hafter pl40
      (by simp [pl40, hpad24]))

private theorem otr_err_34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr pqBuf : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pqCap pa sa pn sln sn : Nat)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : sd.pqRatchetState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      34 [.i64 sretPtr, .v128 (Arm64.word128OfBytesLE cst16_off120Atom.bytes 0),
          .i64 (BitVec.ofNat 64 pqCap), .i64 pqBuf]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗
        ptsToUninit (sretPtr + 0x38#64) 144 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
             (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗
        m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 196)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_materialize_uninit (sretPtr + 0x38#64), tail144, htail144
  ir_steps
  rw [load_cst120_eq]
  have hpack := pack_otr_err20 (block := m.Block) (sretPtr := sretPtr)
    (payload40 := payload40) (tail144 := tail144) r hsret200 hpl40 htail144
  ir_branch_bv hcap0
  · ir_sep_apply hpack
    have hc0 : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    exact otr_ret_12 m ab sretPtr statePtr sd pa sa pn sln sn _ (by rw [hextr, hafter]; sep_perm)
  · ir_sep_apply hpack
    have hc_ne0 : pqCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne0, ↓reduceIte]
    ir_enter
    refine wpOps_forget_vec_data pqBuf pqCap sd.pqRatchetState hpqLe hpqBnd
      (by sep_frame; exact Entails.rfl) ?_
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    refine wpOps_call_dealloc (m := m) 3 2 0 pqBuf pqCap pa sa rfl rfl rfl hpqNe
      (by sep_frame; exact Entails.rfl) ?_
    exact VDec.IR.wpOps.nil (otr_ret_12 m ab sretPtr statePtr sd pa sa pn sln sn _ (by rw [hextr, hafter]; sep_perm))

private theorem otr_err_33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr pqBuf : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pqCap pa sa pn sln sn : Nat)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : sd.pqRatchetState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (payload40 : List (BitVec 8)) (hpl40 : payload40.length = 40) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      33 [.i64 sretPtr, .v128 (Arm64.word128OfBytesLE cst16_off120Atom.bytes 0)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full payload40 ∗
        ptsToUninit (sretPtr + 0x38#64) 144 ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 36#64) 160 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
             (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗
        m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_steps
  ir_alloca_reclaim (ab 0), 196, [20, 8, 8, 160]
  exact IRReaches.conseq (by sep_perm)
    (otr_err_34 m ab sretPtr statePtr pqBuf sd r pqCap pa sa pn sln sn
      hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter payload40 hpl40)

private theorem otr_err_32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr pqBuf : BitVec 64) (sd : ProtoSessionData)
    (r : CryptoGames.LibsignalSession.InvalidSessionReason)
    (pqCap pa sa pn sln sn tag : Nat) (x10 x8 x9 : BitVec 64)
    (hab : AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
      outgoingTripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : sd.pqRatchetState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hextr : otrExtract sd = .error (.invalidSessionStructure r))
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] })
    (htag_eq : x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (htag27 : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      32 [.i64 x10, .i64 x8, .i64 x9, .i64 sretPtr]
      (ptsToUninit sretPtr 200 ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToUninit (ab 0 + 36#64) 104 ∗
        ptsToUninit (ab 0 + 140#64) 56 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
             (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block statePtr .full { sd with pqRatchetState := [] } ∗
        m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  ir_enter
  ir_alloca_split (ab 0 + 140#64), [16, 32, 8]
  ir_materialize_uninit (ab 0 + 156#64), pad32, hpad32
  ir_steps
  rw [htag_eq, show BitVec.ofInt 64 140 = 140#64 from rfl]
  have h140_join : (ptsToU64 (ab 0 + 140#64 + 8#64) .full (x8 ||| x10 &&& 255#64) ∗
      ptsTo (ab 0 + 140#64 + 16#64) .full pad32) ⊢
      ptsTo (ab 0 + 140#64 + 8#64) .full (leBytes64 (x8 ||| x10 &&& 255#64) ++ pad32) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (by simp [hpad32])]
    simp only [len_le64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_sep_apply h140_join
  refine wpOps_call_dropSpe (m := m) (statePtr := statePtr) (sd := sd)
    0 (ab 0 + 140#64) tag (leBytes64 (x8 ||| x10 &&& 255#64) ++ pad32) rfl
    ⟨ab0_off_bound hab (by omega), htag27, hcopy, by simp [hpad32]⟩
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split sretPtr, [16, 16, 24, 144]
  ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
  rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
  have hmerge56 : (ptsToUninit (ab 0 + 140#64) 48 ∗ ptsToUninit (ab 0 + 140#64 + 48#64) 8) =
      ptsToUninit (ab 0 + 140#64) 56 := by
    rw [← ptsToUninit_add (addr := ab 0 + 140#64) (m := 48) (n := 8) (by decide)]
  have hmerge160 : (ptsToUninit (ab 0 + 36#64) 104 ∗ ptsToUninit (ab 0 + 140#64) 56) =
      ptsToUninit (ab 0 + 36#64) 160 := by
    rw [show ab 0 + 140#64 = ab 0 + 36#64 + 104#64 by bv_omega,
      ← ptsToUninit_add (addr := ab 0 + 36#64) (m := 104) (n := 56) (by decide)]
  ir_sep_rw [hmerge56]; ir_sep_rw [hmerge160]
  let pl40 := (leBytes64 ((otrCallees m statePtr sd).symAddr 13) ++
    leBytes64 (BitVec.zeroExtend 64 0x1a#32)) ++ pad24
  have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full ((otrCallees m statePtr sd).symAddr 13) ∗
      ptsToU64 (sretPtr + 0x10#64 + 8#64) .full (BitVec.zeroExtend 64 0x1a#32) ∗
      ptsTo (sretPtr + 32#64) .full pad24) ⊢
      ptsTo (sretPtr + 0x10#64) .full pl40 := by
    dsimp only [pl40, ptsToU64]
    rw [ptsTo_append (by simp [hpad24]), ptsTo_append (by simp)]
    simp only [List.length_append, len_le64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_sep_apply hjoin
  exact IRReaches.conseq (by sep_perm)
    (otr_err_33 m ab sretPtr statePtr pqBuf sd r pqCap pa sa pn sln sn
      hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter pl40 (by simp [pl40, hpad24]))

private theorem list_ofFn_32 (f : Fin 32 → BitVec 8) :
    List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
       f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31] :=
  rfl

private theorem list_eq_ofFn_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ f : Fin 32 → BitVec 8, bs = List.ofFn f :=
  ⟨fun i => bs[i.val]'(by omega),
    List.ext_getElem (by simp [h]) fun j hj _ => by rw [List.getElem_ofFn]⟩

set_option maxHeartbeats 400000 in
private theorem otr_b25_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr pqBuf : BitVec 64) (sd : ProtoSessionData)
    (ch : DefsLayout.ProtoChainData) (srPk locPk : PublicKey)
    (remIk : CryptoGames.LibsignalSession.IdentityKey) (ckData : DefsLayout.ProtoChainKeyData)
    (sr sk lk rk ck : Fin 32 → BitVec 8)
    (pqCap pa sa pn sln sn : Nat) (pad22 : List (BitVec 8))
    (hab : AllocaBaseBoundsMod16Ok outgoingTripleRatchetFromSessIR.allocas
      outgoingTripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret200 : sretPtr.toNat + 200 ≤ 2 ^ 64)
    (hpqLe : sd.pqRatchetState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hck32 : ckData.key.length = 32)
    (hsr_eq : srPk.bytes.toList = List.ofFn sr)
    (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hloc_eq : locPk.bytes.toList = List.ofFn lk)
    (hrem_eq : remIk.publicKey.bytes.toList = List.ofFn rk)
    (hck_eq : ckData.key = List.ofFn ck)
    (hpad22 : pad22.length = 22)
    (hextr : otrExtract sd = .ok
      ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩,
       sd.previousCounter, sd.pqRatchetState,
       BitVec.ofNat 8 (protoSessionVersion sd).toNat, ⟨locPk⟩, remIk⟩)
    (hafter : otrSessionAfter sd = { sd with pqRatchetState := [] }) :
    IRReaches outgoingTripleRatchetFromSessIR (otrCallees m statePtr sd) ab
      (otrPost m ab sretPtr statePtr sd pa sa pn sln sn)
      25
      [.i32 (BitVec.zeroExtend 32 (lk 6)),
       .i32 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 4, lk 5] 0)),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE [lk 9, lk 10, lk 11, lk 12] 0)),
       .i64 (word64OfBytesLE [rk 6, rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13] 0),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 7))),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 13, lk 14] 0))),
       .i64 (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0),
       .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0))),
       .i64 (word64OfBytesLE [rk 14, rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21] 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE [lk 0, lk 1, lk 2, lk 3] 0)),
       .i64 sretPtr,
       .i64 (word64OfBytesLE [sr 7, sr 8, sr 9, sr 10, sr 11, sr 12, sr 13, sr 14] 0),
       .i64 (word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0),
       .i64 (BitVec.ofNat 64 sd.pqRatchetState.length),
       .i64 (word64OfBytesLE [lk 15, lk 16, lk 17, lk 18, lk 19, lk 20, lk 21, lk 22] 0),
       .i64 (word64OfBytesLE [sk 7, sk 8, sk 9, sk 10, sk 11, sk 12, sk 13, sk 14] 0),
       .i64 (word64OfBytesLE [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22] 0),
       .i64 (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0),
       .i64 (word64OfBytesLE [sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0),
       .i64 statePtr]
      (ptsToU64 (ab 0) .full
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0))) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (protoSessionVersion sd))) <<< 32) ∗
        ptsToU32 (ab 0 + 8#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 ckData.index)) ∗
        ptsToU64 (ab 0 + 12#64) .full (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0) ∗
        ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU32 (ab 0 + 36#64) .full (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 40#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [sk 5, sk 6] 0))) ∗
        ptsToUninit (ab 0 + 42#64) 2 ∗
        ptsToU64 (ab 0 + 44#64) .full (word64OfBytesLE [sr 23, sr 24, sr 25, sr 26, sr 27, sr 28, sr 29, sr 30] 0) ∗
        ptsToU8 (ab 0 + 52#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (sr 31))))) ∗
        ptsToUninit (ab 0 + 53#64) 7 ∗
        ptsTo (ab 0 + 60#64) .full [sr 0, sr 1, sr 2, sr 3, sr 4, sr 5, sr 6] ∗
        ptsToUninit (ab 0 + 67#64) 1 ∗
        ptsToU64 (ab 0 + 68#64) .full (word64OfBytesLE [lk 23, lk 24, lk 25, lk 26, lk 27, lk 28, lk 29, lk 30] 0) ∗
        ptsToU8 (ab 0 + 76#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (lk 31))) ∗
        ptsToUninit (ab 0 + 77#64) 7 ∗
        ptsToUninit (ab 0 + 84#64) 4 ∗ ptsToUninit (ab 0 + 88#64) 2 ∗ ptsToUninit (ab 0 + 90#64) 2 ∗
        ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 4 ∗
        ptsToU64 (ab 0 + 100#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 108#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [rk 30, rk 31] 0))) ∗
        ptsToUninit (ab 0 + 110#64) 6 ∗
        ptsToU32 (ab 0 + 116#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 120#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [rk 4, rk 5] 0))) ∗
        ptsToUninit (ab 0 + 122#64) 2 ∗
        ptsToU64 (ab 0 + 124#64) .full (word64OfBytesLE [ck 23, ck 24, ck 25, ck 26, ck 27, ck 28, ck 29, ck 30] 0) ∗
        ptsToU8 (ab 0 + 132#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 31))) ∗
        ptsToUninit (ab 0 + 133#64) 7 ∗
        ptsToU64 (ab 0 + 140#64) .full ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) ∗
        ptsToU64 (ab 0 + 140#64 + 8#64) .full ((otrCallees m statePtr sd).symAddr 12) ∗
        ptsToU64 (ab 0 + 156#64) .full (BitVec.zeroExtend 64 0x1b#32) ∗
        ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 172#64) .full (word16OfBytesLE [rk 30, rk 31] 0) ∗
        ptsTo (ab 0 + 140#64 + 0x22#64) .full pad22 ∗
        ptsToUninit sretPtr 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
             (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block statePtr .full (otrSessionAfter sd) ∗
        m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
      (tailPost := otrTailPost m sretPtr statePtr sd pa sa pn sln sn) := by
  rw [ptsTo_take_drop (ab 0 + 140#64 + 0x22#64) .full pad22 14 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_enter; ir_steps
  let dropPl40 := leBytes64 ((otrCallees m statePtr sd).symAddr 12) ++
    leBytes64 (BitVec.zeroExtend 64 0x1b#32) ++
    leBytes64 (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ++
    leBytes16 (word16OfBytesLE [rk 30, rk 31] 0) ++ pad22.take 14
  have hdrop_join : (ptsToU64 (ab 0 + 148#64) .full ((otrCallees m statePtr sd).symAddr 12) ∗
      ptsToU64 (ab 0 + 156#64) .full (BitVec.zeroExtend 64 0x1b#32) ∗
      ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
      AtomSep.ptsToU16 (ab 0 + 172#64) .full (word16OfBytesLE [rk 30, rk 31] 0) ∗
      ptsTo (ab 0 + 174#64) .full (pad22.take 14)) ⊢
      ptsTo (ab 0 + 140#64 + 8#64) .full dropPl40 := by
    dsimp only [dropPl40, ptsToU64, AtomSep.ptsToU16]
    rw [ptsTo_append (by simp [hpad22]), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_append, len_le64, len_le16, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_sep_apply hdrop_join
  have htag20 : (((8 : BitVec 64) &&& (281474976710655 : BitVec 64) ||| (9223372036854775808 : BitVec 64)) + (12 : BitVec 64)) =
      speTagBaseWord + BitVec.ofNat 64 20 := by decide
  rw [htag20]
  refine wpOps_call_dropSpe (m := m) (statePtr := statePtr) (sd := sd)
    0 (ab 0 + 140#64) 20 dropPl40 rfl
    ⟨ab0_off_bound hab (by omega), by omega, by decide, by simp [dropPl40, hpad22]⟩
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  ir_alloca_split (ab 0 + 140#64), [8, 2, 38]
  ir_alloca_split sretPtr,
    [16, 8, 7, 8, 8, 8, 1, 1, 4, 2, 8, 8, 8, 1, 4, 2, 1, 8, 8, 8, 1,
     4, 2, 8, 8, 8, 2, 4, 8, 2, 1, 4, 1, 2, 1, 8, 1, 8, 1, 7]
  ir_materialize_uninit (sretPtr + 24#64), u_sr, hu_sr
  rcases (show ∃ s0 s1 s2 s3 s4 s5 s6, u_sr = [s0, s1, s2, s3, s4, s5, s6] by
    rcases u_sr with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hu_sr; done)
    exact ⟨s0, s1, s2, s3, s4, s5, s6, rfl⟩) with ⟨s0, s1, s2, s3, s4, s5, s6, rfl⟩
  ir_materialize_uninit (sretPtr + 193#64), pad7_out, hpad7_out
  ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 60#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_steps
  ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 60#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 60#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_sep_rw [ptsTo_split_7b_lo (sretPtr + 24#64) s0 s1 s2 s3 s4 s5 s6]
  ir_steps
  rw [show List.take 3 (leBytes32 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0)) = [sr 0, sr 1, sr 2] by
        rw [le32_eq]; rfl,
      show sretPtr + 27#64 = sretPtr + 24#64 + 3#64 by bv_omega]
  ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 60#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  ir_sep_rw [← ptsTo_split_7b_hi (sretPtr + 24#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
  -- B26
  ir_enter; ir_steps
  -- B27
  rw [ptsToU64_split_u32 (ab 0) .full]
  ir_enter; ir_steps
  -- B28
  ir_open_inv (session_prev_open m.Block statePtr (otrSessionAfter sd)) as []
  have hprev_eq : (otrSessionAfter sd).previousCounter = sd.previousCounter := by rw [hafter]
  rw [hprev_eq]
  ir_enter; ir_steps
  rw [← hprev_eq]
  ir_sep_apply (session_prev_close m.Block statePtr (otrSessionAfter sd))
  ir_alloca_reclaim (ab 0), 196,
    [4, 4, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4,
     8, 2, 6, 4, 2, 2, 8, 1, 7, 8, 2, 38, 8]
  ir_sep_rw [ptsToU64_split_u32 (sretPtr + 184#64) .full]
  have hpack_pq : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (sretPtr + 8#64) .full pqBuf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full sd.pqRatchetState ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
           (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap)) ⊢
      RustVecU8Own m.Block sretPtr .full sd.pqRatchetState := by
    have h := pack_rustVecU8Src (block := m.Block) (ptr := sretPtr)
      (bufPtr := pqBuf) (dq := .full) (cap := pqCap) (bs := sd.pqRatchetState)
      ⟨by omega, hpqLe, hpq63, hpqNe, hpqBnd⟩
    simp only [↓reduceIte] at h ⊢; exact h
  ir_sep_apply hpack_pq
  rw [clamp_lo_b, clamp_hi_b]
  simp only [trunc8_zext32, trunc16_zext32, trunc32_zext64,
    trunc8_zext64_ver, trunc32_pack_lo, trunc32_pack_hi,
    trunc8_loc6, trunc8_lsr16_lsr40, trunc8_lsr32_w64_eq]
  have hloc95 : ptsToU64 (sretPtr + 95#64) .full
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 7)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8)) <<< 8 |||
        (BitVec.zeroExtend 64 (word32OfBytesLE [lk 9, lk 10, lk 11, lk 12] 0) <<< 16 |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 13, lk 14] 0)) <<< 48)) =
      ptsToU64 (sretPtr + 95#64) .full (word64OfBytesLE [lk 7, lk 8, lk 9, lk 10, lk 11, lk 12, lk 13, lk 14] 0) := by
    dsimp only [ptsToU64]; rw [le64_pack_loc7_14]
  have hloc92 : AtomSep.ptsToU16 (sretPtr + 92#64) .full
      (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 4, lk 5] 0) |||
        BitVec.zeroExtend 32 (lk 6) <<< 16)) =
      AtomSep.ptsToU16 (sretPtr + 92#64) .full (word16OfBytesLE [lk 4, lk 5] 0) := by
    dsimp only [AtomSep.ptsToU16]; rw [le16_loc45]
  have hck164 : AtomSep.ptsToU16 (sretPtr + 164#64) .full
      (BitVec.truncate 16 (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0 >>> (40 % 64))) =
      AtomSep.ptsToU16 (sretPtr + 164#64) .full (word16OfBytesLE [ck 12, ck 13] 0) := by
    dsimp only [AtomSep.ptsToU16]; rw [le16_lsr40]
  have hck167 : ptsToU32 (sretPtr + 167#64) .full
      (BitVec.truncate 32 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0)) =
      ptsToU32 (sretPtr + 167#64) .full (word32OfBytesLE [ck 15, ck 16, ck 17, ck 18] 0) := by
    dsimp only [ptsToU32]; rw [le32_trunc32_w64_eq]
  have hck172 : AtomSep.ptsToU16 (sretPtr + 172#64) .full
      (BitVec.truncate 16 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0 >>> (40 % 64))) =
      AtomSep.ptsToU16 (sretPtr + 172#64) .full (word16OfBytesLE [ck 20, ck 21] 0) := by
    dsimp only [AtomSep.ptsToU16]; rw [le16_lsr40]
  ir_sep_rw [hloc95]; ir_sep_rw [hloc92]
  ir_sep_rw [hck164]; ir_sep_rw [hck167]; ir_sep_rw [hck172]
  ir_sep_rw [show ptsToU32 (sretPtr + 184#64 + 4#64) .full (otrSessionAfter sd).previousCounter =
    ptsToU32 (sretPtr + 188#64) .full sd.previousCounter by
    rw [hprev_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have hsr_pack : (ptsTo (sretPtr + 24#64) .full [sr 0, sr 1, sr 2, sr 3, sr 4, sr 5, sr 6] ∗
      ptsToU64 (sretPtr + 31#64) .full (word64OfBytesLE [sr 7, sr 8, sr 9, sr 10, sr 11, sr 12, sr 13, sr 14] 0) ∗
      ptsToU64 (sretPtr + 39#64) .full (word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0) ∗
      ptsToU64 (sretPtr + 47#64) .full (word64OfBytesLE [sr 23, sr 24, sr 25, sr 26, sr 27, sr 28, sr 29, sr 30] 0) ∗
      ptsToU8 (sretPtr + 55#64) .full (sr 31)) =
      ptsTo (sretPtr + 24#64) .full srPk.bytes.toList := by
    rw [hsr_eq, list_ofFn_32, ptsTo_split_sr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsk_pack : (ptsToU8 (sretPtr + 56#64) .full (sk 0 &&& 248#8) ∗
      ptsToU32 (sretPtr + 57#64) .full (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0) ∗
      AtomSep.ptsToU16 (sretPtr + 61#64) .full (word16OfBytesLE [sk 5, sk 6] 0) ∗
      ptsToU64 (sretPtr + 63#64) .full (word64OfBytesLE [sk 7, sk 8, sk 9, sk 10, sk 11, sk 12, sk 13, sk 14] 0) ∗
      ptsToU64 (sretPtr + 71#64) .full (word64OfBytesLE [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22] 0) ∗
      ptsToU64 (sretPtr + 79#64) .full (word64OfBytesLE [sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0) ∗
      ptsToU8 (sretPtr + 87#64) .full ((sk 31 &&& 127#8) ||| 64#8)) =
      ptsTo (sretPtr + 56#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) := by
    rw [hsk_eq, list_ofFn_32, clampScalarBytes_32, ptsTo_split_sk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hloc_pack : (ptsToU32 (sretPtr + 88#64) .full (word32OfBytesLE [lk 0, lk 1, lk 2, lk 3] 0) ∗
      AtomSep.ptsToU16 (sretPtr + 92#64) .full (word16OfBytesLE [lk 4, lk 5] 0) ∗
      ptsToU8 (sretPtr + 94#64) .full (lk 6) ∗
      ptsToU64 (sretPtr + 95#64) .full (word64OfBytesLE [lk 7, lk 8, lk 9, lk 10, lk 11, lk 12, lk 13, lk 14] 0) ∗
      ptsToU64 (sretPtr + 103#64) .full (word64OfBytesLE [lk 15, lk 16, lk 17, lk 18, lk 19, lk 20, lk 21, lk 22] 0) ∗
      ptsToU64 (sretPtr + 111#64) .full (word64OfBytesLE [lk 23, lk 24, lk 25, lk 26, lk 27, lk 28, lk 29, lk 30] 0) ∗
      ptsToU8 (sretPtr + 119#64) .full (lk 31)) =
      ptsTo (sretPtr + 88#64) .full locPk.bytes.toList := by
    rw [hloc_eq, list_ofFn_32, ptsTo_split_loc_out]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrem_pack : (ptsToU32 (sretPtr + 120#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
      AtomSep.ptsToU16 (sretPtr + 124#64) .full (word16OfBytesLE [rk 4, rk 5] 0) ∗
      ptsToU64 (sretPtr + 126#64) .full (word64OfBytesLE [rk 6, rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13] 0) ∗
      ptsToU64 (sretPtr + 134#64) .full (word64OfBytesLE [rk 14, rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21] 0) ∗
      ptsToU64 (sretPtr + 142#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
      AtomSep.ptsToU16 (sretPtr + 150#64) .full (word16OfBytesLE [rk 30, rk 31] 0)) =
      ptsTo (sretPtr + 120#64) .full remIk.publicKey.bytes.toList := by
    rw [hrem_eq, list_ofFn_32, ptsTo_split_rem]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pack : (ptsToU32 (sretPtr + 152#64) .full (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0) ∗
      ptsToU64 (sretPtr + 156#64) .full (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0) ∗
      AtomSep.ptsToU16 (sretPtr + 164#64) .full (word16OfBytesLE [ck 12, ck 13] 0) ∗
      ptsToU8 (sretPtr + 166#64) .full (ck 14) ∗
      ptsToU32 (sretPtr + 167#64) .full (word32OfBytesLE [ck 15, ck 16, ck 17, ck 18] 0) ∗
      ptsToU8 (sretPtr + 171#64) .full (ck 19) ∗
      AtomSep.ptsToU16 (sretPtr + 172#64) .full (word16OfBytesLE [ck 20, ck 21] 0) ∗
      ptsToU8 (sretPtr + 174#64) .full (ck 22) ∗
      ptsToU64 (sretPtr + 175#64) .full (word64OfBytesLE [ck 23, ck 24, ck 25, ck 26, ck 27, ck 28, ck 29, ck 30] 0) ∗
      ptsToU8 (sretPtr + 183#64) .full (ck 31)) =
      ptsTo (sretPtr + 152#64) .full (CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 ckData.key)) := by
    rw [keyToBytes32_bytesToKey32 hck32, hck_eq, list_ofFn_32, ptsTo_split_ck_out]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [show ptsToU8 (sretPtr + 119#64) .full (BitVec.ofNat 8 (BitVec.zeroExtend 32 (lk 31)).toNat) =
    ptsToU8 (sretPtr + 119#64) .full (lk 31) by congr 1; bv_omega]
  ir_sep_rw [show ptsToU8 (sretPtr + 192#64) .full
      (BitVec.truncate 8 ((BitVec.zeroExtend 64 (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0) |||
        BitVec.zeroExtend 64 (protoSessionVersion sd) <<< 32) >>> 32)) =
    ptsToU8 (sretPtr + 192#64) .full (BitVec.ofNat 8 (protoSessionVersion sd).toNat) by
    congr 1
    have hof : BitVec.ofNat 8 (protoSessionVersion sd).toNat = BitVec.truncate 8 (protoSessionVersion sd) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hof]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 32 + i < 64 by omega, show i < 64 by omega]]
  ir_sep_rw [hsr_pack]; ir_sep_rw [hsk_pack]; ir_sep_rw [hloc_pack]
  ir_sep_rw [hrem_pack]; ir_sep_rw [hck_pack]
  exact otr_ret_12 m ab sretPtr statePtr sd pa sa pn sln sn _ (by
    rw [hextr]
    dsimp only [OutgoingTripleRatchetResultOwn, OutgoingTripleRatchetOwn,
      KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad7_out))
    have hb24 : (sretPtr + 0x18#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
    have hb24_32 : (sretPtr + 0x18#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hb56_32 : (sretPtr + 0x18#64 + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hb88_32 : (sretPtr + 0x58#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hb120_32 : (sretPtr + 0x78#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hb152_36 : (sretPtr + 0x98#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
    rw [pure_eq_emp ⟨hsret200, hpad7_out⟩, pure_eq_emp hb24, pure_eq_emp hb24_32,
      pure_eq_emp hb56_32, pure_eq_emp hb88_32, pure_eq_emp hb120_32, pure_eq_emp hb152_36]
    simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd, List.Vector.toList]
    sep_perm)

/-! ## 4. Main `LowIR` Proof (`otr_ir_ok`) & Top-Level Contracts -/

/-- Helper to absorb a persistent context assertion `F` into `AbiCallOk`. -/
private theorem abiCallOk_absorb_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx F : SepProp} [SepPersistent ctx] [SepPersistent F] {spec : AbiSpec}
    (hF : ctx ⊢ F) (h : AbiCallOk onExit pc ctx (spec.frame F)) :
    AbiCallOk onExit pc ctx spec := by
  intro rb req hsp hreq
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (h rb req hsp hreq))
  · dsimp only [AbiSpec.frame]
    have hdup : ctx ⊢ ctx ∗ F := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hF)
    sep_rw [hdup]; sep_perm
  · intro pc'; dsimp only [AbiSpec.frame]
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact AtomSep.sepConj_elim_left _ _

private theorem otr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_free : m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    VDec.Lift.CalleeAbiEnv onExit otrFromSessionStateAtom pl ctx mcs
      outgoingTripleRatchetFromSessMachCFG.symSigs
      (otrCallees m statePtr sd) outgoingTripleRatchetFromSessMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i p hp => ?_
  match i with
  | 0 =>
    cases hp
    refine calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨ptr, req, pa, sa, rfl⟩
    exact ⟨_, rfl, {}, hmcs_free, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 1 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨remSret, rfl⟩
    exact ⟨_, rfl, {}, hmcs_176, hRemoteIk remSret⟩
  | 2 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
    exact ⟨_, rfl, {}, Nat.zero_le _,
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 3 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
    exact ⟨_, rfl, {}, Nat.zero_le _,
      public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 4 =>
    cases hp
    refine calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers otrFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨selfPtr, tag, payload40, rfl⟩
    exact ⟨_, rfl, {}, by dsimp only [dropGlueSpeCopySpec]; omega,
      drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 hdrop⟩
  | 5 => cases hp; exact calleeEntryOk_data
  | 6 => cases hp; exact calleeEntryOk_data
  | 7 => cases hp; exact calleeEntryOk_data
  | 8 => cases hp; exact calleeEntryOk_data
  | 9 => cases hp; exact calleeEntryOk_data
  | 10 => cases hp; exact calleeEntryOk_data
  | 11 => cases hp; exact calleeEntryOk_data
  | 12 => cases hp; exact calleeEntryOk_data
  | 13 => cases hp; exact calleeEntryOk_data
  | n + 14 => simp at hp

set_option maxHeartbeats 600000 in
/-- Entry `+0x000 ..` & full `AbiCallOk` parameterized by exact `remote_identity_key`. -/
theorem otr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off120_extract pl))
  have hmcs_176 : 176 ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  have hmcs_free : m.freeStackNeed ≤ stackNeed - 384 := by unfold otrFromStackNeed at hstack; omega
  refine abiCallOk_absorb_pers hcst120 ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    otrFromSessionStateAtom outgoingTripleRatchetFromSessMachCFG
    outgoingTripleRatchetFromSessHints outgoingTripleRatchetFromSessIR
    (otrCallees m statePtr sd)
    ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed).frame
      (ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes))
    1 0 (stackNeed - 384) hcode outgoingTripleRatchetFromSess_decompiled
    outgoingTripleRatchetFromSess_all64 rfl rfl rfl
    (by unfold otrFromStackNeed at hstack; dsimp only [AbiSpec.frame, otrFromSessionStateSpec,
          outgoingTripleRatchetFromSessHints]; omega)
    {}
    (otr_callees_ok m statePtr sd (stackNeed - 384) hpl hcore hdrop hlog hrt hm hRemoteIk
      hlog_align hlog_bnd hmcs_free hmcs_176)
    ?_
  intro ab args hab
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret, Option.elim]
    ir_pure_left h; exact False.elim h
  · cases a0 <;>
      (simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact False.elim h)
  · cases a0 <;> cases a1 <;>
      try (simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact False.elim h)
    rename_i sretV stateV
    ir_sep_rw [otr_allocas_uninit_eq ab]
    ir_sep_rw [show (abiCallSpecSret 1 0
        ((otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
            sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed).frame
          (ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes))).pre
        [.i64 sretV, .i64 stateV] =
      (⌜sretV = sretPtr ∧ stateV = statePtr ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 200 ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 200 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        m.Heap physAvail slotsAvail) ∗
      ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes from by
        simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret_1, AbiSpec.frame, otrFromSessionStateSpec]]
    ir_pure_left ⟨hx8, hx0, hsret_al, hsret200, _hpn, _hsln⟩
    subst sretV stateV
    ir_open_inv (session_otr_open m.Block statePtr sd) as [hsd344]
    cases hsc_eq : sd.senderChain with
  | none =>
      have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
        simp [otrExtract, hsc_eq]
      have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hsc_eq]
      dsimp only [OptProtoChainOwn]
      ir_exists tail96; ir_pure_left ⟨hsc104, htail96⟩
      ir_enter; ir_steps
      ir_branch_bv heq_sc
      · ir_enter
        have hclose_sc : (ptsToU64 (statePtr + 0x90#64) .full vecNoneNicheWord ∗
            ptsTo (statePtr + 0x90#64 + 8#64) .full tail96) ⊢
            OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain := by
          rw [hsc_eq]; dsimp only [OptProtoChainOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail96)
          rw [pure_eq_emp ⟨hsc104, htail96⟩, emp_sepConj]; sep_perm
        ir_sep_apply hclose_sc
        ir_sep_apply (session_otr_close m.Block statePtr sd sd.pqRatchetState hsd344)
        exact IRReaches.conseq (by sep_perm)
          (otr_err_10 m ab sretPtr statePtr sd .missingSenderChain
            physAvail slotsAvail physNeed slotsNeed stackNeed _ _ hsret200 hextr hafter)
      · exfalso; simp [vecNoneNicheWord] at heq_sc
    | some ch =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]
      ir_pure_left hsc104
      ir_sep_rw [rustVecU8Own_full_eq m.Block (statePtr + 0x90#64) ch.senderRatchetKey]
      ir_exists capSr; ir_exists bufSr
      ir_pure_left ⟨hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩
      obtain ⟨hbufSr_eq, hbufSr_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hsrLe hsrBnd
      simp only [↓reduceIte] at hbufSr_eq
      ir_sep_rw [hbufSr_eq]
      ir_enter; ir_steps
      ir_branch_bv heq_sc
      · exfalso; rw [ofNat64_add_one_ne_zero hsr63] at heq_sc; cases heq_sc
      · ir_alloca_split (ab 0), [140, 40, 16]
        ir_enter; ir_steps
        refine wpOps_call_deser (m := m) (statePtr := statePtr) (sd := sd) 2 (.inl rfl)
          0 4 1 (ab 0 + 140#64) bufSr .full ch.senderRatchetKey rfl rfl rfl
          ⟨by omega, ab0_off_bound hab (by omega), hbufSr_bnd⟩
          (by sep_frame; exact Entails.rfl) ?_
        have hclose_sr : (ptsToU64 (statePtr + 0x90#64) .full (BitVec.ofNat 64 capSr) ∗
            ptsToU64 (statePtr + 0x98#64) .full bufSr ∗
            ptsToU64 (statePtr + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
            ptsTo bufSr .full ch.senderRatchetKey ∗
            (if capSr = 0 then emp
             else ptsToUninit (bufSr + BitVec.ofNat 64 ch.senderRatchetKey.length)
               (capSr - ch.senderRatchetKey.length) ∗ m.Block bufSr capSr)) ⊢
            RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ capSr)
          refine Entails.trans ?_ (sepExists_intro _ bufSr)
          simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
          rw [pure_eq_emp ⟨hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩, emp_sepConj, hbufSr_eq]; sep_perm
        have hclose_sc_some : (RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗
            RustVecU8Own m.Block ((statePtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyOwn m.Block ((statePtr + 0x90#64) + 48#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn m.Block ((statePtr + 0x90#64) + 72#64) .full ch.chainKey) ⊢
            OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain := by
          rw [hsc_eq]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
          exact AtomSep.pure_sepConj_intro_left hsc104 (by sep_perm)
        have hclose_sess_orig : (RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
            RustVecU8Own m.Block (statePtr + 0x90#64) .full ch.senderRatchetKey ∗
            RustVecU8Own m.Block ((statePtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗
            VecProtoMessageKeyOwn m.Block ((statePtr + 0x90#64) + 48#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn m.Block ((statePtr + 0x90#64) + 72#64) .full ch.chainKey ∗
            ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
            OtrSessRest m.Block statePtr sd) ⊢
            SessionStructureOwn m.Block statePtr .full sd := by
          refine Entails.trans ?_ (session_otr_close m.Block statePtr sd sd.pqRatchetState hsd344)
          sep_rw [hclose_sc_some]; sep_perm
        rcases deser_cases ch.senderRatchetKey with ⟨srPk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
        · -- `PublicKey.deserialize ch.senderRatchetKey = .ok srPk`
          rw [hdes]
          dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
          ir_exists pad7_sr; ir_pure_left ⟨_, hpad7_sr⟩; ir_pure_left _
          ir_steps
          ir_branch_bv hne_ok
          · -- ok branch → B4
            ir_sep_apply hclose_sr
            ir_sep_rw [rustVecU8Own_full_eq m.Block ((statePtr + 0x90#64) + 24#64) ch.senderRatchetKeyPrivate]
            ir_exists capSk; ir_exists bufSk
            ir_pure_left ⟨hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
            have hclose_sk : (ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 capSk) ∗
                ptsToU64 (statePtr + 0xb0#64) .full bufSk ∗
                ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
                (if capSk = 0 then emp
                 else ptsTo bufSk .full ch.senderRatchetKeyPrivate ∗
                   ptsToUninit (bufSk + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
                     (capSk - ch.senderRatchetKeyPrivate.length) ∗ m.Block bufSk capSk)) ⊢
                RustVecU8Own m.Block ((statePtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate := by
              have h := pack_rustVecU8Src (block := m.Block) (ptr := statePtr + 0xa8#64)
                (bufPtr := bufSk) (dq := .full) (cap := capSk) (bs := ch.senderRatchetKeyPrivate)
                ⟨by simpa [BitVec.add_assoc, BitVec.reduceAdd] using hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
              simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at h ⊢; exact h
            -- Split ab 0 + 0..140 into clean slots & materialize the 7B srPk overlap slot [60..67)
            ir_alloca_split (ab 0), [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
            ir_materialize_uninit (ab 0 + 60#64), u60, hu60
            rcases (show ∃ u0 u1 u2 u3 u4 u5 u6, u60 = [u0, u1, u2, u3, u4, u5, u6] by
              rcases u60 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hu60; done)
              exact ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩) with ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩
            rcases list_eq_ofFn_32 srPk.bytes.toList_length with ⟨sr, hsr_eq⟩
            rw [hsr_eq, list_ofFn_32]
            ir_sep_rw [show ptsTo (ab 0 + 140#64 + 1#64) .full [sr 0, sr 1, sr 2, sr 3, sr 4, sr 5, sr 6, sr 7,
                sr 8, sr 9, sr 10, sr 11, sr 12, sr 13, sr 14, sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22, sr 23,
                sr 24, sr 25, sr 26, sr 27, sr 28, sr 29, sr 30, sr 31] =
              ptsTo (ab 0 + 141#64) .full [sr 0, sr 1, sr 2, sr 3, sr 4, sr 5, sr 6] ∗
                ptsToU64 (ab 0 + 148#64) .full (word64OfBytesLE [sr 7, sr 8, sr 9, sr 10, sr 11, sr 12, sr 13, sr 14] 0) ∗
                ptsToU64 (ab 0 + 156#64) .full (word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0) ∗
                ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [sr 23, sr 24, sr 25, sr 26, sr 27, sr 28, sr 29, sr 30] 0) ∗
                ptsToU8 (ab 0 + 172#64) .full (sr 31) by
              rw [show ab 0 + 140#64 + 1#64 = ab 0 + 141#64 by bv_omega, ptsTo_split_sr]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]]
            ir_enter
            ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 141#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
            ir_steps
            ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 141#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
            ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 141#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
            ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 60#64) u0 u1 u2 u3 u4 u5 u6]
            ir_steps
            rw [show List.take 3 (leBytes32 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0)) = [sr 0, sr 1, sr 2] by
                  rw [le32_eq]; rfl,
                show ab 0 + BitVec.ofInt 64 196 + 18446744073709551483#64 = ab 0 + 60#64 + 3#64 by bv_omega]
            ir_branch_bv hsk_ne
            · -- sk.length ≠ 32 → B9 → B10
              have hsk_neq : ch.senderRatchetKeyPrivate.length ≠ 32 := by
                intro heq; simp [heq] at hsk_ne
              have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
                simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk_neq]
              have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                simp [otrExtract, hnone_dec]
              have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
              ir_enter
              ir_sep_apply hclose_sk; ir_sep_apply hclose_sess_orig
              ir_alloca_reclaim (ab 0), 196,
                [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 3, 4, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7,
                 1, 3, 4, 8, 8, 8, 1, 7, 16]
              exact IRReaches.conseq (by sep_perm)
                (otr_err_10 m ab sretPtr statePtr sd .missingSenderChain
                  physAvail slotsAvail physNeed slotsNeed stackNeed _ _ hsret200 hextr hafter)
            · -- sk.length = 32 → B5
              ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 60#64) (sr 0) (sr 1) (sr 2) (sr 3) (sr 4) (sr 5) (sr 6)]
              ir_alloca_reclaim (ab 0 + 140#64), 40, [1, 3, 4, 8, 8, 8, 1, 7]
              have hsk32 : ch.senderRatchetKeyPrivate.length = 32 := by
                simp only [bne_eq_false_iff_eq] at hsk_ne
                have ht := congrArg BitVec.toNat hsk_ne
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
              have hcapSk_ne0 : capSk ≠ 0 := by omega
              simp only [hcapSk_ne0, ↓reduceIte] at hclose_sk ⊢
              rcases list_eq_ofFn_32 hsk32 with ⟨sk, hsk_eq⟩
              cases hck_eq : ch.chainKey with
              | none =>
                have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
                  simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq, protoChainKeyDecode]
                have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                  simp [otrExtract, hnone_dec]
                have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
                dsimp only [OptProtoChainKeyOwn]
                ir_exists tail24; ir_pure_left ⟨hck32, htail24⟩
                rw [hsk_eq, list_ofFn_32]; ir_sep_rw [ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                  (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                ir_enter; ir_steps
                ir_branch_bv hck_none
                · ir_enter
                  have hclose_ck : (ptsToU64 (statePtr + 0xd8#64) .full vecNoneNicheWord ∗
                      ptsTo (statePtr + 0xd8#64 + 8#64) .full tail24) ⊢
                      OptProtoChainKeyOwn m.Block ((statePtr + 0x90#64) + 72#64) .full ch.chainKey := by
                    rw [hck_eq]; dsimp only [OptProtoChainKeyOwn]
                    refine Entails.trans ?_ (sepExists_intro _ tail24)
                    rw [pure_eq_emp ⟨hck32, htail24⟩, emp_sepConj]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                  ir_sep_rw [← ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                    (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                  rw [← list_ofFn_32, ← hsk_eq]
                  ir_sep_apply hclose_ck; ir_sep_apply hclose_sk; ir_sep_apply hclose_sess_orig
                  ir_alloca_reclaim (ab 0), 196,
                    [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 40, 16]
                  exact IRReaches.conseq (by sep_perm)
                    (otr_err_15 m ab sretPtr statePtr sd .missingSenderChain
                      physAvail slotsAvail physNeed slotsNeed stackNeed _ hsret200 hextr hafter)
                · exfalso; simp [vecNoneNicheWord] at hck_none
              | some ckData =>
                dsimp only [OptProtoChainKeyOwn]
                ir_exists padCk; ir_pure_left ⟨hck32_bnd, hpadCk⟩
                ir_sep_rw [rustVecU8Own_full_eq m.Block ((statePtr + 0x90#64) + 72#64) ckData.key]
                ir_exists capCk; ir_exists bufCk
                ir_pure_left ⟨hckHdr24, hckLe, hck63, hckNe, hckBnd⟩
                have hclose_ck : (ptsToU64 (statePtr + 0xd8#64) .full (BitVec.ofNat 64 capCk) ∗
                    ptsToU64 (statePtr + 0xe0#64) .full bufCk ∗
                    ptsToU64 (statePtr + 0xe8#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
                    (if capCk = 0 then emp
                     else ptsTo bufCk .full ckData.key ∗
                       ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length)
                         (capCk - ckData.key.length) ∗ m.Block bufCk capCk) ∗
                    ptsToU32 (statePtr + 0xf0#64) .full ckData.index ∗
                    ptsTo (statePtr + 0xf4#64) .full padCk) ⊢
                    OptProtoChainKeyOwn m.Block ((statePtr + 0x90#64) + 72#64) .full (some ckData) := by
                  have h := pack_rustVecU8Src (block := m.Block) (ptr := statePtr + 0xd8#64)
                    (bufPtr := bufCk) (dq := .full) (cap := capCk) (bs := ckData.key)
                    ⟨by simpa [BitVec.add_assoc, BitVec.reduceAdd] using hckHdr24, hckLe, hck63, hckNe, hckBnd⟩
                  dsimp only [OptProtoChainKeyOwn]
                  refine Entails.trans ?_ (sepExists_intro _ padCk)
                  rw [pure_eq_emp ⟨hck32_bnd, hpadCk⟩, emp_sepConj]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte] at h ⊢
                  sep_rw [h]; sep_perm
                rw [hsk_eq, list_ofFn_32]; ir_sep_rw [ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                  (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                ir_enter; ir_steps
                ir_branch_bv hck_none
                · exfalso; rw [ofNat64_add_one_ne_zero hck63] at hck_none; cases hck_none
                · -- B6: check ckData.key.length = 32
                  ir_enter; ir_steps
                  ir_branch_bv hck_ne
                  · -- ckData.key.length ≠ 32 → B14 → B15
                    have hck_neq : ckData.key.length ≠ 32 := by intro heq; simp [heq] at hck_ne
                    have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
                      simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq,
                        protoChainKeyDecode, hck_neq]
                    have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                      simp [otrExtract, hnone_dec]
                    have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
                    ir_enter
                    ir_sep_rw [← ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                      (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                    rw [← list_ofFn_32, ← hsk_eq]
                    ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk; ir_sep_apply hclose_sess_orig
                    ir_alloca_reclaim (ab 0), 196,
                      [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 40, 16]
                    exact IRReaches.conseq (by sep_perm)
                      (otr_err_15 m ab sretPtr statePtr sd .missingSenderChain
                        physAvail slotsAvail physNeed slotsNeed stackNeed _ hsret200 hextr hafter)
                  · -- ckData.key.length = 32 → B7!
                    have hck32 : ckData.key.length = 32 := by
                      simp only [bne_eq_false_iff_eq] at hck_ne
                      have ht := congrArg BitVec.toNat hck_ne
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
                    have hcapCk_ne0 : capCk ≠ 0 := by omega
                    simp only [hcapCk_ne0, ↓reduceIte] at hclose_ck ⊢
                    let sc : SenderChain :=
                      ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
                       ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩
                    have hsc_dec : sd.senderChain.bind protoSenderChainDecode = some sc := by
                      simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32, hck_eq,
                        protoChainKeyDecode, hck32, sc]
                    have hafter : otrSessionAfter sd = { sd with pqRatchetState := [] } := by
                      simp [otrSessionAfter, hsc_dec]
                    rcases list_eq_ofFn_32 hck32 with ⟨ck, hck_key_eq⟩
                    -- Unpack pqRatchetState (statePtr + 0x78)
                    ir_sep_rw [rustVecU8Own_full_eq m.Block (statePtr + 0x78#64) sd.pqRatchetState]
                    ir_exists pqCap; ir_exists pqBuf
                    ir_pure_left ⟨hpqHdr24, hpqLe, hpq63, hpqNe, hpqBnd⟩
                    -- Merge ab 0 + 140..196 (40 + 16 = 56B), split [2, 1, 8, 45] for B7's temp stores
                    ir_alloca_reclaim (ab 0 + 140#64), 56, [40, 16]
                    ir_alloca_split (ab 0 + 140#64), [2, 1, 8, 45]
                    rw [hck_key_eq, list_ofFn_32]; ir_sep_rw [ptsTo_split_ck bufCk (ck 0) (ck 1) (ck 2) (ck 3) (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10)
                      (ck 11) (ck 12) (ck 13) (ck 14) (ck 15) (ck 16) (ck 17) (ck 18) (ck 19) (ck 20) (ck 21) (ck 22) (ck 23) (ck 24) (ck 25) (ck 26) (ck 27) (ck 28) (ck 29) (ck 30) (ck 31)]
                    ir_enter
                    ir_steps
                    -- Re-slice ab 0 + 140..151 (H16 + B8 + X64) into X64 @ 140 + 3B @ 148 for B7's load .X64 @ 140
                    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 140#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [ck 4, ck 5] 0))) ∗
                        ptsToU8 (ab 0 + 142#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 6))) ∗
                        ptsToU64 (ab 0 + 143#64) .full (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0) =
                      ptsToU64 (ab 0 + 140#64) .full (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0) ∗
                        ptsTo (ab 0 + 148#64) .full [ck 12, ck 13, ck 14] by
                      rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [ck 4, ck 5] 0)) = word16OfBytesLE [ck 4, ck 5] 0 by bv_omega,
                        show BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 6)) = ck 6 by bv_omega]
                      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                        ptsTo_reslice_ck11 (ab 0 + 140#64) (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10) (ck 11) (ck 12) (ck 13) (ck 14)]
                    ir_steps
                    have hver_eff : (if ConditionHolds .EQ (AtomSep.subPState sd.sessionVersion 0#32) = true
                        then 2#32 else sd.sessionVersion) = protoSessionVersion sd := by
                      rw [AtomSep.conditionHolds_EQ_subPState]; dsimp only [protoSessionVersion]
                      by_cases hv0 : sd.sessionVersion = 0#32 <;> simp [hv0]
                    rw [hver_eff, show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
                    ir_branch_bv hver_ok
                    · -- protoSessionVersion sd ≤ 255 → B16!
                      ir_sep_apply (pack_empty_vec_u8 m.Block (statePtr + 0x78#64) hpqHdr24)
                      ir_sep_rw [← ptsTo_split_ck bufCk (ck 0) (ck 1) (ck 2) (ck 3) (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10)
                        (ck 11) (ck 12) (ck 13) (ck 14) (ck 15) (ck 16) (ck 17) (ck 18) (ck 19) (ck 20) (ck 21) (ck 22) (ck 23) (ck 24) (ck 25) (ck 26) (ck 27) (ck 28) (ck 29) (ck 30) (ck 31)]
                      ir_sep_rw [← ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                        (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                      rw [← list_ofFn_32, ← list_ofFn_32, ← hck_key_eq, ← hsk_eq]
                      ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk; ir_sep_apply hclose_sc_some
                      ir_sep_apply (session_otr_close m.Block statePtr sd [] hsd344)
                      have hver_lt : (protoSessionVersion sd).toNat < 256 := by
                        simp only [decide_eq_true_eq] at hver_ok
                        have : (0xff#32 : BitVec 32).toNat = 255 := rfl; omega
                      have hver_nle : ¬ 256 ≤ (protoSessionVersion sd).toNat := by omega
                      -- Reclaim ab 0 + 140..151 → [40, 16] for PublicKey::try_from
                      ir_alloca_reclaim (ab 0 + 140#64), 56, [8, 3, 45]
                      ir_alloca_split (ab 0 + 140#64), [40, 16]
                      -- Open statePtr to borrow localIdentityPublic (and extract hrem63)
                      ir_open_inv (session_otr_open m.Block statePtr { sd with pqRatchetState := [] }) as [_]
                      dsimp only [OtrSessRest]
                      ir_open_inv (rustVecU8Own_len_lt m.Block (statePtr + 0x18#64) .full sd.remoteIdentityPublic) as [hrem63]
                      ir_sep_rw [rustVecU8Own_full_eq m.Block statePtr sd.localIdentityPublic]
                      ir_exists locCap; ir_exists locBuf
                      ir_pure_left ⟨hlocHdr24, hlocLe, hloc63, hlocNe, hlocBnd⟩
                      obtain ⟨hloc_eq, hloc_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hlocLe hlocBnd
                      simp only [↓reduceIte] at hloc_eq
                      ir_sep_rw [hloc_eq]
                      ir_enter; ir_steps
                      refine wpOps_call_deser (m := m) (statePtr := statePtr) (sd := sd) 3 (.inr rfl)
                        0 11 10 (ab 0 + 140#64) locBuf .full sd.localIdentityPublic rfl rfl rfl
                        ⟨by omega, ab0_off_bound hab (by omega), hloc_bnd⟩
                        (by sep_frame; exact Entails.rfl) ?_
                      -- Re-close localIdentityPublic into SessionStructureOwn
                      have hclose_loc : (ptsToU64 statePtr .full (BitVec.ofNat 64 locCap) ∗
                          ptsToU64 (statePtr + 8#64) .full locBuf ∗
                          ptsToU64 (statePtr + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
                          ptsTo locBuf .full sd.localIdentityPublic ∗
                          (if locCap = 0 then emp
                           else ptsToUninit (locBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
                             (locCap - sd.localIdentityPublic.length) ∗ m.Block locBuf locCap)) ⊢
                          RustVecU8Own m.Block statePtr .full sd.localIdentityPublic := by
                        dsimp only [RustVecU8Own]
                        refine Entails.trans ?_ (sepExists_intro _ locCap)
                        refine Entails.trans ?_ (sepExists_intro _ locBuf)
                        simp only [↓reduceIte]
                        rw [pure_eq_emp ⟨hlocHdr24, hlocLe, hloc63, hlocNe, hlocBnd⟩, emp_sepConj, hloc_eq]; sep_perm
                      ir_sep_apply hclose_loc
                      have hclose_rest : (RustVecU8Own m.Block statePtr .full sd.localIdentityPublic ∗
                          RustVecU8Own m.Block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
                          RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
                          VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗
                          RustVecU8Own m.Block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
                          OptPendingPreKeyOwn m.Block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
                          OptPendingKyberOwn m.Block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
                          ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗
                          ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
                          ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId) ⊢
                          OtrSessRest m.Block statePtr { sd with pqRatchetState := [] } := by
                        dsimp only [OtrSessRest]; sep_perm
                      ir_sep_apply hclose_rest
                      ir_sep_apply (session_otr_close m.Block statePtr { sd with pqRatchetState := [] } [] hsd344)
                      -- Case split on decodeIdentityKey sd.localIdentityPublic (= PublicKey.deserialize)
                      rcases deser_cases sd.localIdentityPublic with ⟨locPk, hloc_des⟩ | hloc_des | ⟨t, hloc_des⟩ | ⟨n, hloc_des⟩
                      · -- `.ok locPk` → B20 → remote_identity_key → B24 → B25/B36
                        rw [hloc_des]
                        dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
                        ir_exists pad7_loc; ir_pure_left ⟨_, hpad7_loc⟩; ir_pure_left _
                        rcases list_eq_ofFn_32 locPk.bytes.toList_length with ⟨lk, hloc_pk_eq⟩
                        rw [hloc_pk_eq, list_ofFn_32]
                        ir_sep_rw [show ptsTo (ab 0 + 140#64 + 1#64) .full [lk 0, lk 1, lk 2, lk 3, lk 4, lk 5, lk 6, lk 7,
                            lk 8, lk 9, lk 10, lk 11, lk 12, lk 13, lk 14, lk 15, lk 16, lk 17, lk 18, lk 19, lk 20, lk 21, lk 22, lk 23,
                            lk 24, lk 25, lk 26, lk 27, lk 28, lk 29, lk 30, lk 31] =
                          ptsToU32 (ab 0 + 141#64) .full (word32OfBytesLE [lk 0, lk 1, lk 2, lk 3] 0) ∗
                            AtomSep.ptsToU16 (ab 0 + 145#64) .full (word16OfBytesLE [lk 4, lk 5] 0) ∗
                            ptsToU8 (ab 0 + 147#64) .full (lk 6) ∗
                            ptsToU8 (ab 0 + 148#64) .full (lk 7) ∗
                            ptsToU8 (ab 0 + 149#64) .full (lk 8) ∗
                            ptsToU32 (ab 0 + 150#64) .full (word32OfBytesLE [lk 9, lk 10, lk 11, lk 12] 0) ∗
                            AtomSep.ptsToU16 (ab 0 + 154#64) .full (word16OfBytesLE [lk 13, lk 14] 0) ∗
                            ptsToU64 (ab 0 + 156#64) .full (word64OfBytesLE [lk 15, lk 16, lk 17, lk 18, lk 19, lk 20, lk 21, lk 22] 0) ∗
                            ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [lk 23, lk 24, lk 25, lk 26, lk 27, lk 28, lk 29, lk 30] 0) ∗
                            ptsToU8 (ab 0 + 172#64) .full (lk 31) by
                          rw [show ab 0 + 140#64 + 1#64 = ab 0 + 141#64 by bv_omega, ptsTo_split_loc]
                          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
                        ir_steps
                        ir_branch_bv hloc_ok
                        · -- B20: read localIk, call remote_identity_key
                          ir_enter; ir_steps
                          ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 4, 2, 1, 1, 1, 4, 2, 8, 8, 1, 7, 16]
                          have hrem63' : (otrSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63 := by
                            rw [hafter]; exact hrem63
                          refine wpOps_call_remoteIk (m := m) (statePtr := statePtr) (sd := sd)
                            0 40 (ab 0 + 140#64) rfl rfl
                            ⟨ab0_140_align8 hab, ab0_off_bound hab (by omega), hrem63'⟩
                            (by rw [hafter]; sep_frame; exact Entails.rfl) ?_
                          have hloc_ok_dec : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩ := by
                            simp [decodeIdentityKey, hloc_des]; rfl
                          have hrem_iff : (if (otrSessionAfter sd).remoteIdentityPublic.isEmpty then .ok none
                              else (decodeIdentityKey (otrSessionAfter sd).remoteIdentityPublic).map some) =
                              protoRemoteIkDecode sd.remoteIdentityPublic := by
                            rw [hafter]; rfl
                          rw [hrem_iff]
                          cases hrem_eq : protoRemoteIkDecode sd.remoteIdentityPublic with
                          | error e =>
                            have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by
                              simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
                            dsimp only [RemoteIkExactResultOwn]
                            ir_exists pad7_r; ir_exists tail32_r; ir_pure_left ⟨_, hpad7_r, htail32_r⟩
                            ir_steps
                            ir_branch_bv hrem_ne
                            · exfalso; simp at hrem_ne
                            · ir_enter
                              ir_alloca_split sretPtr, [16, 16, 24, 144]
                              ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
                              rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
                              ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
                              ir_alloca_reclaim (ab 0 + 36#64), 160,
                                [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 1, 7, 8, 8, 32]
                              let pl40 := (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++
                                leBytes64 27#64) ++ pad24
                              have hjoin : (ptsToU64 (sretPtr + 0x10#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
                                  ptsToU64 (sretPtr + 0x10#64 + 8#64) .full 27#64 ∗
                                  ptsTo (sretPtr + 32#64) .full pad24) ⊢
                                  ptsTo (sretPtr + 0x10#64) .full pl40 := by
                                dsimp only [pl40, ptsToU64]
                                rw [ptsTo_append (by simp [hpad24]), ptsTo_append (by simp)]
                                simp only [List.length_append, len_le64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                              ir_sep_apply hjoin
                              exact IRReaches.conseq (by rw [hafter]; sep_perm)
                                (otr_err_33 m ab sretPtr statePtr pqBuf sd .missingRemoteIdentity
                                  pqCap physAvail slotsAvail physNeed slotsNeed stackNeed
                                  hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter pl40 (by simp [pl40, hpad24]))
                          | ok optRem =>
                            cases optRem with
                            | none =>
                              have hextr : otrExtract sd = .error (.invalidSessionStructure .missingRemoteIdentity) := by
                                simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
                              dsimp only [RemoteIkExactResultOwn]
                              ir_exists pad54; ir_pure_left ⟨_, hpad54⟩
                              ir_steps
                              ir_branch_bv hrem_ne
                              · -- B24 → B36 → B33
                                ir_alloca_reclaim (ab 0 + 108#64), 2, [1, 1]
                                rw [ptsTo_take_drop (ab 0 + 140#64 + 2#64) .full pad54 32 (by omega) (by omega)]
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                rcases list_eq_ofFn_32 (show (pad54.take 32).length = 32 by simp [hpad54]) with ⟨pf, hp32⟩
                                rw [hp32, list_ofFn_32]
                                ir_sep_rw [show ptsTo (ab 0 + 142#64) .full [pf 0, pf 1, pf 2, pf 3, pf 4, pf 5, pf 6, pf 7,
                                    pf 8, pf 9, pf 10, pf 11, pf 12, pf 13, pf 14, pf 15, pf 16, pf 17, pf 18, pf 19, pf 20, pf 21, pf 22, pf 23,
                                    pf 24, pf 25, pf 26, pf 27, pf 28, pf 29, pf 30, pf 31] =
                                  ptsToU32 (ab 0 + 142#64) .full (word32OfBytesLE [pf 0, pf 1, pf 2, pf 3] 0) ∗
                                    AtomSep.ptsToU16 (ab 0 + 146#64) .full (word16OfBytesLE [pf 4, pf 5] 0) ∗
                                    ptsToU64 (ab 0 + 148#64) .full (word64OfBytesLE [pf 6, pf 7, pf 8, pf 9, pf 10, pf 11, pf 12, pf 13] 0) ∗
                                    ptsToU64 (ab 0 + 156#64) .full (word64OfBytesLE [pf 14, pf 15, pf 16, pf 17, pf 18, pf 19, pf 20, pf 21] 0) ∗
                                    ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [pf 22, pf 23, pf 24, pf 25, pf 26, pf 27, pf 28, pf 29] 0) ∗
                                    AtomSep.ptsToU16 (ab 0 + 172#64) .full (word16OfBytesLE [pf 30, pf 31] 0) by
                                  rw [ptsTo_split_rem]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
                                ir_enter; ir_steps
                                ir_alloca_reclaim (ab 0 + 140#64), 16, [1, 1, 4, 2, 8]
                                ir_steps
                                ir_branch_bv hbit0
                                · -- B36: reslice 148..174 into [4, 2, 8, 8, 4] for B36's loads
                                  have hreslice := ptsTo_reslice_b36 (ab 0 + 148#64)
                                    ((otrCallees m statePtr sd).symAddr 12) (BitVec.zeroExtend 64 0x1b#32)
                                    (word64OfBytesLE [pf 22, pf 23, pf 24, pf 25, pf 26, pf 27, pf 28, pf 29] 0)
                                    (word16OfBytesLE [pf 30, pf 31] 0)
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreslice
                                  rw [show ab 0 + 140#64 + 8#64 = ab 0 + 148#64 by bv_omega]
                                  ir_sep_apply hreslice
                                  ir_exists u0_b36; ir_exists u1_b36; ir_exists u2_b36; ir_exists u3_b36; ir_exists t4_b36
                                  ir_pure_left ht4_b36
                                  ir_enter
                                  ir_alloca_split sretPtr, [16, 4, 2, 8, 8, 18, 144]
                                  ir_materialize_uninit (sretPtr + 38#64), pad18, hpad18
                                  rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
                                  ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
                                  ir_alloca_reclaim (ab 0 + 36#64), 160,
                                    [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 2, 6, 4, 2, 2, 8, 1, 7, 8, 4, 2, 8, 8, 4, 22]
                                  let pl40 := leBytes32 u0_b36 ++ leBytes16 u1_b36 ++
                                    leBytes64 u2_b36 ++ leBytes64 u3_b36 ++ pad18
                                  have hjoin : (ptsToU32 (sretPtr + 0x10#64) .full u0_b36 ∗
                                      AtomSep.ptsToU16 (sretPtr + 0x14#64) .full u1_b36 ∗
                                      ptsToU64 (sretPtr + 0x16#64) .full u2_b36 ∗
                                      ptsToU64 (sretPtr + 0x1e#64) .full u3_b36 ∗
                                      ptsTo (sretPtr + 38#64) .full pad18) ⊢
                                      ptsTo (sretPtr + 0x10#64) .full pl40 := by
                                    dsimp only [pl40, ptsToU64, AtomSep.ptsToU16, ptsToU32]
                                    rw [ptsTo_append (by simp [hpad18]), ptsTo_append (by simp),
                                      ptsTo_append (by simp), ptsTo_append (by simp)]
                                    simp only [List.length_append, len_le64, len_le32, len_le16,
                                      BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                                  rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 u1_b36) = u1_b36 by bv_omega]
                                  ir_sep_apply hjoin
                                  exact IRReaches.conseq (by rw [hafter]; sep_perm)
                                    (otr_err_33 m ab sretPtr statePtr pqBuf sd .missingRemoteIdentity
                                      pqCap physAvail slotsAvail physNeed slotsNeed stackNeed
                                      hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter pl40 (by simp [pl40, hpad18]))
                                · exfalso; simp at hbit0
                              · exfalso; simp at hrem_ne
                            | some remIk =>
                              have hextr : otrExtract sd = .ok ⟨sc.ratchetKey, sc.chainKey, sd.previousCounter,
                                  sd.pqRatchetState, BitVec.ofNat 8 (protoSessionVersion sd).toNat,
                                  ⟨locPk⟩, remIk⟩ := by
                                simp [otrExtract, hsc_dec, hver_nle, hloc_ok_dec, hrem_eq]
                              dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
                              ir_exists pad22; ir_pure_left ⟨_, hpad22⟩; ir_pure_left _
                              rcases list_eq_ofFn_32 remIk.publicKey.bytes.toList_length with ⟨rk, hrem_pk_eq⟩
                              rw [hrem_pk_eq, list_ofFn_32]
                              ir_steps
                              ir_branch_bv hrem_ne
                              · -- B24 → B25 → B26 → B27 → B28 → B12
                                ir_alloca_reclaim (ab 0 + 108#64), 2, [1, 1]
                                ir_sep_rw [show ptsTo (ab 0 + 140#64 + 2#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6, rk 7,
                                    rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14, rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21, rk 22, rk 23,
                                    rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30, rk 31] =
                                  ptsToU32 (ab 0 + 142#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
                                    AtomSep.ptsToU16 (ab 0 + 146#64) .full (word16OfBytesLE [rk 4, rk 5] 0) ∗
                                    ptsToU64 (ab 0 + 148#64) .full (word64OfBytesLE [rk 6, rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13] 0) ∗
                                    ptsToU64 (ab 0 + 156#64) .full (word64OfBytesLE [rk 14, rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21] 0) ∗
                                    ptsToU64 (ab 0 + 164#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
                                    AtomSep.ptsToU16 (ab 0 + 172#64) .full (word16OfBytesLE [rk 30, rk 31] 0) by
                                  rw [show ab 0 + 140#64 + 2#64 = ab 0 + 142#64 by bv_omega, ptsTo_split_rem]
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd]]
                                ir_enter; ir_steps
                                ir_alloca_reclaim (ab 0 + 140#64), 16, [1, 1, 4, 2, 8]
                                ir_steps
                                ir_branch_bv hbit0
                                · exfalso; simp at hbit0
                                · -- B25: dispatch to `otr_b25_ok`!
                                  exact IRReaches.conseq (by sep_perm)
                                    (otr_b25_ok m ab sretPtr statePtr pqBuf sd ch srPk locPk remIk ckData
                                      sr sk lk rk ck pqCap physAvail slotsAvail physNeed slotsNeed stackNeed pad22
                                      hab hsret200 hpqLe hpq63 hpqNe hpqBnd hsk32 hck32
                                      hsr_eq hsk_eq hloc_pk_eq hrem_pk_eq hck_key_eq hpad22 hextr hafter)
                              · exfalso; simp at hrem_ne
                        · exfalso; simp at hloc_ok
                      · -- localIk `.error .noKeyTypeIdentifier` → B17 → B18 → B19 → B32
                        have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error .noKeyTypeIdentifier := by
                          simp [decodeIdentityKey, hloc_des]; rfl
                        have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                          simp [otrExtract, hsc_dec, hver_nle, hloc_err]
                        rw [hloc_des]; dsimp only [CurvePubKeyResultOwn]
                        ir_exists pad7_l; ir_exists tail24_l; ir_pure_left ⟨_, hpad7_l, htail24_l⟩
                        ir_sep_rw [show ptsToU64 (ab 0 + 140#64 + 8#64) .full 0#64 =
                          ptsToU8 (ab 0 + 148#64) .full 0#8 ∗ ptsToU8 (ab 0 + 149#64) .full 0#8 ∗
                            ptsTo (ab 0 + 150#64) .full ((leBytes64 0#64).drop 2) by
                            rw [show ab 0 + 140#64 + 8#64 = ab 0 + 148#64 by bv_omega, ptsTo_split_u64_b8]
                            simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl]
                        ir_steps
                        ir_branch_bv hloc_ok
                        · exfalso; simp at hloc_ok
                        · ir_enter; ir_steps
                          ir_branch_bv hgt
                          · exfalso; simp at hgt
                          · ir_enter
                            ir_branch_bv hne
                            · exfalso; simp at hne
                            · ir_enter
                              ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
                              ir_alloca_reclaim (ab 0 + 36#64), 104,
                                [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
                              ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 6, 24, 16]
                              exact IRReaches.conseq (by sep_perm)
                                (otr_err_32 m ab sretPtr statePtr pqBuf sd .missingSenderChain
                                  pqCap physAvail slotsAvail physNeed slotsNeed stackNeed 7 _ _ _
                                  hab hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter
                                  (by decide) (by omega) (by decide))
                      · -- localIk `.error (.badKeyType t)` → B17 → B18 → B29 → B30 → B32
                        have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyType t) := by
                          simp [decodeIdentityKey, hloc_des]; rfl
                        have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                          simp [otrExtract, hsc_dec, hver_nle, hloc_err]
                        rw [hloc_des]; dsimp only [CurvePubKeyResultOwn]
                        ir_exists pad7_l; ir_exists tail30_l; ir_pure_left ⟨_, hpad7_l, htail30_l⟩
                        ir_sep_rw [show ptsTo (ab 0 + 140#64 + 8#64) .full [1#8, t] =
                          ptsToU8 (ab 0 + 148#64) .full 1#8 ∗ ptsToU8 (ab 0 + 149#64) .full t by
                            dsimp only [ptsToU8]
                            rw [show ab 0 + 140#64 + 8#64 = ab 0 + 148#64 by bv_omega]
                            change ptsTo (ab 0 + 148#64) .full ([1#8] ++ [t]) = _
                            rw [ptsTo_append (by simp)]
                            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc]; rfl]
                        ir_steps
                        ir_branch_bv hloc_ok
                        · exfalso; simp at hloc_ok
                        · ir_enter; ir_steps
                          ir_branch_bv hgt
                          · exfalso; simp at hgt
                          · ir_enter
                            ir_branch_bv hne
                            · ir_enter
                              ir_enter
                              ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
                              ir_alloca_reclaim (ab 0 + 36#64), 104,
                                [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
                              ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 30, 16]
                              exact IRReaches.conseq (by sep_perm)
                                (otr_err_32 m ab sretPtr statePtr pqBuf sd .missingSenderChain
                                  pqCap physAvail slotsAvail physNeed slotsNeed stackNeed 8 _ _ _
                                  hab hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter
                                  (by decide) (by omega) (by decide))
                            · exfalso; simp at hne
                      · -- localIk `.error (.badKeyLength n)` → B17 → B22 → B23 → B30 → B32
                        have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error (.badKeyLength n) := by
                          simp [decodeIdentityKey, hloc_des]; rfl
                        have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
                          simp [otrExtract, hsc_dec, hver_nle, hloc_err]
                        rw [hloc_des]; dsimp only [CurvePubKeyResultOwn]
                        ir_exists pad7_l; ir_exists tail16_l; ir_pure_left ⟨_, hpad7_l, htail16_l⟩
                        ir_sep_rw [show ptsToU64 (ab 0 + 140#64 + 8#64) .full 2#64 =
                          ptsToU8 (ab 0 + 148#64) .full 2#8 ∗ ptsToU8 (ab 0 + 149#64) .full 0#8 ∗
                            ptsTo (ab 0 + 150#64) .full ((leBytes64 2#64).drop 2) by
                            rw [show ab 0 + 140#64 + 8#64 = ab 0 + 148#64 by bv_omega, ptsTo_split_u64_b8]
                            simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl]
                        ir_steps
                        ir_branch_bv hloc_ok
                        · exfalso; simp at hloc_ok
                        · ir_enter; ir_steps
                          ir_branch_bv hgt
                          · ir_enter
                            ir_branch_bv hne2
                            · exfalso; simp at hne2
                            · ir_enter; ir_steps
                              ir_enter
                              ir_alloca_reclaim (ab 0), 20, [8, 4, 8]
                              ir_alloca_reclaim (ab 0 + 36#64), 104,
                                [4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7]
                              ir_alloca_reclaim (ab 0 + 140#64), 56, [1, 7, 1, 1, 6, 8, 16, 16]
                              exact IRReaches.conseq (by sep_perm)
                                (otr_err_32 m ab sretPtr statePtr pqBuf sd .missingSenderChain
                                  pqCap physAvail slotsAvail physNeed slotsNeed stackNeed 9 _ _ _
                                  hab hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter
                                  (by decide) (by omega) (by decide))
                          · exfalso; simp at hgt
                    · -- protoSessionVersion sd ≥ 256 → B8 → B34!
                      ir_sep_apply (pack_empty_vec_u8 m.Block (statePtr + 0x78#64) hpqHdr24)
                      ir_sep_rw [← ptsTo_split_ck bufCk (ck 0) (ck 1) (ck 2) (ck 3) (ck 4) (ck 5) (ck 6) (ck 7) (ck 8) (ck 9) (ck 10)
                        (ck 11) (ck 12) (ck 13) (ck 14) (ck 15) (ck 16) (ck 17) (ck 18) (ck 19) (ck 20) (ck 21) (ck 22) (ck 23) (ck 24) (ck 25) (ck 26) (ck 27) (ck 28) (ck 29) (ck 30) (ck 31)]
                      ir_sep_rw [← ptsTo_split_sk bufSk (sk 0) (sk 1) (sk 2) (sk 3) (sk 4) (sk 5) (sk 6) (sk 7) (sk 8) (sk 9) (sk 10)
                        (sk 11) (sk 12) (sk 13) (sk 14) (sk 15) (sk 16) (sk 17) (sk 18) (sk 19) (sk 20) (sk 21) (sk 22) (sk 23) (sk 24) (sk 25) (sk 26) (sk 27) (sk 28) (sk 29) (sk 30) (sk 31)]
                      rw [← list_ofFn_32, ← list_ofFn_32, ← hck_key_eq, ← hsk_eq]
                      ir_sep_apply hclose_ck; rw [← hck_eq]; ir_sep_apply hclose_sk; ir_sep_apply hclose_sc_some
                      ir_sep_apply (session_otr_close m.Block statePtr sd [] hsd344)
                      have hver_ge : 256 ≤ (protoSessionVersion sd).toNat := by
                        simp only [decide_eq_false_iff_not] at hver_ok
                        have : (0xff#32 : BitVec 32).toNat = 255 := rfl; omega
                      have hextr : otrExtract sd = .error (.invalidSessionStructure .versionTooLarge) := by
                        simp [otrExtract, hsc_dec, hver_ge]
                      ir_enter
                      ir_alloca_split sretPtr, [16, 1, 4, 2, 1, 8, 24, 144]
                      ir_materialize_uninit (sretPtr + 32#64), pad24, hpad24
                      rw [← otr_symAddr_8 m statePtr sd]; ir_steps; rw [otr_symAddr_8 m statePtr sd]
                      ir_alloca_reclaim (ab 0), 196,
                        [8, 4, 8, 8, 8, 4, 2, 2, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 4, 4, 8, 1, 1, 6, 4, 2, 2, 8, 1, 7, 8, 3, 45]
                      let sym7 := (otrCallees m statePtr sd).symAddr 7
                      let pl40 := [BitVec.truncate 8 sym7] ++
                        leBytes32 (BitVec.truncate 32 (sym7 >>> 8)) ++
                        leBytes16 (BitVec.truncate 16 (sym7 >>> (40 % 64))) ++
                        [BitVec.truncate 8 (sym7 >>> 56)] ++
                        leBytes64 (BitVec.zeroExtend 64 0x1a#32) ++ pad24
                      have hjoin : (ptsToU8 (sretPtr + 0x10#64) .full (BitVec.truncate 8 sym7) ∗
                          ptsToU32 (sretPtr + 0x11#64) .full (BitVec.truncate 32 (sym7 >>> 8)) ∗
                          AtomSep.ptsToU16 (sretPtr + 0x15#64) .full (BitVec.truncate 16 (sym7 >>> (40 % 64))) ∗
                          ptsToU8 (sretPtr + 0x17#64) .full (BitVec.truncate 8 (sym7 >>> 56)) ∗
                          ptsToU64 (sretPtr + 0x18#64) .full (BitVec.zeroExtend 64 0x1a#32) ∗
                          ptsTo (sretPtr + 32#64) .full pad24) ⊢
                          ptsTo (sretPtr + 0x10#64) .full pl40 := by
                        dsimp only [pl40, ptsToU64, AtomSep.ptsToU16, ptsToU32, ptsToU8]
                        rw [ptsTo_append (by simp [hpad24]), ptsTo_append (by simp),
                          ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
                        simp only [List.length_append, List.length_cons, List.length_nil,
                          len_le64, len_le32, len_le16, BitVec.add_assoc]
                        sep_perm
                      ir_sep_apply hjoin
                      exact IRReaches.conseq (by sep_perm)
                        (otr_err_34 m ab sretPtr statePtr pqBuf sd .versionTooLarge
                          pqCap physAvail slotsAvail physNeed slotsNeed stackNeed
                          hsret200 hpqLe hpq63 hpqNe hpqBnd hextr hafter pl40
                          (by simp [pl40, hpad24]))
          · exfalso; simp at hne_ok
        · -- `PublicKey.deserialize` `.error .noKeyTypeIdentifier` → B2 → B10
          have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
            simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
          have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [otrExtract, hnone_dec]
          have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
          rw [hdes]
          dsimp only [CurvePubKeyResultOwn]
          ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hpad7, htail24⟩
          ir_steps
          ir_branch_bv hne_ok
          · exfalso; simp at hne_ok
          · ir_enter
            ir_sep_apply hclose_sr; ir_sep_apply hclose_sess_orig
            ir_alloca_reclaim (ab 0), 196, [140, 1, 7, 8, 24, 16]
            exact IRReaches.conseq (by sep_perm)
              (otr_err_10 m ab sretPtr statePtr sd .missingSenderChain
                physAvail slotsAvail physNeed slotsNeed stackNeed _ _ hsret200 hextr hafter)
        · -- `PublicKey.deserialize` `.error (.badKeyType t)` → B2 → B10
          have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
            simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
          have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [otrExtract, hnone_dec]
          have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
          rw [hdes]
          dsimp only [CurvePubKeyResultOwn]
          ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hpad7, htail30⟩
          ir_steps
          ir_branch_bv hne_ok
          · exfalso; simp at hne_ok
          · ir_enter
            ir_sep_apply hclose_sr; ir_sep_apply hclose_sess_orig
            ir_alloca_reclaim (ab 0), 196, [140, 1, 7, 2, 30, 16]
            exact IRReaches.conseq (by sep_perm)
              (otr_err_10 m ab sretPtr statePtr sd .missingSenderChain
                physAvail slotsAvail physNeed slotsNeed stackNeed _ _ hsret200 hextr hafter)
        · -- `PublicKey.deserialize` `.error (.badKeyLength n)` → B2 → B10
          have hnone_dec : sd.senderChain.bind protoSenderChainDecode = none := by
            simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes]
          have hextr : otrExtract sd = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [otrExtract, hnone_dec]
          have hafter : otrSessionAfter sd = sd := by simp [otrSessionAfter, hnone_dec]
          rw [hdes]
          dsimp only [CurvePubKeyResultOwn]
          ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hpad7, htail16⟩
          ir_steps
          ir_branch_bv hne_ok
          · exfalso; simp at hne_ok
          · ir_enter
            ir_sep_apply hclose_sr; ir_sep_apply hclose_sess_orig
            ir_alloca_reclaim (ab 0), 196, [140, 1, 7, 8, 8, 16, 16]
            exact IRReaches.conseq (by sep_perm)
              (otr_err_10 m ab sretPtr statePtr sd .missingSenderChain
                physAvail slotsAvail physNeed slotsNeed stackNeed _ _ hsret200 hextr hafter)
  · cases a0 <;> cases a1 <;>
      (simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact False.elim h)

/-- Self-contained `AbiCallOk` for `P118` (`otrFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
theorem otr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr otrFromSessionStateAtom.id) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (otrSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P118` (`otrFromSessionStateSym`, `hpl.sym_02`). -/
theorem otr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  exact otr_from_session_state_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `otrFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
theorem otr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨
      ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (otrSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : otrFromPhysNeed ≤ physNeed := by omega)
    (hslots : otrFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : otrFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter
        sretPtr statePtr sd physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr otrFromSessionStateSym = _ from hpl.sym_02]
  have hrem_eq : (otrSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet4.otr_session_after_eq sd with h | h <;> rw [h]
  refine otr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret rb cap hsp hcap => ?_) hlog_align hlog_bnd hphys hslots hstack
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hRemoteIkSpec remSret rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    rw [hrem_eq]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
      exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map]
        dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
      · simp only [↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
        exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.TripleRatchet9
