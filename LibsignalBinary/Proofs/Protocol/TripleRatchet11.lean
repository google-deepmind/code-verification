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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import GeneratedLean.VDec.TripleRatchetFromSessDecomp

/-!
# `TripleRatchet::from_session_state` VDec Proof (`Protocol.TripleRatchet11`, `P117`)

Verifies `P117` (`TripleRatchet::from_session_state`, `hpl.sym_38`) directly on its decompiled
`LowIR` (`GeneratedLean.VDec.TripleRatchetFromSessDecomp`) via `ProofLib.VDec`, exposing
`tr_from_session_state_of_exact_remote_ik_atom_ok`, `tr_from_session_state_atom_ok`,
`tr_from_session_state_sym_ok`, and `tr_from_session_state_of_remote_ik_spec_sym_ok`, and
re-exporting the pure models, soundness lemmas, and canonical `AbiSpec` from `TripleRatchet10a`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11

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
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  PublicKey SenderChain ReceiverChain RatchetState TripleRatchet
  InvalidSessionReason SignalProtocolError
)
open VerifiedLibraries.Common (clampScalarBytes)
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
  ProtoChainData ProtoChainKeyData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OptSenderChainAt RatchetStateOwn
  TripleRatchetOwn TripleRatchetResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey RemoteIkResultOwn sessionStateRemoteIkSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec public_key_deserialize_sym_ok public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecChainSpec drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ptsToU64_pair_eq ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateRemoteIkSym le16_w16 le32_w32 le64_w64
  dropGlueSpeCopySpec drop_glue_spe_copy_le27_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trFromSessionStateAtom trFromSessionStateSym
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  protoSenderChainDecode protoChainKeyDecode protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec
  cst16_off120_le128 keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoReceiverChainDecode? ProtoReceiverChainsWf map_ofReceiverChain_filterMap
  protoOptSenderChainDecode trMaxForwardJumps trExtract trSessionAfter
  trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec
  cst16_off3a0_ptsTo pack_tr_err20 pack_empty_vec_u8 pack_empty_vec_chain
)
open LibsignalBinary.Generated.Protocol (
  cst16_off120Atom cst16_off3a0AtomId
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
open GeneratedLean.VDec.TripleRatchetFromSessDecomp (
  tripleRatchetFromSessMachCFG tripleRatchetFromSessHints
  tripleRatchetFromSessIR tripleRatchetFromSess_decompiled
  tripleRatchetFromSess_all64
)

-- Re-export `TripleRatchet10a` pure models, soundness lemmas, budgets, & canonical `AbiSpec`
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoMessageKeyDecode? protoMessageKeyDecode_ofGenerator
  protoReceiverChainDecode? protoReceiverChainDecode_ofReceiverChain
  filterMap_protoReceiverChainDecode_ofReceiverChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  ProtoReceiverChainsWf map_ofReceiverChain_filterMap protoReceiverChainsWf_ofSession
  protoOptSenderChainDecode protoOptSenderChainDecode_ofSenderChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trMaxForwardJumps trExtract trSessionAfter tr_session_after_eq
  trExtract_ofSession
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trSessionAfter_ofSession trExtract_maxForwardJumps trExtract_chainsOk
  trFromPhysNeed trFromSlotsNeed
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trFromStackNeed trFromSessionStateSpec
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
)

@[simp] theorem protoReceiverChainsWf_nil : ProtoReceiverChainsWf [] :=
  ⟨[], rfl⟩

@[simp] theorem protoReceiverChainsWf_map_ofReceiverChain (rcs : List ReceiverChain) :
    ProtoReceiverChainsWf (rcs.map .ofReceiverChain) :=
  ⟨rcs, rfl⟩

/-! ## 1. `CalleeEnv`, `wpOps` Call Wrappers, & Byte-Slicing Helpers -/

private def VecProtoChainHeap (block : BitVec 64 → Nat → SepProp)
    (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData) : SepProp :=
  ⌜chs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
    rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧ rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
  (if rcCap = 0 then emp
   else ProtoChainSliceOwn block rcBuf .full chs ∗
     ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
     block rcBuf (104 * rcCap))

private theorem vecProtoChainOwn_of_words (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (hdrPtr + 8#64) .full rcBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  dsimp only [VecProtoChainOwn, VecProtoChainHeap]
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  refine Entails.trans (by sep_perm)
    (AtomSep.pure_sepConj_elim_left
      (φ := chs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
        rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧ rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) fun hp => ?_)
  rw [pure_eq_emp
    (P := hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧
      104 * rcCap < 2 ^ 63 ∧ rcBuf ≠ 0#64 ∧ rcBuf.toNat % 8 = 0 ∧ rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    ⟨hhdr, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩, emp_sepConj]
  sep_perm

private theorem vecProtoChainOwn_of_bytes (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 chs.length)) ∗
      VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  have h1 := ptsTo_append (addr := hdrPtr) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf)
    (bs2 := leBytes64 (BitVec.ofNat 64 chs.length)) (by simp)
  have h2 := ptsTo_append (addr := hdrPtr) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 rcCap)) (bs2 := leBytes64 rcBuf) (by simp)
  rw [show (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf).length = 16 by simp] at h1
  rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 by simp] at h2
  rw [h1, h2]; exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
    (vecProtoChainOwn_of_words block hdrPtr rcCap rcBuf chs hhdr)

private def trCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) : CalleeEnv :=
  calleeEnvOfList pl tripleRatchetFromSessMachCFG.symSigs [
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => ∃ remSret,
      s = abiCallSpecSret 1 0
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176),
    fun s => ∃ sretPtr slicePtr dqSlice bs,
      s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ sretPtr slicePtr dqSlice bs,
      s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ hdrPtr chs pa sa,
      s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ selfPtr tag payload40,
      s = abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev trTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp :=
  abiCallPostSret
    ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession pa sa pn sln sn).frame
      (ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes))
    [.i64 sretPtr, .i64 statePtr, .i64 selfSessWord, .i64 x2, .i64 x3, .i64 x4] 0

private abbrev trPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) : List VDec.IR.Val → SepProp := fun rv =>
  trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn rv ∗
  allocasUninit ab tripleRatchetFromSessIR.allocas 0

private theorem tr_symAddr_8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (statePtr : BitVec 64) (sd : ProtoSessionData) :
    (trCallees m statePtr sd).symAddr 8 = pl.atomAddr cst16_off3a0AtomId := by
  simp [trCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, tripleRatchetFromSessMachCFG]

private theorem tr_allocas_uninit_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab tripleRatchetFromSessIR.allocas 0 = ptsToUninit (ab 0) 388 := by
  simp [allocasUninit, tripleRatchetFromSessIR, sepConj_emp]

private theorem tr_ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab) :
    (ab 0).toNat + 388 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 388 rfl).2 (by decide)

private theorem tr_ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 388) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h388 := tr_ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

private theorem tr_ab0_324_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab) :
    (ab 0 + 324#64).toNat % 8 = 0 := by
  have hmod16 : (ab 0).toNat % 16 = 12 := hab.toMod16Ok.mod16 (i := 0) (off := 12) rfl
  have h388 := tr_ab0_bound hab
  have hlt : (ab 0).toNat + 324 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, show (324#64 : BitVec 64).toNat = 324 from rfl, Nat.mod_eq_of_lt hlt]
  omega

private theorem sessionStructureOwn_remIk_len_lt {block : BitVec 64 → Nat → SepProp}
    {statePtr : BitVec 64} {sd : ProtoSessionData} :
    SessionStructureOwn block statePtr .full sd ⊢
      ⌜sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗ SessionStructureOwn block statePtr .full sd := by
  have hvec : RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ⊢
      ⌜sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
        RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic := by
    dsimp only [RustVecU8Own]
    refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun buf =>
      AtomSep.pure_sepConj_elim_left fun hp => ?_
    rw [pure_eq_emp (show sd.remoteIdentityPublic.length < 2 ^ 63 by omega), emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    rw [pure_eq_emp hp, emp_sepConj]; exact Entails.rfl
  dsimp only [SessionStructureOwn]
  refine AtomSep.pure_sepConj_elim_left fun h344 => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hvec)) ?_
  refine Entails.trans (by sep_perm)
    (AtomSep.pure_sepConj_elim_left (φ := sd.remoteIdentityPublic.length < 2 ^ 63) fun hlt => ?_)
  rw [pure_eq_emp hlt, pure_eq_emp h344, emp_sepConj, emp_sepConj]; sep_perm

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
    (hnext : VDec.IR.wpOps (trCallees m statePtr sd) ab rest env (m.Heap pa sa ∗ R) k) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab (.call 0 [a0, a1, a2] 0 :: rest) env P k := by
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

private theorem wpOps_call_drop_vc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (a0 : Nat) (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa : Nat)
    (ha0 : VDec.IR.envGet env a0 = .i64 hdrPtr)
    (hpull : P ⊢ VecProtoChainOwn m.Block hdrPtr .full chs ∗ m.Heap pa sa ∗ R)
    (hnext : VDec.IR.wpOps (trCallees m statePtr sd) ab rest env
      (ptsToUninit hdrPtr 24 ∗ m.Heap pa sa ∗ R) k) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab (.call 4 [a0] 0 :: rest) env P k := by
  refine VDec.IR.wpOps_call0
    (spec := abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed))
    ⟨hdrPtr, chs, pa, sa, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 hdrPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPre_1]; dsimp only [dropGlueVecChainSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp rfl, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 hdrPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPost_0]; dsimp only [dropGlueVecChainSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem wpOps_call_drop_spe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (a0 : Nat) (selfPtr : BitVec 64) (tag : Nat) (payload40 : List (BitVec 8))
    (ha0 : VDec.IR.envGet env a0 = .i64 selfPtr)
    (hpure : selfPtr.toNat + 48 ≤ 2 ^ 64 ∧ tag ≤ 27 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40)
    (hpull : P ⊢ ptsToU64 selfPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (selfPtr + 8#64) .full payload40 ∗ R)
    (hnext : ∀ r : BitVec 64,
      VDec.IR.wpOps (trCallees m statePtr sd) ab rest (.i64 r :: env)
        (ptsToUninit selfPtr 48 ∗ R) k) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab (.call 5 [a0] 1 :: rest) env P k := by
  refine VDec.IR.wpOps_call1
    (spec := abiCallSpec 1 1 (dropGlueSpeCopySpec selfPtr tag payload40))
    ⟨selfPtr, tag, payload40, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 selfPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPre_1]; dsimp only [dropGlueSpeCopySpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, hpure⟩, emp_sepConj]; sep_perm)
    fun r0 => by
      have hargs : VDec.IR.envGetList env [a0] = [.i64 selfPtr] := by simp [VDec.IR.envGetList, ha0]
      dsimp only [abiCallSpec]; rw [hargs, VDec.Lift.abiCallPost_1]; dsimp only [dropGlueSpeCopySpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) (hnext r0)

private theorem wpOps_call_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (symId : Nat) (hsym : symId = 2 ∨ symId = 3)
    (a0 a1 a2 : Nat) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (ha0 : VDec.IR.envGet env a0 = .i64 sretPtr)
    (ha1 : VDec.IR.envGet env a1 = .i64 slicePtr)
    (ha2 : VDec.IR.envGet env a2 = .i64 (BitVec.ofNat 64 bs.length))
    (hpure : bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs ∗ R)
    (hnext : VDec.IR.wpOps (trCallees m statePtr sd) ab rest env
      (CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs) ∗
       ptsTo slicePtr dqSlice bs ∗ R) k) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab (.call symId [a0, a1, a2] 0 :: rest) env P k := by
  have hcall : (trCallees m statePtr sd).hasCall symId
      (abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) := by
    rcases hsym with rfl | rfl <;> exact ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
  refine VDec.IR.wpOps_call0 hcall
    (by
      have hargs : VDec.IR.envGetList env [a0, a1, a2] =
          [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPreSret_2]
      dsimp only [publicKeyDeserializeSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, rfl, rfl, hpure⟩, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [a0, a1, a2] =
          [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] := by
        simp [VDec.IR.envGetList, ha0, ha1, ha2]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPostSret_0]
      dsimp only [publicKeyDeserializeSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem wpOps_call_remik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {statePtr : BitVec 64} {sd : ProtoSessionData}
    {ab : AllocaId → BitVec 64} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (a0 a1 : Nat) (remSret : BitVec 64)
    (ha0 : VDec.IR.envGet env a0 = .i64 remSret)
    (ha1 : VDec.IR.envGet env a1 = .i64 statePtr)
    (hpure : remSret.toNat % 8 = 0 ∧ remSret.toNat + 56 ≤ 2 ^ 64 ∧
      (trSessionAfter sd).remoteIdentityPublic.length < 2 ^ 63)
    (hpull : P ⊢ ptsToUninit remSret 56 ∗
      SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ R)
    (hnext : VDec.IR.wpOps (trCallees m statePtr sd) ab rest env
      (RemoteIkExactResultOwn pl remSret .full
        (protoRemoteIkDecode (trSessionAfter sd).remoteIdentityPublic) ∗
       SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ R) k) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab (.call 1 [a0, a1] 0 :: rest) env P k := by
  refine VDec.IR.wpOps_call0
    (spec := abiCallSpecSret 1 0
      (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    ⟨remSret, rfl⟩
    (by
      have hargs : VDec.IR.envGetList env [a0, a1] = [.i64 remSret, .i64 statePtr] := by
        simp [VDec.IR.envGetList, ha0, ha1]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPreSret_1]
      dsimp only [sessionStateRemoteIkExactSpec]
      refine Entails.trans hpull ?_; rw [pure_eq_emp ⟨rfl, rfl, hpure⟩, emp_sepConj]; sep_perm)
    (by
      have hargs : VDec.IR.envGetList env [a0, a1] = [.i64 remSret, .i64 statePtr] := by
        simp [VDec.IR.envGetList, ha0, ha1]
      dsimp only [abiCallSpecSret]; rw [hargs, VDec.Lift.abiCallPostSret_0]
      dsimp only [sessionStateRemoteIkExactSpec]
      exact VDec.IR.wpOps.conseq (by sep_perm) hnext)

/-! ### Pure Byte-Splitting & Packing Helpers -/

private theorem len_le64 (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]
private theorem len_le32 (w : BitVec 32) : (leBytes32 w).length = 4 := by simp [leBytes32]
private theorem len_le16 (w : BitVec 16) : (leBytes16 w).length = 2 := by simp [leBytes16]
private theorem len_le128 (w : BitVec 128) : (leBytes128 w).length = 16 := by simp [leBytes128]

private theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

local macro "close_uninit_split" : tactic => `(tactic| (
  simp only [← sepConj_assoc]
  repeat' (rw [uninit_join_eq (by bv_omega) (by omega)]; try simp only [Nat.reduceAdd])))

local macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (
      subst h; clear hi
      repeat (first
        | rw [BitVec.getLsbD_append]
        | simp [-BitVec.getLsbD_eq_getElem,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth]))))

private theorem bv16_eq_of_le (a b : BitVec 16) (h : leBytes16 a = leBytes16 b) : a = b := by
  have := congrArg (fun xs => word16OfBytesLE xs 0) h
  simpa [AtomSep.Pure.word16OfBytesLE_leBytes16] using this

private theorem bv32_eq_of_le (a b : BitVec 32) (h : leBytes32 a = leBytes32 b) : a = b := by
  have := congrArg (fun xs => word32OfBytesLE xs 0) h
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using this

private theorem bv64_eq_of_le (a b : BitVec 64) (h : leBytes64 a = leBytes64 b) : a = b := by
  have := congrArg (fun xs => word64OfBytesLE xs 0) h
  simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using this

private theorem ptsToU64_split_u32 (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      (ptsToU32 p dq (BitVec.truncate 32 w) ∗
       ptsToU32 (p + 4#64) dq (BitVec.truncate 32 (w >>> 32))) := by
  have hle : leBytes64 w = leBytes32 (BitVec.truncate 32 w) ++ leBytes32 (BitVec.truncate 32 (w >>> 32)) := by
    dsimp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
          (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))
  dsimp only [ptsToU64, ptsToU32]; rw [hle, ptsTo_append (by simp [leBytes32]), len_le32]

private theorem ptsToU128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    AtomSep.ptsToU128 p dq v =
      (ptsToU64 p dq (BitVec.extractLsb' 0 64 v) ∗
       ptsToU64 (p + 8#64) dq (BitVec.extractLsb' 64 64 v)) := by
  dsimp only [AtomSep.ptsToU128, leBytes128, ptsToU64]; rw [ptsTo_append (by simp [leBytes64]), len_le64]

private theorem extractLsb_lo64 (hi lo : BitVec 64) : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]; simp [hi']

private theorem extractLsb_hi64 (hi lo : BitVec 64) : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]; simp [show ¬(64 + i < 64) by omega]

private theorem ptsTo_cons_eq (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  simpa [ptsToU8] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp; omega)

private theorem ptsTo_split_n (p : BitVec 64) (dq : Dfrac) (n : Nat) (bs : List (BitVec 8))
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have h2 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n) (by simp; omega)
  rw [List.length_take, Nat.min_eq_left hn] at h2
  conv_lhs => rw [← List.take_append_drop n bs]
  exact h2

private theorem ptsTo_eq_u128 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h16 : bs.length = 16) :
    ptsTo p dq bs = AtomSep.ptsToU128 p dq (word128OfBytesLE bs 0) := by
  dsimp only [AtomSep.ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_split_11q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h176 : bs.length = 176) :
    ptsTo p dq bs =
      (AtomSep.ptsToU128 p dq (word128OfBytesLE (bs.take 16) 0) ∗
       AtomSep.ptsToU128 (p + 16#64) dq (word128OfBytesLE ((bs.drop 16).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 32#64) dq (word128OfBytesLE ((bs.drop 32).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 48#64) dq (word128OfBytesLE ((bs.drop 48).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 64#64) dq (word128OfBytesLE ((bs.drop 64).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 80#64) dq (word128OfBytesLE ((bs.drop 80).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 96#64) dq (word128OfBytesLE ((bs.drop 96).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 112#64) dq (word128OfBytesLE ((bs.drop 112).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 128#64) dq (word128OfBytesLE ((bs.drop 128).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 144#64) dq (word128OfBytesLE ((bs.drop 144).take 16) 0) ∗
       AtomSep.ptsToU128 (p + 160#64) dq (word128OfBytesLE (bs.drop 160) 0)) := by
  have step : ∀ (q : BitVec 64) (xs : List (BitVec 8)) (k : Nat), xs.length = 16 + k → k ≤ 160 →
      ptsTo q dq xs = (AtomSep.ptsToU128 q dq (word128OfBytesLE (xs.take 16) 0) ∗
        ptsTo (q + 16#64) dq (xs.drop 16)) := fun q xs k hx hk => by
    rw [ptsTo_split_n q dq 16 xs (by omega) (by omega), ptsTo_eq_u128 q dq (xs.take 16) (by simp [hx])]
  rw [step p bs 160 h176 (by omega), step _ _ 144 (by simp [h176]) (by omega),
    step _ _ 128 (by simp [h176]) (by omega), step _ _ 112 (by simp [h176]) (by omega),
    step _ _ 96 (by simp [h176]) (by omega), step _ _ 80 (by simp [h176]) (by omega),
    step _ _ 64 (by simp [h176]) (by omega), step _ _ 48 (by simp [h176]) (by omega),
    step _ _ 32 (by simp [h176]) (by omega), step _ _ 16 (by simp [h176]) (by omega),
    ptsTo_eq_u128 _ dq _ (by simp [h176])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem list_eq_ofFn_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ f : Fin 32 → BitVec 8, bs = List.ofFn f :=
  ⟨fun i => bs[i.val]'(by omega), List.ext_getElem (by simp [h]) (fun _ _ _ => by rw [List.getElem_ofFn])⟩

private theorem list_ofFn_32 (f : Fin 32 → BitVec 8) :
    List.ofFn f =
      [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
       f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31] := rfl

private theorem ptsTo_split_7b_lo (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6] =
      (ptsToU32 p dq (word32OfBytesLE [b0, b1, b2, b3] 0) ∗ ptsTo (p + 4#64) dq [b4, b5, b6]) := by
  simpa [ptsToU32, le32_w32] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)

private theorem ptsTo_split_7b_hi (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6] =
      (ptsTo p dq [b0, b1, b2] ∗ ptsToU32 (p + 3#64) dq (word32OfBytesLE [b3, b4, b5, b6] 0)) := by
  simpa [ptsToU32, le32_w32] using ptsTo_append (addr := p) (dq := dq) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)

private theorem ptsTo_split_7b_uninit_lo (p : BitVec 64) :
    ptsToUninit p 7 = (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 3) := by
  rw [← ptsToUninit_add (by decide)]

private theorem ptsTo_join_step {p : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = n) (hb : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo (p + BitVec.ofNat 64 n) dq b) = ptsTo p dq (a ++ b) := by
  subst ha; exact (ptsTo_append (addr := p) (dq := dq) (bs1 := a) (bs2 := b) hb).symm

private theorem ptsTo_join_off {p o1 o2 : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (ho : o1 + BitVec.ofNat 64 a.length = o2) (hb : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo (p + o1) dq a ∗ ptsTo (p + o2) dq b) = ptsTo (p + o1) dq (a ++ b) := by
  have h : p + o2 = (p + o1) + BitVec.ofNat 64 a.length := by rw [← ho, BitVec.add_assoc]
  rw [h]; exact (ptsTo_append (addr := p + o1) (dq := dq) (bs1 := a) (bs2 := b) hb).symm

local macro "close_pts_split" : tactic => `(tactic| (
  rw [list_ofFn_32]
  dsimp only [ptsToU32, AtomSep.ptsToU16, ptsToU8, ptsToU64]
  try simp only [le32_w32, le16_w16, le64_w64]
  simp only [← sepConj_assoc]
  repeat' (rw [ptsTo_join_step (by simp) (by simp)]; simp only [List.cons_append, List.nil_append, BitVec.add_assoc, BitVec.reduceAdd])
  try rfl))

private theorem ptsTo_split_rk (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsTo p dq [f 0, f 1, f 2, f 3, f 4, f 5, f 6] ∗
       ptsToU64 (p + 7#64) dq (word64OfBytesLE [f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14] 0) ∗
       ptsToU64 (p + 15#64) dq (word64OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22] 0) ∗
       ptsToU64 (p + 23#64) dq (word64OfBytesLE [f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

private theorem ptsTo_split_loc_in (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       AtomSep.ptsToU16 (p + 4#64) dq (word16OfBytesLE [f 4, f 5] 0) ∗
       ptsToU8 (p + 6#64) dq (f 6) ∗ ptsToU8 (p + 7#64) dq (f 7) ∗ ptsToU8 (p + 8#64) dq (f 8) ∗
       ptsToU32 (p + 9#64) dq (word32OfBytesLE [f 9, f 10, f 11, f 12] 0) ∗
       AtomSep.ptsToU16 (p + 13#64) dq (word16OfBytesLE [f 13, f 14] 0) ∗
       ptsToU64 (p + 15#64) dq (word64OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22] 0) ∗
       ptsToU64 (p + 23#64) dq (word64OfBytesLE [f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

private theorem ptsTo_split_loc_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       AtomSep.ptsToU16 (p + 4#64) dq (word16OfBytesLE [f 4, f 5] 0) ∗ ptsToU8 (p + 6#64) dq (f 6) ∗
       ptsToU64 (p + 7#64) dq (word64OfBytesLE [f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14] 0) ∗
       ptsToU64 (p + 15#64) dq (word64OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22] 0) ∗
       ptsToU64 (p + 23#64) dq (word64OfBytesLE [f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

private theorem ptsTo_split_rem (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       AtomSep.ptsToU16 (p + 4#64) dq (word16OfBytesLE [f 4, f 5] 0) ∗
       ptsToU64 (p + 6#64) dq (word64OfBytesLE [f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13] 0) ∗
       ptsToU64 (p + 14#64) dq (word64OfBytesLE [f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21] 0) ∗
       ptsToU64 (p + 22#64) dq (word64OfBytesLE [f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29] 0) ∗
       AtomSep.ptsToU16 (p + 30#64) dq (word16OfBytesLE [f 30, f 31] 0)) := by close_pts_split

private theorem ptsTo_split_sr_in (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       AtomSep.ptsToU16 (p + 4#64) dq (word16OfBytesLE [f 4, f 5] 0) ∗ ptsToU8 (p + 6#64) dq (f 6) ∗
       ptsToU64 (p + 7#64) dq (word64OfBytesLE [f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14] 0) ∗
       ptsToU64 (p + 15#64) dq (word64OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22] 0) ∗
       ptsToU32 (p + 23#64) dq (word32OfBytesLE [f 23, f 24, f 25, f 26] 0) ∗
       ptsToU8 (p + 27#64) dq (f 27) ∗
       ptsToU32 (p + 28#64) dq (word32OfBytesLE [f 28, f 29, f 30, f 31] 0)) := by close_pts_split

private theorem ptsTo_split_sr_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       ptsToU64 (p + 4#64) dq (word64OfBytesLE [f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11] 0) ∗
       ptsToU64 (p + 12#64) dq (word64OfBytesLE [f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19] 0) ∗
       ptsToU64 (p + 20#64) dq (word64OfBytesLE [f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27] 0) ∗
       ptsToU32 (p + 28#64) dq (word32OfBytesLE [f 28, f 29, f 30, f 31] 0)) := by close_pts_split

private theorem ptsTo_split_sk_io (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU8 p dq (f 0) ∗ ptsToU32 (p + 1#64) dq (word32OfBytesLE [f 1, f 2, f 3, f 4] 0) ∗
       AtomSep.ptsToU16 (p + 5#64) dq (word16OfBytesLE [f 5, f 6] 0) ∗
       ptsToU64 (p + 7#64) dq (word64OfBytesLE [f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14] 0) ∗
       AtomSep.ptsToU128 (p + 15#64) dq
         (word128OfBytesLE [f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22,
                            f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by
  rw [(ptsTo_eq_u128 (p + 15#64) dq _ rfl).symm]; close_pts_split

private theorem ptsTo_split_ck_out (p : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 8) :
    ptsTo p dq (List.ofFn f) =
      (ptsToU32 p dq (word32OfBytesLE [f 0, f 1, f 2, f 3] 0) ∗
       ptsToU64 (p + 4#64) dq (word64OfBytesLE [f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11] 0) ∗
       AtomSep.ptsToU16 (p + 12#64) dq (word16OfBytesLE [f 12, f 13] 0) ∗ ptsToU8 (p + 14#64) dq (f 14) ∗
       ptsToU32 (p + 15#64) dq (word32OfBytesLE [f 15, f 16, f 17, f 18] 0) ∗ ptsToU8 (p + 19#64) dq (f 19) ∗
       AtomSep.ptsToU16 (p + 20#64) dq (word16OfBytesLE [f 20, f 21] 0) ∗ ptsToU8 (p + 22#64) dq (f 22) ∗
       ptsToU64 (p + 23#64) dq (word64OfBytesLE [f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30] 0) ∗
       ptsToU8 (p + 31#64) dq (f 31)) := by close_pts_split

private theorem clampScalarBytes_ofFn (f : Fin 32 → BitVec 8) :
    clampScalarBytes (List.ofFn f) =
      List.ofFn (fun i : Fin 32 =>
        if i.val = 0 then f 0 &&& 248#8
        else if i.val = 31 then (f 31 &&& 127#8) ||| 64#8
        else f i) := by
  dsimp only [clampScalarBytes, List.ofFn, list_ofFn_32]; simp

private theorem pack_loc7_14 (b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b7) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8) <<< 8 |||
     (BitVec.zeroExtend 64 (word32OfBytesLE [b9, b10, b11, b12] 0) <<< 16 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b13, b14] 0)) <<< 48)) =
    word64OfBytesLE [b7, b8, b9, b10, b11, b12, b13, b14] 0 := by
  apply bv64_eq_of_le; rw [le64_w64]; dsimp only [leBytes64]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

private theorem le16_pack_loc45 (b4 b5 b6 : BitVec 8) :
    BitVec.truncate 16
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0))) |||
        BitVec.zeroExtend 32 b6 <<< 16) =
    word16OfBytesLE [b4, b5] 0 := by
  apply bv16_eq_of_le; rw [le16_w16]; dsimp only [leBytes16]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)

private theorem trunc8_lsr48_loc6 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    BitVec.truncate 8
      ((BitVec.zeroExtend 64 (word32OfBytesLE [b0, b1, b2, b3] 0) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [b4, b5] 0))) |||
          BitVec.zeroExtend 32 b6 <<< 16) <<< 32) >>> 48) = b6 := by
  bv8_eq

private theorem trunc32_or1_shl32 (w : BitVec 32) :
    BitVec.truncate 32 (1#64 ||| BitVec.zeroExtend 64 w <<< 32) = 1#32 := by
  apply bv32_eq_of_le; dsimp only [leBytes32]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

private theorem trunc32_or1_shl32_hi (w : BitVec 32) :
    BitVec.truncate 32 ((1#64 ||| BitVec.zeroExtend 64 w <<< 32) >>> 32) = w := by
  apply bv32_eq_of_le; dsimp only [leBytes32]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))

private theorem tr_csinv_maxForwardJumps (selfSessWord : BitVec 64) (selfSession : Bool)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession) :
    (if ConditionHolds .EQ (AtomSep.subPState (BitVec.truncate 32 selfSessWord) 0#32)
     then BitVec.zeroExtend 64 25000#32 else ~~~0#64) =
    BitVec.ofNat 64 (trMaxForwardJumps selfSession) := by
  rw [AtomSep.conditionHolds_EQ_subPState]
  cases selfSession with
  | false =>
    have hz : BitVec.truncate 32 selfSessWord = 0#32 := by simpa [bne_iff_ne] using hself
    rw [hz]; decide
  | true =>
    have hnz : BitVec.truncate 32 selfSessWord ≠ 0#32 := by simpa [bne_iff_ne] using hself
    rw [beq_eq_false_iff_ne.mpr hnz]; decide

private theorem cst16_off120_u128_eq (p : BitVec 64) :
    AtomSep.ptsToU128 p .full (word128OfBytesLE cst16_off120Atom.bytes 0) =
    ptsTo p .full (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64)) := by
  dsimp only [AtomSep.ptsToU128]
  rw [show leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0) = cst16_off120Atom.bytes by decide,
    show cst16_off120Atom.bytes = leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 20#64) by
      rw [← cst16_off120_le128]; decide]

private theorem pq_vec_forget_bupd {block : BitVec 64 → Nat → SepProp}
    (pqCap : Nat) (pqBuf : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ pqCap) (hbnd : pqBuf.toNat + pqCap ≤ 2 ^ 64) :
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full bs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 bs.length) (pqCap - bs.length) ∗
       block pqBuf pqCap) ⊢
    |==> (if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ block pqBuf pqCap) := by
  split
  · exact AtomSep.bupd_intro emp
  · refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full pqBuf bs)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [← sepConj_assoc, ← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

private theorem open_vec_at {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  dsimp only [RustVecU8Own]; simp only [↓reduceIte]; exact Entails.rfl

private theorem vec_slice_open {block : BitVec 64 → Nat → SepProp}
    (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) ⊢
    ptsTo buf .full bs ∗
    (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  split
  · rename_i hc0; have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h0, ptsTo_nil, emp_sepConj]; exact Entails.rfl
  · sep_perm

private theorem vec_slice_close {block : BitVec 64 → Nat → SepProp}
    (hdr : BitVec 64) (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8))
    (hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdr + 8#64) .full buf ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
      (if cap = 0 then emp else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap)) ⊢
    RustVecU8Own block hdr .full bs := by
  dsimp only [RustVecU8Own]
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp hp, emp_sepConj]
  split
  · rename_i hc0; have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h0, ptsTo_nil, emp_sepConj]; sep_perm
  · sep_perm

/-! ## 2. Shared Return & Error-Exit Blocks (`B7`, `B6`, `B5`, `B33`, `B32`, `B35`, `B31`) -/

private theorem tr_ret_7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (P : SepProp)
    (hP : P ⊢ TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 388) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      7 [] P (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  refine Entails.trans hP ?_
  dsimp only [trPost, trTailPost, abiCallPostSret, AbiSpec.frame, trFromSessionStateSpec,
    tripleRatchetFromSessIR, allocasUninit]
  rw [sepConj_emp]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (sepExists_intro (fun pa' => ∃ₛ sa', _) pa)))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (sepExists_intro _ sa)))
  rw [pure_eq_emp ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]; sep_perm

private theorem tr_err_b6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      6 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 388)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  ir_sep_rw [show ptsToUninit sretPtr 264 =
    (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
     ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 208) by
    close_uninit_split]
  rw [← tr_symAddr_8 m statePtr sd]; ir_steps; rw [tr_symAddr_8 m statePtr sd]
  ir_materialize_uninit (sretPtr + 32#64), b24, hb24
  ir_materialize_uninit (sretPtr + 56#64), b208, hb208
  have h40 : (ptsToU64 (sretPtr + 16#64) .full w1 ∗ ptsToU64 (sretPtr + 16#64 + 8#64) .full w2 ∗
      ptsTo (sretPtr + 32#64) .full b24) = ptsTo (sretPtr + 0x10#64) .full (leBytes64 w1 ++ leBytes64 w2 ++ b24) := by
    dsimp only [ptsToU64]; simp only [← sepConj_assoc]
    rw [ptsTo_join_step (len_le64 _) (by simp), show sretPtr + 16#64 = sretPtr + 0x10#64 from rfl,
      show sretPtr + 32#64 = (sretPtr + 0x10#64) + 16#64 by bv_omega,
      ptsTo_join_step (by simp) (by simp [hb24])]
  exact tr_ret_7 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn _ (by
    rw [hextr]
    have hpack := pack_tr_err20 (block := m.Block) (sretPtr := sretPtr)
      (payload40 := leBytes64 w1 ++ leBytes64 w2 ++ b24) (tail208 := b208)
      r hsret264 (by simp [hb24]) hb208
    refine Entails.trans ?_ (sepConj_mono_left _ hpack)
    rw [← cst16_off120_le128, ← h40]; sep_perm)

private theorem tr_err_b5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (r : InvalidSessionReason) (w1 w2 : BitVec 64)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      5 [.i64 sretPtr, .i64 w1, .i64 w2]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 324#64) .full sd.receiverChains ∗
        m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 324 ∗ ptsToUninit (ab 0 + 348#64) 40)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  refine wpOps_call_drop_vc 0 (ab 0 + 324#64) sd.receiverChains pa sa rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine VDec.IR.wpOps.nil (by
    refine IRReaches.conseq ?_
      (tr_err_b6 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn r w1 w2 hsret264 hextr)
    have hm : (ptsToUninit (ab 0) 324 ∗ ptsToUninit (ab 0 + 324#64) 24 ∗ ptsToUninit (ab 0 + 348#64) 40) =
        ptsToUninit (ab 0) 388 := by close_uninit_split
    rw [← hm]; sep_perm)

private theorem tr_err_b33 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) 33 []
      (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  refine wpOps_call_drop_vc 0 (ab 0 + 28#64) sd.receiverChains pa sa rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine VDec.IR.wpOps.nil ?_
  exact tr_ret_7 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn _ (by
    have hm : (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 24 ∗ ptsToUninit (ab 0 + 52#64) 336) =
        ptsToUninit (ab 0) 388 := by
      close_uninit_split
    rw [← hm]; sep_perm)

private theorem tr_err_b32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (pqCap : Nat) (pqBuf : BitVec 64) (hpqBuf : pqBuf ≠ 0#64) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      32 [.i64 pqBuf, .i64 (BitVec.ofNat 64 pqCap)]
      (TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  refine wpOps_call_dealloc 4 2 0 pqBuf pqCap pa sa rfl rfl rfl hpqBuf
    (by sep_frame; exact Entails.rfl) ?_
  refine VDec.IR.wpOps.nil (IRReaches.conseq (by sep_perm)
    (tr_err_b33 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn))

private theorem tr_err_b35 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (r : InvalidSessionReason)
    (pqCap : Nat) (pqBuf : BitVec 64) (payload40 : List (BitVec 8))
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hpl40 : payload40.length = 40)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      35 [.i64 sretPtr, .v128 (word128OfBytesLE cst16_off120Atom.bytes 0), .i64 (BitVec.ofNat 64 pqCap)]
      (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 16#64) .full payload40 ∗
        ptsToUninit (sretPtr + 56#64) 208 ∗
        SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        (if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full pqBuf ∗
        ptsToUninit (ab 0 + 52#64) 336)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter; ir_steps
  ir_branch_bv hnz
  · have hpq_ne : pqCap ≠ 0 := by intro h0; subst h0; simp at hnz
    simp only [hpq_ne, ↓reduceIte]
    ir_materialize_uninit (sretPtr + 56#64), b208, hb208
    ir_alloca_reclaim (ab 0), 28, [20, 8]
    refine IRReaches.conseq ?_ (tr_err_b32 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn pqCap pqBuf hpqBuf)
    rw [hextr]; refine Entails.trans ?_ (sepConj_mono_left _ (pack_tr_err20 r hsret264 hpl40 hb208))
    rw [← cst16_off120_u128_eq]; sep_perm
  · have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_iff_ne] using hnz)
    subst hpq_z; simp only [↓reduceIte, emp_sepConj]
    ir_enter
    ir_materialize_uninit (sretPtr + 56#64), b208, hb208
    ir_alloca_reclaim (ab 0), 28, [20, 8]
    refine IRReaches.conseq ?_ (tr_err_b33 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
    rw [hextr]; refine Entails.trans ?_ (sepConj_mono_left _ (pack_tr_err20 r hsret264 hpl40 hb208))
    rw [← cst16_off120_u128_eq]; sep_perm

private theorem tr_err_b31 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (r : InvalidSessionReason)
    (pqCap : Nat) (pqBuf w0 w1 w2 : BitVec 64) (tag : Nat)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (htag : tag ≤ 27) (hcopy : isSpeCopyTag tag = true) (hw2_tag : w2 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure r)) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      31 [.i64 w0, .i64 w1, .i64 w2, .i64 sretPtr, .i64 (BitVec.ofNat 64 pqCap), .i64 pqBuf]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        (if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 336)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  ir_sep_rw [show ptsToUninit (ab 0 + 52#64) 336 =
    (ptsToUninit (ab 0 + 52#64) 272 ∗ ptsToUninit (ab 0 + 324#64) 16 ∗
     ptsToUninit (ab 0 + 340#64) 32 ∗ ptsToUninit (ab 0 + 372#64) 16) by
    close_uninit_split]
  ir_steps
  ir_materialize_uninit (ab 0 + 340#64), pad32, hpad32
  have h40 : (ptsToU64 (ab 0 + 324#64 + 8#64) .full (w1 ||| (w0 &&& 255#64)) ∗ ptsTo (ab 0 + 340#64) .full pad32) =
      ptsTo (ab 0 + 324#64 + 8#64) .full (leBytes64 (w1 ||| (w0 &&& 255#64)) ++ pad32) := by
    dsimp only [ptsToU64]; rw [show ab 0 + 340#64 = ab 0 + 324#64 + 8#64 + 8#64 by bv_omega,
      ptsTo_join_step (len_le64 _) (by simp [hpad32])]
  ir_sep_rw [h40]
  ir_sep_rw [show ptsToU64 (ab 0 + 324#64) .full w2 =
    ptsToU64 (ab 0 + 324#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) by rw [hw2_tag]]
  refine wpOps_call_drop_spe 0 (ab 0 + 324#64) tag (leBytes64 (w1 ||| (w0 &&& 255#64)) ++ pad32) rfl
    ⟨tr_ab0_off_bound hab (off := 324) (len := 48) (by omega), htag, hcopy, by simp [hpad32]⟩
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  ir_sep_rw [show ptsToUninit sretPtr 264 =
    (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
     ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 208) by
    close_uninit_split]
  rw [← tr_symAddr_8 m statePtr sd]; ir_steps; rw [tr_symAddr_8 m statePtr sd]
  have hpack_err : ∀ (b24 b208 : List (BitVec 8)), b24.length = 24 → b208.length = 208 →
      (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE cst16_off120Atom.bytes 0)) ∗
       ptsToU64 (sretPtr + 16#64) .full ((trCallees m statePtr sd).symAddr 13) ∗
       ptsToU64 (sretPtr + 16#64 + 8#64) .full (BitVec.zeroExtend 64 26#32) ∗
       ptsTo (sretPtr + 32#64) .full b24 ∗ ptsTo (sretPtr + 56#64) .full b208) ⊢
      TripleRatchetResultOwn m.Block sretPtr .full (trExtract sd selfSession) := fun b24 b208 hb24 hb208 => by
    rw [hextr, cst16_off120_le128]
    have h40o : (ptsToU64 (sretPtr + 16#64) .full ((trCallees m statePtr sd).symAddr 13) ∗
        ptsToU64 (sretPtr + 16#64 + 8#64) .full (BitVec.zeroExtend 64 26#32) ∗
        ptsTo (sretPtr + 32#64) .full b24) =
        ptsTo (sretPtr + 0x10#64) .full
          (leBytes64 ((trCallees m statePtr sd).symAddr 13) ++ leBytes64 (BitVec.zeroExtend 64 26#32) ++ b24) := by
      dsimp only [ptsToU64]; simp only [← sepConj_assoc]
      rw [ptsTo_join_step (len_le64 _) (by simp), show sretPtr + 16#64 = sretPtr + 0x10#64 from rfl,
        show sretPtr + 32#64 = (sretPtr + 0x10#64) + 16#64 by bv_omega,
        ptsTo_join_step (by simp) (by simp [hb24])]
    have hpack := pack_tr_err20 (block := m.Block) (sretPtr := sretPtr)
      (payload40 := leBytes64 ((trCallees m statePtr sd).symAddr 13) ++ leBytes64 (BitVec.zeroExtend 64 26#32) ++ b24)
      (tail208 := b208) r hsret264 (by simp [hb24]) hb208
    refine Entails.trans ?_ hpack
    rw [← h40o]; sep_perm
  ir_branch_bv hz
  · have hpq_z : pqCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hpq_z; simp only [↓reduceIte, emp_sepConj]
    ir_materialize_uninit (sretPtr + 32#64), b24, hb24
    ir_materialize_uninit (sretPtr + 56#64), b208, hb208
    ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 48, 16]
    refine IRReaches.conseq (Entails.trans (by sep_perm) (sepConj_mono_left _ (hpack_err b24 b208 hb24 hb208)))
      (tr_err_b33 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
  · have hpq_ne : pqCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hpq_ne, ↓reduceIte]
    ir_materialize_uninit (sretPtr + 32#64), b24, hb24
    ir_materialize_uninit (sretPtr + 56#64), b208, hb208
    ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 48, 16]
    refine IRReaches.conseq (Entails.trans (by sep_perm) (sepConj_mono_left _ (hpack_err b24 b208 hb24 hb208)))
      (tr_err_b32 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn pqCap pqBuf hpqBuf)

/-! ## 3. Post-`try_from` Error (`B12`) & Success/Remote-IK Stage (`B20..B26`) -/

private theorem tr_b12_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (pqCap : Nat) (pqBuf : BitVec 64)
    (e : CryptoGames.LibsignalSession.SignalProtocolError) (b333 : BitVec 8)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqBuf : pqBuf ≠ 0#64)
    (hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain)) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      12 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b333)), .i64 sretPtr,
          .i64 (BitVec.ofNat 64 pqCap), .i64 pqBuf]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full sd.receiverChains ∗
        (if pqCap = 0 then emp else ptsToUninit pqBuf pqCap ∗ m.Block pqBuf pqCap) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 52#64) 272 ∗
        CurvePubKeyResultOwn (ab 0 + 324#64) .full (.error e) ∗ ptsToUninit (ab 0 + 364#64) 24)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  cases e with
  | noKeyTypeIdentifier =>
    dsimp only [CurvePubKeyResultOwn]
    ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hpad7, htail24⟩
    ir_enter
    ir_sep_rw [show ptsToU64 (ab 0 + 324#64 + 8#64) .full 0#64 =
      (ptsToU8 (ab 0 + 332#64) .full 0#8 ∗ ptsTo (ab 0 + 333#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) by
      dsimp only [ptsToU64]
      rw [show leBytes64 0#64 = 0#8 :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
        ptsTo_cons_eq _ .full 0#8 _ (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_steps; ir_branch_bv h1
    · exfalso; revert h1; decide
    · ir_enter; ir_branch_bv h2
      · exfalso; revert h2; decide
      · ir_enter
        ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 7, 24, 24]
        exact IRReaches.conseq (by sep_perm)
          (tr_err_b31 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
            .missingSenderChain pqCap pqBuf _ _ _ 7 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
  | badKeyType bt =>
    dsimp only [CurvePubKeyResultOwn]
    ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hpad7, htail30⟩
    ir_enter
    ir_sep_rw [show ptsTo (ab 0 + 324#64 + 8#64) .full [1#8, bt] =
      (ptsToU8 (ab 0 + 332#64) .full 1#8 ∗ ptsToU8 (ab 0 + 333#64) .full bt) by
      rw [ptsTo_cons_eq _ .full 1#8 [bt] (by simp)]; dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_steps; ir_branch_bv h1
    · exfalso; revert h1; decide
    · ir_enter; ir_branch_bv h2
      · ir_enter
        ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 1, 30, 24]
        exact IRReaches.conseq (by sep_perm)
          (tr_err_b31 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
            .missingSenderChain pqCap pqBuf _ _ _ 8 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
      · exfalso; revert h2; decide
  | badKeyLength bl =>
    dsimp only [CurvePubKeyResultOwn]
    ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hpad7, htail16⟩
    ir_enter
    ir_sep_rw [show ptsToU64 (ab 0 + 324#64 + 8#64) .full 2#64 =
      (ptsToU8 (ab 0 + 332#64) .full 2#8 ∗ ptsTo (ab 0 + 333#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) by
      dsimp only [ptsToU64]
      rw [show leBytes64 2#64 = 2#8 :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
        ptsTo_cons_eq _ .full 2#8 _ (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_steps; ir_branch_bv h1
    · ir_enter; ir_branch_bv h2
      · exfalso; revert h2; decide
      · ir_enter
        ir_sep_rw [show ptsToU64 (ab 0 + 324#64 + 16#64) .full (BitVec.ofNat 64 bl) =
          ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 bl) by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps
        ir_alloca_reclaim (ab 0 + 52#64), 336, [272, 1, 7, 1, 7, 8, 16, 24]
        exact IRReaches.conseq (by sep_perm)
          (tr_err_b31 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
            .missingSenderChain pqCap pqBuf _ _ _ 9 hab hsret264 hpqCap63 hpqBuf (by omega) (by decide) (by decide) hextr)
    · exfalso; revert h1; decide
  | _ => dsimp only [CurvePubKeyResultOwn]; ir_pure_left h; exact False.elim h

set_option maxHeartbeats 400000 in
private theorem tr_b20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain) (locPk : PublicKey)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqLenLe : sd.pqRatchetState.length ≤ pqCap)
    (hpqBuf : pqBuf ≠ 0#64) (hpqBufBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hloc : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 →
      ProtoReceiverChainsWf sd.receiverChains →
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      RatchetStateOwn m.Block p .full
        ⟨bytesToKey32 sd.rootKey, optSc,
         sd.receiverChains.filterMap protoReceiverChainDecode?,
         sd.previousCounter, trMaxForwardJumps selfSession⟩)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      20 [.i64 (BitVec.ofNat 64 sd.pqRatchetState.length), .i64 pqBuf, .i64 statePtr, .i64 sretPtr,
          .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (locPk.bytes.toList[8]'(by simp)))),
          .i64 (BitVec.ofNat 64 pqCap)]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        ptsTo (ab 0 + 28#64) .full
          (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
           leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length) (pqCap - sd.pqRatchetState.length) ∗
           m.Block pqBuf pqCap) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 204#64) 120 ∗
        CurvePubKeyResultOwn (ab 0 + 324#64) .full (.ok locPk) ∗ ptsToUninit (ab 0 + 364#64) 24)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hrem_field : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by rw [hsessAfter]
  rcases list_eq_ofFn_32 (show locPk.bytes.toList.length = 32 by simp) with ⟨lk, hlk_eq⟩
  rw [show locPk.bytes.toList[8]'(by simp) = lk 8 by simp [hlk_eq]]
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  ir_exists pad7; ir_pure_left ⟨_, hpad7⟩; ir_pure_left _
  ir_enter
  ir_sep_apply (sessionStructureOwn_remIk_len_lt (block := m.Block) (statePtr := statePtr) (sd := trSessionAfter sd))
  ir_pure_left hrem63
  ir_sep_rw [show ptsTo (ab 0 + 324#64 + 1#64) .full locPk.bytes.toList =
    ptsTo (ab 0 + 325#64) .full (List.ofFn lk) by rw [hlk_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_sep_rw [ptsTo_split_loc_in (ab 0 + 325#64) .full lk]
  ir_sep_rw [show ptsToUninit (ab 0) 28 =
    (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 16) by
    close_uninit_split]
  ir_sep_rw [show ptsToUninit (ab 0 + 204#64) 120 =
    (ptsToUninit (ab 0 + 204#64) 8 ∗ ptsToUninit (ab 0 + 212#64) 1 ∗ ptsToUninit (ab 0 + 213#64) 111) by
    close_uninit_split]
  ir_steps
  ir_sep_rw [← ptsTo_split_loc_in (ab 0 + 325#64) .full lk]
  refine wpOps_reclaim_uninit (ab 0 + 324#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine wpOps_reclaim_uninit (ab 0 + 325#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine wpOps_reclaim_uninit (ab 0 + 324#64 + 33#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  ir_sep_rw [show (ptsToUninit (ab 0 + 324#64) 1 ∗ ptsToUninit (ab 0 + 325#64) 32 ∗
      ptsToUninit (ab 0 + 324#64 + 33#64) 7 ∗ ptsToUninit (ab 0 + 364#64) 24) =
      (ptsToUninit (ab 0 + 324#64) 56 ∗ ptsToUninit (ab 0 + 380#64) 8) by
    close_uninit_split]
  refine wpOps_call_remik 0 38 (ab 0 + 324#64) rfl rfl
    ⟨tr_ab0_324_align8 hab, tr_ab0_off_bound hab (off := 324) (len := 56) (by omega), hrem63⟩
    (by sep_frame; exact Entails.rfl) ?_
  rw [hrem_field]
  have hrs_split : ptsTo (ab 0 + 28#64) .full
      (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
       leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) =
      (ptsTo (ab 0 + 28#64) .full
        (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
         leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
       ptsTo (ab 0 + 52#64) .full rsTail152) := by
    have ha := ptsTo_append (addr := ab 0 + 28#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length))
      (bs2 := rsTail152) (by simp [hrsTail152])
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
        leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)).length = 24 by simp,
      show ab 0 + 28#64 + 24#64 = ab 0 + 52#64 by bv_omega] at ha; exact ha
  cases hrem_dec : protoRemoteIkDecode sd.remoteIdentityPublic with
  | error eRem =>
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
      unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
    dsimp only [RemoteIkExactResultOwn]
    ir_exists pad7r; ir_exists tail32r; ir_pure_left ⟨_, hpad7r, htail32r⟩
    ir_steps; ir_branch_bv hne
    · exfalso; revert hne; decide
    · ir_enter
      ir_sep_rw [show ptsToUninit sretPtr 264 =
        (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
         ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 208) by
        close_uninit_split]
      rw [← tr_symAddr_8 m statePtr sd]; ir_steps; rw [tr_symAddr_8 m statePtr sd]
      ir_materialize_uninit (sretPtr + 32#64), b24, hb24
      ir_sep_rw [hrs_split]
      ir_alloca_reclaim (ab 0), 20, [4, 8, 8]
      ir_alloca_reclaim (ab 0 + 52#64), 336, [152, 8, 1, 111, 1, 7, 8, 8, 32, 8]
      refine IRReaches.bupd (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd))
          (bupd_frame_r _ _))) ?_
      have h40o : (ptsToU64 (sretPtr + 16#64) .full (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ∗
          ptsToU64 (sretPtr + 16#64 + 8#64) .full 27#64 ∗
          ptsTo (sretPtr + 32#64) .full b24) =
          ptsTo (sretPtr + 16#64) .full
            (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ b24) := by
        dsimp only [ptsToU64]; simp only [← sepConj_assoc]
        rw [ptsTo_join_step (len_le64 _) (by simp), show sretPtr + 32#64 = sretPtr + 16#64 + 16#64 by bv_omega,
          ptsTo_join_step (by simp) (by simp [hb24])]
      ir_sep_rw [h40o]
      ir_sep_rw [show ptsToU64 (ab 0 + 12#64 + 8#64) .full pqBuf = ptsToU64 (ab 0 + 20#64) .full pqBuf by
        rw [show ab 0 + 12#64 + 8#64 = ab 0 + 20#64 by bv_omega]]
      ir_sep_apply (vecProtoChainOwn_of_bytes m.Block (ab 0 + 28#64) rcCap rcBuf
        sd.receiverChains (tr_ab0_off_bound hab (off := 28) (len := 24) (by omega)))
      exact IRReaches.conseq (by sep_perm)
        (tr_err_b35 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
          .missingRemoteIdentity pqCap pqBuf
          (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_310Atom.id) ++ leBytes64 27#64 ++ b24)
          hsret264 (by simp [hb24]) hpqCap63 hpqBuf hextr)
  | ok optRem =>
    cases optRem with
    | none =>
      have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingRemoteIdentity) := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      dsimp only [RemoteIkExactResultOwn]
      ir_exists pad54; ir_pure_left ⟨_, hpad54⟩
      ir_steps; ir_branch_bv hne
      · ir_enter
        rcases list_eq_ofFn_32 (show (pad54.take 32).length = 32 by simp [hpad54]) with ⟨t32, ht32⟩
        ir_sep_rw [show ptsTo (ab 0 + 324#64 + 2#64) .full pad54 =
          (ptsTo (ab 0 + 326#64) .full (List.ofFn t32) ∗ ptsTo (ab 0 + 358#64) .full (pad54.drop 32)) by
          rw [ptsTo_split_n _ .full 32 pad54 (by omega) (by omega), ht32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_sep_rw [ptsTo_split_rem (ab 0 + 326#64) .full t32]
        ir_sep_rw [show ptsToUninit (ab 0 + 213#64) 111 =
          (ptsToUninit (ab 0 + 213#64) 7 ∗ ptsToUninit (ab 0 + 220#64) 4 ∗ ptsToUninit (ab 0 + 224#64) 2 ∗
           ptsToUninit (ab 0 + 226#64) 26 ∗ ptsToUninit (ab 0 + 252#64) 4 ∗ ptsToUninit (ab 0 + 256#64) 2 ∗
           ptsToUninit (ab 0 + 258#64) 18 ∗ ptsToUninit (ab 0 + 276#64) 4 ∗ ptsToUninit (ab 0 + 280#64) 20 ∗
           ptsToUninit (ab 0 + 300#64) 8 ∗ ptsToUninit (ab 0 + 308#64) 2 ∗ ptsToUninit (ab 0 + 310#64) 14) by
          close_uninit_split]
        ir_steps
        refine wpOps_reclaim_uninit (ab 0 + 324#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine wpOps_reclaim_uninit (ab 0 + 324#64 + 1#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64) 4 (by sep_frame; exact Entails.rfl) (len_le32 _) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64 + 4#64) 2 (by sep_frame; exact Entails.rfl) (len_le16 _) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64 + 6#64) 8 (by sep_frame; exact Entails.rfl) (len_le64 _) ?_
        ir_sep_rw [show (ptsToUninit (ab 0 + 324#64) 1 ∗ ptsToUninit (ab 0 + 324#64 + 1#64) 1 ∗
            ptsToUninit (ab 0 + 326#64) 4 ∗ ptsToUninit (ab 0 + 326#64 + 4#64) 2 ∗
            ptsToUninit (ab 0 + 326#64 + 6#64) 8) = ptsToUninit (ab 0 + 324#64) 16 by
          close_uninit_split]
        ir_steps; ir_branch_bv hbz
        · ir_enter
          set b24_src := leBytes64 ((trCallees m statePtr sd).symAddr 10) ++
            leBytes64 (BitVec.zeroExtend 64 27#32) ++
            leBytes64 (word64OfBytesLE [t32 22, t32 23, t32 24, t32 25, t32 26, t32 27, t32 28, t32 29] 0)
          have hb24_len : b24_src.length = 24 := by simp [b24_src]
          have h332 : (ptsToU64 (ab 0 + 324#64 + 8#64) .full ((trCallees m statePtr sd).symAddr 10) ∗
              ptsToU64 (ab 0 + 340#64) .full (BitVec.zeroExtend 64 27#32) ∗
              ptsToU64 (ab 0 + 326#64 + 22#64) .full (word64OfBytesLE [t32 22, t32 23, t32 24, t32 25, t32 26, t32 27, t32 28, t32 29] 0)) =
              ptsTo (ab 0 + 332#64) .full b24_src := by
            dsimp only [b24_src, ptsToU64]; simp only [← sepConj_assoc]
            rw [show ab 0 + 324#64 + 8#64 = ab 0 + 332#64 by bv_omega,
              show ab 0 + 340#64 = ab 0 + 332#64 + 8#64 by bv_omega,
              show ab 0 + 326#64 + 22#64 = ab 0 + 332#64 + 16#64 by bv_omega,
              ptsTo_join_step (len_le64 _) (by simp), ptsTo_join_step (by simp) (by simp)]
          have hb24_sp : ptsTo (ab 0 + 332#64) .full b24_src =
              (ptsToU32 (ab 0 + 332#64) .full (word32OfBytesLE (b24_src.take 4) 0) ∗
               AtomSep.ptsToU16 (ab 0 + 336#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ∗
               ptsToU64 (ab 0 + 338#64) .full (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ∗
               ptsToU64 (ab 0 + 346#64) .full (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ∗
               ptsTo (ab 0 + 354#64) .full (b24_src.drop 22)) := by
            have hw4 : ptsTo (ab 0 + 332#64) .full (b24_src.take 4) =
                ptsToU32 (ab 0 + 332#64) .full (word32OfBytesLE (b24_src.take 4) 0) := by
              have hl : (b24_src.take 4).length = 4 := by simp [hb24_len]
              rcases hxs : b24_src.take 4 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp [hxs] at hl
              dsimp only [ptsToU32]; rw [le32_w32]
            have hw2 : ptsTo (ab 0 + 336#64) .full ((b24_src.drop 4).take 2) =
                AtomSep.ptsToU16 (ab 0 + 336#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) := by
              have hl : ((b24_src.drop 4).take 2).length = 2 := by simp [hb24_len]
              rcases hxs : (b24_src.drop 4).take 2 with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp [hxs] at hl
              dsimp only [AtomSep.ptsToU16]; rw [le16_w16]
            have hw8 : ∀ (q : BitVec 64) (xs : List (BitVec 8)), xs.length = 8 →
                ptsTo q .full xs = ptsToU64 q .full (word64OfBytesLE xs 0) := fun q xs hl => by
              rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
              dsimp only [ptsToU64]; rw [le64_w64]
            rw [ptsTo_split_n _ .full 4 b24_src (by omega) (by omega),
              show ab 0 + 332#64 + 4#64 = ab 0 + 336#64 by bv_omega,
              ptsTo_split_n _ .full 2 (b24_src.drop 4) (by simp [hb24_len]) (by simp [hb24_len]),
              List.drop_drop, show ab 0 + 336#64 + 2#64 = ab 0 + 338#64 by bv_omega,
              ptsTo_split_n _ .full 8 (b24_src.drop 6) (by simp [hb24_len]) (by simp [hb24_len]),
              List.drop_drop, show ab 0 + 338#64 + 8#64 = ab 0 + 346#64 by bv_omega,
              ptsTo_split_n _ .full 8 (b24_src.drop 14) (by simp [hb24_len]) (by simp [hb24_len]),
              List.drop_drop, show ab 0 + 346#64 + 8#64 = ab 0 + 354#64 by bv_omega,
              hw4, hw2, hw8 _ _ (by simp [hb24_len]), hw8 _ _ (by simp [hb24_len])]
          ir_sep_rw [h332]; ir_sep_rw [hb24_sp]
          ir_sep_rw [show ptsToUninit sretPtr 264 =
            (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 4 ∗ ptsToUninit (sretPtr + 20#64) 2 ∗
             ptsToUninit (sretPtr + 22#64) 8 ∗ ptsToUninit (sretPtr + 30#64) 8 ∗
             ptsToUninit (sretPtr + 38#64) 18 ∗ ptsToUninit (sretPtr + 56#64) 208) by
            close_uninit_split]
          rw [← tr_symAddr_8 m statePtr sd]; ir_steps; rw [tr_symAddr_8 m statePtr sd]
          ir_materialize_uninit (sretPtr + 38#64), b18, hb18
          ir_sep_rw [hrs_split]; ir_sep_rw [← hb24_sp]
          ir_alloca_reclaim (ab 0), 20, [4, 8, 8]
          ir_alloca_reclaim (ab 0 + 52#64), 336, [152, 8, 1, 7, 4, 2, 26, 4, 2, 18, 4, 20, 8, 2, 14, 8, 24, 2, 22, 8]
          refine IRReaches.bupd (Entails.trans (by sep_frame; exact Entails.rfl)
            (Entails.trans (sepConj_mono_left _ (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd))
              (bupd_frame_r _ _))) ?_
          ir_sep_rw [show AtomSep.ptsToU16 (sretPtr + 20#64) .full
              (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE ((b24_src.drop 4).take 2) 0))) =
            AtomSep.ptsToU16 (sretPtr + 20#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) by
            congr 1; bv_omega]
          set pl40 := leBytes32 (word32OfBytesLE (b24_src.take 4) 0) ++
            leBytes16 (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ++
            leBytes64 (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ++
            leBytes64 (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ++ b18
          have hpl40_eq : (ptsToU32 (sretPtr + 16#64) .full (word32OfBytesLE (b24_src.take 4) 0) ∗
              AtomSep.ptsToU16 (sretPtr + 20#64) .full (word16OfBytesLE ((b24_src.drop 4).take 2) 0) ∗
              ptsToU64 (sretPtr + 22#64) .full (word64OfBytesLE ((b24_src.drop 6).take 8) 0) ∗
              ptsToU64 (sretPtr + 30#64) .full (word64OfBytesLE ((b24_src.drop 14).take 8) 0) ∗
              ptsTo (sretPtr + 38#64) .full b18) = ptsTo (sretPtr + 16#64) .full pl40 := by
            dsimp only [pl40, ptsToU32, AtomSep.ptsToU16, ptsToU64]
            rw [show sretPtr + 20#64 = sretPtr + 16#64 + 4#64 by bv_omega,
              show sretPtr + 22#64 = sretPtr + 16#64 + 6#64 by bv_omega,
              show sretPtr + 30#64 = sretPtr + 16#64 + 14#64 by bv_omega,
              show sretPtr + 38#64 = sretPtr + 16#64 + 22#64 by bv_omega]
            simp only [← sepConj_assoc]
            repeat' (rw [ptsTo_join_step (by simp) (by simp [hb18])]; try simp only [List.append_assoc])
          ir_sep_rw [hpl40_eq]
          ir_sep_apply (vecProtoChainOwn_of_bytes m.Block (ab 0 + 28#64) rcCap rcBuf
            sd.receiverChains (tr_ab0_off_bound hab (off := 28) (len := 24) (by omega)))
          exact IRReaches.conseq (by sep_perm)
            (tr_err_b35 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
              .missingRemoteIdentity pqCap pqBuf pl40 hsret264 (by simp [pl40, hb18]) hpqCap63 hpqBuf hextr)
        · exfalso; revert hbz; decide
      · exfalso; revert hne; decide
    | some remIk =>
      have hextr : trExtract sd selfSession =
          .ok ⟨⟨bytesToKey32 sd.rootKey, optSc,
                sd.receiverChains.filterMap protoReceiverChainDecode?,
                sd.previousCounter, trMaxForwardJumps selfSession⟩,
               sd.pqRatchetState, ⟨locPk⟩, remIk⟩ := by
        unfold trExtract; simp [hrk_beq, hoptSc, hloc, hrem_dec]
      have hrcWf : ProtoReceiverChainsWf sd.receiverChains := hrcs ⟨_, hextr⟩
      rcases list_eq_ofFn_32 (show remIk.publicKey.bytes.toList.length = 32 by simp) with ⟨rk, hrk_rem_eq⟩
      dsimp only [RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt]
      ir_exists pad22r; ir_pure_left ⟨_, hpad22r⟩; ir_pure_left _
      ir_steps; ir_branch_bv hne
      · ir_enter
        ir_sep_rw [show ptsTo (ab 0 + 324#64 + 2#64) .full remIk.publicKey.bytes.toList =
          ptsTo (ab 0 + 326#64) .full (List.ofFn rk) by rw [hrk_rem_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_sep_rw [ptsTo_split_rem (ab 0 + 326#64) .full rk]
        ir_sep_rw [show ptsToUninit (ab 0 + 213#64) 111 =
          (ptsToUninit (ab 0 + 213#64) 7 ∗ ptsToUninit (ab 0 + 220#64) 4 ∗ ptsToUninit (ab 0 + 224#64) 2 ∗
           ptsToUninit (ab 0 + 226#64) 74 ∗ ptsToUninit (ab 0 + 300#64) 8 ∗ ptsToUninit (ab 0 + 308#64) 2 ∗
           ptsToUninit (ab 0 + 310#64) 14) by
          close_uninit_split]
        ir_steps
        refine wpOps_reclaim_uninit (ab 0 + 324#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine wpOps_reclaim_uninit (ab 0 + 324#64 + 1#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64) 4 (by sep_frame; exact Entails.rfl) (len_le32 _) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64 + 4#64) 2 (by sep_frame; exact Entails.rfl) (len_le16 _) ?_
        refine wpOps_reclaim_uninit (ab 0 + 326#64 + 6#64) 8 (by sep_frame; exact Entails.rfl) (len_le64 _) ?_
        ir_sep_rw [show (ptsToUninit (ab 0 + 324#64) 1 ∗ ptsToUninit (ab 0 + 324#64 + 1#64) 1 ∗
            ptsToUninit (ab 0 + 326#64) 4 ∗ ptsToUninit (ab 0 + 326#64 + 4#64) 2 ∗
            ptsToUninit (ab 0 + 326#64 + 6#64) 8) = ptsToUninit (ab 0 + 324#64) 16 by
          close_uninit_split]
        ir_steps; ir_branch_bv hbz
        · exfalso; revert hbz; decide
        · -- B25 → B26 → B7 (SUCCESS!)
          ir_enter; ir_steps
          ir_sep_rw [ptsTo_split_n (ab 0 + 324#64 + 0x22#64) .full 14 pad22r (by omega) (by omega)]
          set spePl40 := leBytes64 ((trCallees m statePtr sd).symAddr 10) ++
            leBytes64 (BitVec.zeroExtend 64 27#32) ++
            leBytes64 (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ++
            leBytes16 (word16OfBytesLE [rk 30, rk 31] 0) ++ pad22r.take 14
          have hspe_pl40 : (ptsToU64 (ab 0 + 324#64 + 8#64) .full ((trCallees m statePtr sd).symAddr 10) ∗
              ptsToU64 (ab 0 + 340#64) .full (BitVec.zeroExtend 64 27#32) ∗
              ptsToU64 (ab 0 + 326#64 + 22#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
              AtomSep.ptsToU16 (ab 0 + 326#64 + 30#64) .full (word16OfBytesLE [rk 30, rk 31] 0) ∗
              ptsTo (ab 0 + 324#64 + 0x22#64) .full (pad22r.take 14)) =
              ptsTo (ab 0 + 324#64 + 8#64) .full spePl40 := by
            dsimp only [spePl40, ptsToU64, AtomSep.ptsToU16]
            rw [show ab 0 + 340#64 = ab 0 + 324#64 + 8#64 + 8#64 by bv_omega,
              show ab 0 + 326#64 + 22#64 = ab 0 + 324#64 + 8#64 + 16#64 by bv_omega,
              show ab 0 + 326#64 + 30#64 = ab 0 + 324#64 + 8#64 + 24#64 by bv_omega,
              show ab 0 + 324#64 + 0x22#64 = ab 0 + 324#64 + 8#64 + 26#64 by bv_omega]
            simp only [← sepConj_assoc]
            repeat' (rw [ptsTo_join_step (by simp) (by simp [hpad22r])]; try simp only [List.append_assoc])
          ir_sep_rw [hspe_pl40]
          ir_sep_rw [show ptsToU64 (ab 0 + 324#64) .full
              ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 12#64) =
            ptsToU64 (ab 0 + 324#64) .full (speTagBaseWord + BitVec.ofNat 64 20) by rfl]
          refine wpOps_call_drop_spe 0 (ab 0 + 324#64) 20 spePl40 rfl
            ⟨tr_ab0_off_bound hab (off := 324) (len := 48) (by omega), by omega, by decide,
             by simp [spePl40, hpad22r]⟩ (by sep_frame; exact Entails.rfl) fun _ => ?_
          ir_sep_rw [show ptsToUninit (ab 0 + 324#64) 48 =
            (ptsToUninit (ab 0 + 324#64) 8 ∗ ptsToUninit (ab 0 + 332#64) 2 ∗ ptsToUninit (ab 0 + 334#64) 38) by
            close_uninit_split]
          set rs176 := leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152
          have hrs176_len : rs176.length = 176 := by simp [rs176, hrsTail152]
          ir_sep_rw [ptsTo_split_11q (ab 0 + 28#64) .full rs176 hrs176_len]
          ir_sep_rw [show ptsToUninit sretPtr 264 =
            (ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 32#64) 32 ∗
             ptsToUninit (sretPtr + 64#64) 32 ∗ ptsToUninit (sretPtr + 96#64) 32 ∗
             ptsToUninit (sretPtr + 128#64) 32 ∗ ptsToUninit (sretPtr + 160#64) 16 ∗
             ptsToUninit (sretPtr + 176#64) 16 ∗
             ptsToUninit (sretPtr + 192#64) 8 ∗ ptsToUninit (sretPtr + 200#64) 4 ∗
             ptsToUninit (sretPtr + 204#64) 2 ∗ ptsToUninit (sretPtr + 206#64) 1 ∗
             ptsToUninit (sretPtr + 207#64) 8 ∗ ptsToUninit (sretPtr + 215#64) 8 ∗
             ptsToUninit (sretPtr + 223#64) 8 ∗ ptsToUninit (sretPtr + 231#64) 1 ∗
             ptsToUninit (sretPtr + 232#64) 4 ∗ ptsToUninit (sretPtr + 236#64) 2 ∗
             ptsToUninit (sretPtr + 238#64) 8 ∗ ptsToUninit (sretPtr + 246#64) 8 ∗
             ptsToUninit (sretPtr + 254#64) 8 ∗ ptsToUninit (sretPtr + 262#64) 2) by
            close_uninit_split]
          ir_steps; ir_enter; ir_steps
          ir_sep_rw [← ptsTo_split_11q (ab 0 + 28#64) .full rs176 hrs176_len]
          ir_sep_rw [← ptsTo_split_11q sretPtr .full rs176 hrs176_len]
          ir_sep_rw [show AtomSep.ptsToU16 (sretPtr + 204#64) .full
              (BitVec.truncate 16 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 4, lk 5] 0))) |||
                BitVec.zeroExtend 32 (lk 6) <<< 16)) =
            AtomSep.ptsToU16 (sretPtr + 204#64) .full (word16OfBytesLE [lk 4, lk 5] 0) by
            rw [le16_pack_loc45]]
          ir_sep_rw [show ptsToU8 (sretPtr + 206#64) .full
              (BitVec.truncate 8 ((BitVec.zeroExtend 64 (word32OfBytesLE [lk 0, lk 1, lk 2, lk 3] 0) |||
                BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 4, lk 5] 0))) |||
                  BitVec.zeroExtend 32 (lk 6) <<< 16) <<< 32) >>> 48)) =
            ptsToU8 (sretPtr + 206#64) .full (lk 6) by rw [trunc8_lsr48_loc6]]
          ir_sep_rw [show ptsToU64 (sretPtr + 207#64) .full
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 7)) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (lk 8)) <<< 8 |||
               (BitVec.zeroExtend 64 (word32OfBytesLE [lk 9, lk 10, lk 11, lk 12] 0) <<< 16 |||
                BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE [lk 13, lk 14] 0)) <<< 48)) =
            ptsToU64 (sretPtr + 207#64) .full (word64OfBytesLE [lk 7, lk 8, lk 9, lk 10, lk 11, lk 12, lk 13, lk 14] 0) by
            rw [pack_loc7_14]]
          ir_sep_rw [show ptsToU8 (sretPtr + 231#64) .full
              (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (lk 31))))) =
            ptsToU8 (sretPtr + 231#64) .full (lk 31) by congr 1; bv_omega]
          ir_sep_rw [show AtomSep.ptsToU16 (sretPtr + 236#64) .full
              (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [rk 4, rk 5] 0))))) =
            AtomSep.ptsToU16 (sretPtr + 236#64) .full (word16OfBytesLE [rk 4, rk 5] 0) by congr 1; bv_omega]
          ir_sep_rw [show AtomSep.ptsToU16 (sretPtr + 262#64) .full
              (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32
                (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [rk 30, rk 31] 0))))))) =
            AtomSep.ptsToU16 (sretPtr + 262#64) .full (word16OfBytesLE [rk 30, rk 31] 0) by congr 1; bv_omega]
          have hloc_pack : (ptsToU32 (sretPtr + 200#64) .full (word32OfBytesLE [lk 0, lk 1, lk 2, lk 3] 0) ∗
              AtomSep.ptsToU16 (sretPtr + 204#64) .full (word16OfBytesLE [lk 4, lk 5] 0) ∗
              ptsToU8 (sretPtr + 206#64) .full (lk 6) ∗
              ptsToU64 (sretPtr + 207#64) .full (word64OfBytesLE [lk 7, lk 8, lk 9, lk 10, lk 11, lk 12, lk 13, lk 14] 0) ∗
              ptsToU64 (sretPtr + 215#64) .full (word64OfBytesLE [lk 15, lk 16, lk 17, lk 18, lk 19, lk 20, lk 21, lk 22] 0) ∗
              ptsToU64 (sretPtr + 223#64) .full (word64OfBytesLE [lk 23, lk 24, lk 25, lk 26, lk 27, lk 28, lk 29, lk 30] 0) ∗
              ptsToU8 (sretPtr + 231#64) .full (lk 31)) = ptsTo (sretPtr + 200#64) .full locPk.bytes.toList := by
            rw [hlk_eq, ptsTo_split_loc_out]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hrem_pack : (ptsToU32 (sretPtr + 232#64) .full (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0) ∗
              AtomSep.ptsToU16 (sretPtr + 236#64) .full (word16OfBytesLE [rk 4, rk 5] 0) ∗
              ptsToU64 (sretPtr + 238#64) .full (word64OfBytesLE [rk 6, rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13] 0) ∗
              ptsToU64 (sretPtr + 246#64) .full (word64OfBytesLE [rk 14, rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21] 0) ∗
              ptsToU64 (sretPtr + 254#64) .full (word64OfBytesLE [rk 22, rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29] 0) ∗
              AtomSep.ptsToU16 (sretPtr + 262#64) .full (word16OfBytesLE [rk 30, rk 31] 0)) =
              ptsTo (sretPtr + 232#64) .full remIk.publicKey.bytes.toList := by
            rw [hrk_rem_eq, ptsTo_split_rem]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_rw [hloc_pack]; ir_sep_rw [hrem_pack]
          ir_alloca_reclaim (ab 0), 388, [4, 8, 8, 8, 176, 8, 1, 7, 4, 2, 74, 8, 2, 14, 8, 2, 38, 8, 8]
          exact tr_ret_7 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn _ (by
            rw [hextr]; dsimp only [TripleRatchetResultOwn, TripleRatchetOwn, IdentityKeyAt, PublicKeyAt]
            have hpq_pack : (ptsToU64 (sretPtr + 176#64) .full (BitVec.ofNat 64 pqCap) ∗
                ptsToU64 (sretPtr + 176#64 + 8#64) .full pqBuf ∗
                ptsToU64 (sretPtr + 192#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
                (if pqCap = 0 then emp
                 else ptsTo pqBuf .full sd.pqRatchetState ∗
                   ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length) (pqCap - sd.pqRatchetState.length) ∗
                   m.Block pqBuf pqCap)) ⊢
                RustVecU8Own m.Block (sretPtr + 0xb0#64) .full sd.pqRatchetState := by
              dsimp only [RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro _ pqCap)
              refine Entails.trans ?_ (sepExists_intro _ pqBuf)
              rw [pure_eq_emp ⟨by bv_omega, hpqLenLe, hpqCap63, hpqBuf, hpqBufBnd⟩, emp_sepConj]
              simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
            rw [pure_eq_emp hsret264, pure_eq_emp (show (sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
              pure_eq_emp (show (sretPtr + 0xe8#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
              emp_sepConj, emp_sepConj, emp_sepConj]
            refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (hrsPack sretPtr (by bv_omega) hrcWf)))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hpq_pack)))
            simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm)
      · exfalso; revert hne; decide

/-! ## 4. Shared `B11` Post-Call Dispatcher & `B9 → B10 → B11` (`none` / `some sc`) -/

private theorem tr_b11_after_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (rcCap pqCap : Nat) (rcBuf pqBuf : BitVec 64)
    (rsTail152 : List (BitVec 8)) (optSc : Option SenderChain)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64) (hrsTail152 : rsTail152.length = 152)
    (hpqCap63 : pqCap < 2 ^ 63) (hpqLenLe : sd.pqRatchetState.length ≤ pqCap)
    (hpqBuf : pqBuf ≠ 0#64) (hpqBufBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hrk32 : sd.rootKey.length = 32)
    (hoptSc : protoOptSenderChainDecode sd.senderChain = .ok optSc)
    (hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hrsPack : ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 →
      ProtoReceiverChainsWf sd.receiverChains →
      (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
          leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
      RatchetStateOwn m.Block p .full
        ⟨bytesToKey32 sd.rootKey, optSc,
         sd.receiverChains.filterMap protoReceiverChainDecode?,
         sd.previousCounter, trMaxForwardJumps selfSession⟩)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    {onRet onTailRet : List VDec.IR.Val → SepProp → Prop}
    (env : List VDec.IR.Val)
    (h28 : VDec.IR.envGet env 27 = .i64 (BitVec.ofNat 64 sd.pqRatchetState.length))
    (h27 : VDec.IR.envGet env 26 = .i64 pqBuf)
    (h26 : VDec.IR.envGet env 25 = .i64 statePtr)
    (h25 : VDec.IR.envGet env 24 = .i64 sretPtr)
    (h24 : VDec.IR.envGet env 23 = .i64 (BitVec.ofNat 64 pqCap)) :
    VDec.IR.wpOps (trCallees m statePtr sd) ab
      [.pure (.allocaAddr 0 388) [], .pure (.const64 0xffffffffffffffc0#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.allocaAddr 0 388) [], .pure (.const64 0xffffffffffffffc9#64) [],
       .pure .add64 [1, 0], .load .B8 false false 0,
       .pure (.const32 0x1#32) [], .pure .sub32 [5, 0], .pure .subFlags32 [6, 1],
       .pure .zext32to64 [3], .pure .zext32to64 [4]]
      env
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (trSessionAfter sd) ∗
        ptsTo (ab 0 + 28#64) .full
          (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
           leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full sd.pqRatchetState ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length) (pqCap - sd.pqRatchetState.length) ∗
           m.Block pqBuf pqCap) ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 204#64) 120 ∗
        CurvePubKeyResultOwn (ab 0 + 324#64) .full (PublicKey.deserialize sd.localIdentityPublic) ∗
        ptsToUninit (ab 0 + 364#64) 24)
      (fun env' P' => VDec.IR.wpTerm (trCallees m statePtr sd)
        (fun bid args Q => IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
          (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
          bid args Q
          (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn))
        onRet
        (.condBr (.flags .NE 2) 20 [40, 39, 38, 37, 1, 36] 12 [0, 37, 36, 39]) env' P'
        tripleRatchetFromSessIR.allocas ab onTailRet) := by
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  cases hdes_loc : PublicKey.deserialize sd.localIdentityPublic with
  | ok locPk =>
    have hloc_ik : decodeIdentityKey sd.localIdentityPublic = .ok ⟨locPk⟩ := by
      simp [decodeIdentityKey, hdes_loc]; rfl
    have hloc_len : locPk.bytes.toList.length = 32 := by simp
    rcases list_eq_ofFn_32 hloc_len with ⟨lk, hlk_eq⟩
    have hpeek : CurvePubKeyResultOwn (ab 0 + 324#64) .full (.ok locPk) =
        (∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 324#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
          ptsToU8 (ab 0 + 324#64) .full 0#8 ∗
          (⌜(ab 0 + 324#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsTo (ab 0 + 325#64) .full (locPk.bytes.toList.take 8) ∗
            ptsToU8 (ab 0 + 333#64) .full (locPk.bytes.toList[8]'(by omega)) ∗
            ptsTo (ab 0 + 334#64) .full (locPk.bytes.toList.drop 9)) ∗
          ptsTo (ab 0 + 324#64 + 33#64) .full pad7) := by
      dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; congr 1; funext pad7; congr 1; congr 1; congr 1; congr 1
      have hsp1 := ptsTo_split_n (ab 0 + 324#64 + 1#64) .full 8 locPk.bytes.toList (by omega) (by omega)
      have hdrop8 : locPk.bytes.toList.drop 8 = (locPk.bytes.toList[8]'(by omega)) :: locPk.bytes.toList.drop 9 := by
        have hk : (List.ofFn lk).drop 8 = lk 8 :: (List.ofFn lk).drop 9 := by rw [list_ofFn_32]; rfl
        have he8 : locPk.bytes.toList[8]'(by omega) = lk 8 := by simp [hlk_eq]
        rw [he8, hlk_eq]; exact hk
      have hsp2 := ptsTo_cons_eq (ab 0 + 324#64 + 1#64 + 8#64) .full
        (locPk.bytes.toList[8]'(by omega)) (locPk.bytes.toList.drop 9) (by simp [hloc_len])
      rw [hsp1, hdrop8, hsp2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hpeek]; ir_exists pad7; ir_pure_left hcpk_p; ir_pure_left hpk_p
    ir_steps; ir_branch_bv hne
    · have hrepack : (ptsToU8 (ab 0 + 324#64) .full 0#8 ∗
          ptsTo (ab 0 + 325#64) .full (locPk.bytes.toList.take 8) ∗
          ptsToU8 (ab 0 + 333#64) .full (locPk.bytes.toList[8]'(by omega)) ∗
          ptsTo (ab 0 + 334#64) .full (locPk.bytes.toList.drop 9) ∗
          ptsTo (ab 0 + 324#64 + 33#64) .full pad7) ⊢
          CurvePubKeyResultOwn (ab 0 + 324#64) .full (.ok locPk) := by
        rw [hpeek]; refine Entails.trans ?_ (sepExists_intro _ pad7)
        refine AtomSep.pure_sepConj_intro_left hcpk_p ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hpk_p Entails.rfl)))
        sep_perm
      simp only [h28, h27, h26, h25, h24]
      ir_sep_apply hrepack
      exact IRReaches.conseq (by sep_perm)
        (tr_b20_ok m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
          rcCap pqCap rcBuf pqBuf rsTail152 optSc locPk hab hsret264 hrsTail152
          hpqCap63 hpqLenLe hpqBuf hpqBufBnd hrk32 hoptSc hloc_ik hsessAfter hrsPack hrcs)
    · exfalso; revert hne; decide
  | error eLoc =>
    have hloc_err : decodeIdentityKey sd.localIdentityPublic = .error eLoc := by
      simp [decodeIdentityKey, hdes_loc]; rfl
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk_beq, hoptSc, hloc_err]
    have hpeek_err : CurvePubKeyResultOwn (ab 0 + 324#64) .full (.error eLoc) ⊢
        ∃ₛ b333 : BitVec 8, ∃ₛ R : SepProp,
          ⌜(ptsToU8 (ab 0 + 324#64) .full 1#8 ∗ ptsToU8 (ab 0 + 333#64) .full b333 ∗ R) ⊢
            CurvePubKeyResultOwn (ab 0 + 324#64) .full (.error eLoc)⌝ ∗
          ptsToU8 (ab 0 + 324#64) .full 1#8 ∗ ptsToU8 (ab 0 + 333#64) .full b333 ∗ R := by
      cases eLoc with
      | noKeyTypeIdentifier =>
        dsimp only [CurvePubKeyResultOwn]
        apply AtomSep.sepExists_elim; intro pad7; apply AtomSep.sepExists_elim; intro tail24
        apply AtomSep.pure_sepConj_elim_left; intro ⟨hb, hp7, ht24⟩
        have h0 : ptsToU64 (ab 0 + 324#64 + 8#64) .full 0#64 =
            (ptsToU8 (ab 0 + 332#64) .full 0#8 ∗ ptsToU8 (ab 0 + 333#64) .full 0#8 ∗
             ptsTo (ab 0 + 334#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
          dsimp only [ptsToU64]
          rw [show leBytes64 0#64 = 0#8 :: 0#8 :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
            ptsTo_cons_eq _ .full 0#8 _ (by decide), ptsTo_cons_eq _ .full 0#8 _ (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro _ 0#8)
        refine Entails.trans ?_ (sepExists_intro _
          (ptsTo (ab 0 + 324#64 + 1#64) .full pad7 ∗ ptsToU8 (ab 0 + 332#64) .full 0#8 ∗
           ptsTo (ab 0 + 334#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
           ptsTo (ab 0 + 324#64 + 16#64) .full tail24))
        apply AtomSep.pure_sepConj_intro_left
        · refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail24)
          rw [pure_eq_emp ⟨hb, hp7, ht24⟩, emp_sepConj, h0]; sep_perm
        · rw [h0]; sep_perm
      | badKeyType bt =>
        dsimp only [CurvePubKeyResultOwn]
        apply AtomSep.sepExists_elim; intro pad7; apply AtomSep.sepExists_elim; intro tail30
        apply AtomSep.pure_sepConj_elim_left; intro ⟨hb, hp7, ht30⟩
        have hcons := ptsTo_cons_eq (ab 0 + 324#64 + 8#64) .full 1#8 [bt] (by simp)
        rw [show ab 0 + 324#64 + 8#64 + 1#64 = ab 0 + 333#64 by bv_omega] at hcons; dsimp only [ptsToU8] at hcons
        refine Entails.trans ?_ (sepExists_intro _ bt)
        refine Entails.trans ?_ (sepExists_intro _
          (ptsTo (ab 0 + 324#64 + 1#64) .full pad7 ∗ ptsTo (ab 0 + 324#64 + 8#64) .full [1#8] ∗
           ptsTo (ab 0 + 324#64 + 10#64) .full tail30))
        apply AtomSep.pure_sepConj_intro_left
        · refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail30)
          rw [pure_eq_emp ⟨hb, hp7, ht30⟩, emp_sepConj, hcons]; dsimp only [ptsToU8]; sep_perm
        · rw [hcons]; dsimp only [ptsToU8]; sep_perm
      | badKeyLength bl =>
        dsimp only [CurvePubKeyResultOwn]
        apply AtomSep.sepExists_elim; intro pad7; apply AtomSep.sepExists_elim; intro tail16
        apply AtomSep.pure_sepConj_elim_left; intro ⟨hb, hp7, ht16⟩
        have h2 : ptsToU64 (ab 0 + 324#64 + 8#64) .full 2#64 =
            (ptsToU8 (ab 0 + 332#64) .full 2#8 ∗ ptsToU8 (ab 0 + 333#64) .full 0#8 ∗
             ptsTo (ab 0 + 334#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
          dsimp only [ptsToU64]
          rw [show leBytes64 2#64 = 2#8 :: 0#8 :: [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
            ptsTo_cons_eq _ .full 2#8 _ (by decide), ptsTo_cons_eq _ .full 0#8 _ (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro _ 0#8)
        refine Entails.trans ?_ (sepExists_intro _
          (ptsTo (ab 0 + 324#64 + 1#64) .full pad7 ∗ ptsToU8 (ab 0 + 332#64) .full 2#8 ∗
           ptsTo (ab 0 + 334#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
           ptsToU64 (ab 0 + 324#64 + 16#64) .full (BitVec.ofNat 64 bl) ∗
           ptsTo (ab 0 + 324#64 + 24#64) .full tail16))
        apply AtomSep.pure_sepConj_intro_left
        · refine Entails.trans ?_ (sepExists_intro _ pad7); refine Entails.trans ?_ (sepExists_intro _ tail16)
          rw [pure_eq_emp ⟨hb, hp7, ht16⟩, emp_sepConj, h2]; sep_perm
        · rw [h2]; sep_perm
      | _ => dsimp only [CurvePubKeyResultOwn]; exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (AtomSep.pure_sepConj_elim_left False.elim)
    refine VDec.IR.wpOps.conseq (Entails.trans (by sep_perm) (sepConj_mono_left _ hpeek_err)) ?_
    ir_exists b333; ir_exists Rerr; ir_pure_left hRerr
    ir_steps; ir_branch_bv hne
    · exfalso; revert hne; decide
    · have hrs_split : ptsTo (ab 0 + 28#64) .full
          (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
           leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) =
          (ptsTo (ab 0 + 28#64) .full
            (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
             leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
           ptsTo (ab 0 + 52#64) .full rsTail152) := by
        have ha := ptsTo_append (addr := ab 0 + 28#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length))
          (bs2 := rsTail152) (by simp [hrsTail152])
        rw [show (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)).length = 24 by simp,
          show ab 0 + 28#64 + 24#64 = ab 0 + 52#64 by bv_omega] at ha; exact ha
      ir_sep_rw [hrs_split]
      ir_alloca_reclaim (ab 0 + 52#64), 272, [152, 120]
      refine IRReaches.bupd (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ (pq_vec_forget_bupd pqCap pqBuf sd.pqRatchetState hpqLenLe hpqBufBnd))
          (bupd_frame_r _ _))) ?_
      simp only [h27, h25, h24]
      ir_sep_apply (vecProtoChainOwn_of_bytes m.Block (ab 0 + 28#64) rcCap rcBuf sd.receiverChains
        (tr_ab0_off_bound hab (off := 28) (len := 24) (by omega)))
      ir_sep_apply hRerr
      exact IRReaches.conseq (by sep_perm)
        (tr_b12_err_ok m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
          pqCap pqBuf eLoc b333 hab hsret264 hpqCap63 hpqBuf hextr)

private theorem tr_ab0_split_b9 (ab : AllocaId → BitVec 64) :
    ptsToUninit (ab 0) 252 =
      (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 16 ∗ ptsToUninit (ab 0 + 44#64) 16 ∗
       ptsToUninit (ab 0 + 60#64) 16 ∗ ptsToUninit (ab 0 + 76#64) 8 ∗ ptsToUninit (ab 0 + 84#64) 4 ∗
       ptsToUninit (ab 0 + 88#64) 1 ∗ ptsToUninit (ab 0 + 89#64) 4 ∗ ptsToUninit (ab 0 + 93#64) 2 ∗
       ptsToUninit (ab 0 + 95#64) 8 ∗ ptsToUninit (ab 0 + 103#64) 16 ∗ ptsToUninit (ab 0 + 119#64) 1 ∗
       ptsToUninit (ab 0 + 120#64) 4 ∗ ptsToUninit (ab 0 + 124#64) 8 ∗ ptsToUninit (ab 0 + 132#64) 2 ∗
       ptsToUninit (ab 0 + 134#64) 1 ∗ ptsToUninit (ab 0 + 135#64) 4 ∗ ptsToUninit (ab 0 + 139#64) 1 ∗
       ptsToUninit (ab 0 + 140#64) 2 ∗ ptsToUninit (ab 0 + 142#64) 1 ∗ ptsToUninit (ab 0 + 143#64) 8 ∗
       ptsToUninit (ab 0 + 151#64) 1 ∗ ptsToUninit (ab 0 + 152#64) 4 ∗ ptsToUninit (ab 0 + 156#64) 7 ∗
       ptsToUninit (ab 0 + 163#64) 8 ∗ ptsToUninit (ab 0 + 171#64) 8 ∗ ptsToUninit (ab 0 + 179#64) 8 ∗
       ptsToUninit (ab 0 + 187#64) 1 ∗ ptsToUninit (ab 0 + 188#64) 8 ∗ ptsToUninit (ab 0 + 196#64) 4 ∗
       ptsToUninit (ab 0 + 200#64) 4 ∗ ptsToUninit (ab 0 + 204#64) 24 ∗ ptsToUninit (ab 0 + 228#64) 8 ∗
       ptsToUninit (ab 0 + 236#64) 1 ∗ ptsToUninit (ab 0 + 237#64) 7 ∗ ptsToUninit (ab 0 + 244#64) 7 ∗
       ptsToUninit (ab 0 + 251#64) 1) := by
  close_uninit_split

private theorem tr_b10_split_228 (p : BitVec 64) (rk : Fin 32 → BitVec 8) :
    ptsToU64 p .full (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0) =
      (ptsToU32 p .full (word32OfBytesLE [rk 23, rk 24, rk 25, rk 26] 0) ∗
       AtomSep.ptsToU16 (p + 4#64) .full (word16OfBytesLE [rk 27, rk 28] 0) ∗
       ptsTo (p + 6#64) .full [rk 29, rk 30]) := by
  dsimp only [ptsToU64, ptsToU32, AtomSep.ptsToU16]; rw [le64_w64, le32_w32, le16_w16]
  simp only [← sepConj_assoc]
  rw [ptsTo_join_step (by simp) (by simp), show p + 6#64 = p + 6#64 from rfl,
    ptsTo_join_step (by simp) (by simp)]; rfl

private theorem tr_pq_empty_pack {block : BitVec 64 → Nat → SepProp}
    (statePtr : BitVec 64) (hsd344 : statePtr.toNat + 344 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 120#64) .full 0#64 ∗
      ptsToU64 (statePtr + 120#64 + 8#64) .full (BitVec.zeroExtend 64 1#32) ∗
      ptsToU64 (statePtr + 136#64) .full 0#64) ⊢
    RustVecU8Own block (statePtr + 0x78#64) .full [] := by
  rw [show BitVec.zeroExtend 64 1#32 = 1#64 by decide,
    show statePtr + 120#64 = statePtr + 0x78#64 from rfl,
    show statePtr + 136#64 = statePtr + 0x78#64 + 16#64 by bv_omega]
  dsimp only [ptsToU64]; rw [← sepConj_assoc, ptsTo_join_step (len_le64 _) (by decide)]
  exact pack_empty_vec_u8 block (statePtr + 0x78#64) (by bv_omega)

set_option maxHeartbeats 400000 in
private theorem tr_b9_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (rcCap : Nat) (rcBuf : BitVec 64) (rk : Fin 32 → BitVec 8)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : BitVec 64) (u10 : BitVec 128) (u11 u12 u13 : BitVec 64)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_none : sd.senderChain = none) (hrcCap63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      9 [.i64 statePtr, .i64 sretPtr, .i64 selfSessWord, .i64 u0, .i64 u1, .i64 u2, .i64 u3,
         .i64 u4, .i64 u5, .i64 u6,
         .i64 (word64OfBytesLE [rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14] 0),
         .i64 (word64OfBytesLE [rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21, rk 22] 0),
         .i64 0#64, .i64 u7, .i64 u8, .i64 u9, .v128 u10, .i64 u11, .i64 u12, .i64 u13]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 252 ∗
        ptsToU64 (ab 0 + 252#64) .full (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0) ∗
        ptsToU8 (ab 0 + 260#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 261#64) 7 ∗
        ptsTo (ab 0 + 268#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
        ptsToUninit (ab 0 + 275#64) 49 ∗
        ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 332#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToUninit (ab 0 + 348#64) 40)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hoptSc : protoOptSenderChainDecode sd.senderChain = .ok none := by rw [hsc_none]; rfl
  have hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
    unfold trSessionAfter; simp [hrk_beq, hoptSc]
  ir_enter
  dsimp only [SessionStructureOwn]; ir_pure_left hsd344
  ir_sep_apply (open_vec_at statePtr sd.localIdentityPublic)
  ir_exists locCap; ir_exists locBuf; ir_pure_left hloc_p
  ir_sep_apply (open_vec_at (statePtr + 0x78#64) sd.pqRatchetState)
  ir_exists pqCap; ir_exists pqBuf; ir_pure_left hpq_p
  ir_sep_rw [tr_ab0_split_b9 ab]
  ir_sep_rw [show ptsToUninit (ab 0 + 275#64) 49 =
    (ptsToUninit (ab 0 + 275#64) 1 ∗ ptsToUninit (ab 0 + 276#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 1 ∗
     ptsToUninit (ab 0 + 285#64) 7 ∗ ptsToUninit (ab 0 + 292#64) 4 ∗ ptsToUninit (ab 0 + 296#64) 2 ∗
     ptsToUninit (ab 0 + 298#64) 2 ∗ ptsToUninit (ab 0 + 300#64) 8 ∗ ptsToUninit (ab 0 + 308#64) 1 ∗
     ptsToUninit (ab 0 + 309#64) 15) by
    close_uninit_split]
  ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_steps
  ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 244#64)]
  ir_steps
  rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
        rw [le32_w32]; rfl,
      show ab 0 + BitVec.ofInt 64 28 + 219#64 = ab 0 + 244#64 + 3#64 by bv_omega]
  ir_branch_bv hrc_niche
  · exfalso; have hne := ofNat64_add_one_ne_zero hrcCap63
    have heq : BitVec.ofNat 64 rcCap + 1#64 = 0#64 := by simpa [ConditionHolds, AtomSep.addPState] using hrc_niche
    simp [heq] at hne
  · ir_enter
    ir_materialize_uninit (ab 0 + 276#64), u276, hu276
    ir_materialize_uninit (ab 0 + 284#64), u284, hu284
    ir_materialize_uninit (ab 0 + 292#64), u292, hu292
    ir_materialize_uninit (ab 0 + 296#64), u296, hu296
    ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
    rcases u284 with _ | ⟨g284, _ | _⟩ <;> simp at hu284
    ir_sep_rw [show ptsTo (ab 0 + 276#64) .full u276 = ptsToU64 (ab 0 + 276#64) .full (word64OfBytesLE u276 0) by
      rcases u276 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hu276
      dsimp only [ptsToU64]; rw [le64_w64]]
    ir_sep_rw [show ptsTo (ab 0 + 284#64) .full [g284] = ptsToU8 (ab 0 + 284#64) .full g284 from rfl]
    ir_sep_rw [show ptsTo (ab 0 + 292#64) .full u292 = ptsToU32 (ab 0 + 292#64) .full (word32OfBytesLE u292 0) by
      rcases u292 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hu292
      dsimp only [ptsToU32]; rw [le32_w32]]
    ir_sep_rw [show ptsTo (ab 0 + 296#64) .full u296 = AtomSep.ptsToU16 (ab 0 + 296#64) .full (word16OfBytesLE u296 0) by
      rcases u296 with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hu296
      dsimp only [AtomSep.ptsToU16]; rw [le16_w16]]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_steps
    ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 156#64)]
    ir_steps
    rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
          rw [le32_w32]; rfl,
        show ab 0 + BitVec.ofInt 64 28 + 131#64 = ab 0 + 156#64 + 3#64 by bv_omega,
        show List.drop 2 (List.drop 4 (leBytes64 (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0))) =
          [rk 29, rk 30] by rw [le64_w64]; rfl]
    ir_enter; ir_steps
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 156#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_alloca_reclaim (ab 0 + 204#64), 184, [24, 4, 2, 2, 1, 7, 7, 1, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 8, 1, 15, 8, 8, 8, 40]
    ir_sep_rw [show ptsToUninit (ab 0 + 204#64) 184 =
      (ptsToUninit (ab 0 + 204#64) 120 ∗ ptsToUninit (ab 0 + 324#64) 40 ∗ ptsToUninit (ab 0 + 364#64) 24) by
      close_uninit_split]
    ir_sep_apply (vec_slice_open (block := m.Block) locCap locBuf sd.localIdentityPublic hloc_p.2.1)
    refine wpOps_call_deser 3 (.inr rfl) 0 21 28 (ab 0 + 324#64) locBuf .full sd.localIdentityPublic
      rfl rfl rfl ⟨by omega, tr_ab0_off_bound hab (off := 324) (len := 40) (by omega), by omega⟩
      (by sep_frame; exact Entails.rfl) ?_
    ir_sep_rw [ptsToU64_split_u32 (ab 0 + 44#64 + 8#64) .full 0#64]
    ir_sep_rw [show ptsToU64 (ab 0 + 188#64) .full
        (if ConditionHolds .EQ (AtomSep.subPState (BitVec.truncate 32 selfSessWord) 0#32)
         then BitVec.zeroExtend 64 25000#32 else ~~~0#64) =
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) by
      rw [tr_csinv_maxForwardJumps selfSessWord selfSession hself]]
    ir_sep_rw [show ptsToU8 (ab 0 + 187#64) .full
        (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (rk 31))))))) =
      ptsToU8 (ab 0 + 187#64) .full (rk 31) by congr 1; bv_omega]
    ir_sep_rw [show ptsToU32 (ab 0 + 196#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.previousCounter)) =
      ptsToU32 (ab 0 + 196#64) .full sd.previousCounter by congr 1; bv_omega]
    have hrk_pack : (ptsTo (ab 0 + 156#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
        ptsToU64 (ab 0 + 163#64) .full (word64OfBytesLE [rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14] 0) ∗
        ptsToU64 (ab 0 + 171#64) .full (word64OfBytesLE [rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21, rk 22] 0) ∗
        ptsToU64 (ab 0 + 179#64) .full (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0) ∗
        ptsToU8 (ab 0 + 187#64) .full (rk 31)) =
        ptsTo (ab 0 + 156#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) := by
      rw [keyToBytes32_bytesToKey32 hrk32, hrk_eq, ptsTo_split_rk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hrk_pack]
    set tail100 : List (BitVec 8) :=
      leBytes32 (BitVec.truncate 32 (0#64 >>> 32)) ++
      leBytes64 u7 ++ leBytes64 u8 ++ leBytes64 u6 ++ leBytes32 (BitVec.truncate 32 u0) ++
      [BitVec.truncate 8 u9] ++
      leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE u292 0))) ++
      leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE u296 0))))) ++
      leBytes64 u2 ++ leBytes128 u10 ++
      [BitVec.truncate 8 u11] ++ leBytes32 (BitVec.truncate 32 u12) ++ leBytes64 u13 ++
      leBytes16 (BitVec.truncate 16 u1) ++
      [BitVec.truncate 8 (BitVec.truncate 32 u1 >>> 16)] ++ leBytes32 (BitVec.truncate 32 u3) ++
      [BitVec.truncate 8 (u3 >>> 32)] ++
      leBytes16 (BitVec.truncate 16 u4) ++
      [BitVec.truncate 8 (BitVec.truncate 32 u4 >>> 16)] ++
      leBytes64 (word64OfBytesLE u276 0) ++ [BitVec.truncate 8 (BitVec.zeroExtend 32 g284 &&& 255#32)] ++
      leBytes32 (BitVec.truncate 32 u5)
    have htail100_len : tail100.length = 100 := by simp [tail100]
    have htail100_eq : (ptsToU32 (ab 0 + 44#64 + 8#64 + 4#64) .full (BitVec.truncate 32 (0#64 >>> 32)) ∗
        ptsToU64 (ab 0 + 60#64) .full u7 ∗ ptsToU64 (ab 0 + 60#64 + 8#64) .full u8 ∗
        ptsToU64 (ab 0 + 76#64) .full u6 ∗ ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 u0) ∗
        ptsToU8 (ab 0 + 88#64) .full (BitVec.truncate 8 u9) ∗
        ptsToU32 (ab 0 + 89#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE u292 0))) ∗
        AtomSep.ptsToU16 (ab 0 + 93#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE u296 0))))) ∗
        ptsToU64 (ab 0 + 95#64) .full u2 ∗ ptsTo (ab 0 + 103#64) .full (leBytes128 u10) ∗
        ptsToU8 (ab 0 + 119#64) .full (BitVec.truncate 8 u11) ∗
        ptsToU32 (ab 0 + 120#64) .full (BitVec.truncate 32 u12) ∗ ptsToU64 (ab 0 + 124#64) .full u13 ∗
        AtomSep.ptsToU16 (ab 0 + 132#64) .full (BitVec.truncate 16 u1) ∗
        ptsToU8 (ab 0 + 134#64) .full (BitVec.truncate 8 (BitVec.truncate 32 u1 >>> 16)) ∗
        ptsToU32 (ab 0 + 135#64) .full (BitVec.truncate 32 u3) ∗
        ptsToU8 (ab 0 + 139#64) .full (BitVec.truncate 8 (u3 >>> 32)) ∗
        AtomSep.ptsToU16 (ab 0 + 140#64) .full (BitVec.truncate 16 u4) ∗
        ptsToU8 (ab 0 + 142#64) .full (BitVec.truncate 8 (BitVec.truncate 32 u4 >>> 16)) ∗
        ptsToU64 (ab 0 + 143#64) .full (word64OfBytesLE u276 0) ∗
        ptsToU8 (ab 0 + 151#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 g284 &&& 255#32)) ∗
        ptsToU32 (ab 0 + 152#64) .full (BitVec.truncate 32 u5)) = ptsTo (ab 0 + 56#64) .full tail100 := by
      dsimp only [tail100, ptsToU32, ptsToU64, AtomSep.ptsToU16, ptsToU8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
      repeat' (rw [ptsTo_join_off (by simp) (by simp)]; try simp only [List.append_assoc])
    rw [AtomSep.Pure.word32OfBytesLE_leBytes32, AtomSep.Pure.word16OfBytesLE_leBytes16]
    ir_sep_rw [htail100_eq]
    set rsTail152 : List (BitVec 8) :=
      leBytes32 0#32 ++ tail100 ++ CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
      leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4
    have hrsTail152_len : rsTail152.length = 152 := by simp [rsTail152, htail100_len, hpad4]
    have hrs176_eq : (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (ab 0 + 28#64 + 8#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToU32 (ab 0 + 44#64 + 8#64) .full (BitVec.truncate 32 0#64) ∗
        ptsTo (ab 0 + 56#64) .full tail100 ∗
        ptsTo (ab 0 + 156#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
        ptsToU32 (ab 0 + 196#64) .full sd.previousCounter ∗ ptsTo (ab 0 + 200#64) .full pad4) =
        ptsTo (ab 0 + 28#64) .full
          (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
           leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) := by
      dsimp only [rsTail152, ptsToU64, ptsToU32]; rw [show BitVec.truncate 32 0#64 = 0#32 from rfl]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
      repeat' (rw [ptsTo_join_off (by simp [htail100_len]) (by simp [htail100_len, hpad4])]; try simp only [List.append_assoc])
    ir_sep_rw [hrs176_eq]
    have hrsPack : ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 → ProtoReceiverChainsWf sd.receiverChains →
        (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
          VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
        RatchetStateOwn m.Block p .full
          ⟨bytesToKey32 sd.rootKey, none, sd.receiverChains.filterMap protoReceiverChainDecode?,
           sd.previousCounter, trMaxForwardJumps selfSession⟩ := fun p hp176 hwf => by
      have hsplit : ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) =
          (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
              leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
           ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full tail100 ∗
           ptsTo (p + 128#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
           ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
           ptsToU32 (p + 168#64) .full sd.previousCounter ∗ ptsTo (p + 172#64) .full pad4) := by
        dsimp only [rsTail152, ptsToU32, ptsToU64]; simp only [← sepConj_assoc]
        repeat' (rw [ptsTo_join_step (by simp [htail100_len]) (by simp [htail100_len, hpad4])]; try simp only [List.append_assoc])
      rw [hsplit]; dsimp only [RatchetStateOwn, OptSenderChainAt]; rw [map_ofReceiverChain_filterMap hwf]
      refine Entails.trans ?_ (sepExists_intro _ pad4); rw [pure_eq_emp ⟨hp176, hpad4⟩, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (vecProtoChainOwn_of_bytes m.Block p rcCap rcBuf sd.receiverChains (by bv_omega)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ tail100)))
      rw [pure_eq_emp ⟨by bv_omega, htail100_len⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
    refine VDec.IR.wpOps.conseq ?_
      (tr_b11_after_call m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
        rcCap pqCap rcBuf pqBuf rsTail152 none hab hsret264 hrsTail152_len
        hpq_p.2.2.1 hpq_p.2.1 hpq_p.2.2.2.1 hpq_p.2.2.2.2 hrk32 hoptSc hsessAfter hrsPack hrcs
        _ rfl rfl rfl rfl rfl)
    rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [pure_eq_emp hsd344, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
      (vec_slice_close statePtr locCap locBuf sd.localIdentityPublic hloc_p))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (tr_pq_empty_pack statePtr hsd344)))))))))
    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm

set_option maxHeartbeats 400000 in
private theorem tr_b9_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64) (sd : ProtoSessionData) (selfSession : Bool)
    (pa sa pn sln sn : Nat) (rcCap : Nat) (rcBuf : BitVec 64)
    (rk sr sk ck : Fin 32 → BitVec 8) (ch : ProtoChainData) (srPk : PublicKey) (ckData : ProtoChainKeyData)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrk32 : sd.rootKey.length = 32) (hrk_eq : sd.rootKey = List.ofFn rk)
    (hsc_some : sd.senderChain = some ch)
    (hsr_des : PublicKey.deserialize ch.senderRatchetKey = .ok srPk) (hsr_eq : srPk.bytes.toList = List.ofFn sr)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32) (hsk_eq : ch.senderRatchetKeyPrivate = List.ofFn sk)
    (hck_some : ch.chainKey = some ckData)
    (hck32 : ckData.key.length = 32) (hck_eq : ckData.key = List.ofFn ck)
    (hrcCap63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      9 [.i64 statePtr, .i64 sretPtr,
         .i64 (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord)),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE [sr 28, sr 29, sr 30, sr 31] 0)),
         .i64 (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0 >>> (40 % 64)),
         .i64 (word64OfBytesLE [sk 7, sk 8, sk 9, sk 10, sk 11, sk 12, sk 13, sk 14] 0),
         .i64 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0),
         .i64 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0 >>> (40 % 64)),
         .i64 (BitVec.zeroExtend 64 ckData.index),
         .i64 (BitVec.truncate 64 (((BitVec.zeroExtend 64 (word32OfBytesLE [sr 23, sr 24, sr 25, sr 26] 0) |||
            BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sr 27)) <<< 32) ++
            word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0) >>> (40 % 64))),
         .i64 (word64OfBytesLE [rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14] 0),
         .i64 (word64OfBytesLE [rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21, rk 22] 0),
         .i64 (1#64 ||| BitVec.zeroExtend 64 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) <<< 32),
         .i64 (word64OfBytesLE [sr 4, sr 5, sr 6, sr 7, sr 8, sr 9, sr 10, sr 11] 0),
         .i64 (word64OfBytesLE [sr 12, sr 13, sr 14, sr 15, sr 16, sr 17, sr 18, sr 19] 0),
         .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0) &&& 4294967288#32)),
         .v128 (word128OfBytesLE
           [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22,
            sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0),
         .i64 (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
           (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))) 0 5),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0)),
         .i64 (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0)]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full { sd with receiverChains := [] } ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 252 ∗
        ptsToU64 (ab 0 + 252#64) .full (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0) ∗
        ptsToU8 (ab 0 + 260#64) .full (rk 31) ∗ ptsToUninit (ab 0 + 261#64) 7 ∗
        ptsTo (ab 0 + 268#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
        ptsToUninit (ab 0 + 275#64) 1 ∗
        ptsToU64 (ab 0 + 276#64) .full (word64OfBytesLE [ck 23, ck 24, ck 25, ck 26, ck 27, ck 28, ck 29, ck 30] 0) ∗
        ptsToU8 (ab 0 + 284#64) .full (ck 31) ∗ ptsToUninit (ab 0 + 285#64) 7 ∗
        ptsToU32 (ab 0 + 292#64) .full (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 296#64) .full (word16OfBytesLE [sk 5, sk 6] 0) ∗
        ptsToUninit (ab 0 + 298#64) 26 ∗
        ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 332#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToUninit (ab 0 + 348#64) 40)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  let sc : SenderChain :=
    ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
     ⟨bytesToKey32 ckData.key, ckData.index⟩⟩
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  have hoptSc : protoOptSenderChainDecode sd.senderChain = .ok (some sc) := by
    simp [hsc_some, protoOptSenderChainDecode, protoSenderChainDecode,
      curveKeyPairDecode, protoChainKeyDecode, hsr_des, hsk32, hck_some, hck32, sc]
  have hsessAfter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
    unfold trSessionAfter; simp [hrk_beq, hoptSc]
  ir_enter
  dsimp only [SessionStructureOwn]; ir_pure_left hsd344
  ir_sep_apply (open_vec_at statePtr sd.localIdentityPublic)
  ir_exists locCap; ir_exists locBuf; ir_pure_left hloc_p
  ir_sep_apply (open_vec_at (statePtr + 0x78#64) sd.pqRatchetState)
  ir_exists pqCap; ir_exists pqBuf; ir_pure_left hpq_p
  ir_sep_rw [tr_ab0_split_b9 ab]
  ir_sep_rw [show ptsToUninit (ab 0 + 298#64) 26 =
    (ptsToUninit (ab 0 + 298#64) 2 ∗ ptsToUninit (ab 0 + 300#64) 8 ∗
     ptsToUninit (ab 0 + 308#64) 1 ∗ ptsToUninit (ab 0 + 309#64) 15) by
    close_uninit_split]
  ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_steps
  ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
  ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 244#64)]
  ir_steps
  rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
        rw [le32_w32]; rfl,
      show ab 0 + BitVec.ofInt 64 28 + 219#64 = ab 0 + 244#64 + 3#64 by bv_omega]
  ir_branch_bv hrc_niche
  · exfalso; have hne := ofNat64_add_one_ne_zero hrcCap63
    have heq : BitVec.ofNat 64 rcCap + 1#64 = 0#64 := by simpa [ConditionHolds, AtomSep.addPState] using hrc_niche
    simp [heq] at hne
  · ir_enter
    ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_lo (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_steps
    ir_sep_rw [← ptsTo_split_7b_lo (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 156#64)]
    ir_steps
    rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
          rw [le32_w32]; rfl,
        show ab 0 + BitVec.ofInt 64 28 + 131#64 = ab 0 + 156#64 + 3#64 by bv_omega,
        show List.drop 2 (List.drop 4 (leBytes64 (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0))) =
          [rk 29, rk 30] by rw [le64_w64]; rfl]
    ir_enter; ir_steps
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 156#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 244#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    ir_alloca_reclaim (ab 0 + 204#64), 184, [24, 4, 2, 2, 1, 7, 7, 1, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 8, 1, 15, 8, 8, 8, 40]
    ir_sep_rw [show ptsToUninit (ab 0 + 204#64) 184 =
      (ptsToUninit (ab 0 + 204#64) 120 ∗ ptsToUninit (ab 0 + 324#64) 40 ∗ ptsToUninit (ab 0 + 364#64) 24) by
      close_uninit_split]
    ir_sep_apply (vec_slice_open (block := m.Block) locCap locBuf sd.localIdentityPublic hloc_p.2.1)
    refine wpOps_call_deser 3 (.inr rfl) 0 21 28 (ab 0 + 324#64) locBuf .full sd.localIdentityPublic
      rfl rfl rfl ⟨by omega, tr_ab0_off_bound hab (off := 324) (len := 40) (by omega), by omega⟩
      (by sep_frame; exact Entails.rfl) ?_
    ir_sep_rw [ptsToU64_split_u32 (ab 0 + 44#64 + 8#64) .full
      (1#64 ||| BitVec.zeroExtend 64 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) <<< 32)]
    ir_sep_rw [show ptsToU32 (ab 0 + 44#64 + 8#64) .full
        (BitVec.truncate 32 (1#64 ||| BitVec.zeroExtend 64 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) <<< 32)) =
      ptsToU32 (ab 0 + 52#64) .full 1#32 by
      rw [show ab 0 + 44#64 + 8#64 = ab 0 + 52#64 by bv_omega, trunc32_or1_shl32]]
    ir_sep_rw [show ptsToU32 (ab 0 + 44#64 + 8#64 + 4#64) .full
        (BitVec.truncate 32 ((1#64 ||| BitVec.zeroExtend 64 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) <<< 32) >>> 32)) =
      ptsToU32 (ab 0 + 56#64) .full (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) by
      rw [show ab 0 + 44#64 + 8#64 + 4#64 = ab 0 + 56#64 by bv_omega, trunc32_or1_shl32_hi]]
    ir_sep_rw [show ptsToU64 (ab 0 + 76#64) .full
        (BitVec.truncate 64 (((BitVec.zeroExtend 64 (word32OfBytesLE [sr 23, sr 24, sr 25, sr 26] 0) |||
            BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sr 27)) <<< 32) ++
          word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0) >>> (40 % 64))) =
      ptsToU64 (ab 0 + 76#64) .full (word64OfBytesLE [sr 20, sr 21, sr 22, sr 23, sr 24, sr 25, sr 26, sr 27] 0) by
      congr 1; apply bv64_eq_of_le; rw [le64_w64]; dsimp only [leBytes64]
      refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
          (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
            (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))]
    ir_sep_rw [show ptsToU32 (ab 0 + 84#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE [sr 28, sr 29, sr 30, sr 31] 0))) =
      ptsToU32 (ab 0 + 84#64) .full (word32OfBytesLE [sr 28, sr 29, sr 30, sr 31] 0) by congr 1; bv_omega]
    ir_sep_rw [show ptsToU8 (ab 0 + 88#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 0) &&& 4294967288#32))) =
      ptsToU8 (ab 0 + 88#64) .full (sk 0 &&& 248#8) by congr 1; bv8_eq]
    rw [AtomSep.Pure.word32OfBytesLE_leBytes32, AtomSep.Pure.word16OfBytesLE_leBytes16]
    ir_sep_rw [show ptsToU32 (ab 0 + 89#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0))) =
      ptsToU32 (ab 0 + 89#64) .full (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0) by congr 1; bv_omega]
    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 93#64) .full
        (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [sk 5, sk 6] 0))))) =
      AtomSep.ptsToU16 (ab 0 + 93#64) .full (word16OfBytesLE [sk 5, sk 6] 0) by congr 1; bv_omega]
    ir_sep_rw [show ptsToU8 (ab 0 + 119#64) .full (BitVec.truncate 8
        (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
          (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (sk 31))) 0 5)) =
      ptsToU8 (ab 0 + 119#64) .full ((sk 31 &&& 127#8) ||| 64#8) by
      have hbfm : ∀ b : BitVec 8, BitVec.truncate 8
          (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5) = (b &&& 127#8) ||| 64#8 := by decide
      exact congrArg _ (hbfm (sk 31))]
    ir_sep_rw [show ptsToU32 (ab 0 + 120#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0))) =
      ptsToU32 (ab 0 + 120#64) .full (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0) by congr 1; bv_omega]
    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 132#64) .full (BitVec.truncate 16 (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0 >>> (40 % 64))) =
      AtomSep.ptsToU16 (ab 0 + 132#64) .full (word16OfBytesLE [ck 12, ck 13] 0) by
      congr 1; apply bv16_eq_of_le; rw [le16_w16]; dsimp only [leBytes16]
      exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)]
    ir_sep_rw [show ptsToU8 (ab 0 + 134#64) .full (BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0 >>> (40 % 64)) >>> 16)) =
      ptsToU8 (ab 0 + 134#64) .full (ck 14) by congr 1; bv8_eq]
    ir_sep_rw [show ptsToU32 (ab 0 + 135#64) .full (BitVec.truncate 32 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0)) =
      ptsToU32 (ab 0 + 135#64) .full (word32OfBytesLE [ck 15, ck 16, ck 17, ck 18] 0) by
      congr 1; apply bv32_eq_of_le; rw [le32_w32]; dsimp only [leBytes32]
      exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))]
    ir_sep_rw [show ptsToU8 (ab 0 + 139#64) .full (BitVec.truncate 8 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0 >>> 32)) =
      ptsToU8 (ab 0 + 139#64) .full (ck 19) by congr 1; bv8_eq]
    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 140#64) .full (BitVec.truncate 16 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0 >>> (40 % 64))) =
      AtomSep.ptsToU16 (ab 0 + 140#64) .full (word16OfBytesLE [ck 20, ck 21] 0) by
      congr 1; apply bv16_eq_of_le; rw [le16_w16]; dsimp only [leBytes16]
      exact congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)]
    ir_sep_rw [show ptsToU8 (ab 0 + 142#64) .full (BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [ck 15, ck 16, ck 17, ck 18, ck 19, ck 20, ck 21, ck 22] 0 >>> (40 % 64)) >>> 16)) =
      ptsToU8 (ab 0 + 142#64) .full (ck 22) by congr 1; bv8_eq]
    ir_sep_rw [show ptsToU8 (ab 0 + 151#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 31) &&& 255#32)) =
      ptsToU8 (ab 0 + 151#64) .full (ck 31) by congr 1; bv8_eq]
    ir_sep_rw [show ptsToU32 (ab 0 + 152#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 ckData.index)) =
      ptsToU32 (ab 0 + 152#64) .full ckData.index by congr 1; bv_omega]
    ir_sep_rw [show ptsToU64 (ab 0 + 188#64) .full
        (if ConditionHolds .EQ (AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord))) 0#32)
         then BitVec.zeroExtend 64 25000#32 else ~~~0#64) =
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) by
      congr 1
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord)) =
        BitVec.truncate 32 selfSessWord by bv_omega]
      exact tr_csinv_maxForwardJumps selfSessWord selfSession hself]
    ir_sep_rw [show ptsToU8 (ab 0 + 187#64) .full
        (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (rk 31))))))) =
      ptsToU8 (ab 0 + 187#64) .full (rk 31) by congr 1; bv_omega]
    ir_sep_rw [show ptsToU32 (ab 0 + 196#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 sd.previousCounter)) =
      ptsToU32 (ab 0 + 196#64) .full sd.previousCounter by congr 1; bv_omega]
    have hsr_pack : (ptsToU32 (ab 0 + 56#64) .full (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0) ∗
        ptsToU64 (ab 0 + 60#64) .full (word64OfBytesLE [sr 4, sr 5, sr 6, sr 7, sr 8, sr 9, sr 10, sr 11] 0) ∗
        ptsToU64 (ab 0 + 60#64 + 8#64) .full (word64OfBytesLE [sr 12, sr 13, sr 14, sr 15, sr 16, sr 17, sr 18, sr 19] 0) ∗
        ptsToU64 (ab 0 + 76#64) .full (word64OfBytesLE [sr 20, sr 21, sr 22, sr 23, sr 24, sr 25, sr 26, sr 27] 0) ∗
        ptsToU32 (ab 0 + 84#64) .full (word32OfBytesLE [sr 28, sr 29, sr 30, sr 31] 0)) =
        ptsTo (ab 0 + 56#64) .full srPk.bytes.toList := by
      rw [hsr_eq, ptsTo_split_sr_out]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hsk_pack : (ptsToU8 (ab 0 + 88#64) .full (sk 0 &&& 248#8) ∗
        ptsToU32 (ab 0 + 89#64) .full (word32OfBytesLE [sk 1, sk 2, sk 3, sk 4] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 93#64) .full (word16OfBytesLE [sk 5, sk 6] 0) ∗
        ptsToU64 (ab 0 + 95#64) .full (word64OfBytesLE [sk 7, sk 8, sk 9, sk 10, sk 11, sk 12, sk 13, sk 14] 0) ∗
        ptsTo (ab 0 + 103#64) .full (leBytes128 (word128OfBytesLE
          [sk 15, sk 16, sk 17, sk 18, sk 19, sk 20, sk 21, sk 22,
           sk 23, sk 24, sk 25, sk 26, sk 27, sk 28, sk 29, sk 30] 0)) ∗
        ptsToU8 (ab 0 + 119#64) .full ((sk 31 &&& 127#8) ||| 64#8)) =
        ptsTo (ab 0 + 88#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) := by
      rw [hsk_eq, clampScalarBytes_ofFn, ptsTo_split_sk_io]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU128]; rfl
    have hck_pack : (ptsToU32 (ab 0 + 120#64) .full (word32OfBytesLE [ck 0, ck 1, ck 2, ck 3] 0) ∗
        ptsToU64 (ab 0 + 124#64) .full (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0) ∗
        AtomSep.ptsToU16 (ab 0 + 132#64) .full (word16OfBytesLE [ck 12, ck 13] 0) ∗ ptsToU8 (ab 0 + 134#64) .full (ck 14) ∗
        ptsToU32 (ab 0 + 135#64) .full (word32OfBytesLE [ck 15, ck 16, ck 17, ck 18] 0) ∗ ptsToU8 (ab 0 + 139#64) .full (ck 19) ∗
        AtomSep.ptsToU16 (ab 0 + 140#64) .full (word16OfBytesLE [ck 20, ck 21] 0) ∗ ptsToU8 (ab 0 + 142#64) .full (ck 22) ∗
        ptsToU64 (ab 0 + 143#64) .full (word64OfBytesLE [ck 23, ck 24, ck 25, ck 26, ck 27, ck 28, ck 29, ck 30] 0) ∗
        ptsToU8 (ab 0 + 151#64) .full (ck 31)) =
        ptsTo (ab 0 + 120#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) := by
      rw [keyToBytes32_bytesToKey32 hck32, hck_eq, ptsTo_split_ck_out]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hrk_pack : (ptsTo (ab 0 + 156#64) .full [rk 0, rk 1, rk 2, rk 3, rk 4, rk 5, rk 6] ∗
        ptsToU64 (ab 0 + 163#64) .full (word64OfBytesLE [rk 7, rk 8, rk 9, rk 10, rk 11, rk 12, rk 13, rk 14] 0) ∗
        ptsToU64 (ab 0 + 171#64) .full (word64OfBytesLE [rk 15, rk 16, rk 17, rk 18, rk 19, rk 20, rk 21, rk 22] 0) ∗
        ptsToU64 (ab 0 + 179#64) .full (word64OfBytesLE [rk 23, rk 24, rk 25, rk 26, rk 27, rk 28, rk 29, rk 30] 0) ∗
        ptsToU8 (ab 0 + 187#64) .full (rk 31)) =
        ptsTo (ab 0 + 156#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) := by
      rw [keyToBytes32_bytesToKey32 hrk32, hrk_eq, ptsTo_split_rk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hsr_pack]; ir_sep_rw [hsk_pack]; ir_sep_rw [hck_pack]; ir_sep_rw [hrk_pack]
    have hcl32 : (clampScalarBytes ch.senderRatchetKeyPrivate).length = 32 := by simp [clampScalarBytes, hsk32]
    set rsTail152 : List (BitVec 8) :=
      leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes ch.senderRatchetKeyPrivate ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key) ++ leBytes32 ckData.index ++
      CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey) ++
      leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++ leBytes32 sd.previousCounter ++ pad4
    have hrsTail152_len : rsTail152.length = 152 := by simp [rsTail152, hcl32, hpad4]
    have hrs176_eq : (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (ab 0 + 28#64 + 8#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ptsToU32 (ab 0 + 52#64) .full 1#32 ∗ ptsTo (ab 0 + 56#64) .full srPk.bytes.toList ∗
        ptsTo (ab 0 + 88#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
        ptsTo (ab 0 + 120#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) ∗
        ptsToU32 (ab 0 + 152#64) .full ckData.index ∗
        ptsTo (ab 0 + 156#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
        ptsToU32 (ab 0 + 196#64) .full sd.previousCounter ∗ ptsTo (ab 0 + 200#64) .full pad4) =
        ptsTo (ab 0 + 28#64) .full
          (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
           leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) := by
      dsimp only [rsTail152, ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
      repeat' (rw [ptsTo_join_off (by simp [hcl32]) (by simp [hcl32, hpad4])]; try simp only [List.append_assoc])
    ir_sep_rw [hrs176_eq]
    have hrsPack : ∀ p : BitVec 64, p.toNat + 176 ≤ 2 ^ 64 → ProtoReceiverChainsWf sd.receiverChains →
        (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) ∗
          VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains) ⊢
        RatchetStateOwn m.Block p .full
          ⟨bytesToKey32 sd.rootKey, some sc, sd.receiverChains.filterMap protoReceiverChainDecode?,
           sd.previousCounter, trMaxForwardJumps selfSession⟩ := fun p hp176 hwf => by
      have hsplit : ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
            leBytes64 (BitVec.ofNat 64 sd.receiverChains.length) ++ rsTail152) =
          (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf ++
              leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
           ptsToU32 (p + 24#64) .full 1#32 ∗ ptsTo (p + 28#64) .full srPk.bytes.toList ∗
           ptsTo (p + 60#64) .full (clampScalarBytes ch.senderRatchetKeyPrivate) ∗
           ptsTo (p + 92#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 ckData.key)) ∗
           ptsToU32 (p + 124#64) .full ckData.index ∗
           ptsTo (p + 128#64) .full (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 sd.rootKey)) ∗
           ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ∗
           ptsToU32 (p + 168#64) .full sd.previousCounter ∗ ptsTo (p + 172#64) .full pad4) := by
        dsimp only [rsTail152, ptsToU32, ptsToU64]; simp only [← sepConj_assoc]
        repeat' (rw [ptsTo_join_step (by simp [hcl32]) (by simp [hcl32, hpad4])]; try simp only [List.append_assoc])
      rw [hsplit]
      dsimp only [RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, sc]
      rw [map_ofReceiverChain_filterMap hwf]
      refine Entails.trans ?_ (sepExists_intro _ pad4); rw [pure_eq_emp ⟨hp176, hpad4⟩, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (vecProtoChainOwn_of_bytes m.Block p rcCap rcBuf sd.receiverChains (by bv_omega)))
      rw [pure_eq_emp (show (p + 0x18#64).toNat + 104 ≤ 2 ^ 64 by bv_omega),
        pure_eq_emp (show (p + 0x18#64 + 4#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
        pure_eq_emp (show (p + 0x18#64 + 4#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
        pure_eq_emp (show (p + 0x18#64 + 4#64 + 32#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
        pure_eq_emp (show (p + 0x18#64 + 0x44#64).toNat + 36 ≤ 2 ^ 64 by bv_omega)]
      simp only [emp_sepConj, BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat, List.Vector.toList]; sep_perm
    refine VDec.IR.wpOps.conseq ?_
      (tr_b11_after_call m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
        rcCap pqCap rcBuf pqBuf rsTail152 (some sc) hab hsret264 hrsTail152_len
        hpq_p.2.2.1 hpq_p.2.1 hpq_p.2.2.2.1 hpq_p.2.2.2.2 hrk32 hoptSc hsessAfter hrsPack hrcs
        _ rfl rfl rfl rfl rfl)
    rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [pure_eq_emp hsd344, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _
      (vec_slice_close statePtr locCap locBuf sd.localIdentityPublic hloc_p))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (tr_pq_empty_pack statePtr hsd344)))))))))
    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm

/-! ## 5. Main `LowIR` Proof (`tr_ir_ok`) & Top-Level `AbiCallOk` Contracts (`P117`) -/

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
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepConj_elim_left _ _)))

private theorem tr_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (statePtr : BitVec 64) (sd : ProtoSessionData) (mcs : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hmcs_drop : 96 + m.freeStackNeed ≤ mcs) (hmcs_176 : 176 ≤ mcs) :
    VDec.Lift.CalleeAbiEnv onExit trFromSessionStateAtom pl ctx mcs
      tripleRatchetFromSessMachCFG.symSigs
      (trCallees m statePtr sd) tripleRatchetFromSessMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i p hp => ?_
  match i with
  | 0 =>
    cases hp
    refine calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨ptr, req, pa, sa, rfl⟩
    exact ⟨_, rfl, {}, by dsimp only [freeBlockNoRefundSpec]; omega,
      dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩
  | 1 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨remSret, rfl⟩
    exact ⟨_, rfl, {}, hmcs_176, hRemoteIk remSret⟩
  | 2 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
    exact ⟨_, rfl, {}, Nat.zero_le _,
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 3 =>
    cases hp
    refine calleeEntryOk_abi_sret rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨sretPtr, slicePtr, dqSlice, bs, rfl⟩
    exact ⟨_, rfl, {}, Nat.zero_le _,
      public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 4 =>
    cases hp
    refine calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨hdrPtr, chs, pa, sa, rfl⟩
    exact ⟨_, rfl, {}, hmcs_drop, drop_glue_vec_chain_atom_ok m hdrPtr chs pa sa hpl hdrop hrt hm⟩
  | 5 =>
    cases hp
    refine calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers trFromSessionStateAtom.id r.offset) ?_
    rintro _ ⟨selfPtr, tag, payload40, rfl⟩
    exact ⟨_, rfl, {}, by dsimp only [dropGlueSpeCopySpec]; omega,
      drop_glue_spe_copy_le27_atom_ok selfPtr tag payload40 hdrop⟩
  | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => cases hp; exact calleeEntryOk_data
  | n + 14 => simp at hp

set_option maxHeartbeats 500000 in
private theorem tr_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr statePtr selfSessWord x2 x3 x4 : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool) (pa sa pn sln sn : Nat)
    (hab : AllocaBaseBoundsMod16Ok tripleRatchetFromSessIR.allocas
      tripleRatchetFromSessHints.layout.allocaOffs ab)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hself : (selfSessWord.truncate 32 != 0#32) = selfSession)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) :
    IRReaches tripleRatchetFromSessIR (trCallees m statePtr sd) ab
      (trPost m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn)
      0 [.i64 sretPtr, .i64 statePtr, .i64 selfSessWord, .i64 x2, .i64 x3, .i64 x4]
      (ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗ m.Heap pa sa ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes ∗
        ptsToUninit (ab 0) 388)
      (tailPost := trTailPost m sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn) := by
  ir_enter
  dsimp only [SessionStructureOwn]; ir_pure_left hsd344
  dsimp only [VecProtoChainOwn]
  ir_exists rcCap; ir_exists rcBuf; ir_pure_left hrc_p
  have hrc128 : (ptsToU64 (statePtr + 0x48#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (statePtr + 0x48#64 + 8#64) .full rcBuf) =
      AtomSep.ptsToU128 (statePtr + 72#64) .full (rcBuf ++ BitVec.ofNat 64 rcCap) := by
    rw [ptsToU128_eq_pair64, extractLsb_lo64, extractLsb_hi64]
  ir_sep_rw [hrc128]
  ir_sep_apply (open_vec_at (statePtr + 0x30#64) sd.rootKey)
  ir_exists rkCap; ir_exists rkBuf; ir_pure_left hrk_p
  ir_sep_rw [show ptsToUninit (ab 0) 388 =
    (ptsToUninit (ab 0) 252 ∗ ptsToUninit (ab 0 + 252#64) 8 ∗ ptsToUninit (ab 0 + 260#64) 1 ∗
     ptsToUninit (ab 0 + 261#64) 7 ∗ ptsToUninit (ab 0 + 268#64) 7 ∗ ptsToUninit (ab 0 + 275#64) 49 ∗
     ptsToUninit (ab 0 + 324#64) 16 ∗ ptsToUninit (ab 0 + 340#64) 8 ∗ ptsToUninit (ab 0 + 348#64) 40) by
    close_uninit_split]
  ir_steps
  ir_sep_rw [show AtomSep.ptsToU128 (ab 0 + 300#64 + 24#64) .full (rcBuf ++ BitVec.ofNat 64 rcCap) =
    (ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (ab 0 + 324#64 + 8#64) .full rcBuf) by
    rw [show ab 0 + 300#64 + 24#64 = ab 0 + 324#64 by bv_omega,
      ptsToU128_eq_pair64, extractLsb_lo64, extractLsb_hi64]]
  ir_sep_rw [← hrc128]
  ir_steps
  have hrc_empty : (ptsToU64 (statePtr + 72#64) .full 0#64 ∗
      ptsToU64 (statePtr + 72#64 + 8#64) .full (BitVec.zeroExtend 64 8#32) ∗
      ptsToU64 (statePtr + 88#64) .full 0#64) ⊢
      VecProtoChainOwn m.Block (statePtr + 0x48#64) .full [] := by
    rw [show BitVec.zeroExtend 64 8#32 = 8#64 by decide,
      show statePtr + 72#64 = statePtr + 0x48#64 from rfl,
      show statePtr + 88#64 = statePtr + 0x48#64 + 16#64 by bv_omega]
    dsimp only [ptsToU64]; rw [← sepConj_assoc, ptsTo_join_step (len_le64 _) (by decide)]
    exact pack_empty_vec_chain m.Block (statePtr + 0x48#64) (by bv_omega)
  have hrc_heap : (if rcCap = 0 then emp
      else ProtoChainSliceOwn m.Block rcBuf .full sd.receiverChains ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗
        m.Block rcBuf (104 * rcCap)) ⊢ VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains := by
    dsimp only [VecProtoChainHeap]
    rw [pure_eq_emp ⟨hrc_p.2.1, hrc_p.2.2.1, hrc_p.2.2.2.1, hrc_p.2.2.2.2.1, hrc_p.2.2.2.2.2.1, hrc_p.2.2.2.2.2.2⟩, emp_sepConj]
    exact Entails.rfl
  have hvc_pack : (ptsToU64 (ab 0 + 324#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 324#64 + 8#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 340#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      (if rcCap = 0 then emp
       else ProtoChainSliceOwn m.Block rcBuf .full sd.receiverChains ∗
         ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗
         m.Block rcBuf (104 * rcCap))) ⊢
      VecProtoChainOwn m.Block (ab 0 + 324#64) .full sd.receiverChains := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrc_heap))) ?_
    have h := vecProtoChainOwn_of_words m.Block (ab 0 + 324#64) rcCap rcBuf sd.receiverChains
      (tr_ab0_off_bound hab (off := 324) (len := 24) (by omega))
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using h
  ir_branch_bv hrk_ne_cond
  · have hrk_ne : sd.rootKey.length ≠ 32 := by intro h32; rw [h32] at hrk_ne_cond; revert hrk_ne_cond; decide
    have hrk_bne : (sd.rootKey.length == 32) = false := beq_eq_false_iff_ne.mpr hrk_ne
    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
      unfold trExtract; simp [hrk_bne]
    have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by unfold trSessionAfter; simp [hrk_bne]
    ir_enter
    ir_alloca_reclaim (ab 0), 324, [252, 8, 1, 7, 7, 49]
    refine IRReaches.conseq ?_
      (tr_err_b5 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
        .missingSenderChain _ _ hsret264 hextr)
    have hrk_pack : (ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (statePtr + 0x30#64 + 8#64) .full rkBuf ∗
        ptsToU64 (statePtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        (if rkCap = 0 then emp
         else ptsTo rkBuf .full sd.rootKey ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 sd.rootKey.length) (rkCap - sd.rootKey.length) ∗
           m.Block rkBuf rkCap)) ⊢ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey := by
      dsimp only [RustVecU8Own]; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ rkCap)
      refine Entails.trans ?_ (sepExists_intro _ rkBuf); exact AtomSep.pure_sepConj_intro_left hrk_p Entails.rfl
    rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [pure_eq_emp hsd344, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ hrk_pack)))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvc_pack)))
    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
  · have hrk32 : sd.rootKey.length = 32 := by
      have heq : BitVec.ofNat 64 sd.rootKey.length = 32#64 := by
        simpa [ConditionHolds, AtomSep.subPState] using hrk_ne_cond
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hrk_cap_nz : rkCap ≠ 0 := by omega
    simp only [hrk_cap_nz, ↓reduceIte]
    rcases list_eq_ofFn_32 hrk32 with ⟨rk, hrk_eq⟩
    have hrk_pack : (ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (statePtr + 0x30#64 + 8#64) .full rkBuf ∗
        ptsToU64 (statePtr + 0x30#64 + 16#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsTo rkBuf .full (List.ofFn rk) ∗
        ptsToUninit (rkBuf + BitVec.ofNat 64 sd.rootKey.length) (rkCap - sd.rootKey.length) ∗
        m.Block rkBuf rkCap) ⊢ RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ rkCap)
      refine Entails.trans ?_ (sepExists_intro _ rkBuf)
      refine AtomSep.pure_sepConj_intro_left hrk_p ?_
      rw [hrk_eq]; simp only [hrk_cap_nz, ↓reduceIte]; sep_perm
    ir_enter
    ir_sep_rw [show ptsTo rkBuf .full sd.rootKey = ptsTo rkBuf .full (List.ofFn rk) by rw [hrk_eq]]
    ir_sep_rw [ptsTo_split_rk rkBuf .full rk]
    ir_sep_rw [ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
    cases hsc : sd.senderChain with
    | none =>
      dsimp only [OptProtoChainOwn]; ir_exists scTail; ir_pure_left hsc_p
      ir_steps
      ir_sep_rw [← ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      ir_sep_rw [ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 268#64)]; ir_steps
      rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
            rw [le32_w32]; rfl,
          show ab 0 + BitVec.ofInt 64 28 + 243#64 = ab 0 + 268#64 + 3#64 by bv_omega]
      ir_branch_bv hsc_eq
      · ir_sep_rw [← ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_sep_rw [← ptsTo_split_rk rkBuf .full rk]
        ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_sep_rw [show ptsToU8 (ab 0 + 260#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (rk 31))) =
          ptsToU8 (ab 0 + 260#64) .full (rk 31) by congr 1; bv_omega]
        ir_enter
        ir_undef uA; ir_undef uB; ir_undef uC; ir_undef uD; ir_undef uE; ir_undef uF
        refine IRReaches.conseq ?_
          (tr_b9_none_ok m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
            rcCap rcBuf rk _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsret264 hself hrk32 hrk_eq hsc hrc_p.2.2.1 hrcs)
        have hsc_pack : (ptsToU64 (statePtr + 0x90#64) .full vecNoneNicheWord ∗
            ptsTo (statePtr + 0x90#64 + 8#64) .full scTail) ⊢ OptProtoChainOwn m.Block (statePtr + 0x90#64) .full none := by
          dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail)
          exact AtomSep.pure_sepConj_intro_left hsc_p Entails.rfl
        dsimp only [SessionStructureOwn]; rw [hsc, pure_eq_emp hsd344, emp_sepConj]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hrk_pack)))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ hsc_pack)))))))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hrc_heap)))
        simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
      · exfalso; revert hsc_eq; decide
    | some ch =>
      dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left hch104
      replace hch104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 := hch104
      ir_sep_apply (open_vec_at (statePtr + 0x90#64) ch.senderRatchetKey)
      ir_exists srCap; ir_exists srBuf; ir_pure_left hsr_p
      ir_steps
      ir_sep_rw [← ptsTo_split_7b_lo rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      ir_sep_rw [ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
      ir_sep_rw [ptsTo_split_7b_uninit_lo (ab 0 + 268#64)]; ir_steps
      rw [show List.take 3 (leBytes32 (word32OfBytesLE [rk 0, rk 1, rk 2, rk 3] 0)) = [rk 0, rk 1, rk 2] by
            rw [le32_w32]; rfl,
          show ab 0 + BitVec.ofInt 64 28 + 243#64 = ab 0 + 268#64 + 3#64 by bv_omega]
      ir_branch_bv hsc_eq
      · exfalso; have hne := ofNat64_add_one_ne_zero hsr_p.2.2.1
        have heq : BitVec.ofNat 64 srCap + 1#64 = 0#64 := by simpa [ConditionHolds, AtomSep.addPState] using hsc_eq
        simp [heq] at hne
      · ir_sep_rw [← ptsTo_split_7b_hi rkBuf .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_sep_rw [← ptsTo_split_rk rkBuf .full rk]
        ir_sep_rw [← ptsTo_split_7b_hi (ab 0 + 268#64) .full (rk 0) (rk 1) (rk 2) (rk 3) (rk 4) (rk 5) (rk 6)]
        ir_enter
        ir_sep_rw [show ptsToUninit (ab 0) 252 =
          (ptsToUninit (ab 0) 28 ∗ ptsToUninit (ab 0 + 28#64) 40 ∗ ptsToUninit (ab 0 + 68#64) 184) by
          close_uninit_split]
        ir_steps
        ir_sep_apply (vec_slice_open (block := m.Block) srCap srBuf ch.senderRatchetKey hsr_p.2.1)
        refine wpOps_call_deser 2 (.inl rfl) 0 1 5 (ab 0 + 28#64) srBuf .full ch.senderRatchetKey
          rfl rfl rfl ⟨by omega, tr_ab0_off_bound hab (off := 28) (len := 40) (by omega), by omega⟩
          (by sep_frame; exact Entails.rfl) ?_
        have hsr_pack_vec := vec_slice_close (block := m.Block) (statePtr + 0x90#64) srCap srBuf ch.senderRatchetKey hsr_p
        cases hdes_sr : PublicKey.deserialize ch.senderRatchetKey with
        | error eSr =>
          have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
          have hdec_err : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
            simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes_sr]
          have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
            unfold trExtract; simp [hrk_beq, hdec_err]
          have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by
            unfold trSessionAfter; simp [hrk_beq, hdec_err]
          have hforget_cpk : CurvePubKeyResultOwn (ab 0 + 28#64) .full (.error eSr) ⊢
              ptsToU8 (ab 0 + 28#64) .full 1#8 ∗ (|==> ptsToUninit (ab 0 + 29#64) 39) := by
            have bu : ∀ (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat),
                bs.length = n → ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
              fun p bs n h => h ▸ ptsTo_uninit_of_full p bs
            cases eSr with
            | noKeyTypeIdentifier =>
              dsimp only [CurvePubKeyResultOwn]
              apply AtomSep.sepExists_elim; intro p7; apply AtomSep.sepExists_elim; intro t24
              apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hp7, ht24⟩
              refine Entails.trans ?_ (sepConj_mono_right _ (bupd_mono (Entails.of_eq (show
                (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 8 ∗
                 ptsToUninit (ab 0 + 28#64 + 16#64) 24) = ptsToUninit (ab 0 + 29#64) 39 by
                close_uninit_split; simp only [BitVec.add_assoc, BitVec.reduceAdd]))))
              have hm : (ptsTo (ab 0 + 28#64 + 1#64) .full p7 ∗ ptsTo (ab 0 + 28#64 + 8#64) .full (leBytes64 0#64) ∗
                  ptsTo (ab 0 + 28#64 + 16#64) .full t24) ⊢
                  |==> (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 8 ∗
                    ptsToUninit (ab 0 + 28#64 + 16#64) 24) :=
                Entails.trans (AtomSep.sepConj_mono (bu _ p7 7 hp7)
                  (Entails.trans (AtomSep.sepConj_mono (bu _ _ 8 (len_le64 0#64)) (bu _ t24 24 ht24))
                    (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)
              refine Entails.trans ?_ (sepConj_mono_right _ hm); dsimp only [ptsToU64]; sep_perm
            | badKeyType bt =>
              dsimp only [CurvePubKeyResultOwn]
              apply AtomSep.sepExists_elim; intro p7; apply AtomSep.sepExists_elim; intro t30
              apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hp7, ht30⟩
              refine Entails.trans ?_ (sepConj_mono_right _ (bupd_mono (Entails.of_eq (show
                (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 2 ∗
                 ptsToUninit (ab 0 + 28#64 + 10#64) 30) = ptsToUninit (ab 0 + 29#64) 39 by
                close_uninit_split; simp only [BitVec.add_assoc, BitVec.reduceAdd]))))
              have hm : (ptsTo (ab 0 + 28#64 + 1#64) .full p7 ∗ ptsTo (ab 0 + 28#64 + 8#64) .full [1#8, bt] ∗
                  ptsTo (ab 0 + 28#64 + 10#64) .full t30) ⊢
                  |==> (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 2 ∗
                    ptsToUninit (ab 0 + 28#64 + 10#64) 30) :=
                Entails.trans (AtomSep.sepConj_mono (bu _ p7 7 hp7)
                  (Entails.trans (AtomSep.sepConj_mono (bu _ [1#8, bt] 2 rfl) (bu _ t30 30 ht30))
                    (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)
              refine Entails.trans ?_ (sepConj_mono_right _ hm); sep_perm
            | badKeyLength bl =>
              dsimp only [CurvePubKeyResultOwn]
              apply AtomSep.sepExists_elim; intro p7; apply AtomSep.sepExists_elim; intro t16
              apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hp7, ht16⟩
              refine Entails.trans ?_ (sepConj_mono_right _ (bupd_mono (Entails.of_eq (show
                (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 8 ∗
                 ptsToUninit (ab 0 + 28#64 + 16#64) 8 ∗ ptsToUninit (ab 0 + 28#64 + 24#64) 16) =
                ptsToUninit (ab 0 + 29#64) 39 by
                close_uninit_split; simp only [BitVec.add_assoc, BitVec.reduceAdd]))))
              have hm : (ptsTo (ab 0 + 28#64 + 1#64) .full p7 ∗ ptsTo (ab 0 + 28#64 + 8#64) .full (leBytes64 2#64) ∗
                  ptsTo (ab 0 + 28#64 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bl)) ∗
                  ptsTo (ab 0 + 28#64 + 24#64) .full t16) ⊢
                  |==> (ptsToUninit (ab 0 + 28#64 + 1#64) 7 ∗ ptsToUninit (ab 0 + 28#64 + 8#64) 8 ∗
                    ptsToUninit (ab 0 + 28#64 + 16#64) 8 ∗ ptsToUninit (ab 0 + 28#64 + 24#64) 16) :=
                Entails.trans (AtomSep.sepConj_mono (bu _ p7 7 hp7)
                  (Entails.trans (AtomSep.sepConj_mono (bu _ _ 8 (len_le64 2#64))
                    (Entails.trans (AtomSep.sepConj_mono (bu _ _ 8 (len_le64 _)) (bu _ t16 16 ht16))
                      (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _))) (AtomSep.bupd_sepConj _ _)
              refine Entails.trans ?_ (sepConj_mono_right _ hm); dsimp only [ptsToU64]; sep_perm
            | _ => dsimp only [CurvePubKeyResultOwn]; exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (AtomSep.pure_sepConj_elim_left False.elim)
          ir_sep_apply hforget_cpk
          ir_bupd
          ir_steps; ir_branch_bv hne
          · exfalso; revert hne; decide
          · ir_enter
            ir_alloca_reclaim (ab 0), 324, [28, 1, 39, 184, 8, 1, 7, 7, 49]
            refine IRReaches.conseq ?_
              (tr_err_b5 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
                .missingSenderChain _ _ hsret264 hextr)
            rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [hsc]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
            rw [pure_eq_emp hsd344, pure_eq_emp hch104, emp_sepConj, emp_sepConj]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_left _ hrk_pack)))))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ (sepConj_mono_left _ hsr_pack_vec))))))))))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvc_pack)))
            simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
        | ok srPk =>
          rcases list_eq_ofFn_32 (show srPk.bytes.toList.length = 32 by simp) with ⟨sr, hsr_eq⟩
          dsimp only [CurvePubKeyResultOwn, PublicKeyAt]; ir_exists pad7sr; ir_pure_left ⟨_, hpad7sr⟩; ir_pure_left _
          ir_steps; ir_branch_bv hne
          · ir_enter
            ir_sep_apply (open_vec_at (statePtr + 0x90#64 + 24#64) ch.senderRatchetKeyPrivate)
            ir_exists skCap; ir_exists skBuf; ir_pure_left hsk_p
            ir_sep_rw [show ptsTo (ab 0 + 28#64 + 1#64) .full srPk.bytes.toList =
              ptsTo (ab 0 + 29#64) .full (List.ofFn sr) by rw [hsr_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
            ir_sep_rw [ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
            ir_sep_rw [show ptsToUninit (ab 0 + 275#64) 49 =
              (ptsToUninit (ab 0 + 275#64) 1 ∗ ptsToUninit (ab 0 + 276#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 1 ∗
               ptsToUninit (ab 0 + 285#64) 7 ∗ ptsToUninit (ab 0 + 292#64) 4 ∗ ptsToUninit (ab 0 + 296#64) 2 ∗
               ptsToUninit (ab 0 + 298#64) 2 ∗ ptsToUninit (ab 0 + 300#64) 2 ∗ ptsToUninit (ab 0 + 302#64) 1 ∗
               ptsToUninit (ab 0 + 303#64) 5 ∗ ptsToUninit (ab 0 + 308#64) 2 ∗ ptsToUninit (ab 0 + 310#64) 1 ∗
               ptsToUninit (ab 0 + 311#64) 4 ∗ ptsToUninit (ab 0 + 315#64) 1 ∗ ptsToUninit (ab 0 + 316#64) 3 ∗
               ptsToUninit (ab 0 + 319#64) 1 ∗ ptsToUninit (ab 0 + 320#64) 2 ∗ ptsToUninit (ab 0 + 322#64) 1 ∗
               ptsToUninit (ab 0 + 323#64) 1) by
              close_uninit_split]
            ir_steps
            have hsk_pack_vec : (ptsToU64 (statePtr + 0x90#64 + 24#64) .full (BitVec.ofNat 64 skCap) ∗
                ptsToU64 (statePtr + 0x90#64 + 24#64 + 8#64) .full skBuf ∗
                ptsToU64 (statePtr + 0x90#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
                (if skCap = 0 then emp
                 else ptsTo skBuf .full ch.senderRatchetKeyPrivate ∗
                   ptsToUninit (skBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (skCap - ch.senderRatchetKeyPrivate.length) ∗
                   m.Block skBuf skCap)) ⊢
                RustVecU8Own m.Block (statePtr + 0x90#64 + 24#64) .full ch.senderRatchetKeyPrivate := by
              dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ skCap)
              refine Entails.trans ?_ (sepExists_intro _ skBuf)
              refine AtomSep.pure_sepConj_intro_left hsk_p ?_; simp only [↓reduceIte]; sep_perm
            ir_branch_bv hsk_ne_cond
            · have hsk_ne : ch.senderRatchetKeyPrivate.length ≠ 32 := by
                intro h32; rw [h32] at hsk_ne_cond; revert hsk_ne_cond; decide
              have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
              have hdec_err : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
                simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes_sr, hsk_ne]
              have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
                unfold trExtract; simp [hrk_beq, hdec_err]
              have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by
                unfold trSessionAfter; simp [hrk_beq, hdec_err]
              ir_enter
              ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
              ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 2, 1, 4, 1, 3, 1, 2, 1, 1]
              refine IRReaches.conseq ?_
                (tr_err_b5 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
                  .missingSenderChain _ _ hsret264 hextr)
              rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [hsc]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
              rw [pure_eq_emp hsd344, pure_eq_emp hch104, emp_sepConj, emp_sepConj]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ hrk_pack)))))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_left _ (sepConj_mono_left _ hsr_pack_vec))))))))))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hsk_pack_vec)))))))))))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvc_pack)))
              simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
            · have hsk32 : ch.senderRatchetKeyPrivate.length = 32 := by
                have heq : BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length = 32#64 := by
                  simpa [ConditionHolds, AtomSep.subPState] using hsk_ne_cond
                have := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
              ir_enter
              cases hck : ch.chainKey with
              | none =>
                have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
                have hdec_err : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
                  simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode,
                    hdes_sr, hsk32, hck]
                have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
                  unfold trExtract; simp [hrk_beq, hdec_err]
                have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by
                  unfold trSessionAfter; simp [hrk_beq, hdec_err]
                dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left hck_p
                ir_steps; ir_branch_bv hck_eq
                · ir_enter
                  ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
                  ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 2, 1, 4, 1, 3, 1, 2, 1, 1]
                  refine IRReaches.conseq ?_
                    (tr_err_b5 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
                      .missingSenderChain _ _ hsret264 hextr)
                  have hck_pack_none : (ptsToU64 (statePtr + 0x90#64 + 72#64) .full vecNoneNicheWord ∗
                      ptsTo (statePtr + 0x90#64 + 72#64 + 8#64) .full ckTail) ⊢
                      OptProtoChainKeyOwn m.Block (statePtr + 0x90#64 + 72#64) .full none := by
                    dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail)
                    exact AtomSep.pure_sepConj_intro_left hck_p Entails.rfl
                  rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [hsc]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
                  rw [hck, pure_eq_emp hsd344, pure_eq_emp hch104, emp_sepConj, emp_sepConj]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_left _ hrk_pack)))))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_left _ (sepConj_mono_left _ hsr_pack_vec))))))))))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hsk_pack_vec)))))))))))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hck_pack_none))))))))))))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvc_pack)))
                  simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
                · exfalso; revert hck_eq; decide
              | some ckData =>
                dsimp only [OptProtoChainKeyOwn]; ir_exists ckPad; ir_pure_left hck_pad
                ir_sep_apply (open_vec_at (statePtr + 0x90#64 + 72#64) ckData.key)
                ir_exists ckCap; ir_exists ckBuf; ir_pure_left hck_p
                ir_steps; ir_branch_bv hck_eq
                · exfalso; have hne := ofNat64_add_one_ne_zero hck_p.2.2.1
                  have heq : BitVec.ofNat 64 ckCap + 1#64 = 0#64 := by simpa [ConditionHolds, AtomSep.addPState] using hck_eq
                  simp [heq] at hne
                · ir_enter; ir_steps
                  have hck_pack_some : (ptsToU64 (statePtr + 0x90#64 + 72#64) .full (BitVec.ofNat 64 ckCap) ∗
                      ptsToU64 (statePtr + 0x90#64 + 72#64 + 8#64) .full ckBuf ∗
                      ptsToU64 (statePtr + 0x90#64 + 72#64 + 16#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
                      (if ckCap = 0 then emp
                       else ptsTo ckBuf .full ckData.key ∗
                         ptsToUninit (ckBuf + BitVec.ofNat 64 ckData.key.length) (ckCap - ckData.key.length) ∗ m.Block ckBuf ckCap) ∗
                      ptsToU32 (statePtr + 0x90#64 + 72#64 + 24#64) .full ckData.index ∗
                      ptsTo (statePtr + 0x90#64 + 72#64 + 28#64) .full ckPad) ⊢
                      OptProtoChainKeyOwn m.Block (statePtr + 0x90#64 + 72#64) .full (some ckData) := by
                    have hvec : (ptsToU64 (statePtr + 0x90#64 + 72#64) .full (BitVec.ofNat 64 ckCap) ∗
                        ptsToU64 (statePtr + 0x90#64 + 72#64 + 8#64) .full ckBuf ∗
                        ptsToU64 (statePtr + 0x90#64 + 72#64 + 16#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
                        (if ckCap = 0 then emp
                         else ptsTo ckBuf .full ckData.key ∗
                           ptsToUninit (ckBuf + BitVec.ofNat 64 ckData.key.length) (ckCap - ckData.key.length) ∗ m.Block ckBuf ckCap)) ⊢
                        RustVecU8Own m.Block (statePtr + 0x90#64 + 72#64) .full ckData.key := by
                      dsimp only [RustVecU8Own]
                      refine Entails.trans ?_ (sepExists_intro _ ckCap)
                      refine Entails.trans ?_ (sepExists_intro _ ckBuf)
                      refine AtomSep.pure_sepConj_intro_left hck_p ?_; simp only [↓reduceIte]; sep_perm
                    dsimp only [OptProtoChainKeyOwn]
                    refine Entails.trans ?_ (sepExists_intro _ ckPad)
                    refine AtomSep.pure_sepConj_intro_left hck_pad ?_
                    refine Entails.trans ?_ (sepConj_mono_left _ hvec); sep_perm
                  ir_branch_bv hck_ne_cond
                  · have hck_ne : ckData.key.length ≠ 32 := by intro h32; rw [h32] at hck_ne_cond; revert hck_ne_cond; decide
                    have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
                    have hdec_err : protoOptSenderChainDecode sd.senderChain = .error (.invalidSessionStructure .missingSenderChain) := by
                      simp [hsc, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, protoChainKeyDecode,
                        hdes_sr, hsk32, hck, beq_eq_false_iff_ne.mpr hck_ne]
                    have hextr : trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) := by
                      unfold trExtract; simp [hrk_beq, hdec_err]
                    have hsessAfter : trSessionAfter sd = { sd with receiverChains := [] } := by
                      unfold trSessionAfter; simp [hrk_beq, hdec_err]
                    ir_enter; ir_steps
                    have h308 : (AtomSep.ptsToU16 (ab 0 + 308#64) .full (BitVec.truncate 16 17#32) ∗
                        ptsToU8 (ab 0 + 310#64) .full (BitVec.truncate 8 0#32) ∗
                        ptsToU32 (ab 0 + 311#64) .full 0#32 ∗ ptsToU8 (ab 0 + 315#64) .full (BitVec.truncate 8 0#32)) =
                        ptsToU64 (ab 0 + 308#64) .full 17#64 := by
                      dsimp only [AtomSep.ptsToU16, ptsToU8, ptsToU32, ptsToU64]; simp only [← sepConj_assoc]
                      repeat' (rw [ptsTo_join_off (by simp) (by simp)]; try simp only [List.append_assoc])
                      rfl
                    ir_sep_rw [h308]; ir_steps
                    ir_sep_rw [← ptsTo_split_sr_in (ab 0 + 29#64) .full sr]
                    ir_alloca_reclaim (ab 0), 324, [28, 1, 32, 7, 184, 8, 1, 7, 7, 1, 8, 1, 7, 4, 2, 2, 2, 1, 5, 8, 3, 1, 2, 1, 1]
                    refine IRReaches.conseq ?_
                      (tr_err_b5 m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
                        .missingSenderChain _ _ hsret264 hextr)
                    rw [hsessAfter]; dsimp only [SessionStructureOwn]; rw [hsc]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
                    rw [hck, pure_eq_emp hsd344, pure_eq_emp hch104, emp_sepConj, emp_sepConj]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_left _ hrk_pack)))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_left _ hsr_pack_vec))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hsk_pack_vec)))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hck_pack_some))))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hvc_pack)))
                    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
                  · have hck32 : ckData.key.length = 32 := by
                      have heq : BitVec.ofNat 64 ckData.key.length = 32#64 := by
                        simpa [ConditionHolds, AtomSep.subPState] using hck_ne_cond
                      have := congrArg BitVec.toNat heq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                    have hsk_cap_nz : skCap ≠ 0 := by omega
                    have hck_cap_nz : ckCap ≠ 0 := by omega
                    simp only [hsk_cap_nz, hck_cap_nz, ↓reduceIte]
                    rcases list_eq_ofFn_32 hsk32 with ⟨sk, hsk_eq⟩
                    rcases list_eq_ofFn_32 hck32 with ⟨ck, hck_eq⟩
                    ir_enter
                    ir_sep_rw [show ptsTo skBuf .full ch.senderRatchetKeyPrivate = ptsTo skBuf .full (List.ofFn sk) by rw [hsk_eq]]
                    ir_sep_rw [show ptsTo ckBuf .full ckData.key = ptsTo ckBuf .full (List.ofFn ck) by rw [hck_eq]]
                    ir_sep_rw [ptsTo_split_sk_io skBuf .full sk]; ir_sep_rw [ptsTo_split_loc_out ckBuf .full ck]
                    ir_sep_rw [show (ptsToUninit (ab 0 + 303#64) 5 ∗ ptsToUninit (ab 0 + 308#64) 2 ∗
                        ptsToUninit (ab 0 + 310#64) 1 ∗ ptsToUninit (ab 0 + 311#64) 4 ∗
                        ptsToUninit (ab 0 + 315#64) 1 ∗ ptsToUninit (ab 0 + 316#64) 3) =
                        (ptsToUninit (ab 0 + 303#64) 8 ∗ ptsToUninit (ab 0 + 311#64) 8) by
                      close_uninit_split]
                    ir_steps
                    rw [show ab 0 + BitVec.ofInt 64 30 = ab 0 + 30#64 by bv_omega,
                        show List.drop 2 (leBytes32 (word32OfBytesLE [sr 0, sr 1, sr 2, sr 3] 0)) = [sr 2, sr 3] by
                          rw [le32_w32]; rfl]
                    refine wpOps_reclaim_uninit (ab 0 + 31#64) 2 (by sep_frame; exact Entails.rfl) (by simp) ?_
                    refine wpOps_reclaim_uninit (ab 0 + 29#64 + 4#64) 2 (by sep_frame; exact Entails.rfl) (len_le16 _) ?_
                    refine wpOps_reclaim_uninit (ab 0 + 29#64 + 6#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
                    refine wpOps_reclaim_uninit (ab 0 + 29#64 + 7#64) 8 (by sep_frame; exact Entails.rfl) (len_le64 _) ?_
                    ir_sep_rw [show (ptsToUninit (ab 0 + 31#64) 2 ∗ ptsToUninit (ab 0 + 29#64 + 4#64) 2 ∗
                        ptsToUninit (ab 0 + 29#64 + 6#64) 1 ∗ ptsToUninit (ab 0 + 29#64 + 7#64) 8) =
                        (ptsToUninit (ab 0 + 31#64) 8 ∗ ptsToUninit (ab 0 + 39#64) 5) by
                      close_uninit_split]
                    ir_steps
                    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 28#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [ck 4, ck 5] 0))) =
                      AtomSep.ptsToU16 (ab 0 + 28#64) .full (word16OfBytesLE [ck 4, ck 5] 0) by congr 1; bv_omega]
                    ir_sep_rw [show ptsToU8 (ab 0 + 30#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 6))) =
                      ptsToU8 (ab 0 + 30#64) .full (ck 6) by congr 1; bv_omega]
                    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 300#64) .full
                        (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [sr 4, sr 5] 0))))) =
                      AtomSep.ptsToU16 (ab 0 + 300#64) .full (word16OfBytesLE [sr 4, sr 5] 0) by congr 1; bv_omega]
                    ir_sep_rw [show ptsToU8 (ab 0 + 302#64) .full
                        (BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 (sr 6))))) =
                      ptsToU8 (ab 0 + 302#64) .full (sr 6) by congr 1; bv_omega]
                    ir_sep_rw [show ptsToU8 (ab 0 + 260#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 (rk 31))) =
                      ptsToU8 (ab 0 + 260#64) .full (rk 31) by congr 1; bv_omega]
                    ir_sep_rw [show AtomSep.ptsToU16 (ab 0 + 296#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE [sk 5, sk 6] 0))) =
                      AtomSep.ptsToU16 (ab 0 + 296#64) .full (word16OfBytesLE [sk 5, sk 6] 0) by congr 1; bv_omega]
                    have h28_reslice : (AtomSep.ptsToU16 (ab 0 + 28#64) .full (word16OfBytesLE [ck 4, ck 5] 0) ∗
                        ptsToU8 (ab 0 + 30#64) .full (ck 6) ∗
                        ptsToU64 (ab 0 + 31#64) .full (word64OfBytesLE [ck 7, ck 8, ck 9, ck 10, ck 11, ck 12, ck 13, ck 14] 0)) =
                        (ptsToU64 (ab 0 + 28#64) .full (word64OfBytesLE [ck 4, ck 5, ck 6, ck 7, ck 8, ck 9, ck 10, ck 11] 0) ∗
                         ptsTo (ab 0 + 36#64) .full [ck 12, ck 13, ck 14]) := by
                      dsimp only [AtomSep.ptsToU16, ptsToU8, ptsToU64]; rw [le16_w16, le64_w64, le64_w64]
                      simp only [← sepConj_assoc]
                      repeat' (rw [ptsTo_join_off (by simp) (by simp)]; try simp only [List.append_assoc])
                      rfl
                    have h300_reslice : (AtomSep.ptsToU16 (ab 0 + 300#64) .full (word16OfBytesLE [sr 4, sr 5] 0) ∗
                        ptsToU8 (ab 0 + 302#64) .full (sr 6) ∗
                        ptsToU64 (ab 0 + 303#64) .full (word64OfBytesLE [sr 7, sr 8, sr 9, sr 10, sr 11, sr 12, sr 13, sr 14] 0) ∗
                        ptsToU64 (ab 0 + 311#64) .full (word64OfBytesLE [sr 15, sr 16, sr 17, sr 18, sr 19, sr 20, sr 21, sr 22] 0)) =
                        (ptsToU64 (ab 0 + 300#64) .full (word64OfBytesLE [sr 4, sr 5, sr 6, sr 7, sr 8, sr 9, sr 10, sr 11] 0) ∗
                         ptsToU64 (ab 0 + 308#64) .full (word64OfBytesLE [sr 12, sr 13, sr 14, sr 15, sr 16, sr 17, sr 18, sr 19] 0) ∗
                         ptsTo (ab 0 + 316#64) .full [sr 20, sr 21, sr 22]) := by
                      dsimp only [AtomSep.ptsToU16, ptsToU8, ptsToU64]; rw [le16_w16, le64_w64, le64_w64, le64_w64, le64_w64]
                      simp only [← sepConj_assoc]
                      repeat' (rw [ptsTo_join_off (by simp) (by simp)]; try simp only [List.append_assoc])
                      rfl
                    ir_sep_rw [h28_reslice]; ir_sep_rw [h300_reslice]; ir_steps
                    ir_sep_rw [← ptsTo_split_sk_io skBuf .full sk]; ir_sep_rw [← ptsTo_split_loc_out ckBuf .full ck]
                    ir_alloca_reclaim (ab 0), 252, [28, 8, 3, 5, 8, 4, 1, 4, 7, 184]
                    ir_alloca_reclaim (ab 0 + 298#64), 26, [2, 8, 8, 3, 1, 2, 1, 1]
                    have hbfm_ze : ∀ b : BitVec 8,
                        BitVec.zeroExtend 64 (BitVec.truncate 32 (evalBitfield RegWidth.W32 BitfieldOp.BFM
                          (BitVec.zeroExtend 64 64#32) (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5)) =
                        evalBitfield RegWidth.W32 BitfieldOp.BFM
                          (BitVec.zeroExtend 64 64#32) (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5 := by decide
                    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 selfSessWord))) =
                        BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 selfSessWord) by simp only [BitVec.zero_or]; bv_omega,
                      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, hbfm_ze (sk 31)]
                    refine IRReaches.conseq ?_
                      (tr_b9_some_ok m ab sretPtr statePtr selfSessWord x2 x3 x4 sd selfSession pa sa pn sln sn
                        rcCap rcBuf rk sr sk ck ch srPk ckData hab hsret264 hself hrk32 hrk_eq hsc hdes_sr hsr_eq
                        hsk32 hsk_eq hck hck32 hck_eq hrc_p.2.2.1 hrcs)
                    dsimp only [SessionStructureOwn]; rw [hsc]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
                    rw [hck, pure_eq_emp hsd344, pure_eq_emp hch104, emp_sepConj, emp_sepConj]
                    have hsk_pack_vec' : (ptsToU64 (statePtr + 0x90#64 + 24#64) .full (BitVec.ofNat 64 skCap) ∗
                        ptsToU64 (statePtr + 0x90#64 + 24#64 + 8#64) .full skBuf ∗
                        ptsToU64 (statePtr + 0x90#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
                        ptsTo skBuf .full (List.ofFn sk) ∗
                        ptsToUninit (skBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (skCap - ch.senderRatchetKeyPrivate.length) ∗
                        m.Block skBuf skCap) ⊢ RustVecU8Own m.Block (statePtr + 0x90#64 + 24#64) .full ch.senderRatchetKeyPrivate := by
                      rw [← hsk_eq]; refine Entails.trans ?_ hsk_pack_vec; simp only [hsk_cap_nz, ↓reduceIte]; sep_perm
                    have hck_pack_some' : (ptsToU64 (statePtr + 0x90#64 + 72#64) .full (BitVec.ofNat 64 ckCap) ∗
                        ptsToU64 (statePtr + 0x90#64 + 72#64 + 8#64) .full ckBuf ∗
                        ptsToU64 (statePtr + 0x90#64 + 72#64 + 16#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
                        ptsTo ckBuf .full (List.ofFn ck) ∗
                        ptsToUninit (ckBuf + BitVec.ofNat 64 ckData.key.length) (ckCap - ckData.key.length) ∗ m.Block ckBuf ckCap ∗
                        ptsToU32 (statePtr + 0x90#64 + 72#64 + 24#64) .full ckData.index ∗
                        ptsTo (statePtr + 0x90#64 + 72#64 + 28#64) .full ckPad) ⊢
                        OptProtoChainKeyOwn m.Block (statePtr + 0x90#64 + 72#64) .full (some ckData) := by
                      rw [← hck_eq]; refine Entails.trans ?_ hck_pack_some; simp only [hck_cap_nz, ↓reduceIte]; sep_perm
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_left _ hrk_pack)))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_left _ hrc_empty))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_left _ hsr_pack_vec))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hsk_pack_vec')))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hck_pack_some'))))))))))))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hrc_heap)))
                    rw [show BitVec.truncate 8 (BitVec.zeroExtend 32 (ck 31)) = ck 31 by bv_omega]
                    simp only [BitVec.add_assoc, BitVec.ofNat, OfNat.ofNat]; sep_perm
          · exfalso; revert hne; decide

/-- Full `AbiCallOk` for `P117` (`trFromSessionStateAtom`) parameterized
by exact `SessionState::remote_identity_key`. -/
theorem tr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off3a0_ptsTo hpl))
  have hmcs_176 : 176 ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  have hmcs_drop : 96 + m.freeStackNeed ≤ stackNeed - 496 := by unfold trFromStackNeed at hstack; omega
  refine abiCallOk_absorb_pers hcst3a0 ?_
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    trFromSessionStateAtom tripleRatchetFromSessMachCFG
    tripleRatchetFromSessHints tripleRatchetFromSessIR
    (trCallees m statePtr sd)
    ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed).frame
      (ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes))
    5 0 (stackNeed - 496) hcode tripleRatchetFromSess_decompiled
    tripleRatchetFromSess_all64 rfl rfl rfl
    (by unfold trFromStackNeed at hstack; dsimp only [AbiSpec.frame, trFromSessionStateSpec,
          tripleRatchetFromSessHints]; omega)
    {}
    (tr_callees_ok m statePtr sd (stackNeed - 496) hpl hcore hdrop hlog hrt hm hRemoteIk
      hlog_align hlog_bnd hmcs_drop hmcs_176)
    ?_
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  cases hpack : VDec.Lift.packArgsSret 5 args with
  | none =>
    simp only [abiCallSpecSret, VDec.Lift.abiCallPreSret, hpack, Option.elim]
    ir_pure_left h; exact False.elim h
  | some regs =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
    · simp only [VDec.Lift.packArgsSret] at hpack; cases hpack
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret, VDec.Lift.packArgsAux] at hpack; cases hpack)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; cases hpack)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a2 <;> (simp only [VDec.Lift.packArgsAux] at hpack; cases hpack)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a2 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a3 <;> (simp only [VDec.Lift.packArgsAux] at hpack; cases hpack)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a2 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a3 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a4 <;> (simp only [VDec.Lift.packArgsAux] at hpack; cases hpack)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a2 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a3 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a4 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a5 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      rename_i sretV stateV selfV x2V x3V x4V
      ir_sep_rw [tr_allocas_uninit_eq ab]
      ir_sep_rw [show (abiCallSpecSret 5 0
          ((trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
              sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed).frame
            (ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes))).pre
          [.i64 sretV, .i64 stateV, .i64 selfV, .i64 x2V, .i64 x3V, .i64 x4V] =
        (⌜sretV = sretPtr ∧ stateV = statePtr ∧ (selfV.truncate 32 != 0#32) = selfSession ∧
            sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 264 ≤ 2 ^ 64 ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 264 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
          m.Heap physAvail slotsAvail) ∗
        ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes by
        dsimp only [abiCallSpecSret]; rw [VDec.Lift.abiCallPreSret_5]
        dsimp only [AbiSpec.frame, trFromSessionStateSpec]]
      ir_pure_left ⟨hsret_eq, hstate_eq, hself, _, hsret264, _, _⟩
      subst sretV stateV
      exact IRReaches.conseq (by sep_perm)
        (tr_ir_ok m ab sretPtr statePtr selfV x2V x3V x4V sd selfSession
          physAvail slotsAvail physNeed slotsNeed stackNeed hab hsret264 hself hrcs)
    · cases a0 <;> (simp only [VDec.Lift.packArgsSret] at hpack; try cases hpack)
      cases a1 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a2 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a3 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a4 <;> (simp only [VDec.Lift.packArgsAux] at hpack; try cases hpack)
      cases a5 <;> (simp only [VDec.Lift.packArgsAux] at hpack; cases hpack)

/-- Self-contained `AbiCallOk` for `P117` (`trFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
theorem tr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (trSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P117` (`trFromSessionStateSym`, `hpl.sym_38`). -/
theorem tr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  exact tr_from_session_state_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `trFromSessionStateSpec` without requiring `ProtocolSessionCoreCtx`. -/
theorem tr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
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
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  have hrem_eq : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet10a.tr_session_after_eq sd with h | h <;> rw [h]
  refine tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret rb cap hsp hcap => ?_) hrcs hlog_align hlog_bnd hphys hslots hstack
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

end LibsignalBinary.Proofs.Protocol.TripleRatchet11
