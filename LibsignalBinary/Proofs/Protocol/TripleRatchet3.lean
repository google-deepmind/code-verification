/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5TripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `TripleRatchet::apply_to_session_state` ProofLib V5 Verification (`Protocol.TripleRatchet3`, `P119`)

Proves `tr_apply_to_session_state_atom_ok` and `tr_apply_to_session_state_sym_ok` (`P119`)
via ProofLib V5 Tier 0 (`MidProg`) over `GeneratedLean.VDec.ProtoV5TripleApplyDecomp` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SenderChain TripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolSessionCoreCtx ro_alias_cst16_off3b0)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoChainKeyData ProtoChainData
  ProtoChainOwn VecProtoChainOwn OptProtoChainKeyOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt
  OptSenderChainAt RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkAtom dropGlueVecChainAtom freeBlockNoRefundSpec
  dropGlueVecMkSpec dropGlueVecChainSpec drop_glue_vec_message_key_atom_ok drop_glue_vec_chain_atom_ok)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
  privateKeySerializeSpec private_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_eq_zero_iff ofNat64_add_one_ne_zero memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyToSessionStateAtom trApplyToSessionStateSym applyTrProto
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed trApplyToSessionStateSpec orr_4_of_align16
  cst16_off3b0_extract tr_forget_iks tr_forget_rs_tail someScBytes someScBytes_len optSenderChain_some_eq)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (uninit_join_eq ptsTo_split_n ptsTo_join_u64_3
  open_vec_at vec_open_close pack_opt_sc_none pack_opt_sc_some pack_opt_ck_some)
open LibsignalBinary.Generated.Protocol (cst16_off3b0Atom cst16_off3b0AtomId)
open GeneratedLean.VDec.ProtoV5TripleApplyDecomp (protoTripleApply_cc protoTripleApply_ccTable
  protoTripleApply_hints protoTripleApply_l2 protoTripleApply_lowerSoundWith)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.FastSep

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

/-! ## 1. Frame Definitions & Spatial Helpers -/

private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private def TrRestFrame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  VecProtoChainOwn block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState

private def TrMidFrame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) : SepProp :=
  TrRestFrame pl block trPtr statePtr tr sd ∗ ptsToUninit ab0 128 ∗
  ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

private def TrB3Frame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr newRkBuf oldRkBuf : BitVec 64) (oldRkCap : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (scBs : List (BitVec 8)) : SepProp :=
  TrRestFrame pl block trPtr statePtr tr sd ∗
  ptsTo ab0 .full scBs ∗ ptsToUninit (ab0 + 104#64) 24 ∗
  ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
  ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
  ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
  ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ block newRkBuf 32 ∗
  OptProtoChainOwn block (statePtr + 0x90#64) .full sd.senderChain ∗
  ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter

private def ScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗ ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗ ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗ ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false :=
  Bool.eq_false_iff.mpr fun hz => hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl)))

private theorem forget_hdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsTo_join_u64_3]
  exact (show (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2).length = 24 by simp) ▸ ptsTo_uninit_of_full p _

private theorem forget_ck32 (p w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  have h2 : (ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit (p + 24#64) 8 := by
    rw [show (ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) =
        ptsTo (p + 24#64) .full (leBytes32 w3 ++ pad) by
      dsimp only [ptsToU32]; simpa [BitVec.add_assoc, BitVec.reduceAdd] using
        (ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 w3) (bs2 := pad) (by simp [hpad])).symm]
    have h := ptsTo_uninit_of_full (p + 24#64) (leBytes32 w3 ++ pad)
    rw [show (leBytes32 w3 ++ pad).length = 8 by simp [hpad]] at h; exact h
  refine Entails.trans (by sep_rw [forget_hdr24 p w0 w1 w2, h2]; sep_cancel : _ ⊢
    |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 8))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := p) (m := 24) (n := 8) rfl (by decide))))

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢ RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (vec_open_close hdrPtr v.length buf v ⟨hhdr, Nat.le_refl _, h63, hne, hbnd⟩)
  dsimp only [TripleRatchetV1Common.PqTail]
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

private theorem pack_rk32 {block : BitVec 64 → Nat → SepProp} {statePtr newRkBuf : BitVec 64}
    (rk : List (BitVec 8)) (hrk32 : rk.length = 32)
    (hrk24 : (statePtr + 0x30#64).toNat + 24 ≤ 2 ^ 64) (hne : newRkBuf ≠ 0#64) (hbd : newRkBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 (statePtr + 0x30#64) .full 32#64 ∗ ptsToU64 (statePtr + 0x38#64) .full newRkBuf ∗
      ptsToU64 (statePtr + 0x40#64) .full 32#64 ∗ ptsTo newRkBuf .full rk ∗ block newRkBuf 32) ⊢
      RustVecU8Own block (statePtr + 0x30#64) .full rk := by
  have h := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x30#64) (buf := newRkBuf) (v := rk)
    hrk24 (by omega) (by omega) hne (by omega)
  rw [hrk32] at h; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h

private theorem pack_none_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr w22 w23 w24 w25 : BitVec 64} {w28 : BitVec 32} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4) :
    ScWords statePtr vecNoneNicheWord w22 w23 w24 w25 w28 ckPad ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full none := by
  let tailBs : List (BitVec 8) :=
    leBytes64 w22 ++ (leBytes64 vecNoneNicheWord ++ (leBytes64 w23 ++ (leBytes64 w24 ++
    (leBytes64 w23 ++ (leBytes64 0#64 ++ (leBytes64 8#64 ++ (leBytes64 0#64 ++
    (leBytes64 32#64 ++ (leBytes64 w25 ++ (leBytes64 32#64 ++ (leBytes32 w28 ++ ckPad)))))))))))
  refine Entails.trans ?_ (pack_opt_sc_none (block := block) (statePtr + 0x90#64) tailBs
    ⟨by bv_omega, by simp [tailBs, hckPad]⟩)
  unfold ScWords ptsToU64 ptsToU32; dsimp only [tailBs]
  repeat rw [ptsTo_append (by simp [hckPad])]
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

private theorem pack_some_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr pubBuf privBuf ckBuf : BitVec 64} {sc : SenderChain} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (hpubNe : pubBuf ≠ 0#64) (hpubBd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hprivNe : privBuf ≠ 0#64) (hprivBd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hckNe : ckBuf ≠ 0#64) (hckBd : ckBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo pubBuf .full sc.ratchetKey.publicKey.serialize ∗ block pubBuf 33 ∗
      ptsTo privBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ block privBuf 32 ∗
      ptsTo ckBuf .full (keyToBytes32 sc.chainKey.key) ∗ block ckBuf 32 ∗
      ScWords statePtr 33#64 pubBuf 32#64 privBuf ckBuf sc.chainKey.index ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full (some (.ofSenderChain sc)) := by
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_opt_ck_some (block := block) (statePtr + 0xd8#64) 32 ckBuf
    (ProtoChainKeyData.ofChainKey sc.chainKey) ckPad ⟨by bv_omega, hckPad⟩
    ⟨by bv_omega, by dsimp [ProtoChainKeyData.ofChainKey]; omega, by decide, hckNe, hckBd⟩
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢
      DefsLayout.VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [DefsLayout.VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  refine Entails.trans ?_ (pack_opt_sc_some (block := block) (statePtr + 0x90#64) (.ofSenderChain sc) (by bv_omega))
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey, ScWords, TripleRatchetV1Common.PqTail] at hp3 ⊢
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [show (32 = 0) = False from by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj,
    BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  sep_rw [hp1, hp2, hmk, hp3]; sep_cancel

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else DefsLayout.ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢ VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn; refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left hp ?_; simp only [↓reduceIte]; sep_cancel

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else DefsLayout.ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block buf (104 * cap)) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]; exact Entails.rfl

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, KeyPairAt, ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    SessionClone0.pure_eq_emp hp, SessionClone0.pure_eq_emp (show (p + 4#64).toNat + 64 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 68#64).toNat + 36 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 4#64).toNat + 32 ≤ 2 ^ 64 by bv_omega),
    SessionClone0.pure_eq_emp (show (p + 36#64).toNat + 32 ≤ 2 ^ 64 by bv_omega), emp_sepConj]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      ptsTo_split_n p .full 16 bs (by omega) (by omega), List.drop_zero,
      List.take_of_length_le (show (bs.drop 16).length ≤ 16 by simp [h32])]

private theorem joinPairQ_32 (p : BitVec 64) {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) ⊢ ptsTo p .full bs :=
  Entails.of_eq (loadPairQ_32 h32).symm

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗ ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  have step : ∀ (k : Nat), k + 16 ≤ 104 → ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) =
      (ptsTo (p + BitVec.ofNat 64 k) .full (leBytes128 (word128OfBytesLE bs k)) ∗
       ptsTo (p + BitVec.ofNat 64 (k + 16)) .full (bs.drop (k + 16))) := fun k hk => by
    rw [ptsTo_split_n _ .full 16 (bs.drop k) (by simp [h104]; omega) (by simp [h104]; omega), List.drop_drop,
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm k 16]
  have h0 : ptsTo p .full bs = ptsTo (p + BitVec.ofNat 64 0) .full (bs.drop 0) := by simp
  rw [h0, step 0 (by decide), step 16 (by decide), step 32 (by decide), step 48 (by decide),
      step 64 (by decide), step 80 (by decide), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (show (bs.drop 96).length ≤ 8 by simp [h104]), show p + BitVec.ofNat 64 0 = p by simp]

private theorem join_ptsTo_104 (p : BitVec 64) {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗ ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
     ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (split_ptsTo_104 h104).symm

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout protoTripleApply_hints.frameSize protoTripleApply_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp0, rfl⟩; change (sp0 + BitVec.ofInt 64 (-224)).toNat % 16 = 0; bv_omega
private theorem cst16_off3b0_bytes_eq : cst16_off3b0Atom.bytes = leBytes64 0#64 ++ leBytes64 32#64 := by decide +kernel
private theorem enc_dec_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
  rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 h]
private theorem val_enc64 (w : BitVec 64) : Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := by simp [Val.encodeLE, leBytes64, BitVec.extractLsb']
private theorem val_enc32 (w : BitVec 32) : Val.encodeLE .w32 (.int .w32 w) = leBytes32 w := by simp [Val.encodeLE, leBytes32, BitVec.extractLsb']
private theorem val_enc128 (w : BitVec 128) : Val.encodeLE .w128 (.v128 w) = leBytes128 w := by simp [Val.encodeLE, leBytes128, BitVec.extractLsb']

private theorem forget_u64_tail (p w : BitVec 64) (tail : List (BitVec 8)) (n : Nat)
    (hlen : tail.length = n) (hn : 8 + n ≤ 2 ^ 64) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + n) := by
  rw [show (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) = ptsTo p .full (leBytes64 w ++ tail) by
    unfold ptsToU64; simpa [AtomSep.Pure.leBytes64_length] using
      (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail) (by simp [hlen]; omega)).symm]
  exact (show (leBytes64 w ++ tail).length = 8 + n by simp [hlen]) ▸ ptsTo_uninit_of_full p _

private theorem forget_ptsTo_merge {p q : BitVec 64} {bs : List (BitVec 8)} {m n : Nat}
    (hlen : bs.length = m) (hq : q = p + BitVec.ofNat 64 m) (hmn : m + n ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit q n) ⊢ |==> ptsToUninit p (m + n) :=
  Entails.trans (sepConj_mono_left _ (hlen ▸ ptsTo_uninit_of_full p bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (uninit_join_eq hq hmn))))

private theorem forget_u32_tail_merge {p : BitVec 64} {w : BitVec 32} {tail : List (BitVec 8)} (htail : tail.length = 100) :
    (ptsToU32 p .full w ∗ ptsTo (p + 4#64) .full tail ∗ ptsToUninit (p + 104#64) 24) ⊢ |==> ptsToUninit p 128 := by
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU32 p .full w ∗ ptsTo (p + 4#64) .full tail) ∗ ptsToUninit (p + 104#64) 24) ?_
  rw [show (ptsToU32 p .full w ∗ ptsTo (p + 4#64) .full tail) = ptsTo p .full (leBytes32 w ++ tail) by
    unfold ptsToU32; simpa [AtomSep.Pure.leBytes32_length] using
      (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 w) (bs2 := tail) (by simp [htail])).symm]
  exact forget_ptsTo_merge (by simp [htail]) rfl (by decide)

private theorem forget_hdr24_merge_l {p : BitVec 64} (w0 w1 w2 : BitVec 64) :
    (ptsToUninit p 24 ∗ ptsToU64 (p + 24#64) .full w0 ∗ ptsToU64 (p + 32#64) .full w1 ∗
      ptsToU64 (p + 40#64) .full w2) ⊢ |==> ptsToUninit p 48 := by
  have hf := forget_hdr24 (p + 24#64) w0 w1 w2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf
  refine Entails.trans (by sep_rw [hf]; sep_cancel : _ ⊢ |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := p) (m := 24) (n := 24) rfl (by decide))))

private theorem forget_sc_hdr24_ab {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) (w0 w1 w2 : BitVec 64) :
    (ptsTo p .full bs ∗ ptsToU64 (p + 104#64) .full w0 ∗ ptsToU64 (p + 112#64) .full w1 ∗
      ptsToU64 (p + 120#64) .full w2) ⊢ |==> ptsToUninit p 128 := by
  have hf2 := forget_hdr24 (p + 104#64) w0 w1 w2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf2
  refine Entails.trans (by sep_rw [h104 ▸ ptsTo_uninit_of_full p bs, hf2]; sep_cancel : _ ⊢
    |==> (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 24))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := p) (m := 104) (n := 24) rfl (by decide))))

private theorem forget_rk_rs_tail {trPtr : BitVec 64} (rs : CryptoGames.LibsignalSession.RatchetState)
    (pad : List (BitVec 8)) (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (ptsTo (trPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗ ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full pad) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 := by
  have hf1 : ptsTo (trPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 32 :=
    (show (keyToBytes32 rs.rootKey).length = 32 by simp [keyToBytes32]) ▸ ptsTo_uninit_of_full _ _
  refine Entails.trans (by sep_rw [hf1, tr_forget_rs_tail rs pad htr264 hpad4]; sep_cancel : _ ⊢
    |==> (ptsToUninit (trPtr + 0x80#64) 32 ∗ ptsToUninit (trPtr + 0xa0#64) 16))
    (bupd_mono (Entails.of_eq (uninit_join_eq (p := trPtr + 0x80#64) (m := 32) (n := 16) (by bv_omega) (by decide))))

/-! ## 2. ProofLib V5 Callee Environment & Linked `MidProg` -/

private def trApplySymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  | 1 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 4 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 5 => pl.atomAddr dropGlueVecMkAtom.id
  | 6 => pl.atomAddr cst16_off3b0AtomId
  | 7 => pl.atomAddr dropGlueVecChainAtom.id
  | 8 => pl.symAddr "memcpy"
  | 9 => pl.symAddr "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serialize"
  | 10 => pl.atomAddr trApplyToSessionStateAtom.id
  | _ => 0#64

section TrExt
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private def trApplyStackOf (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 0 | 1 => m.mallocStackNeed | 2 => m.freeStackNeed | 3 => 32 + m.mallocStackNeed
  | 5 => 48 + m.freeStackNeed | 7 => 96 + m.freeStackNeed | 8 => 0
  | 9 => 32 + m.mallocStackNeed | 10 => trApplyStackNeed m | _ => 0

private def noAllocV4Spec : V4CallSpec SepProp := mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)
private def allocPre (m : MallocngIface onExit pl) (p : Nat × Nat) : List (BitVec 64) → SepProp
  | [req, align] => ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
      mallocPhysCost req.toNat ≤ p.1 ∧ mallocSlotsCost req.toNat ≤ p.2⌝ ∗ m.Heap p.1 p.2
  | _ => ⌜False⌝
private def allocPost (m : MallocngIface onExit pl) (p : Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ Arm64.USER_VA_LIMIT ∧
      ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr req.toNat ∗ m.Block ptr req.toNat ∗
      m.Heap (p.1 - mallocPhysCost req.toNat) (p.2 - mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝
private def allocV4Spec (m : MallocngIface onExit pl) (p : Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 2 2 1 (allocPre m p) (allocPost m p)
private def deallocPre (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗ ptsToUninit p.1 p.2.1 ∗ m.Block p.1 p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def deallocPost (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, _], [] => m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def deallocV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × Nat × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 3 3 0 (deallocPre m p) (deallocPost m p)
private def pubSerPre (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PublicKey × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1 ∧ mallocPhysCost 33 ≤ p.2.2.2.1 ∧ mallocSlotsCost 33 ≤ p.2.2.2.2⌝ ∗ PublicKeyAt p.1 p.2.1 p.2.2.1 ∗ m.Heap p.2.2.2.1 p.2.2.2.2 | _ => ⌜False⌝
private def pubSerPost (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PublicKey × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0, r1] => PublicKeyAt p.1 p.2.1 p.2.2.1 ∗ BoxSliceRegsOwn m.Block r0 r1 p.2.2.1.serialize ∗
      m.Heap (p.2.2.2.1 - mallocPhysCost 33) (p.2.2.2.2 - mallocSlotsCost 33) | _, _ => ⌜False⌝
private def pubSerV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PublicKey × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 4 1 2 (pubSerPre m p) (pubSerPost m p)
private def dropMkPre (m : MallocngIface onExit pl) (p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1⌝ ∗ DefsLayout.VecProtoMessageKeyOwn m.Block p.1 .full p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def dropMkPost (m : MallocngIface onExit pl) (p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [] => ptsToUninit p.1 24 ∗ m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def dropMkV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 6 1 0 (dropMkPre m p) (dropMkPost m p)
private def dropChainPre (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 = p.1⌝ ∗ VecProtoChainOwn m.Block p.1 .full p.2.1 ∗ m.Heap p.2.2.1 p.2.2.2 | _ => ⌜False⌝
private def dropChainPost (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [] => ptsToUninit p.1 24 ∗ m.Heap p.2.2.1 p.2.2.2 | _, _ => ⌜False⌝
private def dropChainV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × List ProtoChainData × Nat × Nat) : V4CallSpec SepProp := mkV4GprSpec 6 1 0 (dropChainPre m p) (dropChainPost m p)
private def memcpyPre (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] => ⌜p.2.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat ∗ ptsTo src p.1 p.2 | _ => ⌜False⌝
private def memcpyPost (p : Dfrac × List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r0] => ptsTo dst .full p.2 ∗ ptsTo src p.1 p.2 ∗ ⌜r0 = dst⌝ | _, _ => ⌜False⌝
private def memcpyV4Spec (p : Dfrac × List (BitVec 8)) : V4CallSpec SepProp := mkV4GprSpec 7 3 1 (memcpyPre p) (memcpyPost p)
private def privSerPre (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) (sret : BitVec 64) : List (BitVec 64) → SepProp
  | [x0] => ⌜sret = p.1 ∧ x0 = p.2.1 ∧ p.1.toNat + 24 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ p.2.2.2.2.1 ∧ mallocSlotsCost 32 ≤ p.2.2.2.2.2⌝ ∗
      ptsToUninit p.1 24 ∗ PrivateKeyAt p.2.1 p.2.2.1 p.2.2.2.1 ∗ m.Heap p.2.2.2.2.1 p.2.2.2.2.2 | _ => ⌜False⌝
private def privSerPost (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) (_sret : BitVec 64) : List (BitVec 64) → SepProp
  | [_] => PrivateKeyAt p.2.1 p.2.2.1 p.2.2.2.1 ∗ RustVecU8Own m.Block p.1 .full p.2.2.2.1.bytes.toList ∗
      m.Heap (p.2.2.2.2.1 - mallocPhysCost 32) (p.2.2.2.2.2 - mallocSlotsCost 32) | _ => ⌜False⌝
private def privSerV4Spec (m : MallocngIface onExit pl) (p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat) : V4CallSpec SepProp := mkV4SretSpec 8 1 (privSerPre m p) (privSerPost m p)

private def trApplyExt (pl : LinkPlacement) (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  ((((((((Arm64EnvCtx.empty (trApplySymAddr pl) protoTripleApply_ccTable
    |>.withCall 0 1 noAllocV4Spec) |>.withCallFam 1 2 (allocV4Spec m))
    |>.withCallFam 2 3 (deallocV4Spec m)) |>.withCallFam 3 4 (pubSerV4Spec m))
    |>.withCallFam 5 6 (dropMkV4Spec m)) |>.withCallFam 7 6 (dropChainV4Spec m))
    |>.withCallFam 8 7 memcpyV4Spec) |>.withCallFam 9 8 (privSerV4Spec m))

private theorem trApplyExt_noAlloc {m : MallocngIface onExit pl} : (trApplyExt pl m).calls 0 1 noAllocV4Spec := by
  repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_alloc {m : MallocngIface onExit pl} (pa sa : Nat) : (trApplyExt pl m).calls 1 2 (allocV4Spec m (pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dealloc {m : MallocngIface onExit pl} (ptr : BitVec 64) (req pa sa : Nat) : (trApplyExt pl m).calls 2 3 (deallocV4Spec m (ptr, req, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, req, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_pubSer {m : MallocngIface onExit pl} (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : CryptoGames.LibsignalSession.PublicKey) (pa sa : Nat) :
    (trApplyExt pl m).calls 3 4 (pubSerV4Spec m (pkPtr, dqPk, pk, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pkPtr, dqPk, pk, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dropMk {m : MallocngIface onExit pl} (hdrPtr : BitVec 64) (mks : List DefsLayout.ProtoMessageKeyData) (pa sa : Nat) :
    (trApplyExt pl m).calls 5 6 (dropMkV4Spec m (hdrPtr, mks, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (hdrPtr, mks, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_dropChain {m : MallocngIface onExit pl} (hdrPtr : BitVec 64) (chs : List ProtoChainData) (pa sa : Nat) :
    (trApplyExt pl m).calls 7 6 (dropChainV4Spec m (hdrPtr, chs, pa, sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (hdrPtr, chs, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)
private theorem trApplyExt_memcpy {m : MallocngIface onExit pl} (dq : Dfrac) (bs : List (BitVec 8)) : (trApplyExt pl m).calls 8 7 (memcpyV4Spec (dq, bs)) :=
  Arm64EnvCtx.withCallFam_prev <| Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, bs)
private theorem trApplyExt_privSer {m : MallocngIface onExit pl} (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : CryptoGames.LibsignalSession.PrivateKey) (pa sa : Nat) :
    (trApplyExt pl m).calls 9 8 (privSerV4Spec m (sretPtr, skPtr, dqSk, sk, pa, sa)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (sretPtr, skPtr, dqSk, sk, pa, sa)

private theorem trApplyExt_sound {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ExtSound onExit ctx (trApplyExt pl m) (trApplyStackOf m) .sysv := by
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (trApplySymAddr pl) protoTripleApply_ccTable (trApplyStackOf m)
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr h0 (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec) (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    rfl (by dsimp [rustNoAllocShimSpec, trApplyStackOf]; omega) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr h1 (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p : Nat × Nat => rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed)
    (preFn := allocPre m) (postFn := allocPost m) rfl (fun _ => by simp only [rdlAllocSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr h2 (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × Nat × Nat × Nat => freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := deallocPre m) (postFn := deallocPost m) rfl (fun _ => by simp only [freeBlockNoRefundSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => dealloc_no_refund_in_runtime_ctx m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr h3 (sym := 3) (ccId := 4) (nArgs := 1) (nRets := 2)
    (abiSpec := fun p : BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PublicKey × Nat × Nat =>
      publicKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := pubSerPre m) (postFn := pubSerPost m) rfl (fun _ => by simp only [publicKeySerializeSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => public_key_serialize_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hpl rt hcore hrt hm)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr h4 (sym := 5) (ccId := 6) (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat =>
      dropGlueVecMkSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := dropMkPre m) (postFn := dropMkPost m) rfl (fun _ => by simp only [dropGlueVecMkSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => drop_glue_vec_message_key_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr h5 (sym := 7) (ccId := 6) (nArgs := 1) (nRets := 0)
    (abiSpec := fun p : BitVec 64 × List ProtoChainData × Nat × Nat =>
      dropGlueVecChainSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed)
    (preFn := dropChainPre m) (postFn := dropChainPost m) rfl (fun _ => by simp only [dropGlueVecChainSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => drop_glue_vec_chain_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
  have h7 := arm64ExtSound_withCallFam_abiCallOk_gpr h6 (sym := 8) (ccId := 7) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2) (preFn := memcpyPre) (postFn := memcpyPost)
    rfl (fun _ => by simp only [memcpyUninitSpec, trApplyStackOf]; omega) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => memcpy_in_rt p.1 p.2 hpl hrt)
  exact arm64ExtSound_withCallFam_sret h7 (sym := 9) (ccId := 8) (nArgs := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × CryptoGames.LibsignalSession.PrivateKey × Nat × Nat =>
      privateKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := privSerPre m) (postFn := privSerPost m) rfl (fun _ => by simp only [privateKeySerializeSpec, trApplyStackOf]; omega)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => private_key_serialize_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hpl rt hcore hrt hm)

private def trApplyProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := protoTripleApply_l2, cc := 0, abPred := FrameChunksAbLayout protoTripleApply_hints.frameSize protoTripleApply_hints.chunks }

private theorem trApplyProg_linked {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    Arm64ProgLinked onExit ctx trApplyProg (trApplyExt pl m) (trApplyStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl := Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded trApplyToSessionStateAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers trApplyToSessionStateAtom.id))
  refine (arm64ProgLinked_empty (trApplyExt_sound m hpl rt hcore hdrop hrt hm)).add (sym := 10) (cc := protoTripleApply_cc) rfl ?_
  intro envCtx hSymAddr _hInd hConvs hCallsEnv
  have hExtSym : (trApplyExt pl m).symAddr = trApplySymAddr pl := rfl
  have hExtConvs : (trApplyExt pl m).callConvs = protoTripleApply_ccTable := rfl
  refine protoTripleApply_lowerSoundWith onExit pl ctx envCtx (max (32 + m.mallocStackNeed) (96 + m.freeStackNeed))
    (fun d => trApplyStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd; simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [trApplyStackOf] <;> omega
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only at hcc hsig hcall ⊢; refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hCallsEnv _ _ _ _ _ (hExtConvs ▸ hcc) hsig hcall
  · intro desc hmem; simp only [protoTripleApply_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl; rw [hSymAddr, hExtSym]; simp [trApplySymAddr]

end TrExt

/-! ## 3. Block Proofs (`B16..B18`, `B8..B15`, `B4..B31`, `B0..B3`) -/

section TrBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
  {trPtr statePtr : BitVec 64} {tr : TripleRatchet (List (BitVec 8))} {sd : ProtoSessionData}
  {physAvail slotsAvail physNeed slotsNeed : Nat}

private def trApplyV4Spec (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 0
    (fun | [a0, a1] => ⌜a0 = trPtr ∧ a1 = statePtr ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
            TripleRatchetOwn m.Block trPtr .full tr ∗ SessionStructureOwn m.Block statePtr .full sd ∗
            m.Heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun _ _ => ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (applyTrProto tr sd) ∗ m.Heap pa sa)

private def trApplyPost (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic protoTripleApply_l2.allocas ab ∗
    (trApplyV4Spec m trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed).post
      [.int .w64 trPtr, .int .w64 statePtr] rets)

private abbrev trApplyCtx (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : MidBlockCtx arm64V4Arch .erased where
  prog := trApplyProg; ext := trApplyExt pl m; cfg := { tlsBase := 0#64 }; onExit := fun o _ => onExit o
  fn := protoTripleApply_l2; ab := ab
  post := trApplyPost m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed

private abbrev trBlk (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) (bid : BlockId) (args : List Val) : SepProp :=
  (trApplyCtx m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed).wpBlk bid args

private theorem midAllocaRes_trApply (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoTripleApply_l2.allocas ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp) := rfl

private theorem apply_bupd_lhs {P Q R : SepProp} [h : AtomSep.IPM.ElimBupd R]
    (hupd : P ⊢ |==> Q) (hk : Q ⊢ R) : P ⊢ R :=
  Entails.trans hupd (Entails.trans (bupd_mono hk) h.elim_bupd)

private theorem elim_bupd_lhs {P R : SepProp} [h : AtomSep.IPM.ElimBupd R]
    (hk : P ⊢ R) : |==> P ⊢ R :=
  Entails.trans (bupd_mono hk) h.elim_bupd

private theorem hb16_ok (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w22 w21 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain)) :
    |==> (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
      ptsToUninit (statePtr + 0x90#64) 104 ∗ WandRes ∗ m.Heap pa sa) ⊢
    trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 16
      [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
       .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28] := by
  prog_enter; refine elim_bupd_lhs ?_; dsimp only [TrMidFrame, TrRestFrame]
  prog_alloca_split (statePtr + 0x90#64) into [8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 4, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block
  rw [show (progArch arm64V4Arch .erased trApplyProg (trApplyExt pl m) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (trApplyExt pl m) 6 = pl.atomAddr cst16_off3b0AtomId from rfl, cst16_off3b0_bytes_eq]
  prog_steps_block 64
  rw [enc_dec_w128 (by simp), ← SessionClone0.ptsToU64_pair_eq (statePtr + 208#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_materialize (statePtr + 244#64); intro ckPad hckPad
  have hsc := hwand ckPad hckPad; dsimp only [ScWords, ptsToU64, ptsToU32] at hsc
  simp only [val_enc64, val_enc32, ptsToU64]
  refine Entails.trans (by sep_rw [hsc]; sep_perm) ?_
  prog_ext_call! (trApplyExt_dropChain (statePtr + 0x48#64) sd.receiverChains pa sa) => _; dsimp only
  ipm enter as [[hUnRc, hHeap], hScNew, [[hRo, hTrRc], [hTrPqr, hTrC8], hSessF], [hStPq, hAb0, hTr18], hStRk, hStPctr]
  ipm have exists rcCap, exists rcBuf, [pure hRcP, hTrRc0, hTrRc1, hTrRc2, hTrRcTail] consuming hTrRc by
    vecChain_open m.Block trPtr (tr.ratchet.receiverChains.map .ofReceiverChain)
  ipm have exists oldPqCap, exists oldPqBuf, [pure hOldPqP, hOldPq0, hOldPq1, hOldPq2, hOldPqTail] consuming hStPq by
    open_vec_at (block := m.Block) (statePtr + 0x78#64) sd.pqRatchetState
  rcases hRcP with ⟨_, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩
  rcases hOldPqP with ⟨hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd⟩
  ipm have hTrRc01 consuming [hTrRc0, hTrRc1] by
    Entails.of_eq (SessionClone0.ptsToU64_pair_eq trPtr (BitVec.ofNat 64 rcCap) rcBuf)
  ipm exit; prog_alloca_split (statePtr + 0x48#64) into [16, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; prog_steps_block 32
  have hrc16 : (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf).length = 16 := by simp
  rw [Val.encodeLE_decodeLE .w128 hrc16, val_enc64, ← SessionClone0.ptsToU64_pair_eq (statePtr + 0x48#64),
      ← SessionClone0.ptsToU64_pair_eq trPtr]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := tr.ratchet.receiverChains.map .ofReceiverChain)
    ⟨by bv_omega, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf
    (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf
    (BitVec.ofNat 64 sd.pqRatchetState.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc hf_pq
  let S18 : SepProp := TrSessionFrame m.Block statePtr sd ∗
    RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
    VecProtoChainOwn m.Block (statePtr + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
    OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
    ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗ m.Heap pa sa
  let U18 : SepProp := ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗ ptsToUninit (trPtr + 0xc8#64) 64
  have hb18 : |==> (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToUninit (ab 0) 128 ∗ U18 ∗ RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗ S18) ⊢
      trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 18 [.int .w64 trPtr, .int .w64 (statePtr + 0x78#64)] := by
    prog_enter; ipm enter as [mod [hRo, hAb0, hU18, hTrPq, hUnPq, hS18]]
    ipm have exists pqCap, exists pqBuf, [pure hPqP, hPq0, hPq1, hPq2, hPqTail] consuming hTrPq by
      open_vec_at (block := m.Block) (trPtr + 0xb0#64) tr.pqrState
    rcases hPqP with ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩
    ipm have hPq01 consuming [hPq0, hPq1] by
      Entails.of_eq (SessionClone0.ptsToU64_pair_eq (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf)
    ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_alloca_split (statePtr + 0x78#64) into [16, 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block 32
    have hpq16 : (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf).length = 16 := by simp
    rw [Val.encodeLE_decodeLE .w128 hpq16, val_enc64, ← SessionClone0.ptsToU64_pair_eq (statePtr + 0x78#64),
        ← SessionClone0.ptsToU64_pair_eq (trPtr + 0xb0#64)]
    have hpack_pq := vec_open_close (block := m.Block) (statePtr + 0x78#64) pqCap pqBuf tr.pqrState ⟨hpqState24, hpqLe, hpq63, hpqNe, hpqBnd⟩
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (U18 ∗ ptsToUninit (trPtr + 0xb0#64) 24) ⊢ ptsToUninit trPtr 264 := by
      dsimp only [U18]
      refine Entails.trans (by sep_perm : _ ⊢ (((ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152) ∗
        ptsToUninit (trPtr + 0xb0#64) 24) ∗ ptsToUninit (trPtr + 0xc8#64) 64)) (Entails.of_eq ?_)
      rw [uninit_join_eq (p := trPtr) (m := 24) (n := 152) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 176) (n := 24) rfl (by decide),
        uninit_join_eq (p := trPtr) (m := 200) (n := 64) rfl (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_pq hf_tr_pq ⊢
    dsimp only [trApplyPost, trApplyV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    rw [midAllocaRes_arm64_eq, show protoTripleApply_l2.allocas = [{ size := 128, align := 16 }] from rfl, allocaRes_singleton]
    sep_rw [hpack_pq]
    refine Entails.trans (by sep_rw [hf_tr_pq]; sep_cancel : _ ⊢
      |==> (ptsToUninit (ab 0) 128 ∗ S18 ∗ (U18 ∗ ptsToUninit (trPtr + 0xb0#64) 24) ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full tr.pqrState)) (bupd_mono ?_)
    sep_rw [hmerge_tr]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bd Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
    dsimp only [S18]; unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl))))
    sep_cancel
  by_cases hc0 : oldPqCap = 0
  · subst hc0; prog_branch_true; refine Entails.trans ?_ hb18
    dsimp only [S18, U18, TripleRatchetV1Common.PqTail]; simp only [↓reduceIte]; sep_rw [hpack_rc, hf_tr_rc, hf_pq]; sep_cancel
  · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
    prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
    refine apply_bupd_lhs (by sep_rw [vecBuf_clear oldPqBuf oldPqCap sd.pqRatchetState holdPqLe holdPqBnd]; exact bupd_intro _) ?_
    prog_ext_call! (trApplyExt_dealloc oldPqBuf oldPqCap pa sa) => _; dsimp only; prog_steps 2
    refine Entails.trans ?_ hb18; dsimp only [S18, U18]; sep_rw [hpack_rc, hf_tr_rc, hf_pq]; sep_cancel

private theorem hb8_ok (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w22 w21 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain)) :
    |==> (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ WandRes ∗ m.Heap pa sa) ⊢
    trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 8
      [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
       .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28] := by
  let a8 : List Val := [.int .w64 trPtr, .int .w64 statePtr, .int .w64 w22, .int .w64 w21,
    .int .w64 w23, .int .w64 w24, .int .w64 w25, .int .w64 w28]
  let F8 : SepProp := TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗ WandRes ∗ m.Heap pa sa
  have h16 : |==> (ptsToUninit (statePtr + 0x90#64) 104 ∗ F8) ⊢
      trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 16 a8 :=
    Entails.trans (bupd_mono (by dsimp only [F8]; sep_perm))
      (hb16_ok hab0_bd hst344 w22 w21 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
  prog_enter; ipm enter as [mod [hMid, hOptSc, hW, hHeap]]
  cases hosc : sd.senderChain with
  | none =>
    ipm ctx unfold [OptProtoChainOwn]; ipm have exists tail96, [pure hT96P, hNiche, hTail96] from hyp hOptSc
    rcases hT96P with ⟨_, htail96⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_true by decide
    refine Entails.trans ?_ h16
    have hf := forget_u64_tail (statePtr + 0x90#64) vecNoneNicheWord tail96 96 htail96 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf; dsimp only [F8]; sep_rw [hf]; sep_cancel
  | some oldCh =>
    ipm ctx unfold [OptProtoChainOwn, ProtoChainOwn]; ipm have [pure _, hPub, hPriv, hMk, hCk] from hyp hOptSc
    ipm have exists pCap, exists pBuf, [pure hPP, hP0, hP1, hP2, hPTail] consuming hPub by
      open_vec_at (block := m.Block) (statePtr + 0x90#64) oldCh.senderRatchetKey
    ipm have exists sCap, exists sBuf, [pure hSP, hS0, hS1, hS2, hSTail] consuming hPriv by
      open_vec_at (block := m.Block) (statePtr + 0x90#64 + 24#64) oldCh.senderRatchetKeyPrivate
    rcases hPP with ⟨_, hpLe, hp63, hpNe, hpBd⟩; rcases hSP with ⟨_, hsLe, hs63, hsNe, hsBd⟩
    ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_false by exact ofNat64_add_one_ne_zero hp63
    let F15 : SepProp := ptsToUninit (statePtr + 0x90#64) 48 ∗
      DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗ F8
    have hb15 : |==> (ptsToUninit (statePtr + 0xd8#64) 32 ∗ F15) ⊢
        trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 15 a8 := by
      prog_enter; refine elim_bupd_lhs ?_; dsimp only [a8, F15, F8]; prog_steps_block
      prog_ext_call! (trApplyExt_dropMk (statePtr + 0xc0#64) oldCh.messageKeys pa sa) => _; dsimp only; prog_steps 2
      refine Entails.trans ?_ h16
      have hmerge : (ptsToUninit (statePtr + 0x90#64) 48 ∗ ptsToUninit (statePtr + 0xc0#64) 24 ∗
          ptsToUninit (statePtr + 0xd8#64) 32) ⊢ ptsToUninit (statePtr + 0x90#64) 104 := by
        refine Entails.trans (by sep_perm : _ ⊢ ((ptsToUninit (statePtr + 0x90#64) 48 ∗
          ptsToUninit (statePtr + 0xc0#64) 24) ∗ ptsToUninit (statePtr + 0xd8#64) 32)) (Entails.of_eq ?_)
        rw [uninit_join_eq (p := statePtr + 0x90#64) (m := 48) (n := 24) (by bv_omega) (by decide),
          uninit_join_eq (p := statePtr + 0x90#64) (m := 72) (n := 32) (by bv_omega) (by decide)]
      dsimp only [F8]; sep_rw [hmerge]; exact Entails.trans (by sep_cancel) (bupd_intro _)
    have hb13 : |==> (OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F15) ⊢
        trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 13 a8 := by
      prog_enter; ipm enter as [mod [hCk', hF15]]
      cases hck : oldCh.chainKey with
      | none =>
        ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists t24, [pure hT24P, hCkNiche, hT24] from hyp hCk'
        rcases hT24P with ⟨_, ht24⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block; prog_branch_true by decide
        refine Entails.trans ?_ hb15
        have hf := forget_u64_tail (statePtr + 0xd8#64) vecNoneNicheWord t24 24 ht24 (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf; sep_rw [hf]; sep_cancel
      | some oldCk =>
        ipm ctx unfold [OptProtoChainKeyOwn]; ipm have exists ckP, [pure hCkPP, hCkVec, hCkIdx, hCkPad] from hyp hCk'
        rcases hCkPP with ⟨_, hckP⟩
        ipm have exists cCap, exists cBuf, [pure hCP, hC0, hC1, hC2, hCTail] consuming hCkVec by
          open_vec_at (block := m.Block) (statePtr + 0xd8#64) oldCk.key
        rcases hCP with ⟨_, hcLe, hc63, hcNe, hcBd⟩; ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_ck
        by_cases hc0 : cCap = 0
        · subst hc0; prog_branch_true by decide
          refine Entails.trans ?_ hb15; simp only [↓reduceIte]; sep_rw [hf_ck]; sep_cancel
        · prog_branch_false by exact Bool.eq_false_iff.mpr fun hlt => hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
          refine apply_bupd_lhs (by sep_rw [vecBuf_clear cBuf cCap oldCk.key hcLe hcBd]; exact bupd_intro _) ?_
          dsimp only [F15, F8]; prog_ext_call! (trApplyExt_dealloc cBuf cCap pa sa) => _; dsimp only; prog_steps 2
          refine Entails.trans ?_ hb15; dsimp only [F15, F8]; sep_rw [hf_ck]; sep_cancel
    have hb11 : |==> (ptsToUninit (statePtr + 0x90#64) 24 ∗ ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (statePtr + 0xb0#64) .full sBuf ∗ ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) ∗
        TripleRatchetV1Common.PqTail m.Block sCap sBuf oldCh.senderRatchetKeyPrivate ∗
        DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
        OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ F8) ⊢
        trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 11 a8 := by
      prog_enter; refine elim_bupd_lhs ?_; dsimp only [a8, TripleRatchetV1Common.PqTail, F8]; prog_steps_block
      have hf_s := forget_hdr24_merge_l (p := statePtr + 0x90#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_s
      by_cases hc0 : sCap = 0
      · subst hc0; prog_branch_true; refine Entails.trans ?_ hb13; dsimp only [F15, F8]; simp only [↓reduceIte]; sep_rw [hf_s]; sep_cancel
      · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
        prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
        refine apply_bupd_lhs (by sep_rw [vecBuf_clear sBuf sCap oldCh.senderRatchetKeyPrivate hsLe hsBd]; exact bupd_intro _) ?_
        prog_ext_call! (trApplyExt_dealloc sBuf sCap pa sa) => _; dsimp only; prog_steps 2
        refine Entails.trans ?_ hb13; dsimp only [F15, F8]; sep_rw [hf_s]; sep_cancel
    prog_enter; prog_steps_block
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_p
    by_cases hc0 : pCap = 0
    · subst hc0; prog_branch_true; refine Entails.trans ?_ hb11; dsimp only [TripleRatchetV1Common.PqTail, F8]; simp only [↓reduceIte]; sep_rw [hf_p]; sep_cancel
    · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
      prog_enter; prog_steps_block; simp only [hc0, ↓reduceIte]
      refine apply_bupd_lhs (by sep_rw [vecBuf_clear pBuf pCap oldCh.senderRatchetKey hpLe hpBd]; exact bupd_intro _) ?_
      prog_ext_call! (trApplyExt_dealloc pBuf pCap pa sa) => _; dsimp only; prog_steps 2
      refine Entails.trans ?_ hb11; dsimp only [TripleRatchetV1Common.PqTail, F8]; sep_rw [hf_p]; sep_cancel

private theorem tr_apply_some_budget (avail need c32 c33 : Nat)
    (h1 : need ≤ avail) (h2 : 4 * c32 + 2 * c33 ≤ need) :
    ∃ p1 p2 p3 p4 p5 p6 : Nat,
      p1 = avail - c32 ∧ p2 = p1 - c33 ∧ p3 = p2 - c33 ∧ p4 = p3 - c32 ∧ p5 = p4 - c32 ∧ p6 = p5 - c32 ∧
      c33 ≤ p1 ∧ c33 ≤ p2 ∧ c32 ≤ p3 ∧ c32 ≤ p4 ∧ c32 ≤ p5 ∧ avail - need ≤ p6 := by
  refine ⟨avail - c32, avail - c32 - c33, avail - c32 - c33 - c33, avail - c32 - c33 - c33 - c32,
   avail - c32 - c33 - c33 - c32 - c32, avail - c32 - c33 - c33 - c32 - c32 - c32,
   rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [Nat.sub_sub]); omega)

private theorem hb4_some_ok (sc : SenderChain)
    (hsc_case : tr.ratchet.senderChain = some sc)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed) :
    (TrRestFrame pl m.Block trPtr statePtr tr sd ∗
      ptsTo (ab 0) .full (someScBytes sc) ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
      ptsTo (trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
      RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗
      m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ⊢
    trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed
      4 [.int .w64 trPtr, .int .w64 statePtr,
        .int .w64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .int .w64 (ab 0 + 128#64)] := by
  dsimp only [trApplyPhysNeed] at hphys; dsimp only [trApplySlotsNeed] at hslots
  rcases tr_apply_some_budget physAvail physNeed (mallocPhysCost 32) (mallocPhysCost 33) hpa_need hphys with
    ⟨pa1, pa2, pa3, pa4, pa5, pa6, hpa1, hpa2, hpa3, hpa4, hpa5, hpa6,
     hpa1_33, hpa2_33, hpa3_32, hpa4_32, hpa5_32, hpa6_le⟩
  rcases tr_apply_some_budget slotsAvail slotsNeed (mallocSlotsCost 32) (mallocSlotsCost 33) hsa_need hslots with
    ⟨sa1, sa2, sa3, sa4, sa5, sa6, hsa1, hsa2, hsa3, hsa4, hsa5, hsa6,
     hsa1_33, hsa2_33, hsa3_32, hsa4_32, hsa5_32, hsa6_le⟩
  rw [← hpa1, ← hsa1]
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hab0_104_bd : (ab 0 + 104#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
  -- B4: PublicKey::serialize(ab 0 + 4) -> (boxPubPtr, boxPubLen) -> B19 -> B20
  prog_enter; prog_steps_block; rw [orr_4_of_align16 hab0_mod16]
  prog_ext_call! (trApplyExt_pubSer (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) => (boxPubPtr, boxPubLen)
  dsimp only; rw [← hpa2, ← hsa2]
  ipm enter as [[hPkAb, hBoxPub, hHeap2], hRest4]; ipm ctx unfold [BoxSliceRegsOwn]
  ipm have [pure hBoxP, hBoxTail] from hyp hBoxPub; rcases hBoxP with ⟨_, hboxPtrNe, hboxPtrBd, hboxLenEq⟩
  rw [hpubLen] at hboxLenEq hboxPtrBd; subst hboxLenEq; ipm exit
  simp only [hpubLen, show (33 = 0) = False from by decide, ↓reduceIte]
  prog_steps_block; prog_enter; prog_steps_block
  -- B20: alloc(33, 1) -> newPubBuf
  prog_enter; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa2 sa2) => newPubBuf
  dsimp only; rw [show (33#64).toNat = 33 from rfl, ← hpa3, ← hsa3]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewPubNe, _, _, hnewPubBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewPubNe
  -- B21: memcpy(newPubBuf, boxPubPtr, 33) + PrivateKey::serialize(ab 0 + 36, sret = ab 0 + 104) -> B25 -> B26
  prog_enter; prog_steps_block
  rw [show ptsToUninit newPubBuf 33 = ptsToUninit newPubBuf (33#64).toNat from rfl]
  prog_ext_call! (trApplyExt_memcpy .full sc.ratchetKey.publicKey.serialize) => _mc1; dsimp only; prog_steps_block
  prog_ext_call! (trApplyExt_privSer (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3) => _
  dsimp only; rw [← hpa4, ← hsa4]
  ipm enter as [[hSkAb, hPrivVec, hHeap4], hRest21]
  ipm have exists privCap, exists privBuf, [pure hPrivP, hPr0, hPr1, hPr2, hPrTail] consuming hPrivVec by
    open_vec_at (block := m.Block) (ab 0 + 104#64) sc.ratchetKey.privateKey.bytes.toList
  rcases hPrivP with ⟨_, hprivLe, hpriv63, hprivNe, hprivBd⟩; rw [hprivLen] at hprivLe
  have hprivCapNe0 : privCap ≠ 0 := by omega
  ipm exit; simp only [BitVec.add_assoc, BitVec.reduceAdd, hprivLen, hprivCapNe0, ↓reduceIte]
  prog_steps_block; prog_enter; prog_steps_block
  -- B26: alloc(32, 1) -> newPrivBuf
  prog_enter; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa4 sa4) => newPrivBuf
  dsimp only; rw [show (32#64).toNat = 32 from rfl, ← hpa5, ← hsa5]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewPrivNe, _, _, hnewPrivBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewPrivNe
  -- B27: memcpy(newPrivBuf, privBuf, 32) + load ckIdx + alloc(32, 1) -> newCkBuf
  prog_enter; prog_steps_block
  rw [show ptsToUninit newPrivBuf 32 = ptsToUninit newPrivBuf (32#64).toNat from rfl]
  prog_ext_call! (trApplyExt_memcpy .full sc.ratchetKey.privateKey.bytes.toList) => _mc2
  · exact ⟨hprivLen, hnewPrivBd, by change privBuf.toNat + 32 ≤ 2 ^ 64; omega⟩
  dsimp only; prog_steps_block; prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  prog_ext_call! (trApplyExt_alloc pa5 sa5) => newCkBuf
  dsimp only; rw [show (32#64).toNat = 32 from rfl, ← hpa6, ← hsa6]
  ipm enter as [[pure hP, hUn, hBlk, hHp], hR]; rcases hP with ⟨hnewCkNe, _, _, hnewCkBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewCkNe
  -- B28: copy 32B chainKey trPtr+92..+123 -> newCkBuf, load privCap
  rw [split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [loadPairQ_32 (p := trPtr + 92#64) hckLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split newCkBuf into [16, 16]
  prog_enter; prog_steps_block 32; simp only [val_enc128]
  prog_branch_false by exact ofNat64_ne_zero (by omega) hprivCapNe0
  -- B29: dealloc(privBuf, privCap, 1) -> B30 -> B31: dealloc(boxPubPtr, 33, 1) -> B8
  prog_enter; prog_steps_block
  have hclrPriv := vecBuf_clear privBuf privCap sc.ratchetKey.privateKey.bytes.toList (by omega) hprivBd
  rw [hprivLen] at hclrPriv; refine apply_bupd_lhs (by sep_rw [hclrPriv]; exact bupd_intro _) ?_
  prog_ext_call! (trApplyExt_dealloc privBuf privCap pa6 sa6) => _; dsimp only; prog_steps 2
  prog_enter; prog_steps_block; prog_enter; prog_steps_block
  refine apply_bupd_lhs (by sep_rw [hpubLen ▸ ptsTo_uninit_of_full boxPubPtr sc.ratchetKey.publicKey.serialize]; exact bupd_intro _) ?_
  prog_ext_call! (trApplyExt_dealloc boxPubPtr 33 pa6 sa6) => _; dsimp only; prog_steps 2
  -- Assemble TrMidFrame + WandRes and delegate to hb8_ok
  let WandRes : SepProp := ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
    ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
    ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
  have hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr 33#64 newPubBuf 32#64 newPrivBuf newCkBuf
        (BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index)) ckPad) ⊢
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) := by
    intro ckPad hckPad
    rw [hsc_case, show BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index) = sc.chainKey.index by bv_solve]
    exact Entails.trans (by dsimp only [WandRes]; sep_perm)
      (pack_some_sc hst344 hckPad hnewPubNe hnewPubBd hnewPrivNe hnewPrivBd hnewCkNe hnewCkBd)
  refine Entails.trans ?_ (hb8_ok hab0_bd hst344 newPubBuf 33#64 32#64 newPrivBuf newCkBuf
    (BitVec.zeroExtend 64 sc.chainKey.index) pa6 sa6 WandRes hpa6_le hsa6_le hwand)
  have hjoinTrCk := joinPairQ_32 (trPtr + 92#64) hckLen; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrCk
  have hjoinTrSc := Entails.of_eq (split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrSc
  have hjoinAbSc := Entails.of_eq (split_someScBytes (p := ab 0) sc (by bv_omega)).symm
  have hf_tr := forget_ptsTo_merge (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (bs := someScBytes sc)
    (m := 104) (n := 48) (someScBytes_len sc) (by bv_omega) (by decide)
  have hf_ab := forget_sc_hdr24_ab (p := ab 0) (bs := someScBytes sc) (someScBytes_len sc)
    (BitVec.ofNat 64 privCap) privBuf 32#64
  dsimp only [TrMidFrame, WandRes]
  sep_rw [joinPairQ_32 newCkBuf hckLen, hjoinTrCk]; sep_rw [hjoinTrSc, hjoinAbSc]; sep_rw [hf_tr, hf_ab]; sep_cancel

private theorem tr_apply_b0_budget (avail need c32 c33 : Nat)
    (h1 : need ≤ avail) (h2 : 4 * c32 + 2 * c33 ≤ need) :
    c32 ≤ avail ∧ avail - need ≤ avail - c32 := by
  omega

private theorem val_eq_int64_of_ty {v : Val} (h : v.ty = .int .w64) :
    ∃ w : BitVec 64, v = .int .w64 w := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

private theorem step_undef64 {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hL : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (h : ∀ w : BitVec 64, P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 w :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.undef (.int .w64) :: rest) env k := by
  have heq : ∀ Q, A.logic.Entails P Q = Entails P Q := fun Q => by rw [hL]; rfl
  rw [← heq]
  exact ProofLib.V4.Tactics.wpOps_undef_erased fun v hv => by
    rcases val_eq_int64_of_ty hv with ⟨w, rfl⟩
    rw [heq]; exact h w

private theorem hb0_ok (scBs padRs : List (BitVec 8)) (hscBs : scBs.length = 104) (hpadRs4 : padRs.length = 4)
    (hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (ab 0).toNat % 16 = 0)
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (hpa_need : physNeed ≤ physAvail) (hsa_need : slotsNeed ≤ slotsAvail)
    (hphys : trApplyPhysNeed ≤ physNeed) (hslots : trApplySlotsNeed ≤ slotsNeed)
    (hsc_ab : ptsTo (ab 0) .full scBs ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain)
    (hscSome : ∀ sc, tr.ratchet.senderChain = some sc → scBs = someScBytes sc) :
    |==> (TrRestFrame pl m.Block trPtr statePtr tr sd ∗ ptsToUninit (ab 0) 128 ∗
      ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
      RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap physAvail slotsAvail) ⊢
    trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed
      0 [.int .w64 trPtr, .int .w64 statePtr] := by
  prog_enter; refine elim_bupd_lhs ?_
  have ⟨hpa0_32, hpa1_le⟩ :=
    tr_apply_b0_budget physAvail physNeed (mallocPhysCost 32) (mallocPhysCost 33) hpa_need hphys
  have ⟨hsa0_32, hsa1_le⟩ :=
    tr_apply_b0_budget slotsAvail slotsNeed (mallocSlotsCost 32) (mallocSlotsCost 33) hsa_need hslots
  have halloc0 : 1 ≤ (32#64).toNat ∧ (32#64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64).toNat ≤ 16 ∧ (1#64).toNat ≤ (32#64).toNat ∧
      mallocPhysCost (32#64).toNat ≤ physAvail ∧ mallocSlotsCost (32#64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hpa0_32, hsa0_32⟩
  have hrkLen : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  -- B0: copy 104B senderChain from trPtr+0x18 into ab 0, load prevCtr, alloc 32B -> newRkBuf
  rw [split_ptsTo_104 (p := trPtr + 0x18#64) hscBs]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 8, 24]
  prog_steps_block 64; simp only [val_enc128]
  have hjoinAbSc := join_ptsTo_104 (ab 0) hscBs; simp only [ptsToU64] at hjoinAbSc
  have hjoinTrSc := join_ptsTo_104 (trPtr + 0x18#64) hscBs; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrSc
  sep_rw [hjoinAbSc, hjoinTrSc]
  prog_ext_call! trApplyExt_noAlloc => _; prog_steps_block
  let F0 : SepProp := TrRestFrame pl m.Block trPtr statePtr tr sd ∗
    ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsTo (ab 0) .full scBs ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
    ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
    ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
    ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
    RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
    OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
    ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [F0]; sep_cancel : _ ⊢ m.Heap physAvail slotsAvail ∗ F0) ?_
  prog_ext_call (trApplyExt_alloc physAvail slotsAvail) with F0
  · dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, allocPre]
    exact Entails.trans (by sep_cancel) (sepConj_mono_left _ (pure_sepConj_intro_left halloc0 Entails.rfl))
  intro rets
  have hdead : ∀ {Q : SepProp}, (⌜False⌝ ∗ F0) ⊢ Q := fun {_} => by
    ipm enter as [hF, _]; ipm have [pure h] from hyp hF; exact h.elim
  rcases rets with _ | ⟨⟨w, newRkBuf⟩ | _ | _, _ | _⟩
  case nil | cons.v128.nil | cons.bool.nil | cons.v128.cons | cons.bool.cons => exact hdead
  case cons.int.cons => cases w <;> exact hdead
  cases w
  case w8 | w16 | w32 => exact hdead
  dsimp only [allocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, allocPost, F0,
    List.reverse, List.cons_append, List.nil_append]
  rw [show (32#64).toNat = 32 from rfl]
  ipm enter as [[pure hNewRkP, hNewRkUn, hNewRkBlk, hHeap1], hRest0]
  rcases hNewRkP with ⟨hnewRkNe, _, _, hnewRkBd⟩; ipm exit
  prog_steps_block; prog_branch_false by exact beq_false_of_ne hnewRkNe
  -- Open sd.rootKey at statePtr + 0x30
  refine Entails.trans (by sep_rw [open_vec_at (block := m.Block) (statePtr + 0x30#64) sd.rootKey]; exact Entails.rfl) ?_
  ipm enter as [hOldRkAll, hRestRk]
  ipm have exists oldRkCap, exists oldRkBuf, [pure hOldRkP, hRk0, hRk1, hRk2, hRkTail] from hyp hOldRkAll
  rcases hOldRkP with ⟨holdRk24, holdRkLe, holdRk63, holdRkNe, holdRkBd⟩; ipm exit
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- B3: tag check + stores prevCtr & newRkVec -> B7/B8 (none) or B4 (some)
  have hb3 : ∀ u23 u24 u25 u28 : BitVec 64,
      |==> (TrB3Frame pl m.Block (ab 0) trPtr statePtr newRkBuf oldRkBuf oldRkCap tr sd scBs ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ⊢
      trBlk m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed 3
        [.int .w64 trPtr, .int .w64 statePtr, .int .w64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter),
         .int .w64 (ab 0 + 128#64), .int .w64 newRkBuf, .int .w64 u23, .int .w64 u24, .int .w64 u25, .int .w64 u28] := by
    intro u23 u24 u25 u28; prog_enter; refine elim_bupd_lhs ?_; dsimp only [TrB3Frame]
    have hpackRk := pack_rk32 (block := m.Block) (statePtr := statePtr) (newRkBuf := newRkBuf)
      (keyToBytes32 tr.ratchet.rootKey) hrkLen (by bv_omega) hnewRkNe hnewRkBd
    simp only [ptsToU64] at hpackRk
    cases hsc_case : tr.ratchet.senderChain with
    | none =>
      rw [hsc_case] at hsc_ab; refine Entails.trans (by sep_rw [hsc_ab]; exact Entails.rfl) ?_
      ipm enter as [hAbOpt, hRest3]; ipm ctx unfold [OptSenderChainAt]
      ipm have exists abTail, [pure hAbTailP, hAbTag, hAbTail] from hyp hAbOpt
      rcases hAbTailP with ⟨_, hAbTailLen⟩; ipm exit
      prog_steps_block 64; prog_enter; prog_steps_block; simp only [val_enc32, val_enc64]
      have hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
          (emp ∗ ScWords statePtr vecNoneNicheWord (BitVec.zeroExtend 64 tr.ratchet.previousCounter)
            u23 u24 u25 (BitVec.truncate 32 u28) ckPad) ⊢
          OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) := by
        intro ckPad hckPad; rw [hsc_case, emp_sepConj]; exact pack_none_sc hst344 hckPad
      refine Entails.trans ?_ (hb8_ok hab0_bd hst344
        (BitVec.zeroExtend 64 tr.ratchet.previousCounter) vecNoneNicheWord u23 u24 u25 u28
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) emp hpa1_le hsa1_le hwand)
      have hf_tr := forget_ptsTo_merge (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (m := 104) (n := 48) hscBs (by bv_omega) (by decide)
      dsimp only [TrMidFrame]; sep_rw [hpackRk, forget_u32_tail_merge (p := ab 0) (w := 0#32) hAbTailLen, hf_tr]; sep_cancel
    | some sc =>
      have hsc_eq := hscSome sc hsc_case; subst hsc_eq
      rw [split_someScBytes (p := ab 0) sc (by bv_omega)]; prog_steps_block 64; simp only [val_enc32, val_enc64]
      refine Entails.trans ?_ (hb4_some_ok sc hsc_case hab0_bd hab0_mod16 htr264 hst344 hpa_need hsa_need hphys hslots)
      sep_rw [hpackRk, Entails.of_eq (split_someScBytes (p := ab 0) sc (by bv_omega)).symm]; sep_cancel
  -- B1: undef x4, copy 32B rootKey trPtr+0x80 -> newRkBuf, load oldRkCap, branch on oldRkCap == 0
  rw [loadPairQ_32 (p := trPtr + 0x80#64) hrkLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split newRkBuf into [16, 16]; prog_enter
  refine step_undef64 rfl fun u23 => step_undef64 rfl fun u24 => step_undef64 rfl fun u25 => step_undef64 rfl fun u28 => ?_
  prog_steps_block 32; simp only [val_enc128]
  have hjoinTrRk := joinPairQ_32 (trPtr + 0x80#64) hrkLen; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinTrRk
  have hf_rk := forget_rk_rs_tail tr.ratchet padRs htr264 hpadRs4
  sep_rw [joinPairQ_32 newRkBuf hrkLen, hjoinTrRk]
  by_cases hc0 : oldRkCap = 0
  · subst hc0; prog_branch_true; refine Entails.trans ?_ (hb3 u23 u24 u25 u28)
    dsimp only [TrB3Frame]; simp only [↓reduceIte]; sep_rw [hf_rk]; sep_cancel
  · prog_branch_false by exact ofNat64_ne_zero (by omega) hc0
    -- B2: undef x4, load oldRkBuf, dealloc(oldRkBuf, oldRkCap, 1) -> B3
    prog_enter
    refine step_undef64 rfl fun u23' => step_undef64 rfl fun u24' => step_undef64 rfl fun u25' => step_undef64 rfl fun u28' => ?_
    prog_steps_block; simp only [hc0, ↓reduceIte]
    refine apply_bupd_lhs (by sep_rw [vecBuf_clear oldRkBuf oldRkCap sd.rootKey holdRkLe holdRkBd]; exact bupd_intro _) ?_
    let F2 : SepProp := TrRestFrame pl m.Block trPtr statePtr tr sd ∗
      ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32 ∗
      ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsTo (ab 0) .full scBs ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
      ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (trPtr + 0xac#64) .full padRs ∗
      OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗ ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
      ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length)
    prog_ext_call (trApplyExt_dealloc oldRkBuf oldRkCap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) with F2
    · dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, deallocPre, F2]
      exact Entails.trans (by sep_cancel) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, holdRkNe⟩ Entails.rfl))
    intro rets; rcases rets with _ | ⟨_, _⟩; swap
    · dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm enter as [hF, _]; ipm have [pure h] from hyp hF; exact h.elim
    dsimp only [deallocV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, deallocPost, F2, List.reverse, List.nil_append]
    prog_steps 2; refine Entails.trans ?_ (hb3 u23' u24' u25' u28'); dsimp only [TrB3Frame]; sep_rw [hf_rk]; sep_cancel

end TrBlocks

/-! ## 4. Main `P119` V5 Theorems -/

public theorem tr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trApplyToSessionStateAtom.id) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel))
      (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  have hLinked := trApplyProg_linked m hpl rt hcore hrat hdrop hrt hm
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec protoTripleApply_cc (trApplyStackOf m 10)
      (trApplyV4Spec m trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed))
    (by dsimp [V4CallSpec.toAbiSpec, trApplyToSessionStateSpec, trApplyStackOf]; exact hstack)
    (fun _ => by
      dsimp only [V4CallSpec.toAbiSpec, trApplyToSessionStateSpec, trApplyV4Spec, mkV4GprSpec,
        readCallConvArgs, protoTripleApply_cc, List.map, Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl)
    (fun _ _ => by
      dsimp only [V4CallSpec.toAbiSpec, trApplyToSessionStateSpec, trApplyV4Spec, mkV4GprSpec,
        readCallConvArgs, readCallConvRets, protoTripleApply_cc, List.map, Arm64Loc.readMachineRegs, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.rfl) ?_
  refine abiCallOk_of_wpProgCall_ctx (sym := 10) (ccId := 0) (tp := 0#64)
    (cc := protoTripleApply_cc) (sig := AtomSep.ABI.V2.CallSig.c 2 0 (trApplyStackOf m 10) .sysv)
    hLinked rfl (callConvToCallSig?_aapcs64C 2 0 (trApplyStackOf m 10) .sysv (by decide) (by decide)) ?_
  intro args
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _))
    (matchGprList_sep_elim2 (vals := args)
      (Q := fun a => wpProgCall arm64V4Arch .erased trApplyProg (trApplyExt pl m)
        { tlsBase := 0#64 } (fun o _ => onExit o) 10 0 a
        ((trApplyV4Spec m trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed).post a))
      fun a0 a1 => ?_)
  dsimp only [TripleRatchetOwn, RatchetStateOwn, SessionStructureOwn]
  ipm enter as [[pure hArgs, hTr1, hSess1, hHeap], hCtx]
  rcases hArgs with ⟨ha0, ha1, hpa_need, hsa_need⟩; subst a0 a1
  ipm exit; prog_inline; intro ab habLayout
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := ab0_mod16_of_layout habLayout
  rw [midAllocaRes_trApply]
  ipm enter as [[_, [[[hTr1, hSess1], hHeap], hCtx]], pure hab0_bd, hAb0, _]
  ipm have hRo consuming hCtx by hcst3b0
  ipm have [pure htr264, [exists padRs, [pure hPadPure, hRc, hSc, hRk, hMfj, hPctr, hPadRs]], hPqr, hIk1, hIk2] from hyp hTr1
  ipm have [pure hst344, hLik, hRik, hSRk, hSRc, hAbk, hSPq, hSSc, hPpk, hPkp, hSver, hSPctr, hRrid, hLrid] from hyp hSess1
  rcases hPadPure with ⟨_, hpadRs4⟩
  cases hsc_init : tr.ratchet.senderChain with
  | none =>
    ipm ctx unfold [OptSenderChainAt]; ipm have exists tailInit, [pure hTailPure, hTag, hTail] from hyp hSc
    rcases hTailPure with ⟨_, htailInit⟩
    have hjoin_none : (ptsToU32 (trPtr + 0x18#64) .full 0#32 ∗ ptsTo (trPtr + 0x18#64 + 4#64) .full tailInit) =
        ptsTo (trPtr + 0x18#64) .full (leBytes32 0#32 ++ tailInit) := by
      unfold ptsToU32; simpa using (ptsTo_append (addr := trPtr + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tailInit) (by simp [htailInit])).symm
    ipm have hScBs consuming [hTag, hTail] by Entails.of_eq hjoin_none; ipm exit
    have hsc_ab : ptsTo (ab 0) .full (leBytes32 0#32 ++ tailInit) ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init]; dsimp only [OptSenderChainAt, ptsToU32]; rw [ptsTo_append (by simp [htailInit]), AtomSep.Pure.leBytes32_length]
      refine Entails.trans ?_ (sepExists_intro _ tailInit)
      exact pure_sepConj_intro_left ⟨by bv_omega, htailInit⟩ Entails.rfl
    exact Entails.trans (by dsimp only [TrRestFrame, TrSessionFrame]; sep_rw [tr_forget_iks tr htr264]; sep_cancel)
      (hb0_ok (leBytes32 0#32 ++ tailInit) padRs (by simp [htailInit]) hpadRs4 hab0_bd hab0_mod16 htr264 hst344
        hpa_need hsa_need hphys hslots hsc_ab fun _ h => by rw [hsc_init] at h; cases h)
  | some sc =>
    ipm have hScBs consuming hSc by Entails.of_eq (optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)); ipm exit
    have hsc_ab : ptsTo (ab 0) .full (someScBytes sc) ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init, optSenderChain_some_eq sc (by bv_omega)]; exact Entails.rfl
    exact Entails.trans (by dsimp only [TrRestFrame, TrSessionFrame]; sep_rw [tr_forget_iks tr htr264]; sep_cancel)
      (hb0_ok (someScBytes sc) padRs (someScBytes_len sc) hpadRs4 hab0_bd hab0_mod16 htr264 hst344
        hpa_need hsa_need hphys hslots hsc_ab fun _ h => by rw [hsc_init] at h; cases h; rfl)

public theorem tr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  hpl.sym_39 ▸ tr_apply_to_session_state_atom_ok m trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hsess hrat hdrop hrt hm
    hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet3
