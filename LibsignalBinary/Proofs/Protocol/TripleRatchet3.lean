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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoTripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `TripleRatchet::apply_to_session_state` VDec Verification (`Protocol.TripleRatchet3`, `P119`)

Proves the `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) of `P119`
(`TripleRatchet::apply_to_session_state`, `0x268f60`, `rfl`-identical to
`Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`) via `ProofLib.VDec` over
`GeneratedLean.VDec.ProtoTripleApplyDecomp` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SenderChain TripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCoreCtx
  ro_alias_cst16_off3b0
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData
  ProtoChainOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt
  ChainKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecMkSpec dropGlueVecChainSpec
  drop_glue_vec_message_key_atom_ok drop_glue_vec_chain_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
  privateKeySerializeSpec private_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyToSessionStateAtom trApplyToSessionStateSym applyTrProto
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed trApplyToSessionStateSpec
  orr_4_of_align16 cst16_off3b0_extract cst16_off3b0_le128 tr_forget_iks tr_forget_rs_tail
  someScBytes someScBytes_len optSenderChain_some_eq
)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom cst16_off3b0Atom cst16_off3b0AtomId)
open GeneratedLean.VDec.ProtoTripleApplyDecomp (
  protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
  protoTripleApply_decompiled protoTripleApply_all64
  protoTripleApply_ir_0 protoTripleApply_ir_1 protoTripleApply_ir_2 protoTripleApply_ir_3
  protoTripleApply_ir_4 protoTripleApply_ir_7 protoTripleApply_ir_8 protoTripleApply_ir_9
  protoTripleApply_ir_10 protoTripleApply_ir_11 protoTripleApply_ir_12 protoTripleApply_ir_13
  protoTripleApply_ir_14 protoTripleApply_ir_15 protoTripleApply_ir_16 protoTripleApply_ir_17
  protoTripleApply_ir_18 protoTripleApply_ir_19 protoTripleApply_ir_20 protoTripleApply_ir_21
  protoTripleApply_ir_25 protoTripleApply_ir_26 protoTripleApply_ir_27 protoTripleApply_ir_28
  protoTripleApply_ir_29 protoTripleApply_ir_30 protoTripleApply_ir_31
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallPost abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx irFnOkWith_abi2
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-! ## 1. Pure & Spatial Helpers -/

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

private def TrMidFrame (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  ptsToUninit ab0 128 ∗
  VecProtoChainOwn block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗
  ptsToUninit (trPtr + 0xc8#64) 64 ∗
  TrSessionFrame block statePtr sd ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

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
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro hz; exact hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap := by
  have hm : (ptsToUninit ptr v.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      ptsToUninit ptr cap := by
    have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
    rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono hm))

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by rw [← hl]; exact ptsTo_uninit_of_full p bs

private theorem ptsToU64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_to_uninit (AtomSep.Pure.leBytes64_length v)

private theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  ptsTo_to_uninit (AtomSep.Pure.leBytes32_length v)

private theorem forget_hdr24 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [List.append_assoc, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
        ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp)

private theorem forget_ck32 (p : BitVec 64) (w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  unfold ptsToU64 ptsToU32
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes32 w3) ∗
      ptsTo (p + 28#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes32 w3 ++ pad)))) := by
    repeat rw [ptsTo_append (by simp [hpad])]
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp [hpad])

private theorem ptsToUninit_merge2 {p q : BitVec 64} {m n : Nat} (hq : q = p + BitVec.ofNat 64 m)
    (hb : m + n ≤ 2 ^ 64) : (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p (m + n) := by
  subst hq; exact Entails.of_eq (ptsToUninit_add hb).symm

private theorem pack_rustVecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : v.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      (if cap = 0 then emp else ptsTo buf .full v ∗
        ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap)) ⊢
      RustVecU8Own block hdrPtr .full v := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢
      RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (pack_rustVecU8 hhdr (Nat.le_refl _) h63 hne hbnd)
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

private theorem pack_none_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr w22 w23 w24 w25 : BitVec 64} {w28 : BitVec 32} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4) :
    ScWords statePtr vecNoneNicheWord w22 w23 w24 w25 w28 ckPad ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full none := by
  unfold ScWords OptProtoChainOwn ptsToU64 ptsToU32
  have h90_104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  let tailBs : List (BitVec 8) :=
    leBytes64 w22 ++ (leBytes64 vecNoneNicheWord ++ (leBytes64 w23 ++ (leBytes64 w24 ++
    (leBytes64 w23 ++ (leBytes64 0#64 ++ (leBytes64 8#64 ++ (leBytes64 0#64 ++
    (leBytes64 32#64 ++ (leBytes64 w25 ++ (leBytes64 32#64 ++ (leBytes32 w28 ++ ckPad)))))))))))
  refine Entails.trans ?_ (sepExists_intro _ tailBs)
  refine pure_sepConj_intro_left ⟨h90_104, by simp [tailBs, hckPad]⟩ ?_
  dsimp only [tailBs]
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
  have hprivLen : sc.ratchetKey.privateKey.bytes.toList.length = 32 :=
    sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xd8#64) (buf := ckBuf)
    (v := keyToBytes32 sc.chainKey.key) (by bv_omega) (by omega) (by omega) hckNe (by omega)
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢
      DefsLayout.VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [DefsLayout.VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  unfold OptProtoChainOwn ProtoChainOwn OptProtoChainKeyOwn ScWords
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey]
  refine pure_sepConj_intro_left (by bv_omega) ?_
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  refine Entails.trans ?_ (sepConj_mono_left _ hp1)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hp2))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hmk)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro _ ckPad))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by bv_omega, hckPad⟩ (sepConj_mono_left _ hp3)))))
  sep_cancel

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (h104 : 104 * cap < 2 ^ 63) (hne : buf ≠ 0#64) (hal : buf.toNat % 8 = 0)
    (hbnd : buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else DefsLayout.ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢
      VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, h104, hne, hal, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  have hp1 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp2 : (p + 68#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  have hp3 : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp4 : (p + 36#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, KeyPairAt, ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    SessionClone0.pure_eq_emp hp, SessionClone0.pure_eq_emp hp1,
    SessionClone0.pure_eq_emp hp2, SessionClone0.pure_eq_emp hp3,
    SessionClone0.pure_eq_emp hp4, emp_sepConj]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hcat : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    rw [List.drop_zero]; have h1 := (List.take_append_drop 16 bs).symm
    rwa [show bs.drop 16 = (bs.drop 16).take 16 by
      rw [List.take_of_length_le (by simp [h32])]] at h1
  conv_lhs => rw [hcat]
  rw [ptsTo_append (by simp [h32]), show ((bs.drop 0).take 16).length = 16 by simp [h32]]

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have step16 : ∀ (q : BitVec 64) (l : List (BitVec 8)), 16 ≤ l.length → l.length ≤ 2 ^ 64 →
      ptsTo q .full l = (ptsTo q .full (l.take 16) ∗ ptsTo (q + 16#64) .full (l.drop 16)) := by
    intro q l hl hl2; conv_lhs => rw [← List.take_append_drop 16 l]
    rw [ptsTo_append (by simp [hl]; omega), List.length_take_of_le hl]
  have h1 := step16 p bs (by omega) (by omega)
  have h2 := step16 (p + 16#64) (bs.drop 16) (by simp [h104]) (by simp [h104])
  have h3 := step16 (p + 32#64) (bs.drop 32) (by simp [h104]) (by simp [h104])
  have h4 := step16 (p + 48#64) (bs.drop 48) (by simp [h104]) (by simp [h104])
  have h5 := step16 (p + 64#64) (bs.drop 64) (by simp [h104]) (by simp [h104])
  have h6 := step16 (p + 80#64) (bs.drop 80) (by simp [h104]) (by simp [h104])
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd] at h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, List.drop_zero,
      show (bs.drop 96).take 8 = bs.drop 96 by rw [List.take_of_length_le (by simp [h104])]]

private theorem rustVec_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : List (BitVec 8)) :
    RustVecU8Own block p .full v ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        (if cap = 0 then emp else ptsTo buf .full v ∗
          ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap) := by
  unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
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

/-! ## 2. Callee Environment for `ProtoTripleApplyIR` -/

private def trApplyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoTripleApplyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr cap pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dqPk pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun s => ∃ sretPtr skPtr dqSk sk pa sa, s = abiCallSpecSret 1 0 (privateKeySerializeSpec m sretPtr skPtr dqSk sk pa sa),
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ hdrPtr chs pa sa, s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ hdrPtr mks pa sa, s = abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks pa sa m.freeStackNeed),
    fun _ => False
  ]

private theorem trApplyCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (subStack : Nat)
    (hstack : max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CalleeAbiEnv onExit trApplyToSessionStateAtom pl ctx subStack
      protoTripleApplyMachCFG.symSigs (trApplyCallees m) protoTripleApplyMachCFG.sretSyms := by
  have hnoVen : ∀ r, r ∈ trApplyToSessionStateAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt trApplyToSessionStateAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers trApplyToSessionStateAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega,
        rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨ptr, cap, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec]; omega,
        dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl hrt hm⟩
  | 2 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ hs =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega,
        rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec]; omega,
        public_key_serialize_sym_ok m pkPtr dqPk pk pa sa hpl rt hcore hrt hm⟩
  | 4 => cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sretPtr, skPtr, dqSk, sk, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [privateKeySerializeSpec]; omega,
        private_key_serialize_sym_ok m sretPtr skPtr dqSk sk pa sa hpl rt hcore hrt hm⟩
  | 5 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨dq, bs, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega,
        memcpy_in_rt dq bs hpl hrt⟩
  | 6 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨hdrPtr, chs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueVecChainSpec]; omega,
        drop_glue_vec_chain_atom_ok m hdrPtr chs pa sa hpl hdrop hrt hm⟩
  | 7 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨hdrPtr, mks, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueVecMkSpec]; omega,
        drop_glue_vec_message_key_atom_ok m hdrPtr mks pa sa hpl hdrop hrt hm⟩
  | 8 => cases h; exact calleeEntryOk_data
  | _ + 9 => simp at h

/-! ## 3. Shared Tail (`B16..B18`) & Old-Sender-Chain Drop (`B8..B15`) -/

private def trApplyPostGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp
  | [] =>
    (|==> ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗ SessionStructureOwn m.Block statePtr .full (applyTrProto tr sd) ∗ m.Heap pa sa) ∗
    ptsToUninit (ab 0) 128 ∗ emp
  | _ => ⌜False⌝ ∗ ptsToUninit (ab 0) 128 ∗ emp

private theorem hb16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 16
      [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
        ptsToUninit (statePtr + 0x90#64) 104 ∗ WandRes ∗ m.Heap pa sa) (tailPost := tailGoal) := by
  have hsym8 : (trApplyCallees m).symAddr 8 = pl.atomAddr cst16_off3b0AtomId := by
    simp [trApplyCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoTripleApplyMachCFG]
  have hsplit104 : ptsToUninit (statePtr + 0x90#64) 104 =
      (ptsToUninit (statePtr + 0x90#64) 100 ∗ ptsToUninit (statePtr + 0xf4#64) 4) := by
    rw [ptsToUninit_add (m := 100) (n := 4) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [TrMidFrame]
  ir_sep_rw [hsplit104]
  ir_blk protoTripleApply_ir_16
  rw [hsym8]
  rw [cst16_off3b0_le128, show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
      ← SessionClone0.ptsToU64_pair_eq (statePtr + 208#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (statePtr + 0xf4#64), ckPad, hckPad
  have hsc := hwand ckPad hckPad
  dsimp only [ScWords] at hsc; ir_sep_apply hsc
  ir_call (dropGlueVecChainSpec m.Heap m.Block (statePtr + 0x48#64) sd.receiverChains pa sa m.freeStackNeed)
  ir_open_inv (vecChain_open m.Block trPtr (tr.ratchet.receiverChains.map .ofReceiverChain))
    as [rcCap, rcBuf, _, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd]
  ir_open_inv (rustVec_open m.Block (statePtr + 0x78#64) sd.pqRatchetState)
    as [oldPqCap, oldPqBuf, hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd]
  ir_steps
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := tr.ratchet.receiverChains.map .ofReceiverChain)
    (by bv_omega) hrcLe hrc63 hrc104 hrcNe hrcAl hrcBnd
  have hrc_pair : ptsTo (statePtr + 0x48#64) .full (leBytes128 (rcBuf ++ BitVec.ofNat 64 rcCap)) =
      (ptsToU64 (statePtr + 0x48#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (statePtr + 0x50#64) .full rcBuf) := by
    rw [AtomSep.Pure.leBytes128_append, ← SessionClone0.ptsToU64_pair_eq (statePtr + 0x48#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hb18 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 18
      [.i64 trPtr, .i64 (statePtr + 0x78#64)]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
        ptsToUninit (ab 0) 128 ∗ ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗ ptsToUninit (trPtr + 0xc8#64) 64 ∗
        TrSessionFrame m.Block statePtr sd ∗
        RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
        ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗ m.Heap pa sa)
      (tailPost := tailGoal) := by
    ir_open_inv (rustVec_open m.Block (trPtr + 0xb0#64) tr.pqrState)
      as [pqCap, pqBuf, _, hpqLe, hpq63, hpqNe, hpqBnd]
    ir_blk protoTripleApply_ir_18
    have hpq_pair : ptsTo (statePtr + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) =
        (ptsToU64 (statePtr + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (statePtr + 0x80#64) .full pqBuf) := by
      rw [AtomSep.Pure.leBytes128_append, ← SessionClone0.ptsToU64_pair_eq (statePtr + 0x78#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_pq := pack_rustVecU8 (block := m.Block) (hdrPtr := statePtr + 0x78#64) (buf := pqBuf)
      (cap := pqCap) (v := tr.pqrState) hpqState24 hpqLe hpq63 hpqNe hpqBnd
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        ptsToUninit (trPtr + 0xb0#64) 24 ∗ ptsToUninit (trPtr + 0xc8#64) 64) ⊢ ptsToUninit trPtr 264 := by
      have h1 := ptsToUninit_add (addr := trPtr) (m := 24) (n := 152) (by decide)
      have h2 := ptsToUninit_add (addr := trPtr) (m := 176) (n := 24) (by decide)
      have h3 := ptsToUninit_add (addr := trPtr) (m := 200) (n := 64) (by decide)
      rw [show (264 : Nat) = 200 + 64 from rfl, h3, show (200 : Nat) = 176 + 24 from rfl, h2,
          show (176 : Nat) = 24 + 152 from rfl, h1]; sep_cancel
    dsimp only [trApplyPostGoal]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_pq hf_tr_pq ⊢
    sep_rw [hpq_pair, hpack_pq]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((TrSessionFrame m.Block statePtr sd ∗
        RustVecU8Own m.Block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        ptsToUninit (trPtr + 0xc8#64) 64 ∗
        ptsToU64 (trPtr + 0xb0#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (trPtr + 0xb8#64) .full pqBuf ∗
        ptsToU64 (trPtr + 0xc0#64) .full (BitVec.ofNat 64 tr.pqrState.length) ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full
          (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) ∗
        RustVecU8Own m.Block (statePtr + 0x78#64) .full tr.pqrState ∗
        m.Heap pa sa ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full
          (tr.ratchet.senderChain.map ProtoChainData.ofSenderChain)) ∗
        (ptsToUninit (ab 0) 128 ∗ emp))) (sepConj_mono_left _ ?_)
    sep_rw [hf_tr_pq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa)
    refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl)))
    sep_rw [hmerge_tr]; sep_cancel
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 sd.pqRatchetState.length)
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf
    (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc hf_pq
  by_cases hpq0 : oldPqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    ir_branch hb; swap; · exfalso; simp at hb
    simp only [BitVec.add_assoc]
    ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc; ir_sep_apply hf_pq
    exact IRReaches.conseq (by sep_cancel) hb18
  · simp only [hpq0, ↓reduceIte]
    have hnz := ofNat64_ne_zero (by omega) hpq0
    ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
    simp only [BitVec.add_assoc]
    ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc
    ir_blk protoTripleApply_ir_17
    ir_sep_apply (vecBuf_clear oldPqBuf oldPqCap sd.pqRatchetState holdPqLe holdPqBnd)
    ir_call (freeBlockNoRefundSpec m.Heap m.Block oldPqBuf oldPqCap pa sa m.freeStackNeed)
    ir_steps; ir_sep_apply hf_pq
    exact IRReaches.conseq (by sep_cancel) hb18

private theorem hb8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (trPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ ScWords statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 8
      [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
      (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗ WandRes ∗ m.Heap pa sa)
      (tailPost := tailGoal) := by
  cases hosc : sd.senderChain with
  | none =>
    dsimp only [OptProtoChainOwn]; ir_exists tail96; ir_pure_left ⟨_hb90, htail96⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb; swap; · exfalso; simp [vecNoneNicheWord] at hb
    ir_sep_apply (ptsToU64_to_uninit (statePtr + 0x90#64) vecNoneNicheWord)
    ir_sep_apply (ptsTo_to_uninit (p := statePtr + 0x98#64) (n := 96) htail96)
    exact IRReaches.conseq (by
      sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0x98#64) (m := 8) (n := 96) (by bv_omega) (by decide)]
      sep_cancel) (hb16_ok m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed hst344 w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
  | some oldCh =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left _hb90
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_open_inv (rustVec_open m.Block (statePtr + 0x90#64) oldCh.senderRatchetKey)
      as [pCap, pBuf, _, hpLe, hp63, hpNe, hpBd]
    ir_open_inv (rustVec_open m.Block (statePtr + 0xa8#64) oldCh.senderRatchetKeyPrivate)
      as [sCap, sBuf, _, hsLe, hs63, hsNe, hsBd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb
    · exfalso; rw [AtomSep.addPState_z, ofNat64_add_one_ne_zero hp63] at hb; cases hb
    have hb15 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 15
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
          ptsToUninit (statePtr + 0x90#64) 48 ∗
          DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          ptsToUninit (statePtr + 0xd8#64) 32 ∗ WandRes ∗ m.Heap pa sa) (tailPost := tailGoal) := by
      ir_blk protoTripleApply_ir_15
      ir_call (dropGlueVecMkSpec m.Heap m.Block (statePtr + 0xc0#64) oldCh.messageKeys pa sa m.freeStackNeed)
      ir_steps
      have hm104 : (ptsToUninit (statePtr + 0x90#64) 48 ∗ ptsToUninit (statePtr + 0xc0#64) 24 ∗
          ptsToUninit (statePtr + 0xd8#64) 32) ⊢ ptsToUninit (statePtr + 0x90#64) 104 := by
        have h1 := ptsToUninit_add (addr := statePtr + 0x90#64) (m := 48) (n := 24) (by decide)
        have h2 := ptsToUninit_add (addr := statePtr + 0x90#64) (m := 72) (n := 32) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
        rw [show (104 : Nat) = 72 + 32 from rfl, h2, show (72 : Nat) = 48 + 24 from rfl, h1]; sep_cancel
      exact IRReaches.conseq (by sep_rw [hm104]; sep_cancel)
        (hb16_ok m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed hst344 w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand)
    have hb13 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 13
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
          ptsToUninit (statePtr + 0x90#64) 48 ∗
          DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ WandRes ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
      cases hck : oldCh.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists t24; ir_pure_left ⟨_hbd8, ht24⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_blk protoTripleApply_ir_13
        ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
        ir_sep_apply (ptsToU64_to_uninit (statePtr + 0xd8#64) vecNoneNicheWord)
        ir_sep_apply (ptsTo_to_uninit (p := statePtr + 0xe0#64) (n := 24) ht24)
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0xd8#64) (q := statePtr + 0xe0#64) (m := 8) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb15
      | some oldCk =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckP; ir_pure_left ⟨_hbd8, hckP⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_open_inv (rustVec_open m.Block (statePtr + 0xd8#64) oldCk.key)
          as [cCap, cBuf, _, hcLe, hc63, hcNe, hcBd]
        ir_blk protoTripleApply_ir_13
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_ck
        by_cases hc0 : cCap = 0
        · subst hc0; simp only [↓reduceIte]
          ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
          simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
        · simp only [hc0, ↓reduceIte]
          ir_branch hb
          · exfalso
            have hcond := AtomSep.conditionHolds_LT_subPState (BitVec.ofNat 64 cCap) 1#64
            have hlt : BitVec.slt (BitVec.ofNat 64 cCap) 1#64 = true := by
              rw [← hcond]; simpa [Arm64.ConditionHolds, AtomSep.subPState_n] using hb
            exact hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          ir_blk protoTripleApply_ir_14
          ir_sep_apply (vecBuf_clear cBuf cCap oldCk.key hcLe hcBd)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block cBuf cCap pa sa m.freeStackNeed)
          ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
    have hb11 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 11
        [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
        (TrMidFrame pl m.Block (ab 0) trPtr statePtr tr sd ∗
          ptsToUninit (statePtr + 0x90#64) 24 ∗
          ptsToU64 (statePtr + 0xa8#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (statePtr + 0xb0#64) .full sBuf ∗
          ptsToU64 (statePtr + 0xb8#64) .full (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length) ∗
          (if sCap = 0 then emp else ptsTo sBuf .full oldCh.senderRatchetKeyPrivate ∗
            ptsToUninit (sBuf + BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
              (sCap - oldCh.senderRatchetKeyPrivate.length) ∗ m.Block sBuf sCap) ∗
          DefsLayout.VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
          OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey ∗ WandRes ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
      ir_blk protoTripleApply_ir_11
      have hf_s := forget_hdr24 (statePtr + 0xa8#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_s
      by_cases hs0 : sCap = 0
      · subst hs0; simp only [↓reduceIte]
        ir_branch hb; swap; · exfalso; simp at hb
        ir_sep_apply hf_s
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0xa8#64) (m := 24) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb13
      · simp only [hs0, ↓reduceIte]
        have hnz := ofNat64_ne_zero (by omega) hs0
        ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
        ir_blk protoTripleApply_ir_12
        ir_sep_apply (vecBuf_clear sBuf sCap oldCh.senderRatchetKeyPrivate hsLe hsBd)
        ir_call (freeBlockNoRefundSpec m.Heap m.Block sBuf sCap pa sa m.freeStackNeed)
        ir_steps; ir_sep_apply hf_s
        exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0xa8#64) (m := 24) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb13
    ir_blk protoTripleApply_ir_9
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf_p
    by_cases hp0 : pCap = 0
    · subst hp0; simp only [↓reduceIte]
      ir_branch hb; swap; · exfalso; simp at hb
      simp only [BitVec.add_assoc]; ir_sep_apply hf_p
      exact IRReaches.conseq (by sep_cancel) hb11
    · simp only [hp0, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hp0
      ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
      ir_blk protoTripleApply_ir_10
      ir_sep_apply (vecBuf_clear pBuf pCap oldCh.senderRatchetKey hpLe hpBd)
      ir_call (freeBlockNoRefundSpec m.Heap m.Block pBuf pCap pa sa m.freeStackNeed)
      ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_p
      exact IRReaches.conseq (by sep_cancel) hb11

/-! ## 4. Main `P119` VDec Theorems -/

set_option maxHeartbeats 400000 in
theorem tr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trApplyToSessionStateAtom.id) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans hro170 (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  set spec := trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed
  set specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  set subStack := stackNeed - 224
  have hsub_pos : 0 < subStack := by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hcst3b0) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    trApplyToSessionStateAtom protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
    (trApplyCallees m) specC 2 0 subStack
    hcode protoTripleApply_decompiled protoTripleApply_all64 rfl rfl rfl
    (by dsimp only [specC, spec, trApplyToSessionStateSpec, subStack, protoTripleApplyHints, trApplyStackNeed] at hstack ⊢; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (trApplyCallees_ok m subStack (by dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega)
      hpl rt hcore hdrop hrt hm) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi2 fun ab a0 a1 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoTripleApplyIR.allocas 0 = ptsToUninit (ab 0) 128 ∗ emp from rfl]
  have hpost_eq : ∀ x0 x1, (fun rv => abiCallPost specC [.i64 x0, .i64 x1] 0 rv ∗
      (ptsToUninit (ab 0) 128 ∗ emp)) =
      trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed := fun _ _ => by
    funext rv; cases rv <;> rfl
  rw [hpost_eq]
  dsimp only [specC, spec, trApplyToSessionStateSpec]
  ir_pure_left ⟨hv0, hv1, hpa_need, hsa_need⟩
  subst a0 a1
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab.1 0 128 (by simp [protoTripleApplyIR])).2; dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  dsimp only [TripleRatchetOwn, RatchetStateOwn, SessionStructureOwn]
  ir_exists padRs
  ir_pure_left ⟨_htr176, hpadRs4⟩
  ir_pure_left htr264
  ir_pure_left hst344
  ir_sep_apply (tr_forget_iks tr htr264)
  have hcopy_and_rk : ∀ (scBs : List (BitVec 8)), scBs.length = 104 →
      (ptsTo (ab 0) .full scBs ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain) →
      (∀ sc, tr.ratchet.senderChain = some sc → scBs = someScBytes sc) →
      IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 0
        [.i64 trPtr, .i64 statePtr]
        (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
          ptsToUninit (ab 0) 128 ∗
          VecProtoChainOwn m.Block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          ptsTo (trPtr + 0x18#64) .full scBs ∗
          ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (trPtr + 0xa8#64) .full tr.ratchet.previousCounter ∗
          ptsTo (trPtr + 0xac#64) .full padRs ∗
          RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗
          ptsToUninit (trPtr + 0xc8#64) 64 ∗
          TrSessionFrame m.Block statePtr sd ∗
          RustVecU8Own m.Block (statePtr + 0x30#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗
          RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
          OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
          ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap physAvail slotsAvail)
        (tailPost := abiCallPost specC [.i64 trPtr, .i64 statePtr] 0) := by
    intro scBs hscBs hsc_ab hscSome
    have hsplit_tr := split_ptsTo_104 (p := trPtr + 0x18#64) hscBs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit_tr
    ir_sep_rw [hsplit_tr]
    ir_alloca_split (ab 0), [32, 32, 32, 8, 24]
    ir_blk protoTripleApply_ir_0
    ir_call rustNoAllocShimSpec; ir_steps
    have hrk_phys : mallocPhysCost 32 ≤ physAvail := by dsimp only [trApplyPhysNeed] at hphys; omega
    have hrk_slots : mallocSlotsCost 32 ≤ slotsAvail := by dsimp only [trApplySlotsNeed] at hslots; omega
    ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) with newRkBuf
    swap; · exact ⟨by decide, by decide, by decide, by decide, hrk_phys, hrk_slots⟩
    ir_pure_left ⟨hnewRkNe, _, _, hnewRkBd⟩
    rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewRkBd ⊢
    ir_steps
    ir_branch hoom; · exfalso; simp [hnewRkNe] at hoom
    ir_sep_apply (tr_forget_rs_tail tr.ratchet padRs htr264 hpadRs4)
    have hq_idem : ∀ w : BitVec 128, leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := fun w => by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero, List.take_of_length_le (by simp)]
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [← hsplit_tr]
    ir_sep_rw [(split_ptsTo_104 (p := ab 0) hscBs).symm]
    have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
    ir_sep_rw [loadPairQ_32 (p := trPtr + 0x80#64) hrk32]
    ir_open_inv (rustVec_open m.Block (statePtr + 0x30#64) sd.rootKey)
      as [oldRkCap, oldRkBuf, hrkState24, holdRkLe, holdRk63, holdRkNe, holdRkBd]
    ir_blk protoTripleApply_ir_1
    have htr80_48 : (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
        ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16)) ∗
        ptsToUninit (trPtr + 0xa0#64) 16) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 := by
      have hcat : (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
          ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16))) =
          ptsTo (trPtr + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (loadPairQ_32 (p := trPtr + 0x80#64) hrk32).symm
      rw [← sepConj_assoc, hcat]
      refine Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit (p := trPtr + 0x80#64) (n := 32) hrk32))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      exact ptsToUninit_merge2 (p := trPtr + 0x80#64) (q := trPtr + 0xa0#64) (m := 32) (n := 16) (by bv_omega) (by decide)
    set pa1 := physAvail - mallocPhysCost 32; set sa1 := slotsAvail - mallocSlotsCost 32
    have hb3 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
        (trApplyPostGoal m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed) 3
        [.i64 statePtr, .i64 (BitVec.zeroExtend 64 tr.ratchet.previousCounter), .i64 newRkBuf, .i64 trPtr]
        (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
          ptsTo (ab 0) .full scBs ∗ ptsToUninit (ab 0 + 104#64) 24 ∗
          VecProtoChainOwn m.Block trPtr .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          ptsTo (trPtr + 0x18#64) .full scBs ∗ ptsToUninit (trPtr + 0x80#64) 48 ∗
          RustVecU8Own m.Block (trPtr + 0xb0#64) .full tr.pqrState ∗
          ptsToUninit (trPtr + 0xc8#64) 64 ∗
          TrSessionFrame m.Block statePtr sd ∗
          ptsToU64 (statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
          ptsToU64 (statePtr + 0x38#64) .full oldRkBuf ∗
          ptsToU64 (statePtr + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32 ∗
          VecProtoChainOwn m.Block (statePtr + 0x48#64) .full sd.receiverChains ∗
          RustVecU8Own m.Block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
          OptProtoChainOwn m.Block (statePtr + 0x90#64) .full sd.senderChain ∗
          ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗ m.Heap pa1 sa1)
        (tailPost := abiCallPost specC [.i64 trPtr, .i64 statePtr] 0) := by
      cases hsc_case : tr.ratchet.senderChain with
      | none =>
        ir_sep_apply (hsc_ab.trans (by rw [hsc_case]; exact Entails.rfl))
        dsimp only [OptSenderChainAt]; ir_exists abTail; ir_pure_left ⟨_, habTail⟩
        ir_blk protoTripleApply_ir_3
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 tr.ratchet.previousCounter) = tr.ratchet.previousCounter by bv_omega,
            show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
        ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
        have hpack_rk := pack_rustVecU8_exact (block := m.Block) (hdrPtr := statePtr + 0x30#64)
          (buf := newRkBuf) (v := keyToBytes32 tr.ratchet.rootKey) hrkState24 (by omega) (by omega) hnewRkNe (by omega)
        rw [hrk32] at hpack_rk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rk ⊢
        ir_sep_apply hpack_rk
        ir_blk protoTripleApply_ir_7; ir_undefs
        ir_sep_apply (ptsToU32_to_uninit (ab 0) 0#32)
        ir_sep_apply (ptsTo_to_uninit (p := ab 0 + 4#64) (n := 100) habTail)
        ir_sep_apply (ptsTo_to_uninit (p := trPtr + 0x18#64) (n := 104) hscBs)
        have hm128 : (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 100 ∗ ptsToUninit (ab 0 + 104#64) 24) ⊢
            ptsToUninit (ab 0) 128 := by
          have h1 := ptsToUninit_add (addr := ab 0) (m := 4) (n := 100) (by decide)
          have h2 := ptsToUninit_add (addr := ab 0) (m := 104) (n := 24) (by decide)
          rw [show (128 : Nat) = 104 + 24 from rfl, h2, show (104 : Nat) = 4 + 100 from rfl, h1]; sep_cancel
        have hm152 := ptsToUninit_merge2 (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (m := 104) (n := 48) (by bv_omega) (by decide)
        exact IRReaches.conseq (by dsimp only [TrMidFrame]; sep_rw [hm128, hm152]; sep_cancel)
          (hb8_ok m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed hst344
            vecNoneNicheWord _ _ _ _ _ pa1 sa1 emp
            (by dsimp only [pa1, trApplyPhysNeed] at hphys ⊢; omega)
            (by dsimp only [sa1, trApplySlotsNeed] at hslots ⊢; omega)
            fun ckPad hckPad => by rw [hsc_case, emp_sepConj]; exact pack_none_sc hst344 hckPad)
      | some sc =>
        have hsc_eq := hscSome sc hsc_case; subst hsc_eq
        ir_sep_rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
        ir_blk protoTripleApply_ir_3
        rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 tr.ratchet.previousCounter) = tr.ratchet.previousCounter by bv_omega,
            show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
        ir_branch hb; · exfalso; exact absurd hb (by decide)
        have hpack_rk := pack_rustVecU8_exact (block := m.Block) (hdrPtr := statePtr + 0x30#64)
          (buf := newRkBuf) (v := keyToBytes32 tr.ratchet.rootKey) hrkState24 (by omega) (by omega) hnewRkNe (by omega)
        rw [hrk32] at hpack_rk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rk ⊢
        ir_sep_apply hpack_rk
        ir_blk protoTripleApply_ir_4
        rw [orr_4_of_align16 hab0_mod16]
        have hp2_p : mallocPhysCost 33 ≤ pa1 := by dsimp only [pa1, trApplyPhysNeed] at hphys ⊢; omega
        have hp2_s : mallocSlotsCost 33 ≤ sa1 := by dsimp only [sa1, trApplySlotsNeed] at hslots ⊢; omega
        ir_call (publicKeySerializeSpec m (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) with boxPubPtr boxPubLen
        dsimp only [BoxSliceRegsOwn]
        have hpubLen33 : sc.ratchetKey.publicKey.serialize.length = 33 := by
          simp [CryptoGames.LibsignalSession.PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
        ir_pure_left ⟨_, hboxPubNe, hboxPubBd, hboxPubLen⟩
        rw [hpubLen33] at hboxPubLen hboxPubBd ⊢
        simp only [show (33 = 0) = False from by decide, ↓reduceIte]; subst boxPubLen
        ir_steps; ir_branch hb4; swap; · exfalso; simp at hb4
        ir_blk protoTripleApply_ir_19; ir_branch hb19; · exfalso; simp at hb19
        ir_blk protoTripleApply_ir_20; ir_call rustNoAllocShimSpec; ir_steps
        set pa2 := pa1 - mallocPhysCost 33; set sa2 := sa1 - mallocSlotsCost 33
        have hp3_p : mallocPhysCost 33 ≤ pa2 := by dsimp only [pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
        have hp3_s : mallocSlotsCost 33 ≤ sa2 := by dsimp only [sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
        ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed) with newPubBuf
        swap; · exact ⟨by decide, by decide, by decide, by decide, hp3_p, hp3_s⟩
        ir_pure_left ⟨hnewPubNe, _, _, hnewPubBd⟩; ir_steps
        ir_branch hoom2; · exfalso; simp [hnewPubNe] at hoom2
        ir_blk protoTripleApply_ir_21
        ir_call (memcpyUninitSpec .full sc.ratchetKey.publicKey.serialize) with _mc1
        ir_steps
        set pa3 := pa2 - mallocPhysCost 33; set sa3 := sa2 - mallocSlotsCost 33
        have hp4_p : mallocPhysCost 32 ≤ pa3 := by dsimp only [pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
        have hp4_s : mallocSlotsCost 32 ≤ sa3 := by dsimp only [sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
        ir_call (privateKeySerializeSpec m (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3)
        swap; · exact ⟨rfl, rfl, by bv_omega, hp4_p, hp4_s⟩
        ir_open_inv (rustVec_open m.Block (ab 0 + 104#64) sc.ratchetKey.privateKey.bytes.toList)
          as [privCap, privBuf, _, hprivLe, hpriv63, hprivNe, hprivBd]
        have hprivLen32 : sc.ratchetKey.privateKey.bytes.toList.length = 32 :=
          sc.ratchetKey.privateKey.bytes.toList_length
        rw [hprivLen32] at hprivLe ⊢
        have hprivCapNz : privCap ≠ 0 := by omega
        simp only [hprivCapNz, ↓reduceIte]; ir_steps
        ir_branch hb21; swap; · exfalso; simp at hb21
        ir_blk protoTripleApply_ir_25; ir_branch hb25; · exfalso; simp at hb25
        ir_blk protoTripleApply_ir_26; ir_call rustNoAllocShimSpec; ir_steps
        set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
        have hp5_p : mallocPhysCost 32 ≤ pa4 := by dsimp only [pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
        have hp5_s : mallocSlotsCost 32 ≤ sa4 := by dsimp only [sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
        ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with newPrivBuf
        swap; · exact ⟨by decide, by decide, by decide, by decide, hp5_p, hp5_s⟩
        ir_pure_left ⟨hnewPrivNe, _, _, hnewPrivBd⟩
        ir_steps
        ir_branch hoom3; · exfalso; simp [hnewPrivNe] at hoom3
        ir_blk protoTripleApply_ir_27
        ir_call (memcpyUninitSpec .full sc.ratchetKey.privateKey.bytes.toList) with _mc2
        swap; · exact ⟨by rw [hprivLen32]; rfl, hnewPrivBd, by rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
        ir_steps; ir_call rustNoAllocShimSpec; ir_steps
        set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
        have hp6_p : mallocPhysCost 32 ≤ pa5 := by dsimp only [pa5, pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega
        have hp6_s : mallocSlotsCost 32 ≤ sa5 := by dsimp only [sa5, sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega
        ir_call (rdlAllocSpec m.Heap m.Block pa5 sa5 m.mallocStackNeed) with newCkBuf
        swap; · exact ⟨by decide, by decide, by decide, by decide, hp6_p, hp6_s⟩
        ir_pure_left ⟨hnewCkNe, _, _, hnewCkBd⟩
        rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewCkBd ⊢
        ir_steps; ir_branch hoom4; · exfalso; simp [hnewCkNe] at hoom4
        have hck32 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
        have htr_sc_split := split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_sc_split
        ir_sep_rw [htr_sc_split]
        have htr_ck_split := loadPairQ_32 (p := trPtr + 0x5c#64) hck32
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at htr_ck_split
        ir_sep_rw [htr_ck_split]
        ir_blk protoTripleApply_ir_28
        have hprivNz := ofNat64_ne_zero (by omega) hprivCapNz
        ir_branch hb28; · exfalso; rw [hprivNz] at hb28; cases hb28
        simp only [hq_idem]; ir_sep_rw [(loadPairQ_32 (p := newCkBuf) hck32).symm]
        ir_blk protoTripleApply_ir_29
        have hprivClr := vecBuf_clear privBuf privCap sc.ratchetKey.privateKey.bytes.toList (by omega) hprivBd
        rw [hprivLen32] at hprivClr
        ir_sep_apply hprivClr
        ir_call (freeBlockNoRefundSpec m.Heap m.Block privBuf privCap (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
        ir_steps
        ir_blk protoTripleApply_ir_30; ir_branch hb30; · exfalso; simp at hb30
        ir_blk protoTripleApply_ir_31
        ir_sep_apply (ptsTo_to_uninit (p := boxPubPtr) (n := 33) hpubLen33)
        ir_call (freeBlockNoRefundSpec m.Heap m.Block boxPubPtr 33 (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) m.freeStackNeed)
        ir_steps
        ir_sep_rw [← htr_ck_split, ← htr_sc_split]
        ir_sep_apply (ptsTo_to_uninit (p := trPtr + 0x18#64) (n := 104) (someScBytes_len sc))
        ir_sep_rw [← split_someScBytes (p := ab 0) sc (by bv_omega)]
        ir_sep_apply (ptsTo_to_uninit (p := ab 0) (n := 104) (someScBytes_len sc))
        ir_sep_apply (forget_hdr24 (ab 0 + 104#64) (BitVec.ofNat 64 privCap) privBuf 32#64)
        have hm128 := ptsToUninit_merge2 (p := ab 0) (q := ab 0 + 104#64) (m := 104) (n := 24) (by bv_omega) (by decide)
        have hm152 := ptsToUninit_merge2 (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (m := 104) (n := 48) (by bv_omega) (by decide)
        let WandRes : SepProp :=
          ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
          ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
          ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
        exact IRReaches.conseq (by dsimp only [TrMidFrame, WandRes]; sep_rw [hm128, hm152]; sep_cancel)
          (hb8_ok m ab trPtr statePtr tr sd physAvail slotsAvail physNeed slotsNeed hst344
            33#64 newPubBuf 32#64 newPrivBuf newCkBuf (BitVec.zeroExtend 64 sc.chainKey.index)
            (pa5 - mallocPhysCost 32) (sa5 - mallocSlotsCost 32) WandRes
            (by dsimp only [pa5, pa4, pa3, pa2, pa1, trApplyPhysNeed] at hphys ⊢; omega)
            (by dsimp only [sa5, sa4, sa3, sa2, sa1, trApplySlotsNeed] at hslots ⊢; omega)
            fun ckPad hckPad => by
              rw [hsc_case, show BitVec.truncate 32 (BitVec.zeroExtend 64 sc.chainKey.index) = sc.chainKey.index by bv_omega]
              dsimp only [WandRes, Option.map]
              exact Entails.trans (by sep_perm) (pack_some_sc (block := m.Block) (sc := sc) hst344 hckPad
                hnewPubNe (by rw [show (33#64 : BitVec 64).toNat = 33 from rfl] at hnewPubBd; omega)
                hnewPrivNe (by rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hnewPrivBd; omega)
                hnewCkNe (by omega)))
    by_cases hrk0 : oldRkCap = 0
    · subst hrk0; simp only [↓reduceIte]
      ir_branch hb; swap; · exfalso; simp at hb
      simp only [hq_idem, BitVec.add_assoc]
      ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm]
      ir_sep_apply htr80_48
      exact IRReaches.conseq (by sep_cancel) hb3
    · simp only [hrk0, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hrk0
      ir_branch hb; · exfalso; rw [hnz] at hb; cases hb
      simp only [hq_idem, BitVec.add_assoc]
      ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm]
      ir_sep_apply htr80_48
      ir_blk protoTripleApply_ir_2
      ir_sep_apply (vecBuf_clear oldRkBuf oldRkCap sd.rootKey holdRkLe holdRkBd)
      ir_call (freeBlockNoRefundSpec m.Heap m.Block oldRkBuf oldRkCap pa1 sa1 m.freeStackNeed)
      ir_steps; exact IRReaches.conseq (by sep_cancel) hb3
  cases hsc_init : tr.ratchet.senderChain with
  | none =>
    dsimp only [OptSenderChainAt]; ir_exists tailInit; ir_pure_left ⟨_, htailInit⟩
    have hjoin_none : (ptsToU32 (trPtr + 0x18#64) .full 0#32 ∗ ptsTo (trPtr + 0x18#64 + 4#64) .full tailInit) =
        ptsTo (trPtr + 0x18#64) .full (leBytes32 0#32 ++ tailInit) := by
      unfold ptsToU32
      have h := (ptsTo_append (addr := trPtr + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32)
        (bs2 := tailInit) (by simp [htailInit])).symm
      simpa using h
    have hsc_ab : ptsTo (ab 0) .full (leBytes32 0#32 ++ tailInit) ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init]; dsimp only [OptSenderChainAt, ptsToU32]
      rw [ptsTo_append (by simp [htailInit]), AtomSep.Pure.leBytes32_length]
      refine Entails.trans ?_ (sepExists_intro _ tailInit)
      exact pure_sepConj_intro_left ⟨by bv_omega, htailInit⟩ Entails.rfl
    exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_rw [hjoin_none]; sep_cancel)
      (hcopy_and_rk (leBytes32 0#32 ++ tailInit) (by simp [htailInit]) hsc_ab
        fun sc h => by rw [hsc_init] at h; cases h)
  | some sc =>
    have htr_some := optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)
    have hsc_ab : ptsTo (ab 0) .full (someScBytes sc) ⊢ OptSenderChainAt (ab 0) .full tr.ratchet.senderChain := by
      rw [hsc_init, optSenderChain_some_eq sc (by bv_omega)]; exact Entails.rfl
    exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_rw [htr_some]; sep_cancel)
      (hcopy_and_rk (someScBytes sc) (someScBytes_len sc) hsc_ab
        fun sc' h => by rw [hsc_init] at h; injection h with h'; subst h'; rfl)

theorem tr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  dsimp only [trApplyToSessionStateSym]
  rw [hpl.sym_39]
  exact tr_apply_to_session_state_atom_ok m trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hsess hrat hdrop hrt hm
    hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet3
