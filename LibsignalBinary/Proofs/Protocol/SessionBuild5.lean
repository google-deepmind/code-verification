/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1

/-!
# `SessionState::with_sender_chain` (`Protocol.SessionBuild5`, `P064`)

Proves `0-sorry` `AbiCallOk` contracts (`session_state_with_sender_chain_atom_ok` and
`session_state_with_sender_chain_sym_ok`) for `P064` `SessionState::with_sender_chain`
(`0x2657c4`, `133` insns) in [LibsignalBinary](../../../README.md),
discharging
`DefsSpecsHkdf.sessionStateWithSenderChainSpec` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionStateWithSenderChainSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded RODataAtomLoaded
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepExists_intro emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey KeyPair ChainKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolSessionCoreCtx
  ro_alias_cst16_off1c0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt
  ProtoChainKeyData ProtoChainData ProtoSessionData
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  VecProtoMessageKeyOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  sessionWithSenderChainAtom sessionStateWithSenderChainSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn public_key_serialize_sym_ok private_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo
  reaches_strip_alloc_pure ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (leBytes128_pair32)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainSym
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
  SessionSenderFrame
  dealloc_no_refund_in_rt reaches_bind_framed reaches_push_past_ctx_regs
  reaches_forget_vecHdr24 reaches_forget_vec_data exact_vecU8_own
  with_sender_drop_old_sc reaches_tail_memcpy_sessionStructure
)
open LibsignalBinary.Generated.Protocol (
  cst16_off170Atom cst16_off1c0Atom cst16_off1c0AtomId
)

/-! ## `P064` `SessionState::with_sender_chain` (`0x2657c4`, `133i`) -/

private theorem movw_roundtrip (w : BitVec 32) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32
         (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 w))) = w := by
  ext i hi; simp

private theorem reaches_extract_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

private theorem add_off_bnd {p : BitVec 64} {off k : Nat}
    (hp : p.toNat + 344 ≤ 2 ^ 64) (ho : off < 2 ^ 64 := by decide)
    (hk : off + k ≤ 344 := by decide) :
    (p + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  by_cases hk0 : k = 0
  · subst hk0; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
    have hlt : p.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by rw [hoff]; omega
    rw [BitVec.toNat_add_of_lt hlt, hoff]; omega

private theorem pack_sender_chain_newSd
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr pubBuf privBuf ckBuf : BitVec 64)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey) (padCk : List (BitVec 8))
    (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hpub33 : ourKp.publicKey.serialize.length = 33)
    (hpubNe : pubBuf ≠ 0#64) (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hpriv32 : ourKp.privateKey.bytes.toList.length = 32)
    (hprivNe : privBuf ≠ 0#64) (hprivBnd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hck32 : (keyToBytes32 ck.key).length = 32)
    (hckNe : ckBuf ≠ 0#64) (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64)
    (hpadCk : padCk.length = 4) :
    (SessionSenderFrame block selfPtr sd ∗
     ptsTo (selfPtr + 0x90#64) .full (leBytes64 33#64 ++ leBytes64 pubBuf) ∗
     ptsTo (selfPtr + 0xa0#64) .full (leBytes64 33#64 ++ leBytes64 32#64) ∗
     ptsTo (selfPtr + 0xb0#64) .full (leBytes64 privBuf ++ leBytes64 32#64) ∗
     ptsTo (selfPtr + 0xc0#64) .full
       (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))) ∗
     ptsTo (selfPtr + 0xd0#64) .full
       (leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0)) ∗
     ptsTo (selfPtr + 0xe0#64) .full
       (leBytes64 ckBuf ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64))) ∗
     ptsTo (selfPtr + 0xf0#64) .full (leBytes32 ck.index) ∗
     ptsTo (selfPtr + 0xf4#64) .full padCk ∗
     ptsTo pubBuf .full ourKp.publicKey.serialize ∗ block pubBuf 33 ∗
     ptsTo privBuf .full ourKp.privateKey.bytes.toList ∗ block privBuf 32 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ block ckBuf 32) ⊢
    SessionStructureOwn block selfPtr .full
      ({ sd with
         senderChain := some
           (ProtoChainData.mk ourKp.publicKey.serialize ourKp.privateKey.bytes.toList
             [] (some (.ofChainKey ck))) }) := by
  have hcst_q0 : leBytes128 (word128OfBytesLE cst16_off1c0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide
  have hw8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
  have hw32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
  have hsplit_pair64 : ∀ (p : BitVec 64) (a b : BitVec 64),
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
    fun p a b =>
      ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [hcst_q0, hw8, hw32,
      hsplit_pair64 (selfPtr + 0x90#64), hsplit_pair64 (selfPtr + 0xa0#64),
      hsplit_pair64 (selfPtr + 0xb0#64), hsplit_pair64 (selfPtr + 0xc0#64),
      hsplit_pair64 (selfPtr + 0xd0#64), hsplit_pair64 (selfPtr + 0xe0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv_pub := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0x90#64) (bufPtr := pubBuf) (bs := ourKp.publicKey.serialize)
    (n := 33) (add_off_bnd hself344) hpub33 (by decide) (by decide) hpubNe hpubBnd
  have hv_priv := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0xa8#64) (bufPtr := privBuf) (bs := ourKp.privateKey.bytes.toList)
    (n := 32) (add_off_bnd hself344) hpriv32 (by decide) (by decide) hprivNe hprivBnd
  have hv_ck := exact_vecU8_own (block := block)
    (hdrPtr := selfPtr + 0xd8#64) (bufPtr := ckBuf) (bs := keyToBytes32 ck.key)
    (n := 32) (add_off_bnd hself344) hck32 (by decide) (by decide) hckNe hckBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv_pub hv_priv hv_ck
  have hv_mk : (ptsToU64 (selfPtr + 0xc0#64) .full 0#64 ∗
      ptsToU64 (selfPtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (selfPtr + 0xd0#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block (selfPtr + 0xc0#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨add_off_bnd hself344, Nat.le_refl 0, by decide, by decide,
      by decide, by decide, by decide⟩, emp_sepConj]
    sep_perm
  have hv_optCk : (RustVecU8Own block (selfPtr + 0xd8#64) .full (keyToBytes32 ck.key) ∗
      ptsTo (selfPtr + 0xf0#64) .full (leBytes32 ck.index) ∗
      ptsTo (selfPtr + 0xf4#64) .full padCk) ⊢
      OptProtoChainKeyOwn block (selfPtr + 0xd8#64) .full (some (.ofChainKey ck)) := by
    dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ padCk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨add_off_bnd hself344, hpadCk⟩, emp_sepConj]
    sep_perm
  dsimp only [SessionStructureOwn, SessionSenderFrame, OptProtoChainOwn, ProtoChainOwn]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [pure_eq_emp hself344, pure_eq_emp (add_off_bnd hself344 (off := 0x90) (k := 104)),
      emp_sepConj, emp_sepConj]
  sep_rw [hv_pub]; sep_rw [hv_priv]; sep_rw [hv_ck]; sep_rw [hv_mk]; sep_rw [hv_optCk]
  sep_perm

set_option maxHeartbeats 400000 in
theorem session_state_with_sender_chain_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateWithSenderChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithSenderChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithSenderChainStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr sessionWithSenderChainAtom.id) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr ourKpPtr ckPtr
        dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionWithSenderChainAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro1c0 : ctx ⊢ RODataAtomLoaded cst16_off1c0Atom pl :=
    Entails.trans hro170 (ro_alias_cst16_off1c0 hpl)
  have hcst1c0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off1c0AtomId) .discarded cst16_off1c0Atom.bytes :=
    Entails.trans hro1c0 (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
  have hv34 := hpl.no_veneers sessionWithSenderChainAtom.id 0x34
  have hv40 := hpl.no_veneers sessionWithSenderChainAtom.id 0x40
  have hv58 := hpl.no_veneers sessionWithSenderChainAtom.id 0x58
  have hv7c := hpl.no_veneers sessionWithSenderChainAtom.id 0x7c
  have hv8c := hpl.no_veneers sessionWithSenderChainAtom.id 0x8c
  have hva0 := hpl.no_veneers sessionWithSenderChainAtom.id 0xa0
  have hvac := hpl.no_veneers sessionWithSenderChainAtom.id 0xac
  have hvf0 := hpl.no_veneers sessionWithSenderChainAtom.id 0xf0
  have hv100 := hpl.no_veneers sessionWithSenderChainAtom.id 0x100
  have hv114 := hpl.no_veneers sessionWithSenderChainAtom.id 0x114
  have hv130 := hpl.no_veneers sessionWithSenderChainAtom.id 0x130
  have hv144 := hpl.no_veneers sessionWithSenderChainAtom.id 0x144
  have hv1f0 := hpl.no_veneers sessionWithSenderChainAtom.id 0x1f0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateWithSenderChainSpec] at hstack_ge
  dsimp only [sessionStateWithSenderChainPhysNeed, sessionStateWithSenderChainSlotsNeed,
    sessionStateWithSenderChainStackNeed] at hpn hsln hsn
  have hstack_req : 176 + Nat.max m.mallocStackNeed m.freeStackNeed ≤ reqStack :=
    Nat.le_trans hsn hstack_ge
  dsimp only [sessionStateWithSenderChainSpec]
  have hfold_sd : SessionStructureOwn m.Block selfPtr .full sd =
      (⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗
       SessionSenderFrame m.Block selfPtr sd ∗
       OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain) := by
    dsimp only [SessionStructureOwn, SessionSenderFrame]; sep_perm
  rw [hfold_sd]
  dsimp only [KeyPairAt, ChainKeyAt]
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, _hsretAl, hsret344, hpAvail, hsAvail,
    hself344, hkp64, hck36⟩
  subst hx8 hx0 hx1 hx2
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 128
  have hsp_al : (rb.sp - 128#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 128) % 16 = 0; omega
  stack_frame split (rb.sp - 128#64) [8, 24, 16, 16, 16, 16, 16, 16]
  have hsimd0 := simdCsEq_refl rb
  -- 1. `__rust_alloc(32, 1)` for `ckBuf` + copy `ck.key` (`+0x000 .. +0x058`)
  sym_steps to 0x34
  sym_call hshim
  have hsimd1 := simdCsEq_step hsimd0 ‹CalleeSavedPreserved _ _›
  sym_steps to 0x40
  have hp_alloc_ck : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧
      mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail := by
    change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail
    exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
  let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
  sym_branch hoom1
  · simp only [beq_iff_eq] at hoom1; simp only [hoom1, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let ckBuf := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := ckBuf) (n := 32) (by sep_frame; exact Entails.rfl)
      fun hckNe _ hckBnd => ?_
    sym_steps to 0x58
    rw [leBytes128_pair32 hck32]
    -- 2. `ourKp.publicKey.serialize` (`+0x058`) + `__rust_alloc(33, 1)` + `memcpy` (`+0x05c .. +0x0ac`)
    have hp_pub_ser : mallocPhysCost 33 ≤ pa1 ∧ mallocSlotsCost 33 ≤ sa1 := ⟨by omega, by omega⟩
    sym_bind_regs rbPrePub
    have hsimd2' : SimdCsEq rb rbPrePub := simdCsEq_v8_15 hsimd2
    sym_call (public_key_serialize_sym_ok m rb.x1 dqKp ourKp.publicKey pa1 sa1 hpl rt hcore hrt hm)
    have hsimd3 := simdCsEq_step hsimd2' ‹CalleeSavedPreserved _ _›
    let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
    have hpub33 : ourKp.publicKey.serialize.length = 33 := by
      simp [PublicKey.serialize, ourKp.publicKey.bytes.toList_length]
    dsimp only [BoxSliceRegsOwn]; simp only [hpub33, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_open_inv as ⟨_, _htmpPubNe, htmpPubBnd, htmpPubLen⟩
    let tmpPubBuf := rb_ret.x0
    rw [htmpPubLen]
    sym_steps to 0x7c
    sym_call hshim
    have hsimd4 := simdCsEq_step hsimd3 ‹CalleeSavedPreserved _ _›
    sym_steps to 0x8c
    have hp_alloc_pub : 1 ≤ (33#64 : BitVec 64).toNat ∧ (33#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (33#64 : BitVec 64).toNat ∧
        mallocPhysCost (33#64 : BitVec 64).toNat ≤ pa2 ∧
        mallocSlotsCost (33#64 : BitVec 64).toNat ≤ sa2 := by
      change 1 ≤ 33 ∧ 33 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 33 ∧
        mallocPhysCost 33 ≤ pa2 ∧ mallocSlotsCost 33 ≤ sa2
      exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
    sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
    have hsimd5 := simdCsEq_step hsimd4 ‹CalleeSavedPreserved _ _›
    let pa3 := pa2 - mallocPhysCost 33; let sa3 := sa2 - mallocSlotsCost 33
    sym_branch hoom2
    · simp only [beq_iff_eq] at hoom2; simp only [hoom2, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let pubBuf := rb_ret.x0
      refine reaches_strip_alloc_pure (o := pubBuf) (n := 33) (by sep_frame; exact Entails.rfl)
        fun hpubNe _ hpubBnd => ?_
      sym_steps to 0xa0
      have hpubBnd' : rb_ret.x0.toNat ≤ 18446744073709551583 := by
        dsimp only [pubBuf] at hpubBnd; omega
      have htmpPubBnd' : tmpPubBuf.toNat ≤ 18446744073709551583 := by
        dsimp only [tmpPubBuf] at htmpPubBnd ⊢; omega
      sym_call (memcpy_in_rt .full ourKp.publicKey.serialize hpl hrt)
      have hsimd6 := simdCsEq_step hsimd5 ‹CalleeSavedPreserved _ _›
      -- 3. `ourKp.privateKey.serialize` (`+0x0ac`) + `__rust_alloc(32, 1)` + `memcpy` (`+0x0b0 .. +0x120`)
      sym_steps to 0xac
      have hsp8_24 : ((rb.sp - 128#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have hp_priv_ser : mallocPhysCost 32 ≤ pa3 ∧ mallocSlotsCost 32 ≤ sa3 := ⟨by omega, by omega⟩
      sym_call (private_key_serialize_sym_ok m ((rb.sp - 128#64) + 8#64) (rb.x1 + 32#64)
        dqKp ourKp.privateKey pa3 sa3 hpl rt hcore hrt hm)
      have hsimd7 := simdCsEq_step hsimd6 ‹CalleeSavedPreserved _ _›
      let pa4 := pa3 - mallocPhysCost 32; let sa4 := sa3 - mallocSlotsCost 32
      have hpriv32 : ourKp.privateKey.bytes.toList.length = 32 :=
        ourKp.privateKey.bytes.toList_length
      conv in (RustVecU8Own m.Block ((rb.sp - 128#64) + 8#64) .full ourKp.privateKey.bytes.toList) =>
        dsimp only [RustVecU8Own]
      sym_open_inv as ⟨tmpPrivCap, tmpPrivBuf, _, htmpPrivLe, htmpPriv63, _htmpPrivNe, htmpPrivBnd⟩
      have htmpPrivCapNe : tmpPrivCap ≠ 0 := by omega
      simp only [hpriv32, htmpPrivCapNe, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0xf0
      sym_call hshim
      have hsimd8 := simdCsEq_step hsimd7 ‹CalleeSavedPreserved _ _›
      sym_steps to 0x100
      have hp_alloc_priv : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
          mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa4 ∧
          mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa4 := by
        change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧
          mallocPhysCost 32 ≤ pa4 ∧ mallocSlotsCost 32 ≤ sa4
        exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
      sym_call (rust_alloc_in_runtime_ctx m pa4 sa4 hpl.runtime hrt hm)
      have hsimd9 := simdCsEq_step hsimd8 ‹CalleeSavedPreserved _ _›
      let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
      sym_branch hoom3
      · simp only [beq_iff_eq] at hoom3; simp only [hoom3, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let privBuf := rb_ret.x0
        refine reaches_strip_alloc_pure (o := privBuf) (n := 32) (by sep_frame; exact Entails.rfl)
          fun hprivNe _ hprivBnd => ?_
        sym_steps to 0x114
        have hprivBnd' : rb_ret.x0.toNat ≤ 18446744073709551584 := by
          dsimp only [privBuf] at hprivBnd; omega
        have htmpPrivBnd' : tmpPrivBuf.toNat ≤ 18446744073709551584 := by omega
        sym_call (memcpy_in_rt .full ourKp.privateKey.bytes.toList hpl hrt)
        have hsimd10 := simdCsEq_step hsimd9 ‹CalleeSavedPreserved _ _›
        -- 4. Dealloc `tmpPrivBuf` (`+0x120 .. +0x134`) and `tmpPubBuf` (`+0x134 .. +0x148`)
        sym_steps to 0x124
        sym_branch hcbz_priv
        · exfalso
          have hc0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_priv
          omega
        · refine reaches_forget_vec_data tmpPrivBuf tmpPrivCap ourKp.privateKey.bytes.toList
            htmpPrivLe (by omega)
            (by simp only [hpriv32]; sep_frame; exact Entails.rfl) ?_
          refine reaches_push_past_ctx_regs ?_
          sym_steps to 0x130
          sym_call (dealloc_no_refund_in_rt m tmpPrivBuf tmpPrivCap pa5 sa5 hpl hrt hm)
          have hsimd11 := simdCsEq_step hsimd10 ‹CalleeSavedPreserved _ _›
          refine reaches_forget_ptsTo tmpPubBuf 33 (by sep_frame; exact Entails.rfl) hpub33 ?_
          refine reaches_push_past_ctx_regs ?_
          sym_steps to 0x144
          sym_call (dealloc_no_refund_in_rt m tmpPubBuf 33 pa5 sa5 hpl hrt hm)
          have hsimd12 := simdCsEq_step hsimd11 ‹CalleeSavedPreserved _ _›
          -- 5. Drop old `sd.senderChain` (`+0x148 .. +0x198`)
          sym_bind_regs rbPreDrop
          have hfree_le : m.freeStackNeed ≤ Nat.max m.mallocStackNeed m.freeStackNeed :=
            Nat.le_max_right _ _
          have h48 : 48 + m.freeStackNeed ≤ reqStack - 128 := by omega
          rw [AtomSep.stackBelow_split_bottom (sp := rb.sp - 128#64) h48]
          refine reaches_extract_pure (φ := reqStack - 128 ≤ (rb.sp - 128#64).toNat)
            (by sep_frame; exact Entails.rfl) fun hsp_rem => ?_
          have hsb_back :
              (StackBelow (rb.sp - 128#64) (48 + m.freeStackNeed) ∗
                ptsToUninit (rb.sp - 128#64 - BitVec.ofNat 64 (reqStack - 128))
                  (reqStack - 128 - (48 + m.freeStackNeed))) ⊢
              StackBelow (rb.sp - 128#64) (reqStack - 128) := by
            rw [AtomSep.stackBelow_split_bottom (sp := rb.sp - 128#64) h48]
            sep_cancel
          have hdrop_sc := with_sender_drop_old_sc m pa5 sa5 hpl hcode hdrop hrt hm
            (rb.sp - 128#64) rb.x0 rbPreDrop hsp_al sd.senderChain rfl rfl
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdrop_sc ?_
          sym_open_inv as ⟨rbPostDrop, hcsDrop⟩
          sep_rw [hsb_back]
          refine reaches_push_past_ctx_regs ?_
          have hsimd13 : SimdCsEq rb rbPostDrop := simdCsEq_step hsimd12 hcsDrop
          have hrbPost : rbPostDrop =
              { rbPostDrop with
                sp := rb.sp - 128#64
                x19 := rb.x0
                x20 := rb.x8
                x21 := ckBuf
                x22 := 33#64
                x23 := pubBuf
                x24 := 32#64
                x28 := rbPreDrop.x28 } := by
            cases rbPostDrop
            have hspD := hcsDrop.sp_eq
            have hx19D := hcsDrop.x19_eq
            have hx20D := hcsDrop.x20_eq
            have hx21D := hcsDrop.x21_eq
            have hx22D := hcsDrop.x22_eq
            have hx23D := hcsDrop.x23_eq
            have hx24D := hcsDrop.x24_eq
            have hx28D := hcsDrop.x28_eq
            dsimp only [rbPreDrop] at hspD hx19D hx20D hx21D hx22D hx23D hx24D
            dsimp only at hx28D ⊢
            rw [hspD, hx19D, hx20D, hx21D, hx22D, hx23D, hx24D, hx28D]
          rw [hrbPost]
          -- 6. Write `Some(newSc)` (`+0x198 .. +0x1d4`), restore frame (`+0x1d4 .. +0x1ec`), & `b memcpy` (`+0x1f0`)
          have hsplit_sc104 : ptsToUninit (rb.x0 + 0x90#64) 104 =
              (ptsToUninit (rb.x0 + 0x90#64) 16 ∗
               ptsToUninit (rb.x0 + 0xa0#64) 16 ∗
               ptsToUninit (rb.x0 + 0xb0#64) 16 ∗
               ptsToUninit (rb.x0 + 0xc0#64) 16 ∗
               ptsToUninit (rb.x0 + 0xd0#64) 16 ∗
               ptsToUninit (rb.x0 + 0xe0#64) 16 ∗
               ptsToUninit (rb.x0 + 0xf0#64) 4 ∗
               ptsToUninit (rb.x0 + 0xf4#64) 4) := by
            rw [ptsToUninit_add (addr := rb.x0 + 0x90#64) (m := 16) (n := 88) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64) (m := 16) (n := 72) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64 + 16#64) (m := 16) (n := 56) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 40) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 24) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 8) (by decide),
                ptsToUninit_add (addr := rb.x0 + 0x90#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hsplit_sc104]
          sym_steps to 0x1bc
          apply AtomSep.Reaches.with_ctx_ptsTo_discarded hcst1c0
          sym_step
          apply AtomSep.Reaches.drop_discarded_after_regs
          sym_steps to 0x1f0
          refine reaches_mat_uninit (rb.x0 + 0xf4#64) 4 (by sep_frame; exact Entails.rfl)
            fun padCk hpadCk => ?_
          refine reaches_forget_ptsTo (rb.sp - 128#64) 8 (by sep_frame; exact Entails.rfl)
            (by simp) ?_
          refine reaches_forget_vecHdr24 ((rb.sp - 128#64) + 8#64)
            (BitVec.ofNat 64 tmpPrivCap) tmpPrivBuf 32#64
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_push_past_ctx_regs ?_
          refine reaches_push_past_ctx_regs ?_
          refine reaches_push_past_ctx_regs ?_
          stack_frame join (rb.sp - 128#64)
          sym_stack_free
          sym_step
          sym_bind_regs rbTail
          have hsimd_end : SimdCsEq rb rbTail := simdCsEq_v8_15 hsimd13
          rcases hsimd_end with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
          have hcsTail : CalleeSavedPreserved rb rbTail := by
            refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_,
                     x23_eq := ?_, x24_eq := ?_, x25_eq := ?_, x26_eq := ?_,
                     x27_eq := ?_, x28_eq := ?_, x29_eq := ?_, sp_eq := ?_,
                     d8_eq := dv8, d9_eq := dv9, d10_eq := dv10, d11_eq := dv11,
                     d12_eq := dv12, d13_eq := dv13, d14_eq := dv14, d15_eq := dv15 } <;>
            simp only [rbTail]
          let newSc : ProtoChainData :=
            { senderRatchetKey := ourKp.publicKey.serialize
              senderRatchetKeyPrivate := ourKp.privateKey.bytes.toList
              messageKeys := []
              chainKey := some (.ofChainKey ck) }
          have hpack_newSd := pack_sender_chain_newSd m.Block rb.x0 pubBuf privBuf ckBuf
            sd ourKp ck padCk hself344 hpub33 hpubNe hpubBnd
            hpriv32 hprivNe hprivBnd hck32 hckNe hckBnd hpadCk
          let TailFrame :=
            PublicKeyAt rb.x1 dqKp ourKp.publicKey ∗
            PrivateKeyAt (rb.x1 + 32#64) dqKp ourKp.privateKey ∗
            ptsTo rb.x2 dqCk (keyToBytes32 ck.key) ∗
            ptsToU32 (rb.x2 + 0x20#64) dqCk ck.index ∗
            m.Heap pa5 sa5
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbTail ∗ StackBelow rb.sp reqStack ∗
              ptsToUninit rb.x8 344 ∗
              SessionStructureOwn m.Block rb.x0 .full { sd with senderChain := some newSc } ∗
              TailFrame)
            (by
              rw [movw_roundtrip ck.index]
              dsimp only [pubBuf, privBuf, ckBuf] at hpack_newSd ⊢
              sep_rw [hpack_newSd]
              dsimp only [TailFrame, newSc]
              sep_perm) ?_
          refine reaches_tail_memcpy_sessionStructure m.Block rb rbTail rb.x8 rb.x0
            { sd with senderChain := some newSc } reqStack hpl hrt hsp hsret344 hself344
            rfl rfl rfl (by simp only [rbTail]) hcsTail ?_
          dsimp only [TailFrame, newSc]
          refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa5)
          refine Entails.trans ?_ (sepExists_intro _ sa5)
          rw [pure_eq_emp ⟨by dsimp only [pa5, pa4, pa3, pa2, pa1]; omega,
                           by dsimp only [sa5, sa4, sa3, sa2, sa1]; omega⟩,
              pure_eq_emp hkp64, pure_eq_emp hck36, emp_sepConj, emp_sepConj, emp_sepConj]
          sep_perm

theorem session_state_with_sender_chain_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpn : sessionStateWithSenderChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithSenderChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithSenderChainStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr ourKpPtr ckPtr
        dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateWithSenderChainSym = _ from hpl.sym_07]
  exact session_state_with_sender_chain_atom_ok m sretPtr selfPtr ourKpPtr ckPtr
    dqKp dqCk sd ourKp ck physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl rt hcore hsess hdrop hrt hm hpn hsln hsn

end LibsignalBinary.Proofs.Protocol.SessionBuild5
