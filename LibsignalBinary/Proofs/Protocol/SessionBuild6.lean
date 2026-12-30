/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild6a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5SessionWithRecvChainDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `SessionState::with_receiver_chain` (`Protocol.SessionBuild6`, `P059`)

Proves `0-sorry` `AbiCallOk` contracts (`session_state_with_receiver_chain_exact_atom_ok`,
`session_state_with_receiver_chain_exact_sym_ok`, `session_state_with_receiver_chain_atom_ok`,
and `session_state_with_receiver_chain_sym_ok`) for `P059` `SessionState::with_receiver_chain`
via ProofLib V5 (`ProtoV5SessionWithRecvChainDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right sepImp_mp_symm bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust (memmoveAtom memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym rustNoAllocShimSpec rdlAllocSpec
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey ChainKey)
open GeneratedLean.VDec.ProtoV5SessionWithRecvChainDecomp (
  protoSessionWithRecvChain_cc protoSessionWithRecvChain_ccTable
  protoSessionWithRecvChain_hints protoSessionWithRecvChain_l2
  protoSessionWithRecvChain_lowerSoundWith_liveVeneers
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCoreCtx ProtocolAllocDropCtx
  ro_alias_cst16_off1d0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainKeyData ProtoChainData ProtoSessionData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn SessionStructureOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  growOneChainSym rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeySerializeSym BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueVecMkAtom freeBlockNoRefundSpec dropGlueVecMkSpec drop_glue_vec_message_key_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp RelocAt reloc_pair reloc_congr reloc_ptsTo reloc_pure reloc_frame_r reloc_exists
  reloc_protoChain reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (dealloc_no_refund_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (
  sessionWithReceiverChainAtom sessionStateWithReceiverChainSym
  chainGrowPhysNeed chainGrowSlotsNeed chainGrow_le_max5_of_le5
  sessionStateWithReceiverChainExactPhysNeed sessionStateWithReceiverChainExactSlotsNeed
  sessionStateWithReceiverChainPhysNeed sessionStateWithReceiverChainSlotsNeed
  sessionStateWithReceiverChainStackNeed
  sessionStateWithReceiverChainSpec sessionStateWithReceiverChainExactSpec
  recvChains_exact_eq_drop_of_le5 protoChainSliceOwn_append
  writeSlice_erase_104 memmove_in_buf_in_ctx
)
open LibsignalBinary.Generated.Protocol (
  cst16_off1d0Atom cst16_off1d0AtomId
)

/-! ## 1. Pure & Reloc Helpers -/

private def SessionReceiverFrame (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block selfPtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (selfPtr + 0x30#64) .full sd.rootKey ∗
  RustVecU8Own block (selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗
  DefsLayout.OptProtoChainOwn block (selfPtr + 0x90#64) .full sd.senderChain ∗
  DefsLayout.OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
  DefsLayout.OptPendingKyberOwn block (selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (selfPtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (selfPtr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (selfPtr + 0x154#64) .full sd.localRegistrationId

private theorem sessionStructureOwn_unpack_recv (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block selfPtr .full sd ⊢
      ⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗
      VecProtoChainOwn block (selfPtr + 72#64) .full sd.receiverChains ∗
      SessionReceiverFrame block selfPtr sd := by
  dsimp only [SessionStructureOwn, SessionReceiverFrame]; sep_perm

private theorem sessionStructureOwn_pack_recv (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (rcs' : List ProtoChainData)
    (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64) :
    (VecProtoChainOwn block (selfPtr + 72#64) .full rcs' ∗
      SessionReceiverFrame block selfPtr sd) ⊢
      SessionStructureOwn block selfPtr .full { sd with receiverChains := rcs' } := by
  dsimp only [SessionStructureOwn, SessionReceiverFrame]
  rw [pure_eq_emp hself344, emp_sepConj]; sep_perm

private theorem slot_off_bnd {bufPtr : BitVec 64} {len cap' off k : Nat}
    (hcap : len + 1 ≤ cap') (hbuf : bufPtr.toNat + 104 * cap' ≤ 2 ^ 64)
    (hk : off + k ≤ 104 := by decide) :
    ((bufPtr + BitVec.ofNat 64 (104 * len)) + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hk0 : k = 0
  · subst hk0; have := (bufPtr + BitVec.ofNat 64 (104 * len + off)).isLt; omega
  · have hoff : (BitVec.ofNat 64 (104 * len + off)).toNat = 104 * len + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add_of_lt (by rw [hoff]; omega), hoff]; omega

private def UnpackAt (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢
    ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
      ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst⌝ ∗
      ptsTo src .full bs ∗ H

private theorem unpack_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hn12 : n1 + n2 ≤ 2 ^ 64)
    (h1 : UnpackAt P1 n1) (h2 : UnpackAt P2 n2) :
    UnpackAt (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src
  refine Entails.trans (AtomSep.sepConj_mono (h1 src) (h2 (src + BitVec.ofNat 64 n1))) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H1 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb1, hp1⟩ => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun b2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun H2 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜b2.length = n2 ∧ ∀ d, d.toNat + n2 ≤ 2 ^ 64 → (ptsTo d .full b2 ∗ H2) ⊢ P2 d⌝ ∗
      (ptsTo src .full b1 ∗ H1 ∗ ptsTo (src + BitVec.ofNat 64 n1) .full b2 ∗ H2)) (pure_sepConj_elim_left fun ⟨hb2, hp2⟩ => ?_)
  have hjoin : ∀ a : BitVec 64, (ptsTo a .full b1 ∗ ptsTo (a + BitVec.ofNat 64 n1) .full b2) = ptsTo a .full (b1 ++ b2) := by
    intro a; have h := ptsTo_append (addr := a) (dq := .full) (bs1 := b1) (bs2 := b2) (by omega); rw [hb1] at h; exact h.symm
  refine Entails.trans ?_ (sepExists_intro _ (b1 ++ b2)); refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
  have hpk : ∀ d : BitVec 64, d.toNat + (n1 + n2) ≤ 2 ^ 64 → (ptsTo d .full (b1 ++ b2) ∗ (H1 ∗ H2)) ⊢ P1 d ∗ P2 (d + BitVec.ofNat 64 n1) := by
    intro d hd; rw [← hjoin d]
    have hd2 : (d + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases h0 : n2 = 0
      · subst h0; have := (d + BitVec.ofNat 64 n1).isLt; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have q1 := hp1 d (by omega); have q2 := hp2 (d + BitVec.ofNat 64 n1) hd2; sep_rw [q1, q2]; sep_perm
  rw [pure_eq_emp ⟨by simp [hb1, hb2], hpk⟩, emp_sepConj, ← hjoin src]; sep_perm

private theorem unpack_vec24 {P : BitVec 64 → SepProp} (len : Nat)
    (Qprop : Nat → BitVec 64 → Prop) (Hbody : Nat → BitVec 64 → SepProp)
    (heq : ∀ a, P a = ∃ₛ (c : Nat) (p : BitVec 64),
      ⌜a.toNat + 24 ≤ 2 ^ 64 ∧ Qprop c p⌝ ∗
      ptsToU64 a .full (BitVec.ofNat 64 c) ∗ ptsToU64 (a + 8#64) .full p ∗
      ptsToU64 (a + 16#64) .full (BitVec.ofNat 64 len) ∗ Hbody c p) : UnpackAt P 24 := by
  intro src; rw [heq src]
  refine sepExists_elim fun c => sepExists_elim fun p => pure_sepConj_elim_left fun ⟨_, hq⟩ => ?_
  let bs := leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 p ++ leBytes64 (BitVec.ofNat 64 len)
  have hjoin : ∀ a : BitVec 64, (ptsToU64 a .full (BitVec.ofNat 64 c) ∗ ptsToU64 (a + 8#64) .full p ∗
      ptsToU64 (a + 16#64) .full (BitVec.ofNat 64 len)) = ptsTo a .full bs := by
    intro a; dsimp only [bs, ptsToU64]; rw [ptsTo_append (by simp), ptsTo_append (by simp)]; simp [AtomSep.sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ (Hbody c p))
  have hpk : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ Hbody c p) ⊢ P dst := by
    intro dst hdst; rw [heq dst, ← hjoin dst]
    refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ p)
    rw [pure_eq_emp ⟨hdst, hq⟩, emp_sepConj]; sep_perm
  rw [pure_eq_emp ⟨by simp [bs], hpk⟩, emp_sepConj, ← hjoin src]; sep_perm

private theorem unpack_protoChainSlice_any (block : BitVec 64 → Nat → SepProp) :
    ∀ (chs : List ProtoChainData), 104 * chs.length ≤ 2 ^ 64 →
      UnpackAt (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  have hunpack_u8 : ∀ xs, UnpackAt (fun p => RustVecU8Own block p .full xs) 24 := fun xs =>
    unpack_vec24 xs.length
      (fun c p => xs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64)
      (fun c p => if c = 0 then emp else ptsTo p .full xs ∗ ptsToUninit (p + BitVec.ofNat 64 xs.length) (c - xs.length) ∗ block p c)
      (fun a => by dsimp only [RustVecU8Own]; simp only [↓reduceIte])
  have hunpack_mk : ∀ mks, UnpackAt (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := fun mks =>
    unpack_vec24 mks.length
      (fun c p => mks.length ≤ c ∧ c < 2 ^ 63 ∧ 104 * c < 2 ^ 63 ∧ p ≠ 0#64 ∧
        p.toNat % 8 = 0 ∧ p.toNat + 104 * c ≤ 2 ^ 64)
      (fun c p => if c = 0 then emp else DefsLayout.ProtoMessageKeySliceOwn block p .full mks ∗
        ptsToUninit (p + BitVec.ofNat 64 (104 * mks.length)) (104 * (c - mks.length)) ∗ block p (104 * c))
      (fun a => by dsimp only [VecProtoMessageKeyOwn]; simp only [↓reduceIte])
  have hunpack_ck : ∀ opt, UnpackAt (fun p => OptProtoChainKeyOwn block p .full opt) 32 := fun opt src => by
    cases opt with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      let bs := leBytes64 vecNoneNicheWord ++ t
      have hjoin : ∀ a : BitVec 64, (ptsToU64 a .full vecNoneNicheWord ∗ ptsTo (a + 8#64) .full t) = ptsTo a .full bs := by
        intro a; dsimp only [bs, ptsToU64]; rw [ptsTo_append (by simp [ht])]; simp
      refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ emp)
      have hpk : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ emp) ⊢ OptProtoChainKeyOwn block dst .full none := by
        intro dst hdst; dsimp only [OptProtoChainKeyOwn]; rw [← hjoin dst]
        refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp ⟨hdst, ht⟩, emp_sepConj]; sep_perm
      rw [pure_eq_emp ⟨by simp [bs, ht], hpk⟩, emp_sepConj, ← hjoin src]; sep_perm
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]; refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
      refine Entails.trans (AtomSep.sepConj_mono (hunpack_u8 ck.key src) Entails.rfl) ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun b24 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
      rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb24, hpk24⟩ => ?_
      let bs := b24 ++ leBytes32 ck.index ++ pad
      have hjoin : ∀ a : BitVec 64, (ptsTo a .full b24 ∗ ptsToU32 (a + 24#64) .full ck.index ∗ ptsTo (a + 28#64) .full pad) = ptsTo a .full bs := by
        intro a; dsimp only [bs, ptsToU32]; rw [ptsTo_append (by simp [hb24, hpad]), ptsTo_append (by simp [hb24])]; simp [hb24, AtomSep.sepConj_assoc]
      refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ H)
      have hpk : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ OptProtoChainKeyOwn block dst .full (some ck) := by
        intro dst hdst; dsimp only [OptProtoChainKeyOwn]; rw [← hjoin dst]
        refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
        have := hpk24 dst (by omega); sep_rw [this]; sep_perm
      rw [pure_eq_emp ⟨by simp [bs, hb24, hpad], hpk⟩, emp_sepConj, ← hjoin src]; sep_perm
  have hunpack_ch : ∀ ch, UnpackAt (fun p => ProtoChainOwn block p .full ch) 104 := fun ch src => by
    dsimp only [ProtoChainOwn]; refine pure_sepConj_elim_left fun _ => ?_
    have h1234 := unpack_pair (by decide) (hunpack_u8 ch.senderRatchetKey)
      (unpack_pair (by decide) (hunpack_u8 ch.senderRatchetKeyPrivate)
        (unpack_pair (by decide) (hunpack_mk ch.messageKeys) (hunpack_ck ch.chainKey))) src
    refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (Entails.trans h1234 ?_)
    refine AtomSep.sepExists_mono fun bs => AtomSep.sepExists_mono fun H => pure_sepConj_elim_left fun ⟨hbs, hpk⟩ => ?_
    have hfin : bs.length = 104 ∧ ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H) ⊢ ⌜dst.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block dst .full ch.senderRatchetKey ∗
          RustVecU8Own block (dst + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn block (dst + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn block (dst + 72#64) .full ch.chainKey :=
      ⟨hbs, fun dst hdst => by rw [pure_eq_emp hdst, emp_sepConj]; refine Entails.trans (hpk dst hdst) ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm⟩
    rw [pure_eq_emp hfin, emp_sepConj]; exact Entails.rfl
  intro chs; induction chs with
  | nil =>
    intro _ src; simp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun d _ => by rw [AtomSep.ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩, emp_sepConj, AtomSep.ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  | cons ch rest ih =>
    intro hbnd src; simp only [ProtoChainSliceOwn, List.length_cons] at hbnd ⊢
    simpa [Nat.mul_add, Nat.add_comm] using unpack_pair (by omega) (hunpack_ch ch) (ih (by omega)) src

private def ChainTail96At (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData)
    (cap1 : Nat) (ptr1 p : BitVec 64) : SepProp :=
  ptsToU64 p .full ptr1 ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
  (if cap1 = 0 then emp else ptsTo ptr1 .full ch.senderRatchetKey ∗
    ptsToUninit (ptr1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap1 - ch.senderRatchetKey.length) ∗
    block ptr1 cap1) ∗
  RustVecU8Own block (p + 16#64) .full ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn block (p + 40#64) .full ch.messageKeys ∗
  OptProtoChainKeyOwn block (p + 64#64) .full ch.chainKey

private theorem reloc_protoChain_tail96 (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData)
    (cap1 : Nat) (ptr1 : BitVec 64) : RelocAt (ChainTail96At block ch cap1 ptr1) .full 96 := by
  have h1 := reloc_pair (reloc_ptsTo .full (leBytes64 ptr1))
    (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)))
  have h2 := reloc_frame_r (if cap1 = 0 then emp else ptsTo ptr1 .full ch.senderRatchetKey ∗
      ptsToUninit (ptr1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap1 - ch.senderRatchetKey.length) ∗
      block ptr1 cap1) h1
  have h3 := reloc_pair (SessionClone0.reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
    (reloc_pair (SessionClone0.reloc_vecMk block .full ch.messageKeys)
      (SessionClone0.reloc_optChainKey block .full ch.chainKey))
  refine reloc_congr (fun p => ?_) (reloc_pair h2 h3)
  dsimp only [ChainTail96At, ptsToU64]
  simp only [AtomSep.Pure.leBytes64_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_newRc_chainOwn (block : BitVec 64 → Nat → SepProp)
    (bufPtr pubBuf ckBuf : BitVec 64) (len cap' : Nat)
    (theirEk : PublicKey) (ck : ChainKey) (padCk : List (BitVec 8))
    (hcap : len + 1 ≤ cap') (hbuf : bufPtr.toNat + 104 * cap' ≤ 2 ^ 64)
    (hpub33 : theirEk.serialize.length = 33) (hpubNe : pubBuf ≠ 0#64)
    (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64) (hck32 : (keyToBytes32 ck.key).length = 32)
    (hckNe : ckBuf ≠ 0#64) (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64) (hpadCk : padCk.length = 4) :
    let slotPtr := bufPtr + BitVec.ofNat 64 (104 * len)
    (ptsToU64 slotPtr .full 33#64 ∗ ptsToU64 (slotPtr + 8#64) .full pubBuf ∗
     ptsToU64 (slotPtr + 16#64) .full 33#64 ∗ ptsToU64 (slotPtr + 24#64) .full 0#64 ∗
     ptsToU64 (slotPtr + 32#64) .full 1#64 ∗ ptsToU64 (slotPtr + 40#64) .full 0#64 ∗
     ptsToU64 (slotPtr + 48#64) .full 0#64 ∗ ptsToU64 (slotPtr + 56#64) .full 8#64 ∗
     ptsToU64 (slotPtr + 64#64) .full 0#64 ∗ ptsToU64 (slotPtr + 72#64) .full 32#64 ∗
     ptsToU64 (slotPtr + 80#64) .full ckBuf ∗ ptsToU64 (slotPtr + 88#64) .full 32#64 ∗
     ptsToU32 (slotPtr + 96#64) .full ck.index ∗ ptsTo (slotPtr + 100#64) .full padCk ∗
     ptsTo pubBuf .full theirEk.serialize ∗ block pubBuf 33 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ block ckBuf 32) ⊢
    ProtoChainOwn block (bufPtr + BitVec.ofNat 64 (104 * len)) .full
      (ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))) := by
  dsimp only
  have hsl_0 : (bufPtr + BitVec.ofNat 64 (104 * len)).toNat + 104 ≤ 2 ^ 64 := by
    simpa [show (BitVec.ofNat 64 0) = 0#64 from rfl] using slot_off_bnd hcap hbuf (off := 0) (k := 104)
  have hsl_18 := slot_off_bnd hcap hbuf (off := 0x18) (k := 24)
  have hsl_30 := slot_off_bnd hcap hbuf (off := 0x30) (k := 24)
  have hsl_48_24 := slot_off_bnd hcap hbuf (off := 0x48) (k := 24)
  have hsl_48_32 := slot_off_bnd hcap hbuf (off := 0x48) (k := 32)
  generalize bufPtr + BitVec.ofNat 64 (104 * len) = slotPtr at hsl_0 hsl_18 hsl_30 hsl_48_24 hsl_48_32 ⊢
  dsimp only [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn, OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
  simp only [hpub33, hck32, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  rw [pure_eq_emp hsl_0, emp_sepConj]
  refine Entails.trans ?_ (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) 33) Entails.rfl)
  refine Entails.trans ?_ (AtomSep.sepConj_mono (sepExists_intro _ pubBuf) Entails.rfl)
  rw [pure_eq_emp ⟨by omega, Nat.le_refl 33, by decide, hpubNe, hpubBnd⟩, emp_sepConj]
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) 0) Entails.rfl))
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro _ 1#64) Entails.rfl))
  simp only [↓reduceIte]; rw [pure_eq_emp ⟨hsl_18, Nat.le_refl 0, by decide, by decide, by decide⟩, emp_sepConj]
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) 0) Entails.rfl)))
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro _ 8#64) Entails.rfl)))
  simp only [↓reduceIte]; rw [pure_eq_emp ⟨hsl_30, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (sepExists_intro _ padCk))))
  rw [pure_eq_emp ⟨hsl_48_32, hpadCk⟩, emp_sepConj]
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) 32) Entails.rfl))))
  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro _ ckBuf) Entails.rfl))))
  simp only [show ¬(33 = 0) by decide, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hsl_48_24, Nat.le_refl 32, by decide, hckNe, hckBnd⟩, emp_sepConj]
  sep_perm

private theorem split_uninit_104 (bufPtr : BitVec 64) (len cap' : Nat)
    (hcap : len + 1 ≤ cap') (hbuf : bufPtr.toNat + 104 * cap' ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * len)) (104 * (cap' - len)) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * len)) 100 ∗
       ptsToUninit ((bufPtr + BitVec.ofNat 64 (104 * len)) + 100#64) 4 ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
  have hsz : 104 * (cap' - len) = 104 + 104 * (cap' - (len + 1)) := by omega
  have hoff : (bufPtr + BitVec.ofNat 64 (104 * len)) + 104#64 = bufPtr + BitVec.ofNat 64 (104 * (len + 1)) := by
    rw [BitVec.add_assoc, show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add,
      show 104 * len + 104 = 104 * (len + 1) by omega]
  rw [hsz, ptsToUninit_add (by omega), hoff, ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (104 * len)) (m := 100) (n := 4) (by decide), AtomSep.sepConj_assoc]

private theorem split_96_to_6x128 (a : BitVec 64) {bs : List (BitVec 8)} (h96 : bs.length = 96) :
    ptsTo a .full bs =
      (ptsTo a .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (a + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (a + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (a + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (a + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (a + 80#64) .full (leBytes128 (word128OfBytesLE bs 80))) := by
  have sp : ∀ (p : BitVec 64) (xs : List (BitVec 8)) (k : Nat), k ≤ xs.length → xs.length ≤ 96 →
      ptsTo p .full xs = (ptsTo p .full (xs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (xs.drop k)) := by
    intro p xs k hk h96'
    conv_lhs => rw [← List.take_append_drop k xs]
    rw [ptsTo_append (by simp [hk]; omega), List.length_take_of_le hk]
  rw [sp a bs 16 (by omega) (by omega),
    sp (a + 16#64) (bs.drop 16) 16 (by simp [h96]) (by simp [h96]),
    sp (a + 16#64 + 16#64) ((bs.drop 16).drop 16) 16 (by simp [h96]) (by simp [h96]),
    sp (a + 16#64 + 16#64 + 16#64) (((bs.drop 16).drop 16).drop 16) 16 (by simp [h96]) (by simp [h96]),
    sp (a + 16#64 + 16#64 + 16#64 + 16#64) ((((bs.drop 16).drop 16).drop 16).drop 16) 16 (by simp [h96]) (by simp [h96])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 16 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 32 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 48 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 64 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 80 + 16 ≤ bs.length),
    List.drop_zero, List.take_of_length_le (l := bs.drop 80) (by simp [h96])]

private theorem split_32_to_2x128 (a : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo a dq bs =
      (ptsTo a dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (a + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h32]), List.length_take_of_le (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 0 + 16 ≤ bs.length),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega : 16 + 16 ≤ bs.length),
    List.drop_zero, List.take_of_length_le (l := bs.drop 16) (by simp [h32])]

private theorem free_u64_triple (a w0 w1 w2 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) ⊢
      |==> ptsToUninit a 24 := by
  dsimp only [ptsToU64]
  have h16 := (ptsTo_append (addr := a + 8#64) (dq := .full) (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)).symm
  have h24 := (ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)).symm
  simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h16 h24
  rw [h16, h24]
  exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸
    AtomSep.ptsTo_uninit_of_full a _

private theorem vec_buf_to_uninit (p : BitVec 64) (xs : List (BitVec 8)) (cap : Nat)
    (hle : xs.length ≤ cap) (h64 : cap < 2 ^ 64) :
    (ptsTo p .full xs ∗ ptsToUninit (p + BitVec.ofNat 64 xs.length) (cap - xs.length)) ⊢
      |==> ptsToUninit p cap := by
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full p xs) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  conv_rhs => rw [show cap = xs.length + (cap - xs.length) by omega, ptsToUninit_add (by omega)]
  exact Entails.rfl

private theorem split_uninit_6x16 (a : BitVec 64) :
    ptsToUninit a 96 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗
       ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16) := by
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 80) (by decide),
    ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 64) (by decide),
    ptsToUninit_add (addr := a + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
    ptsToUninit_add (addr := a + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := a + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_vec_protoChain (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (chs : List ProtoChainData)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ cap) (hcap0 : cap ≠ 0)
    (hcapLt : cap < 2 ^ 63) (hcap63 : 104 * cap < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufAlign : bufPtr.toNat % 8 = 0)
    (hbufBnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
     ProtoChainSliceOwn block bufPtr .full chs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
     block bufPtr (104 * cap)) ⊢ VecProtoChainOwn block hdrPtr .full chs := by
  dsimp only [VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hcap0, ↓reduceIte]
  rw [pure_eq_emp ⟨hhdr, hle, hcapLt, hcap63, hbufNe, hbufAlign, hbufBnd⟩, emp_sepConj]
  sep_perm

private theorem bv64_ofNat_beq_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
  refine beq_false_of_ne fun h => hne ?_
  have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn; exact htn

/-! ## 2. ProofLib V5 External Environment & Machine Linking -/

private abbrev gprRegs : List (BitVec 64) → MachineRegs
  | [] => {}
  | [x0] => { x0 := x0 }
  | [x0, x1] => { x0 := x0, x1 := x1 }
  | [x0, x1, x2] => { x0 := x0, x1 := x1, x2 := x2 }
  | _ => {}

private abbrev sret3Regs (sretPtr : BitVec 64) : List (BitVec 64) → MachineRegs
  | [x0, x1, x2] => { x8 := sretPtr, x0 := x0, x1 := x1, x2 := x2 }
  | _ => { x8 := sretPtr }

private abbrev abiV4Spec (ccId nArgs nRets : Nat) (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => s.pre (gprRegs xs)) (fun xs rs => s.post (gprRegs xs) (gprRegs rs))

private def recvChainSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr publicKeySerializeSym
  | 3 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.symAddr rustDeallocSym
  | 6 => pl.atomAddr cst16_off1d0AtomId
  | 7 => pl.symAddr maxLogLevelFilterSym
  | 8 => pl.symAddr growOneChainSym
  | 9 => pl.symAddr "memmove"
  | 10 => pl.atomAddr dropGlueVecMkAtom.id
  | 11 => pl.atomAddr sessionWithReceiverChainAtom.id
  | _ => 0#64

private def recvChainMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  112 + Nat.max (Nat.max 64 m.reallocStackNeed) (Nat.max m.mallocStackNeed m.freeStackNeed)

private def recvChainStackOf (mcs : Nat) (s : SymId) : Nat :=
  if s = 11 then 368 + mcs else mcs

private def recvChainExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : Arm64EnvCtx :=
  (((((((((Arm64EnvCtx.empty (recvChainSymAddr pl) protoSessionWithRecvChain_ccTable
    |>.withCall 0 1 (abiV4Spec 1 0 0 rustNoAllocShimSpec))
    |>.withCallFam 1 2 fun p : Nat × Nat =>
        abiV4Spec 2 2 1 (rdlAllocSpec m.Heap m.Block p.1 p.2 m.mallocStackNeed))
    |>.withCallFam 2 3 fun p : BitVec 64 × Dfrac × PublicKey × Nat × Nat =>
        abiV4Spec 3 1 2 (publicKeySerializeSpec m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    |>.withCallFam 4 5 fun p : Dfrac × List (BitVec 8) =>
        abiV4Spec 5 3 1 (memcpyUninitSpec p.1 p.2))
    |>.withCallFam 5 6 fun p : BitVec 64 × Nat × Nat × Nat =>
        abiV4Spec 6 3 0 (freeBlockNoRefundSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed))
    |>.withCallFam 8 7 fun p : BitVec 64 × BitVec 64 × Nat × Nat =>
        abiV4Spec 7 1 0 (rawVecGrowOneFreshSpec m.Heap m.Block p.1 p.2.1 104 p.2.2.1 p.2.2.2 m.mallocStackNeed))
    |>.withCallFam 8 7 fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat =>
        abiV4Spec 7 1 0 (rawVecGrowOneGrowSpec m.Heap m.Block p.1 p.2.1 104 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 (Nat.max 64 m.reallocStackNeed)))
    |>.withCallFam 9 5 fun p : BitVec 64 × List (BitVec 8) × Nat × Nat =>
        abiV4Spec 5 3 1 (memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2))
    |>.withCallFam 10 7 fun p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat =>
        abiV4Spec 7 1 0 (dropGlueVecMkSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2 m.freeStackNeed))

private def recvChainProg : MidProg :=
  MidProg.add MidProg.empty 11 {
    fn := protoSessionWithRecvChain_l2,
    cc := 0,
    abPred := FrameChunksAbLayout protoSessionWithRecvChain_hints.frameSize protoSessionWithRecvChain_hints.chunks
  }

private theorem recvChainExt_symAddr {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) :
    (recvChainExt pl m).symAddr = recvChainSymAddr pl := rfl

private theorem recvChainExt_callConvs {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) :
    (recvChainExt pl m).callConvs = protoSessionWithRecvChain_ccTable := rfl

private theorem hCall_shim {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) :
    (recvChainExt pl m).calls 0 1 (abiV4Spec 1 0 0 rustNoAllocShimSpec) := by
  repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _ | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_alloc {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl) (pa sa : Nat) :
    (recvChainExt pl m).calls 1 2 (abiV4Spec 2 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (pa, sa) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_pubSer {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    (recvChainExt pl m).calls 2 3 (abiV4Spec 3 1 2 (publicKeySerializeSpec m ptr dq pk pa sa)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, dq, pk, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_memcpy {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    (recvChainExt pl m).calls 4 5 (abiV4Spec 5 3 1 (memcpyUninitSpec dq bs)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, bs) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_dealloc {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (sz pa sa : Nat) :
    (recvChainExt pl m).calls 5 6 (abiV4Spec 6 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (ptr, sz, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_growFresh {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (sp op : BitVec 64) (pa sa : Nat) :
    (recvChainExt pl m).calls 8 7 (abiV4Spec 7 1 0 (rawVecGrowOneFreshSpec m.Heap m.Block sp op 104 pa sa m.mallocStackNeed)) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (sp, op, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_growGrow {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (sp op : BitVec 64) (oc : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    (recvChainExt pl m).calls 8 7 (abiV4Spec 7 1 0 (rawVecGrowOneGrowSpec m.Heap m.Block sp op 104 oc bs pa sa (Nat.max 64 m.reallocStackNeed))) := by
  repeat (first | exact Arm64EnvCtx.withCallFam_self _ _ _ _ (sp, op, oc, bs, pa, sa) | apply Arm64EnvCtx.withCallFam_prev)

private theorem hCall_memmove {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (base : BitVec 64) (bs : List (BitVec 8)) (dOff sOff : Nat) :
    (recvChainExt pl m).calls 9 5 (abiV4Spec 5 3 1 (memmoveInBufSpec base bs dOff sOff)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (base, bs, dOff, sOff))

private theorem hCall_dropMk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (hdr : BitVec 64) (mks : List DefsLayout.ProtoMessageKeyData) (pa sa : Nat) :
    (recvChainExt pl m).calls 10 7 (abiV4Spec 7 1 0 (dropGlueVecMkSpec m.Heap m.Block hdr mks pa sa m.freeStackNeed)) :=
  Arm64EnvCtx.withCallFam_self _ _ _ _ (hdr, mks, pa, sa)

private theorem extSound_addGpr {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {abiSpec : AbiSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx abiSpec .sysv)
    (hStack : abiSpec.stackNeed ≤ stackOf sym)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ abiSpec.post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals nRets rb')))
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by rfl)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (abiV4Spec ccId nArgs nRets abiSpec)) stackOf .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr hPrev hCc hStack hPre hPost hOk hA hR

private theorem extSound_addGprFam {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {abiSpec : α → AbiSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    (hOk : ∀ x, AbiCallOk onExit (ext.symAddr sym) ctx (abiSpec x) .sysv)
    (hStack : ∀ x, (abiSpec x).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : MachineRegs), (abiSpec x).pre (gprRegs (aapcs64GprVals nArgs rb)) ⊢ (abiSpec x).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs), (abiSpec x).post rb rb' ⊢ (abiSpec x).post (gprRegs (aapcs64GprVals nArgs rb)) (gprRegs (aapcs64GprVals nRets rb')))
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by rfl)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId fun x => abiV4Spec ccId nArgs nRets (abiSpec x)) stackOf .sysv :=
  arm64ExtSound_withCallFam_abiCallOk_gpr hPrev hCc hStack hPre hPost hOk hA hR

private theorem recvChainExtSound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false) :
    Arm64ExtSound onExit ctx (recvChainExt pl m) (recvChainStackOf (recvChainMcs m)) .sysv := by
  have hst : ∀ {n s}, n ≤ recvChainMcs m → n ≤ recvChainStackOf (recvChainMcs m) s := fun hn => by
    dsimp only [recvChainStackOf]; split_ifs <;> omega
  have hmc : 112 ≤ recvChainMcs m ∧ 112 + m.mallocStackNeed ≤ recvChainMcs m ∧
      112 + m.freeStackNeed ≤ recvChainMcs m ∧ 112 + Nat.max 64 m.reallocStackNeed ≤ recvChainMcs m := by
    dsimp only [recvChainMcs, Nat.max_def]; split_ifs <;> omega
  have h0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (recvChainSymAddr pl) protoSessionWithRecvChain_ccTable (recvChainStackOf (recvChainMcs m))
  have h1 := extSound_addGpr h0 0 1 0 0 (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt)
    (hst (by dsimp [rustNoAllocShimSpec]; omega)) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
  have h2 := extSound_addGprFam h1 1 2 2 1 (fun p : Nat × Nat => rust_alloc_in_runtime_ctx m p.1 p.2 hpl.runtime hrt hm)
    (fun _ => hst (by dsimp [rdlAllocSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h3 := extSound_addGprFam h2 2 3 1 2
    (fun p : BitVec 64 × Dfrac × PublicKey × Nat × Nat => public_key_serialize_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hpl rt hcore hrt hm)
    (fun _ => hst (by dsimp [publicKeySerializeSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h4 := extSound_addGprFam h3 4 5 3 1 (fun p : Dfrac × List (BitVec 8) => memcpy_in_rt p.1 p.2 hpl hrt)
    (fun _ => hst (by dsimp [memcpyUninitSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h5 := extSound_addGprFam h4 5 6 3 0
    (fun p : BitVec 64 × Nat × Nat × Nat => dealloc_no_refund_in_rt m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hm)
    (fun _ => hst (by dsimp [freeBlockNoRefundSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h6 := extSound_addGprFam h5 8 7 1 0
    (fun p : BitVec 64 × BitVec 64 × Nat × Nat => grow_one_chain_fresh_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
    (fun _ => hst (by dsimp [rawVecGrowOneFreshSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h7 := extSound_addGprFam h6 8 7 1 0
    (fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat =>
      grow_one_chain_grow_sym_ok m p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hpl hdrop hrt hm)
    (fun _ => hst (by dsimp [rawVecGrowOneGrowSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  have h8 := extSound_addGprFam h7 9 5 3 1
    (fun p : BitVec 64 × List (BitVec 8) × Nat × Nat => memmove_in_buf_in_ctx p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hrt hmemmove hsym_memmove hndef_memcpy)
    (fun _ => hst (by dsimp [memmoveInBufSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
  exact extSound_addGprFam h8 10 7 1 0
    (fun p : BitVec 64 × List DefsLayout.ProtoMessageKeyData × Nat × Nat => drop_glue_vec_message_key_atom_ok m p.1 p.2.1 p.2.2.1 p.2.2.2 hpl hdrop hrt hm)
    (fun _ => hst (by dsimp [dropGlueVecMkSpec]; omega)) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)

private theorem recvChainLinked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false) :
    Arm64ProgLinked onExit ctx recvChainProg (recvChainExt pl m) (recvChainStackOf (recvChainMcs m)) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded sessionWithReceiverChainAtom protoSessionWithRecvChain_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers sessionWithReceiverChainAtom.id))
  refine (arm64ProgLinked_empty (recvChainExtSound m hpl rt hcore hdrop hrt hm hmemmove hsym_memmove hndef_memcpy)).add rfl ?_
  intro envCtx hSym _ hCc hEnvCalls
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ protoSessionWithRecvChain_hints.callees →
      protoSessionWithRecvChain_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (recvChainMcs m) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hMem hLk hSig hCall
    have h11 : desc.sym ≠ 11 ∧ desc.flavor = .sysv := by
      simp only [protoSessionWithRecvChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    have hSpec := hEnvCalls desc.sym desc.ccId calleeCc sig spec
      (recvChainExt_callConvs pl m ▸ hLk)
      (by simp only [recvChainStackOf, h11.1, ↓reduceIte]; rw [← h11.2]; exact hSig) hCall
    simp only [protoSessionWithRecvChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only at hSpec ⊢
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.reduceOfInt,
          BitVec.add_zero, recvChainExt_symAddr, recvChainSymAddr] at hSpec ⊢
        exact hSpec
  have hData : ∀ (desc : Arm64DataRefDesc), desc ∈ protoSessionWithRecvChain_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := by
    intro desc hMem
    simp only [protoSessionWithRecvChain_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      simp [hSym, recvChainExt_symAddr, recvChainSymAddr, maxLogLevelFilterSym]
  exact protoSessionWithRecvChain_lowerSoundWith_liveVeneers onExit pl ctx envCtx
    (recvChainMcs m) (fun _ => recvChainMcs m) hcode hven (fun _ _ => Nat.le_refl _) hCalls hData

/-! ## 3. Stage Lemmas (Blocks 20, 19, 17, 15, 13, 7) -/

private theorem bv64_slt_ofNat_iff {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt (BitVec.ofNat 64 k) = decide (n < k) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2]; omega

private abbrev recvChainBlk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased recvChainProg (recvChainExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (recvChainExt pl m) { tlsBase := 0#64 } protoSessionWithRecvChain_l2 ab
    post post (fun o _ => onExit o) blk args

private theorem step_br {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {blk tgt : BlockId} {argVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ recvChainBlk pl m ab post tgt (envGetList env argVars)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased recvChainProg (recvChainExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (recvChainExt pl m) blk (recvChainBlk pl m ab post) post post (.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased (A := progArch arm64V4Arch .erased recvChainProg (recvChainExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o)) h

private theorem step_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {blk : BlockId} {retVars : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased recvChainProg (recvChainExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (recvChainExt pl m) blk (recvChainBlk pl m ab post) post post (.ret retVars) env :=
  ProofLib.V4.Tactics.wpTerm_ret_erased (A := progArch arm64V4Arch .erased recvChainProg (recvChainExt pl m) { tlsBase := 0#64 } (fun o _ => onExit o)) h

private theorem blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr : BitVec 64) (finSd : ProtoSessionData)
    (R : SepProp) (k : List Val → SepProp)
    (hab0 : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hK : (SessionStructureOwn m.Block sretPtr .full finSd ∗ ptsToUninit selfPtr 344 ∗ R) ⊢ k []) :
    (ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full finSd ∗
      ptsToUninit (ab 0) 272 ∗ R) ⊢
      recvChainBlk pl m ab
        (fun rv => |==> (midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab ∗ k rv))
        20 [.int .w64 selfPtr, .int .w64 sretPtr] := by
  have hrel := reloc_sessionStructure m.Block .full finSd selfPtr sretPtr hsret344
  have hpre : (ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full finSd ∗
        ptsToUninit (ab 0) 272 ∗ R) ⊢
      ∃ₛ raw344 : List (BitVec 8), ⌜raw344.length = 344⌝ ∗
        ptsTo selfPtr .full raw344 ∗
        (ptsTo sretPtr .full raw344 -∗ SessionStructureOwn m.Block sretPtr .full finSd) ∗
        ptsToUninit sretPtr 344 ∗ ptsToUninit (ab 0) 272 ∗ R := by
    refine Entails.trans (by sep_perm : _ ⊢ SessionStructureOwn m.Block selfPtr .full finSd ∗
        (ptsToUninit sretPtr 344 ∗ ptsToUninit (ab 0) 272 ∗ R)) ?_
    refine Entails.trans (AtomSep.sepConj_mono hrel Entails.rfl) ?_
    rw [AtomSep.sepExists_sepConj_left]
    exact AtomSep.sepExists_mono fun raw344 => by sep_perm
  refine Entails.trans hpre (sepExists_elim fun raw344 => pure_sepConj_elim_left fun hraw344 => ?_)
  prog_enter
  prog_steps_block
  rw [show ptsToUninit sretPtr 344 = ptsToUninit sretPtr (344#64).toNat from rfl]
  prog_ext_call! (hCall_memcpy pl m .full raw344) => _r0
  dsimp only [gprRegs, wpOps]
  refine step_ret ?_
  dsimp only [envGetList]
  refine Entails.trans ?_ (AtomSep.bupd_mono (AtomSep.sepConj_mono Entails.rfl hK))
  have hwand := sepImp_mp_symm (ptsTo sretPtr .full raw344) (SessionStructureOwn m.Block sretPtr .full finSd)
  have hself_u : ptsTo selfPtr .full raw344 ⊢ |==> ptsToUninit selfPtr 344 := by
    simpa [hraw344] using AtomSep.ptsTo_uninit_of_full selfPtr raw344
  have halloc_ent : ptsToUninit (ab 0) 272 ⊢
      midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab := by
    rw [show protoSessionWithRecvChain_l2.allocas = [{ size := 272, align := 16 }] from rfl,
      midAllocaRes_singleton]
    change ptsToUninit (ab 0) 272 ⊢ ⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272 ∗ emp
    rw [pure_eq_emp hab0]; sep_perm
  refine Entails.trans ?_ (AtomSep.bupd_mono (AtomSep.sepConj_mono halloc_ent Entails.rfl))
  refine Entails.trans (by sep_cancel : _ ⊢ ptsTo selfPtr .full raw344 ∗
      (ptsToUninit (ab 0) 272 ∗
       (ptsTo sretPtr .full raw344 ∗ (ptsTo sretPtr .full raw344 -∗ SessionStructureOwn m.Block sretPtr .full finSd)) ∗ R)) ?_
  refine Entails.trans (AtomSep.sepConj_mono hself_u (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hwand Entails.rfl))) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  sep_perm

private theorem bupd_elim_load {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {w : MemW} {aVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.load w aVar :: rest) env k) :
    (|==> P) ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.load w aVar :: rest) env k :=
  Entails.trans (AtomSep.bupd_mono h)
    (instElimBupdWpOpsLoad (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') ext cfg ab onExit' w aVar rest env k).elim_bupd

private theorem bupd_elim_call {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.call sym cc argVars :: rest) env k) :
    (|==> P) ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.call sym cc argVars :: rest) env k :=
  Entails.trans (AtomSep.bupd_mono h) (instElimBupdWpOpsProgCall arm64V4Arch recvChainProg ext cfg ab onExit' sym cc argVars rest env k).elim_bupd

private theorem blk19_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr : BitVec 64) (mks : List DefsLayout.ProtoMessageKeyData)
    (pa4 sa4 : Nat) (R : SepProp) (post : List Val → SepProp)
    (h20 : (ptsToUninit (ab 0 + 104#64) 24 ∗ m.Heap pa4 sa4 ∗ R) ⊢
      recvChainBlk pl m ab post 20 [.int .w64 selfPtr, .int .w64 sretPtr]) :
    (|==> (VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full mks ∗ m.Heap pa4 sa4 ∗ R)) ⊢
      recvChainBlk pl m ab post 19 [.int .w64 selfPtr, .int .w64 sretPtr] := by
  prog_enter
  prog_pure_n 3
  refine bupd_elim_call ?_
  prog_ext_call! (hCall_dropMk pl m (ab 0 + 104#64) mks pa4 sa4) => _
  dsimp only [wpOps]
  refine step_br ?_
  dsimp only [envGetList, envGet]
  exact Entails.trans (by sep_perm) h20

private theorem blk17_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr : BitVec 64) (ckOpt : Option ProtoChainKeyData)
    (pa4 sa4 : Nat) (R : SepProp) (post : List Val → SepProp)
    (h19 : (|==> (ptsToUninit (ab 0 + 128#64) 32 ∗ m.Heap pa4 sa4 ∗ R)) ⊢
      recvChainBlk pl m ab post 19 [.int .w64 selfPtr, .int .w64 sretPtr]) :
    (|==> (OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ckOpt ∗ m.Heap pa4 sa4 ∗ R)) ⊢
      recvChainBlk pl m ab post 17 [.int .w64 selfPtr, .int .w64 sretPtr] := by
  prog_enter; prog_pure; refine bupd_elim_load ?_
  cases ckOpt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ckt24 => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hckt24⟩ => ?_
    prog_steps_block
    have hfr32 : (ptsToU64 (ab 0 + 128#64) .full vecNoneNicheWord ∗
        ptsTo (ab 0 + 128#64 + 8#64) .full ckt24) ⊢ |==> ptsToUninit (ab 0 + 128#64) 32 := by
      dsimp only [ptsToU64]
      have h32 := (ptsTo_append (addr := ab 0 + 128#64) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := ckt24) (by simp [hckt24])).symm
      simp only [AtomSep.Pure.leBytes64_length] at h32; rw [h32]
      exact (show (leBytes64 vecNoneNicheWord ++ ckt24).length = 32 by simp [hckt24]) ▸
        AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64) _
    exact Entails.trans (Entails.trans (AtomSep.sepConj_mono hfr32 Entails.rfl) (AtomSep.bupd_frame_r _ _)) h19
  | some ck0 =>
    dsimp only [OptProtoChainKeyOwn]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ckPad4 => ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hckPad4⟩ => ?_
    dsimp only [RustVecU8Own]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap3 => ?_
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ptr3 => ?_
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hle3, h63_3, hne3, hbnd3⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hdone : (ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 cap3) ∗
        ptsToU64 (ab 0 + 136#64) .full ptr3 ∗ ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 ck0.key.length) ∗
        ptsToU32 (ab 0 + 152#64) .full ck0.index ∗ ptsTo (ab 0 + 156#64) .full ckPad4 ∗
        m.Heap pa4 sa4 ∗ R) ⊢ recvChainBlk pl m ab post 19 [.int .w64 selfPtr, .int .w64 sretPtr] := by
      have h24 := free_u64_triple (ab 0 + 128#64) (BitVec.ofNat 64 cap3) ptr3 (BitVec.ofNat 64 ck0.key.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24
      have h8 : (ptsToU32 (ab 0 + 152#64) .full ck0.index ∗ ptsTo (ab 0 + 156#64) .full ckPad4) ⊢
          |==> ptsToUninit (ab 0 + 152#64) 8 := by
        dsimp only [ptsToU32]
        have h := (ptsTo_append (addr := ab 0 + 152#64) (dq := .full) (bs1 := leBytes32 ck0.index) (bs2 := ckPad4) (by simp [hckPad4])).symm
        simp only [AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd] at h; rw [h]
        simpa [hckPad4] using AtomSep.ptsTo_uninit_of_full (ab 0 + 152#64) (leBytes32 ck0.index ++ ckPad4)
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 cap3) ∗ ptsToU64 (ab 0 + 136#64) .full ptr3 ∗
            ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 ck0.key.length)) ∗
          (ptsToU32 (ab 0 + 152#64) .full ck0.index ∗ ptsTo (ab 0 + 156#64) .full ckPad4) ∗ (m.Heap pa4 sa4 ∗ R)) ?_
      refine Entails.trans (AtomSep.sepConj_mono h24 (AtomSep.sepConj_mono h8 Entails.rfl)) ?_
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (AtomSep.bupd_mono ?_) h19)
      have hu := ptsToUninit_add (addr := ab 0 + 128#64) (m := 24) (n := 8) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu; rw [hu]; sep_perm
    by_cases hc3 : cap3 = 0
    · subst hc3; simp only [↓reduceIte]; prog_steps_block; exact Entails.trans (by sep_perm) hdone
    · simp only [hc3, ↓reduceIte]; prog_steps_block
      prog_branch_false by
        have h := bv64_slt_ofNat_iff (n := cap3) (k := 1) h63_3 (by decide)
        rw [show (BitVec.ofNat 64 1) = 1#64 from rfl] at h; rw [h]; exact decide_eq_false (by omega)
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ptr3 .full ck0.key ∗
          ptsToUninit (ptr3 + BitVec.ofNat 64 ck0.key.length) (cap3 - ck0.key.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (vec_buf_to_uninit ptr3 ck0.key cap3 hle3 (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_elim_call ?_)
      prog_ext_call! (hCall_dealloc pl m ptr3 cap3 pa4 sa4) => _
      dsimp only [wpOps]; refine step_br ?_; dsimp only [envGetList, envGet]
      exact Entails.trans (by sep_perm) hdone

private theorem blk15_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr : BitVec 64) (privKey : List (BitVec 8))
    (pa4 sa4 : Nat) (R : SepProp) (post : List Val → SepProp)
    (h17 : (|==> (ptsToUninit (ab 0 + 80#64) 24 ∗ m.Heap pa4 sa4 ∗ R)) ⊢
      recvChainBlk pl m ab post 17 [.int .w64 selfPtr, .int .w64 sretPtr]) :
    (|==> (RustVecU8Own m.Block (ab 0 + 80#64) .full privKey ∗ m.Heap pa4 sa4 ∗ R)) ⊢
      recvChainBlk pl m ab post 15 [.int .w64 selfPtr, .int .w64 sretPtr] := by
  prog_enter; prog_pure; refine bupd_elim_load ?_
  dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap2 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ptr2 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle2, h63_2, hne2, hbnd2⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hdone : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 cap2) ∗
      ptsToU64 (ab 0 + 88#64) .full ptr2 ∗ ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 privKey.length) ∗
      m.Heap pa4 sa4 ∗ R) ⊢ recvChainBlk pl m ab post 17 [.int .w64 selfPtr, .int .w64 sretPtr] := by
    have h24 := free_u64_triple (ab 0 + 80#64) (BitVec.ofNat 64 cap2) ptr2 (BitVec.ofNat 64 privKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ab 0 + 88#64) .full ptr2 ∗ ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 privKey.length)) ∗ (m.Heap pa4 sa4 ∗ R)) ?_
    exact Entails.trans (Entails.trans (AtomSep.sepConj_mono h24 Entails.rfl) (AtomSep.bupd_frame_r _ _)) h17
  by_cases hc2 : cap2 = 0
  · subst hc2; simp only [↓reduceIte]; prog_steps_block; exact Entails.trans (by sep_perm) hdone
  · simp only [hc2, ↓reduceIte]; prog_steps_block
    prog_branch_false by exact bv64_ofNat_beq_false (by omega) (by decide) hc2
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ptr2 .full privKey ∗
        ptsToUninit (ptr2 + BitVec.ofNat 64 privKey.length) (cap2 - privKey.length)) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono (vec_buf_to_uninit ptr2 privKey cap2 hle2 (by omega)) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_elim_call ?_)
    prog_ext_call! (hCall_dealloc pl m ptr2 cap2 pa4 sa4) => _
    dsimp only [wpOps]; refine step_br ?_; dsimp only [envGetList, envGet]
    exact Entails.trans (by sep_perm) hdone

private theorem blk13_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr ptr1 : BitVec 64) (cap1 : Nat)
    (ch0 : ProtoChainData) (tail96 : List (BitVec 8))
    (finSd : ProtoSessionData) (pa4 sa4 : Nat) (R : SepProp) (k : List Val → SepProp)
    (htail96 : tail96.length = 96)
    (hcap1_63 : cap1 < 2 ^ 63) (hle1 : ch0.senderRatchetKey.length ≤ cap1)
    (hne1 : cap1 ≠ 0 → ptr1 ≠ 0#64) (hbnd1 : cap1 ≠ 0 → ptr1.toNat + cap1 ≤ 2 ^ 64)
    (hab0 : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64) (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hK : (SessionStructureOwn m.Block sretPtr .full finSd ∗ ptsToUninit selfPtr 344 ∗
      m.Heap pa4 sa4 ∗ R) ⊢ k []) :
    (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗
      ptsTo (ab 0 + 160#64) .full tail96 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
      (ptsTo (ab 0 + 64#64) .full tail96 -∗ ChainTail96At m.Block ch0 cap1 ptr1 (ab 0 + 64#64)) ∗
      m.Heap pa4 sa4 ∗ ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full finSd ∗ R) ⊢
      recvChainBlk pl m ab
        (fun rv => |==> (midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab ∗ k rv))
        13 [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (ab 0 + 272#64),
            .int .w64 (BitVec.ofNat 64 cap1), .int .w64 (ab 0 + 56#64)] := by
  let post := fun rv => |==> (midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab ∗ k rv)
  let tailF := ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full finSd ∗ R
  have hdone : (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 cap1) ∗
      ptsToU64 (ab 0 + 64#64) .full ptr1 ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length) ∗
      ptsTo (ab 0 + 160#64) .full tail96 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
      RustVecU8Own m.Block (ab 0 + 80#64) .full ch0.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey ∗ m.Heap pa4 sa4 ∗ tailF) ⊢
      recvChainBlk pl m ab post 15 [.int .w64 selfPtr, .int .w64 sretPtr] := by
    have h20 := blk20_ok m ab sretPtr selfPtr finSd (m.Heap pa4 sa4 ∗ R) k hab0 hsret344 hself344
      (Entails.trans (by sep_perm) hK)
    have h19 := blk19_ok m ab sretPtr selfPtr ch0.messageKeys pa4 sa4
      (ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 128#64) 144 ∗ tailF) post (by
        refine Entails.trans ?_ h20
        have h1 := ptsToUninit_add (addr := ab 0) (m := 104) (n := 168) (by decide)
        have h2 := ptsToUninit_add (addr := ab 0 + 104#64) (m := 24) (n := 144) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; dsimp only [tailF]; rw [h1, h2]; sep_perm)
    have h17 := blk17_ok m ab sretPtr selfPtr ch0.chainKey pa4 sa4
      (VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
        ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 160#64) 112 ∗ tailF) post (by
        refine Entails.trans (AtomSep.bupd_mono ?_) h19
        have h := ptsToUninit_add (addr := ab 0 + 128#64) (m := 32) (n := 112) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [h]; sep_perm)
    have h15 := blk15_ok m ab sretPtr selfPtr ch0.senderRatchetKeyPrivate pa4 sa4
      (OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey ∗
        VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
        ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 160#64) 112 ∗ tailF) post (by
        refine Entails.trans (AtomSep.bupd_mono ?_) h17
        rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 24) (by decide)]; sep_perm)
    have hu80 : (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 64#64) .full ptr1 ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length)) ⊢
        |==> ptsToUninit (ab 0) 80 := by
      have h24 := free_u64_triple (ab 0 + 56#64) (BitVec.ofNat 64 cap1) ptr1 (BitVec.ofNat 64 ch0.senderRatchetKey.length)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24
      refine Entails.trans (AtomSep.sepConj_mono Entails.rfl h24) (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0) (m := 56) (n := 24) (by decide)]; exact Entails.rfl
    have hu112 : (ptsTo (ab 0 + 160#64) .full tail96 ∗ ptsToUninit (ab 0 + 256#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 160#64) 112 := by
      have hu96 : ptsTo (ab 0 + 160#64) .full tail96 ⊢ |==> ptsToUninit (ab 0 + 160#64) 96 := by
        simpa [htail96] using AtomSep.ptsTo_uninit_of_full (ab 0 + 160#64) tail96
      refine Entails.trans (AtomSep.sepConj_mono hu96 Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
      have h := ptsToUninit_add (addr := ab 0 + 160#64) (m := 96) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; rw [h]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 (ab 0 + 64#64) .full ptr1 ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length)) ∗
        (ptsTo (ab 0 + 160#64) .full tail96 ∗ ptsToUninit (ab 0 + 256#64) 16) ∗
        (RustVecU8Own m.Block (ab 0 + 80#64) .full ch0.senderRatchetKeyPrivate ∗
          OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey ∗
          VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗ m.Heap pa4 sa4 ∗ tailF)) ?_
    refine Entails.trans (AtomSep.sepConj_mono hu80 (AtomSep.sepConj_mono hu112 Entails.rfl)) ?_
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) ?_
    refine Entails.trans (ProofLib.Arm64.V5.bupd_pair Entails.rfl Entails.rfl) (Entails.trans (AtomSep.bupd_mono ?_) h15)
    sep_perm
  have hsp104 : ptsToUninit (ab 0 + 56#64) 104 =
      (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
       ptsToUninit (ab 0 + 144#64) 16) := by
    rw [ptsToUninit_add (addr := ab 0 + 56#64) (m := 8) (n := 96) (by decide), split_uninit_6x16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp104, split_96_to_6x128 (ab 0 + 160#64) htail96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block; dsimp only [Val.encodeLE]
  have hjoin64 := (split_96_to_6x128 (ab 0 + 64#64) htail96).symm
  have hjoin160 := (split_96_to_6x128 (ab 0 + 160#64) htail96).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin64 hjoin160
  sep_rw [hjoin64, hjoin160]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 64#64) .full tail96 ∗
        (ptsTo (ab 0 + 64#64) .full tail96 -∗ ChainTail96At m.Block ch0 cap1 ptr1 (ab 0 + 64#64))) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono (sepImp_mp_symm _ _) Entails.rfl) ?_
  dsimp only [ChainTail96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  by_cases hc1 : cap1 = 0
  · subst hc1; simp only [↓reduceIte, beq_self_eq_true]; exact Entails.trans (by dsimp only [tailF]; sep_perm) hdone
  · have hne_bv : (BitVec.ofNat 64 cap1 == 0#64) = false := bv64_ofNat_beq_false (by omega) (by decide) hc1
    simp only [hc1, hne_bv, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr1 .full ch0.senderRatchetKey ∗
          ptsToUninit (ptr1 + BitVec.ofNat 64 ch0.senderRatchetKey.length) (cap1 - ch0.senderRatchetKey.length)) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono (vec_buf_to_uninit ptr1 ch0.senderRatchetKey cap1 hle1 (by omega)) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_elim_call ?_)
    prog_ext_call! (hCall_dealloc pl m ptr1 cap1 pa4 sa4) => _
    · exact ⟨rfl, hne1 hc1⟩
    dsimp only [wpOps]; refine step_br ?_; dsimp only [envGetList, envGet]
    exact Entails.trans (by dsimp only [tailF]; sep_perm) hdone

private theorem uninit_elim_load {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {w : MemW} {aVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {len : Nat} {P : SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.load w aVar :: rest) env k) :
    (ptsToUninit addr len ∗ P) ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.load w aVar :: rest) env k :=
  (instElimUninitWpOpsLoad (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') ext cfg ab onExit' w aVar rest env k).elim_uninit addr len P h

private theorem bupd_elim_store {onExit' : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {w : MemW} {aVar vVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.store w aVar vVar :: rest) env k) :
    (|==> P) ⊢ wpOps (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') .erased ext cfg ab onExit' (.store w aVar vVar :: rest) env k :=
  Entails.trans (AtomSep.bupd_mono h)
    (instElimBupdWpOpsStore (progArch arm64V4Arch .erased recvChainProg ext cfg onExit') ext cfg ab onExit' w aVar vVar rest env k).elim_bupd

private theorem blk12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr bufPtr' : BitVec 64) (cap' : Nat)
    (sd : ProtoSessionData) (ch0 : ProtoChainData) (tl : List ProtoChainData) (newRc : ProtoChainData)
    (pa4 sa4 : Nat) (R : SepProp) (k : List Val → SepProp)
    (hvec72 : (selfPtr + 72#64).toNat + 24 ≤ 2 ^ 64)
    (hcap' : tl.length + 2 ≤ cap') (hcap'Lt : cap' < 2 ^ 63) (hcap'63 : 104 * cap' < 2 ^ 63)
    (hbuf'Ne : bufPtr' ≠ 0#64) (hbuf'Align : bufPtr'.toNat % 8 = 0)
    (hbuf'Bnd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hab0 : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64) (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hK : (SessionStructureOwn m.Block sretPtr .full { sd with receiverChains := tl ++ [newRc] } ∗
      ptsToUninit selfPtr 344 ∗ m.Heap pa4 sa4 ∗ R) ⊢ k []) :
    (ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
      ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 (tl.length + 2)) ∗
      ProtoChainOwn m.Block bufPtr' .full ch0 ∗
      ProtoChainSliceOwn m.Block (bufPtr' + 104#64) .full (tl ++ [newRc]) ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 2))) (104 * (cap' - (tl.length + 2))) ∗
      m.Block bufPtr' (104 * cap') ∗
      SessionReceiverFrame m.Block selfPtr sd ∗
      ptsToUninit (ab 0) 272 ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa4 sa4 ∗ R) ⊢
      recvChainBlk pl m ab
        (fun rv => |==> (midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab ∗ k rv))
        12 [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 (tl.length + 1)),
            .int .w64 bufPtr', .int .w64 (ab 0 + 272#64), .int .w64 (ab 0 + 56#64),
            .int .w64 (BitVec.ofNat 64 (tl.length + 2))] := by
  let finSd := { sd with receiverChains := tl ++ [newRc] }
  conv_lhs => dsimp only [ProtoChainOwn]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bufPtr'.toNat + 104 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Own m.Block bufPtr' .full ch0.senderRatchetKey ∗ _) ?_
  conv_lhs => arg 1; dsimp only [RustVecU8Own]
  simp only [↓reduceIte]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ptr1 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle1, hcap1_63, hne1, hbnd1⟩ => ?_
  have hab64 : (ab 0 + 64#64).toNat + 96 ≤ 2 ^ 64 := by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp; omega
  have hrel96 := reloc_protoChain_tail96 m.Block ch0 cap1 ptr1 (bufPtr' + 8#64) (ab 0 + 64#64) hab64
  refine Entails.trans (by dsimp only [ChainTail96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm :
      _ ⊢ ChainTail96At m.Block ch0 cap1 ptr1 (bufPtr' + 8#64) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono hrel96 Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail96 => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun htail96 => ?_
  have hsp272 : ptsToUninit (ab 0) 272 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
       ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
       ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16) := by
    rw [ptsToUninit_add (addr := ab 0) (m := 56) (n := 216) (by decide),
      ptsToUninit_add (addr := ab 0 + 56#64) (m := 104) (n := 112) (by decide),
      ptsToUninit_add (addr := ab 0 + 56#64 + 104#64) (m := 96) (n := 16) (by decide), split_uninit_6x16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  conv_lhs => rw [hsp272, split_96_to_6x128 (bufPtr' + 8#64) htail96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block; dsimp only [Val.encodeLE, Val.as128]
  have hjoin_buf := (split_96_to_6x128 (bufPtr' + 8#64) htail96).symm
  have hjoin_ab := (split_96_to_6x128 (ab 0 + 160#64) htail96).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin_buf hjoin_ab
  set ch0Bs := leBytes64 (BitVec.ofNat 64 cap1) ++ tail96
  have hch0Bs_len : ch0Bs.length = 104 := by simp [ch0Bs, htail96]
  have hjoin_ch0 : (ptsToU64 bufPtr' .full (BitVec.ofNat 64 cap1) ∗ ptsTo (bufPtr' + 8#64) .full tail96) =
      ptsTo bufPtr' .full ch0Bs := by
    dsimp only [ptsToU64, ch0Bs]
    simpa [AtomSep.Pure.leBytes64_length] using
      (ptsTo_append (addr := bufPtr') (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap1)) (bs2 := tail96) (by simp [htail96])).symm
  have hunp_rest := unpack_protoChainSlice_any m.Block (tl ++ [newRc]) (by simp; omega) (bufPtr' + 104#64)
  refine Entails.trans (by sep_perm : _ ⊢ ProtoChainSliceOwn m.Block (bufPtr' + 104#64) .full (tl ++ [newRc]) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono hunp_rest Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun restBs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hrest => ?_
  rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hrestLen, hrestPack⟩ => ?_
  simp only [List.length_append, List.length_singleton] at hrestLen hrestPack
  have hjoin_full : (ptsTo bufPtr' .full ch0Bs ∗ ptsTo (bufPtr' + 104#64) .full restBs) =
      ptsTo bufPtr' .full (ch0Bs ++ restBs) := by
    simpa [hch0Bs_len] using (ptsTo_append (addr := bufPtr') (dq := .full) (bs1 := ch0Bs) (bs2 := restBs) (by omega)).symm
  have hmv_len : (-104#64 : BitVec 64) + BitVec.ofNat 64 (tl.length + 2) * 104#64 =
      BitVec.ofNat 64 (104 * (tl.length + 1)) := by
    rw [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_mul,
      show (tl.length + 2) * 104 = 104 + 104 * (tl.length + 1) by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, show (-104#64 : BitVec 64) + BitVec.ofNat 64 104 = 0#64 by decide, BitVec.zero_add]
  have hmv_len_nat : (BitVec.ofNat 64 (104 * (tl.length + 1))).toNat = 104 * (tl.length + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let Frest := ptsTo (ab 0 + 160#64) .full tail96 ∗
    ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
    (ptsTo (ab 0 + 64#64) .full tail96 -∗ ChainTail96At m.Block ch0 cap1 ptr1 (ab 0 + 64#64)) ∗
    ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
    ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 (tl.length + 2)) ∗
    m.Block bufPtr' (104 * cap') ∗ SessionReceiverFrame m.Block selfPtr sd ∗
    ptsToUninit sretPtr 344 ∗ m.Heap pa4 sa4 ∗ R
  refine wpProgOps_call_ext_gpr1 (xs := [bufPtr', bufPtr' + 104#64, BitVec.ofNat 64 (104 * (tl.length + 1))])
    (F := Hrest ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 2))) (104 * (cap' - (tl.length + 2))) ∗ Frest)
    rfl (hCall_memmove pl m bufPtr' (ch0Bs ++ restBs) 0 104)
    (by dsimp [envGetList, envGet]; rw [← hmv_len]; rfl) rfl ?_ fun _r0 => ?_
  · dsimp only [gprRegs, memmoveInBufSpec, Frest]
    have hguard : bufPtr' = bufPtr' + 0#64 ∧ bufPtr' + 104#64 = bufPtr' + 104#64 ∧
        0 + (BitVec.ofNat 64 (104 * (tl.length + 1))).toNat ≤ (ch0Bs ++ restBs).length ∧
        104 + (BitVec.ofNat 64 (104 * (tl.length + 1))).toNat ≤ (ch0Bs ++ restBs).length ∧
        (BitVec.ofNat 64 (104 * (tl.length + 1))).toNat < 2 ^ 63 ∧
        bufPtr'.toNat + (ch0Bs ++ restBs).length ≤ 2 ^ 64 := by
      refine ⟨(BitVec.add_zero bufPtr').symm, rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp [List.length_append, hch0Bs_len, hrestLen, hmv_len_nat] <;> omega
    rw [pure_eq_emp hguard, emp_sepConj, ← hjoin_full, ← hjoin_ch0, ← hjoin_buf, ← hjoin_ab]; sep_perm
  dsimp only [gprRegs, memmoveInBufSpec]
  rw [hmv_len_nat, ← hrestLen]
  obtain ⟨rem104, hrem104, hws⟩ := writeSlice_erase_104 (tailBs := restBs) hch0Bs_len
  rw [hws, ptsTo_append (by omega), hrestLen]
  have hrem_uninit : (ptsTo (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) .full rem104 ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 2))) (104 * (cap' - (tl.length + 2)))) ⊢
      |==> ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) (104 * (cap' - (tl.length + 1))) := by
    have hu : ptsTo (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) .full rem104 ⊢
        |==> ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) 104 := by
      simpa [hrem104] using AtomSep.ptsTo_uninit_of_full (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) rem104
    refine Entails.trans (AtomSep.sepConj_mono hu Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    have hoff : (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) + 104#64 = bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 2)) := by
      rw [BitVec.add_assoc, show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add,
        show 104 * (tl.length + 1) + 104 = 104 * (tl.length + 2) by omega]
    rw [show 104 * (cap' - (tl.length + 1)) = 104 + 104 * (cap' - (tl.length + 2)) by omega, ptsToUninit_add (by omega), hoff]
    exact Entails.rfl
  prog_pure_n 9
  refine Entails.trans (by sep_cancel : _ ⊢
      (ptsTo (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 1))) .full rem104 ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (tl.length + 2))) (104 * (cap' - (tl.length + 2)))) ∗
      (ptsTo bufPtr' .full restBs ∗ Hrest) ∗ Frest) ?_
  refine Entails.trans (AtomSep.sepConj_mono hrem_uninit (AtomSep.sepConj_mono (hrestPack bufPtr' (by omega)) Entails.rfl)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_elim_store ?_)
  dsimp only [Frest]; prog_steps_block
  have hcap1_ne_m1 : (BitVec.ofNat 64 cap1 + 1#64 == 0#64) = false := by
    refine beq_false_of_ne fun h => ?_
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap1 < 2 ^ 64)] at htn; simp at htn; omega
  simp only [hcap1_ne_m1, Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (blk13_ok m ab sretPtr selfPtr ptr1 cap1 ch0 tail96 finSd pa4 sa4 R k
    htail96 hcap1_63 hle1 (fun _ => hne1) (fun _ => hbnd1) hab0 hsret344 hself344 hK)
  have hvec_pack := pack_vec_protoChain m.Block (selfPtr + 72#64) bufPtr' cap' (tl ++ [newRc])
    hvec72 (by simp; omega) (by omega) hcap'Lt hcap'63 hbuf'Ne hbuf'Align hbuf'Bnd
  simp only [List.length_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at hvec_pack
  sep_rw [hvec_pack, sessionStructureOwn_pack_recv m.Block selfPtr sd (tl ++ [newRc]) hself344]; sep_perm

private theorem blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr selfPtr bufPtr' pubBuf ckBuf : BitVec 64) (cap' : Nat)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (pa4 sa4 : Nat) (R : SepProp) (k : List Val → SepProp)
    (hvec72 : (selfPtr + 72#64).toNat + 24 ≤ 2 ^ 64)
    (hcap' : sd.receiverChains.length + 1 ≤ cap')
    (hcap'Lt : cap' < 2 ^ 63) (hcap'63 : 104 * cap' < 2 ^ 63)
    (hbuf'Ne : bufPtr' ≠ 0#64) (hbuf'Align : bufPtr'.toNat % 8 = 0)
    (hbuf'Bnd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hpub33 : theirEk.serialize.length = 33) (hpubNe : pubBuf ≠ 0#64)
    (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hck32 : (keyToBytes32 ck.key).length = 32) (hckNe : ckBuf ≠ 0#64)
    (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64)
    (hab0 : (ab 0).toNat + 272 ≤ 2 ^ 64)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64) (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hK :
      let newRc := ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))
      let finSd := { sd with receiverChains :=
        if 5 ≤ sd.receiverChains.length then sd.receiverChains.tail ++ [newRc]
        else sd.receiverChains ++ [newRc] }
      (SessionStructureOwn m.Block sretPtr .full finSd ∗ ptsToUninit selfPtr 344 ∗
        m.Heap pa4 sa4 ∗ R) ⊢ k []) :
    (ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
      ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ProtoChainSliceOwn m.Block bufPtr' .full sd.receiverChains ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length))
        (104 * (cap' - sd.receiverChains.length)) ∗
      m.Block bufPtr' (104 * cap') ∗
      SessionReceiverFrame m.Block selfPtr sd ∗
      ptsTo pubBuf .full theirEk.serialize ∗ m.Block pubBuf 33 ∗
      ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
      ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded (leBytes128 (32#128 <<< 64)) ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗
      ptsToUninit (ab 0) 272 ∗ ptsToUninit sretPtr 344 ∗
      m.Heap pa4 sa4 ∗ R) ⊢
      recvChainBlk pl m ab
        (fun rv => |==> (midAllocaRes arm64V4Arch.logic protoSessionWithRecvChain_l2.allocas ab ∗ k rv))
        7 [.int .w64 selfPtr, .int .w64 sretPtr,
           .int .w64 (BitVec.ofNat 64 sd.receiverChains.length),
           .int .w64 (BitVec.zeroExtend 64 ck.index),
           .int .w64 (ab 0 + 272#64), .int .w64 ckBuf,
           .int .w64 33#64, .int .w64 pubBuf] := by
  let newRc := ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))
  let finSd := { sd with receiverChains :=
    if 5 ≤ sd.receiverChains.length then sd.receiverChains.tail ++ [newRc]
    else sd.receiverChains ++ [newRc] }
  rw [split_uninit_104 bufPtr' sd.receiverChains.length cap' hcap' hbuf'Bnd]
  set slotPtr := bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length) with hslotPtr_def
  have hsp100 : ptsToUninit slotPtr 100 =
      (ptsToUninit slotPtr 8 ∗ ptsToUninit (slotPtr + 8#64) 8 ∗
       ptsToUninit (slotPtr + 16#64) 8 ∗ ptsToUninit (slotPtr + 24#64) 8 ∗
       ptsToUninit (slotPtr + 32#64) 16 ∗ ptsToUninit (slotPtr + 48#64) 16 ∗
       ptsToUninit (slotPtr + 64#64) 16 ∗ ptsToUninit (slotPtr + 80#64) 8 ∗
       ptsToUninit (slotPtr + 88#64) 8 ∗ ptsToUninit (slotPtr + 96#64) 4) := by
    rw [ptsToUninit_add (addr := slotPtr) (m := 8) (n := 92) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64) (m := 8) (n := 84) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64) (m := 8) (n := 76) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64) (m := 8) (n := 68) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64 + 8#64) (m := 16) (n := 52) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64) (m := 16) (n := 36) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64) (m := 8) (n := 12) (by decide),
      ptsToUninit_add (addr := slotPtr + 8#64 + 8#64 + 8#64 + 8#64 + 16#64 + 16#64 + 16#64 + 8#64) (m := 8) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp100]
  prog_enter
  prog_pure_n 4
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (slotPtr + 100#64) 4 ∗ _)
    (uninit_elim_load fun padCk hpadCk => ?_)
  prog_steps_block
  dsimp only [Val.encodeLE]
  have h32_40 : ptsTo (slotPtr + 32#64) .full (leBytes128 1#128) =
      (ptsToU64 (slotPtr + 32#64) .full 1#64 ∗ ptsToU64 (slotPtr + 40#64) .full 0#64) := by
    rw [show leBytes128 1#128 = leBytes64 1#64 ++ leBytes64 0#64 by decide +kernel, ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have h48_56 : ptsTo (slotPtr + 48#64) .full (leBytes128 147573952589676412928#128) =
      (ptsToU64 (slotPtr + 48#64) .full 0#64 ∗ ptsToU64 (slotPtr + 56#64) .full 8#64) := by
    rw [show leBytes128 147573952589676412928#128 = leBytes64 0#64 ++ leBytes64 8#64 by decide +kernel,
      ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have h64_72 : ptsTo (slotPtr + 64#64) .full (leBytes128 (32#128 <<< 64)) =
      (ptsToU64 (slotPtr + 64#64) .full 0#64 ∗ ptsToU64 (slotPtr + 72#64) .full 32#64) := by
    rw [show leBytes128 (32#128 <<< 64) = leBytes64 0#64 ++ leBytes64 32#64 by decide +kernel, ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  have hadd1_len : BitVec.ofNat 64 sd.receiverChains.length + 1#64 =
      BitVec.ofNat 64 (sd.receiverChains.length + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [h32_40, h48_56, h64_72, hadd1_len]
  have hpack_new := pack_newRc_chainOwn m.Block bufPtr' pubBuf ckBuf sd.receiverChains.length cap'
    theirEk ck padCk hcap' hbuf'Bnd hpub33 hpubNe hpubBnd hck32 hckNe hckBnd hpadCk
  dsimp only at hpack_new; rw [← hslotPtr_def] at hpack_new
  have hslice_app : (ProtoChainSliceOwn m.Block bufPtr' .full sd.receiverChains ∗
      ProtoChainOwn m.Block slotPtr .full newRc) ⊢
      ProtoChainSliceOwn m.Block bufPtr' .full (sd.receiverChains ++ [newRc]) := by
    rw [protoChainSliceOwn_append m.Block bufPtr' .full sd.receiverChains [newRc]]
    dsimp only [ProtoChainSliceOwn]; rw [← hslotPtr_def]; sep_perm
  sep_rw [hpack_new, hslice_app]
  have hslt5 : (BitVec.ofNat 64 sd.receiverChains.length).slt 5#64 = decide (sd.receiverChains.length < 5) :=
    bv64_slt_ofNat_iff (by omega) (by decide)
  by_cases hlt5 : sd.receiverChains.length < 5
  · have hge5 : ¬ (5 ≤ sd.receiverChains.length) := by omega
    simp only [hslt5, hlt5, decide_true, ↓reduceIte]
    refine Entails.trans ?_ (blk20_ok m ab sretPtr selfPtr finSd (m.Heap pa4 sa4 ∗ R) k hab0 hsret344 hself344
      (Entails.trans (by sep_perm) hK))
    have hfin_eq : finSd = { sd with receiverChains := sd.receiverChains ++ [newRc] } := by
      dsimp only [finSd]; simp only [hge5, ↓reduceIte]
    rw [hfin_eq]
    have hvec_pack := pack_vec_protoChain m.Block (selfPtr + 72#64) bufPtr' cap' (sd.receiverChains ++ [newRc])
      hvec72 (by simp; omega) (by omega) hcap'Lt hcap'63 hbuf'Ne hbuf'Align hbuf'Bnd
    simp only [List.length_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at hvec_pack
    sep_rw [hvec_pack, sessionStructureOwn_pack_recv m.Block selfPtr sd (sd.receiverChains ++ [newRc]) hself344]; sep_cancel
  · simp only [hslt5, hlt5, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    cases hrcs : sd.receiverChains with
    | nil => simp [hrcs] at hlt5
    | cons ch0 tl =>
      have hge5 : 5 ≤ tl.length + 1 := by simp [hrcs] at hlt5; omega
      have hfin_eq : finSd = { sd with receiverChains := tl ++ [newRc] } := by
        dsimp only [finSd]; simp only [hrcs, List.length_cons, hge5, ↓reduceIte, List.tail_cons]
      have h12 := blk12_ok m ab sretPtr selfPtr bufPtr' cap' sd ch0 tl newRc pa4 sa4 R k
        hvec72 (by simp [hrcs] at hcap'; omega) hcap'Lt hcap'63 hbuf'Ne hbuf'Align hbuf'Bnd hab0 hsret344 hself344
        (hfin_eq ▸ hK)
      simp only [List.length_cons, List.cons_append] at h12 ⊢
      refine Entails.trans ?_ h12
      dsimp only [ProtoChainSliceOwn]; sep_cancel

/-! ## 4. ProofLib V5 Proof of `SessionState::with_receiver_chain` -/

private theorem cst16_off1d0_eq_le128 :
    cst16_off1d0Atom.bytes = leBytes128 (32#128 <<< 64) := by
  decide +kernel

theorem session_state_with_receiver_chain_exact_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hgrow_cap : ∀ cap, sd.receiverChains.length = cap → 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hpn : sessionStateWithReceiverChainExactPhysNeed sd.receiverChains.length ≤ physNeed := by omega)
    (hsln : sessionStateWithReceiverChainExactSlotsNeed sd.receiverChains.length ≤ slotsNeed := by omega)
    (hsn : sessionStateWithReceiverChainStackNeed m ≤ stackNeed := by omega)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionWithReceiverChainAtom.id) ctx
      (sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
        dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hlog_align; have _ := hlog_bnd
  have hLink := recvChainLinked m hpl rt hcore hsess hdrop hrt hm hmemmove hsym_memmove hndef_memcpy
  have hStack : recvChainStackOf (recvChainMcs m) 11 ≤
      (sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
        dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed).stackNeed := by
    dsimp only [sessionStateWithReceiverChainExactSpec, recvChainStackOf, recvChainMcs,
      sessionStateWithReceiverChainStackNeed] at hsn ⊢
    simp only [↓reduceIte]; omega
  refine abiCallOk_of_wpProgCall_sret_first (sym := 11) (ccId := 0) (nArgs := 3) (tp := 0#64)
    hLink rfl hStack
    (fun sret xs => (sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed).pre (sret3Regs sret xs))
    (fun sret xs => (sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed).post (sret3Regs sret xs) {})
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sret xs hxs
  match xs, hxs with
  | [x0, x1, x2], _ =>
    dsimp only [sret3Regs, sessionStateWithReceiverChainExactSpec]
    have hctx_ro : ctx ⊢ ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded (leBytes128 (32#128 <<< 64)) ∗
        ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
      have hcst : ctx ⊢ ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded (leBytes128 (32#128 <<< 64)) := by
        rw [← cst16_off1d0_eq_le128]
        refine Entails.trans (Entails.trans hsess ?_)
          (Entails.trans (ro_alias_cst16_off1d0 hpl)
            (AtomSep.ObjLink.roDataAtomLoaded_realizes_bytes cst16_off1d0Atom pl (by decide +kernel)))
        dsimp only [ProtocolSessionCoreCtx]
        sep_cancel
      have hlg : ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
        refine Entails.trans hlog ?_
        dsimp only [MaxLogOffCtx]
        sep_cancel
      exact Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (AtomSep.sepConj_mono hcst hlg)
    refine Entails.trans (AtomSep.sepConj_mono hctx_ro Entails.rfl) ?_
    rw [AtomSep.sepConj_comm (ptsTo _ _ _ ∗ _), AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hsretAlign, hsret344, hpa, hsa⟩ => ?_
    subst sret; subst x0; subst x1; subst x2
    prog_inline; intro ab _
    conv_lhs => rw [show protoSessionWithRecvChain_l2.allocas = [{ size := 272, align := 16 }] from rfl,
      midAllocaRes_singleton]
    change _ ∗ (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272 ∗ emp) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hab0 => ?_)
    have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    conv_lhs => dsimp only [ChainKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun hckBnd => ?_)
    conv_lhs => rw [split_32_to_2x128 ckPtr dqCk hck32]
    prog_enter
    prog_steps_block
    prog_ext_call! (hCall_shim pl m) => _
    prog_steps_block
    have hpn' : mallocPhysCost 32 + 2 * mallocPhysCost 33 + chainGrowPhysNeed sd.receiverChains.length ≤ physAvail := by
      dsimp only [sessionStateWithReceiverChainExactPhysNeed] at hpn; omega
    have hsln' : mallocSlotsCost 32 + 2 * mallocSlotsCost 33 + chainGrowSlotsNeed sd.receiverChains.length ≤ slotsAvail := by
      dsimp only [sessionStateWithReceiverChainExactSlotsNeed] at hsln; omega
    prog_ext_call! (hCall_alloc pl m physAvail slotsAvail) => ckBuf
    · dsimp only [gprRegs]; rw [show (32#64).toNat = 32 from rfl]
      exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
    dsimp only [gprRegs]
    rw [show (32#64).toNat = 32 from rfl, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hckNe, _, _, hckBufBnd⟩ => ?_
    generalize hpa1_eq : physAvail - mallocPhysCost 32 = pa1
    generalize hsa1_eq : slotsAvail - mallocSlotsCost 32 = sa1
    prog_steps_block
    simp only [beq_false_of_ne hckNe, Bool.false_eq_true, ↓reduceIte]
    rw [ptsToUninit_add (addr := ckBuf) (m := 16) (n := 16) (by decide)]
    prog_enter
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as128]
    have hckJoin : (ptsTo ckBuf .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
        ptsTo (ckBuf + 16#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) =
        ptsTo ckBuf .full (keyToBytes32 ck.key) := (split_32_to_2x128 ckBuf .full hck32).symm
    have hckSrcJoin : (ptsTo ckPtr dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
        ptsTo (ckPtr + 16#64) dqCk (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16))) =
        ptsTo ckPtr dqCk (keyToBytes32 ck.key) := (split_32_to_2x128 ckPtr dqCk hck32).symm
    let staticF := ptsToUninit sretPtr 344 ∗
      ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded (leBytes128 (32#128 <<< 64)) ∗
      ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 ∗ ptsToUninit (ab 0) 272
    let ckF := ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗ ChainKeyAt ckPtr dqCk ck
    have hpa1 : mallocPhysCost 33 ≤ pa1 := by omega
    have hsa1 : mallocSlotsCost 33 ≤ sa1 := by omega
    refine wpProgOps_call_ext_gpr2 (xs := [theirEkPtr])
      (F := ckF ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ staticF)
      rfl (hCall_pubSer pl m theirEkPtr dqEk theirEk pa1 sa1) rfl rfl ?_ fun tmpBuf tmpLen => ?_
    · dsimp only [gprRegs, publicKeySerializeSpec, ckF, staticF, ChainKeyAt]
      rw [pure_eq_emp (P := theirEkPtr = theirEkPtr ∧ _) ⟨rfl, hpa1, hsa1⟩, pure_eq_emp hckBnd,
        ← hckJoin, ← hckSrcJoin]; sep_cancel
    dsimp only [gprRegs, publicKeySerializeSpec, BoxSliceRegsOwn]
    have hpub33 : theirEk.serialize.length = 33 := by simp [PublicKey.serialize]
    rw [hpub33]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜33 < 2 ^ 63 ∧ tmpBuf ≠ 0#64 ∧ tmpBuf.toNat + 33 ≤ 2 ^ 64 ∧ tmpLen = 33#64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨_, htmpNe, htmpBnd, htmpLen⟩ => ?_)
    subst htmpLen
    generalize hpa2_eq : pa1 - mallocPhysCost 33 = pa2
    generalize hsa2_eq : sa1 - mallocSlotsCost 33 = sa2
    prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    prog_ext_call! (hCall_shim pl m) => _
    prog_steps_block
    have hpa2 : mallocPhysCost 33 ≤ pa2 := by omega
    have hsa2 : mallocSlotsCost 33 ≤ sa2 := by omega
    refine wpProgOps_call_ext_gpr1 (xs := [33#64, 1#64])
      (F := PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsTo tmpBuf .full theirEk.serialize ∗ m.Block tmpBuf 33 ∗
        ckF ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ staticF)
      rfl (hCall_alloc pl m pa2 sa2) rfl rfl ?_ fun pubBuf => ?_
    · dsimp only [gprRegs, rdlAllocSpec]
      rw [show (33#64).toNat = 33 from rfl, show (1#64).toNat = 1 from rfl,
        pure_eq_emp (P := 1 ≤ 33 ∧ _) ⟨by decide, by decide, by decide, by decide, hpa2, hsa2⟩, emp_sepConj]
      sep_cancel
    dsimp only [gprRegs, rdlAllocSpec]
    rw [show (33#64).toNat = 33 from rfl, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hpubNe, _, _, hpubBufBnd⟩ => ?_
    generalize hpa3_eq : pa2 - mallocPhysCost 33 = pa3
    generalize hsa3_eq : sa2 - mallocSlotsCost 33 = sa3
    prog_steps_block
    simp only [beq_false_of_ne hpubNe, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    let pubCkF := ptsTo pubBuf .full theirEk.serialize ∗ m.Block pubBuf 33 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗ ckF
    refine wpProgOps_call_ext_gpr1 (xs := [pubBuf, tmpBuf, 33#64])
      (F := m.Block pubBuf 33 ∗ m.Heap pa3 sa3 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        m.Block tmpBuf 33 ∗ ckF ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ staticF)
      rfl (hCall_memcpy pl m .full theirEk.serialize) rfl rfl ?_ fun _r0 => ?_
    · dsimp only [gprRegs, memcpyUninitSpec]
      rw [show (33#64).toNat = 33 from rfl,
        pure_eq_emp (P := theirEk.serialize.length = 33 ∧ _) ⟨hpub33, hpubBufBnd, htmpBnd⟩, emp_sepConj]
      sep_cancel
    dsimp only [gprRegs, memcpyUninitSpec]
    prog_steps_block
    have htmpUninit : ptsTo tmpBuf .full theirEk.serialize ⊢ |==> ptsToUninit tmpBuf 33 := by
      simpa [hpub33] using AtomSep.ptsTo_uninit_of_full tmpBuf theirEk.serialize
    refine wpProgOps_call_ext_gpr0_bupd (xs := [tmpBuf, 33#64, 1#64])
      (F := pubCkF ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ staticF)
      rfl (hCall_dealloc pl m tmpBuf 33 pa3 sa3) rfl rfl ?_ ?_
    · dsimp only [gprRegs, freeBlockNoRefundSpec, pubCkF]
      rw [pure_eq_emp (P := tmpBuf = tmpBuf ∧ _) ⟨rfl, htmpNe⟩, emp_sepConj]
      refine Entails.trans (by sep_cancel : _ ⊢ ptsTo tmpBuf .full theirEk.serialize ∗
          (m.Block tmpBuf 33 ∗ m.Heap pa3 sa3 ∗ ptsTo pubBuf .full theirEk.serialize ∗ m.Block pubBuf 33 ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ckF ∗ SessionStructureOwn m.Block selfPtr .full sd ∗ staticF)) ?_
      exact Entails.trans (AtomSep.sepConj_mono htmpUninit Entails.rfl)
        (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))
    dsimp only [gprRegs, freeBlockNoRefundSpec]
    refine Entails.trans (by sep_perm : _ ⊢ SessionStructureOwn m.Block selfPtr .full sd ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono (sessionStructureOwn_unpack_recv m.Block selfPtr sd) Entails.rfl) ?_
    rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun hself344 => ?_
    conv_lhs => dsimp only [VecProtoChainOwn]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hvec72, hleCap, hcapLt, hcap63, hbufNe, hbufAlign, hbufBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    prog_steps_block
    let newRc := ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))
    let finSd := { sd with receiverChains :=
      if 5 ≤ sd.receiverChains.length then sd.receiverChains.tail ++ [newRc]
      else sd.receiverChains ++ [newRc] }
    let kPost : List Val → SepProp := fun rv =>
      matchGprList 0 rv fun _ =>
        ∃ₛ pa, ∃ₛ sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureOwn m.Block sretPtr .full finSd ∗ ptsToUninit selfPtr 344 ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck ∗ m.Heap pa sa
    have hK_mk : ∀ (pa4 sa4 : Nat),
        physAvail - physNeed ≤ pa4 → slotsAvail - slotsNeed ≤ sa4 →
        (SessionStructureOwn m.Block sretPtr .full finSd ∗ ptsToUninit selfPtr 344 ∗
          m.Heap pa4 sa4 ∗ (PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck)) ⊢
        kPost [] := by
      intro pa4 sa4 hpa4 hsa4; dsimp only [kPost, matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ pa4); refine Entails.trans ?_ (sepExists_intro _ sa4)
      rw [pure_eq_emp ⟨hpa4, hsa4⟩, emp_sepConj]; sep_perm
    have hmax_p1 : mallocPhysCost 416 ≤ chainGrowPhysNeed sd.receiverChains.length := Nat.le_max_left _ _
    have hmax_p2 : reallocPhysCost (104 * rawVecGrowOneCap sd.receiverChains.length) ≤
        chainGrowPhysNeed sd.receiverChains.length := Nat.le_max_right _ _
    have hmax_s1 : mallocSlotsCost 416 ≤ chainGrowSlotsNeed sd.receiverChains.length := Nat.le_max_left _ _
    have hmax_s2 : reallocSlotsCost (104 * rawVecGrowOneCap sd.receiverChains.length) ≤
        chainGrowSlotsNeed sd.receiverChains.length := Nat.le_max_right _ _
    by_cases heq : sd.receiverChains.length = cap
    · have hbv_eq : (BitVec.ofNat 64 sd.receiverChains.length == BitVec.ofNat 64 cap) = true := by
        rw [heq]; exact beq_self_eq_true _
      simp only [hbv_eq, ↓reduceIte]
      by_cases hcap0 : cap = 0
      · subst hcap0; simp only [↓reduceIte]
        have hlen0 : sd.receiverChains.length = 0 := heq
        have hnil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hlen0
        have hgp : mallocPhysCost 416 ≤ pa3 := by omega
        have hgs : mallocSlotsCost 416 ≤ sa3 := by omega
        prog_enter; prog_steps_block
        refine wpProgOps_call_ext_gpr0 (xs := [selfPtr + 72#64])
          (F := ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
            SessionReceiverFrame m.Block selfPtr sd ∗ pubCkF ∗ staticF)
          rfl (hCall_growFresh pl m (selfPtr + 72#64) bufPtr pa3 sa3) rfl rfl ?_ ?_
        · dsimp only [gprRegs, rawVecGrowOneFreshSpec]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
          rw [pure_eq_emp (P := True ∧ _) ⟨trivial, by omega, by decide, hgp, hgs⟩, emp_sepConj]; sep_cancel
        dsimp only [gprRegs, rawVecGrowOneFreshSpec]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
        rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, hnewAlign16, _, hnewBnd⟩ => ?_
        dsimp only [wpOps]; refine step_br ?_; dsimp only [envGetList, envGet]
        have hpa4 : physAvail - physNeed ≤ pa3 - mallocPhysCost 416 := by
          dsimp only [sessionStateWithReceiverChainExactPhysNeed] at hpn; omega
        have hsa4 : slotsAvail - slotsNeed ≤ sa3 - mallocSlotsCost 416 := by
          dsimp only [sessionStateWithReceiverChainExactSlotsNeed] at hsln; omega
        have h7 := blk7_ok m ab sretPtr selfPtr newPtr pubBuf ckBuf 4 sd theirEk ck
          (pa3 - mallocPhysCost 416) (sa3 - mallocSlotsCost 416)
          (PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck) kPost
          hvec72 (by omega) (by decide) (by decide) hnewNe (by omega) hnewBnd
          hpub33 hpubNe hpubBufBnd hck32 hckNe hckBufBnd hab0 hsret344 hself344 (hK_mk _ _ hpa4 hsa4)
        refine Entails.trans ?_ h7
        rw [hnil]; dsimp only [ProtoChainSliceOwn, pubCkF, ckF, staticF]
        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]; sep_perm
      · simp only [hcap0, ↓reduceIte]
        have hunp := unpack_protoChainSlice_any m.Block sd.receiverChains (by omega) bufPtr
        refine Entails.trans (by sep_perm : _ ⊢ ProtoChainSliceOwn m.Block bufPtr .full sd.receiverChains ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono hunp Entails.rfl) ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun oldBs => ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hold => ?_
        rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨holdLen, holdPack⟩ => ?_
        have hmax_req : 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ := hgrow_cap cap heq
        have hgp : reallocPhysCost (104 * rawVecGrowOneCap cap) ≤ pa3 := by rw [← heq]; omega
        have hgs : reallocSlotsCost (104 * rawVecGrowOneCap cap) ≤ sa3 := by rw [← heq]; omega
        prog_enter; prog_steps_block
        refine wpProgOps_call_ext_gpr0 (xs := [selfPtr + 72#64])
          (F := Hold ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
            SessionReceiverFrame m.Block selfPtr sd ∗ pubCkF ∗ staticF)
          rfl (hCall_growGrow pl m (selfPtr + 72#64) bufPtr cap oldBs pa3 sa3) rfl rfl ?_ ?_
        · dsimp only [gprRegs, rawVecGrowOneGrowSpec]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, holdLen, heq, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero]
          rw [pure_eq_emp (P := True ∧ _)
            ⟨trivial, by omega, by omega, hbufNe, by omega, hmax_req, hgp, hgs⟩, emp_sepConj]; sep_perm
        dsimp only [gprRegs, rawVecGrowOneGrowSpec]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
        rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, hnewAlign16, _, hnewBnd⟩ => ?_
        dsimp only [wpOps]; refine step_br ?_; dsimp only [envGetList, envGet]
        have hnewCap_ge : sd.receiverChains.length + 1 ≤ rawVecGrowOneCap cap := by
          have : 2 * cap ≤ rawVecGrowOneCap cap := Nat.le_max_left _ _; omega
        have hnewCap_63 : 104 * rawVecGrowOneCap cap < 2 ^ 63 := by
          have : MAX_MALLOC_REQ < 2 ^ 63 := by decide
          omega
        have hpa4 : physAvail - physNeed ≤
            pa3 - reallocPhysCost (104 * rawVecGrowOneCap cap) +
              VerifiedLibraries.Mallocng.Pure.freePhysRefund (104 * cap) := by
          dsimp only [sessionStateWithReceiverChainExactPhysNeed] at hpn; rw [← heq]; omega
        have hsa4 : slotsAvail - slotsNeed ≤ sa3 - reallocSlotsCost (104 * rawVecGrowOneCap cap) := by
          dsimp only [sessionStateWithReceiverChainExactSlotsNeed] at hsln; rw [← heq]; omega
        have h7 := blk7_ok m ab sretPtr selfPtr newPtr pubBuf ckBuf (rawVecGrowOneCap cap) sd theirEk ck
          _ _ (PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck) kPost
          hvec72 hnewCap_ge (by omega) hnewCap_63 hnewNe (by omega) hnewBnd
          hpub33 hpubNe hpubBufBnd hck32 hckNe hckBufBnd hab0 hsret344 hself344 (hK_mk _ _ hpa4 hsa4)
        refine Entails.trans ?_ h7
        have hrepack := holdPack newPtr (by omega)
        dsimp only [pubCkF, ckF, staticF]
        rw [holdLen, show 104 * rawVecGrowOneCap cap - 104 * sd.receiverChains.length =
          104 * (rawVecGrowOneCap cap - sd.receiverChains.length) by omega]
        sep_rw [hrepack]; sep_perm
    · have hbv_ne : (BitVec.ofNat 64 sd.receiverChains.length == BitVec.ofNat 64 cap) = false :=
        bv64_ofNat_beq_false (by omega) (by omega) heq
      have hcap0 : cap ≠ 0 := by omega
      simp only [hbv_ne, hcap0, Bool.false_eq_true, ↓reduceIte]
      have h7 := blk7_ok m ab sretPtr selfPtr bufPtr pubBuf ckBuf cap sd theirEk ck
        pa3 sa3 (PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck) kPost
        hvec72 (by omega) hcapLt hcap63 hbufNe hbufAlign hbufBnd
        hpub33 hpubNe hpubBufBnd hck32 hckNe hckBufBnd hab0 hsret344 hself344
        (hK_mk pa3 sa3
          (by dsimp only [sessionStateWithReceiverChainExactPhysNeed] at hpn; omega)
          (by dsimp only [sessionStateWithReceiverChainExactSlotsNeed] at hsln; omega))
      exact Entails.trans (by dsimp only [pubCkF, ckF, staticF]; sep_perm) h7

theorem session_state_with_receiver_chain_exact_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hgrow_cap : ∀ cap, sd.receiverChains.length = cap → 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hpn : sessionStateWithReceiverChainExactPhysNeed sd.receiverChains.length ≤ physNeed := by omega)
    (hsln : sessionStateWithReceiverChainExactSlotsNeed sd.receiverChains.length ≤ slotsNeed := by omega)
    (hsn : sessionStateWithReceiverChainStackNeed m ≤ stackNeed := by omega)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
      (sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
        dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateWithReceiverChainSym =
      pl.atomAddr sessionWithReceiverChainAtom.id from hpl.sym_10]
  exact session_state_with_receiver_chain_exact_atom_ok m
    sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck
    physAvail slotsAvail physNeed slotsNeed stackNeed hgrow_cap
    hpl rt hcore hsess hdrop hrt hm hlog hmemmove
    hpn hsln hsn hsym_memmove hndef_memcpy hlog_align hlog_bnd

theorem session_state_with_receiver_chain_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hlen5 : sd.receiverChains.length ≤ 5)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hpn : sessionStateWithReceiverChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithReceiverChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithReceiverChainStackNeed m ≤ stackNeed := by omega)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr sessionWithReceiverChainAtom.id) ctx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
        dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rcases chainGrow_le_max5_of_le5 hlen5 with ⟨hpg, hsg, hmax_req⟩
  have hexact := session_state_with_receiver_chain_exact_atom_ok m
    sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck
    physAvail slotsAvail physNeed slotsNeed stackNeed (fun cap hcap => hcap ▸ hmax_req)
    hpl rt hcore hsess hdrop hrt hm hlog hmemmove
    (by dsimp only [sessionStateWithReceiverChainExactPhysNeed];
        dsimp only [sessionStateWithReceiverChainPhysNeed] at hpn; omega)
    (by dsimp only [sessionStateWithReceiverChainExactSlotsNeed];
        dsimp only [sessionStateWithReceiverChainSlotsNeed] at hsln; omega)
    hsn hsym_memmove hndef_memcpy hlog_align hlog_bnd
  intro rb reqStack hsp hstack_ge
  have hrun := hexact rb reqStack hsp hstack_ge
  dsimp only [sessionStateWithReceiverChainSpec, sessionStateWithReceiverChainExactSpec] at hrun ⊢
  rwa [recvChains_exact_eq_drop_of_le5 sd.receiverChains _ hlen5] at hrun

theorem session_state_with_receiver_chain_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hlen5 : sd.receiverChains.length ≤ 5)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hmemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl)
    (hpn : sessionStateWithReceiverChainPhysNeed ≤ physNeed := by omega)
    (hsln : sessionStateWithReceiverChainSlotsNeed ≤ slotsNeed := by omega)
    (hsn : sessionStateWithReceiverChainStackNeed m ≤ stackNeed := by omega)
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by decide)
    (hndef_memcpy : pl.undefWeak "memcpy" = false := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
        dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr sessionStateWithReceiverChainSym =
      pl.atomAddr sessionWithReceiverChainAtom.id from hpl.sym_10]
  exact session_state_with_receiver_chain_atom_ok m
    sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck
    physAvail slotsAvail physNeed slotsNeed stackNeed hlen5
    hpl rt hcore hsess hdrop hrt hm hlog hmemmove
    hpn hsln hsn hsym_memmove hndef_memcpy hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.SessionBuild6
