/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import GeneratedLean.ProtocolAtoms

/-!
# `ratchet::initialize_bob_session` Post-`SPQR` Session Construction (`Protocol.Pqxdh4b`)

Proves the separation-logic packing helpers and the post-`spqr::initial_state` `Ok` continuation
(`+0x16c .. +0x254`: inlined `SessionState::new` + `SessionState::with_sender_chain` + shared
epilogue) for `P123` `libsignal_protocol::ratchet::initialize_bob_session` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_zero emp_sepConj sepConj_assoc
  sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey KeyPair IdentityKey ChainKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCtx ProtocolRatchetPqxdhCtx ro_alias_cst16_off480
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own PublicKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn VecProtoChainOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SpqrRawParamsOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit
  reaches_forget_ptsTo reaches_strip_alloc_pure
  SimdCsEq simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (SessionStructureResultOwn)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom leBytes128_pair_of_len32 simdCsEq_trans_csp reaches_split_uninit
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  BobSavedRegs reaches_merge_uninit' init_bob_epilogue_ok
)
open LibsignalBinary.Generated.Protocol (
  cst16_off480Atom cst16_off480AtomId cst16_off490Atom cst16_off490AtomId
)

/-! ## 1. Pure & Separation-Logic Packing Helpers -/

theorem ro16_ptsTo_extract (a : Carbon.ObjLink.ObjDataAtom) (pl : LinkPlacement)
    (hblen : a.bytes.length = a.size := by decide)
    (hrel : a.relocs = [] := by rfl) :
    RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded a.bytes :=
  Carbon.roDataAtomLoaded_noRelocs (atom := a) (pl := pl) hrel hblen

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hw : word128OfBytesLE (leBytes64 lo ++ leBytes64 hi) 0 = hi ++ lo := by simp
  rw [← hw, Carbon.Pure.leBytes128_word128OfBytesLE (by simp), List.take_of_length_le (by simp)]
  rfl

theorem csinv_maxJump_eq (selfSess : Bool) :
    BitVec.truncate 32
      (if (Carbon.subPState
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (if selfSess then 1#8 else 0#8)))
            (BitVec.truncate 32 0#64)).z then
        BitVec.zeroExtend 64 (BitVec.truncate 32 25000#64)
       else
        ~~~0#64) =
      (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

private theorem box33_to_vecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = 33)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + 33 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 33#64 ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full 33#64 ∗
     ptsTo bufPtr .full bs ∗
     block bufPtr 33) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ 33)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, show ¬(33 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl 33, by decide, hne, hbnd⟩, emp_sepConj]
  sep_perm

theorem forget_spqr_params {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p authPtr : BitVec 64) (pqrKey : List (BitVec 8))
    (maxJump : BitVec 32) {post : BitVec 64 → SepProp}
    (hpqr32 : pqrKey.length = 32)
    (hperm : P ⊢ SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 1#32 ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 40 ∗ ptsToUninit authPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad4 => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hpad4, _, _, _⟩ => ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x10#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x14#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x18#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x20#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 0x24#64) 4 (by sep_frame; exact Entails.rfl) hpad4 ?_
  refine reaches_forget_ptsTo authPtr 32 (by sep_frame; exact Entails.rfl) hpqr32 ?_
  refine reaches_merge_uninit' p 8 8 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 16 4 20 rfl
    (by rw [show p + BitVec.ofNat 64 16 = p + 0x10#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 20 4 24 rfl
    (by rw [show p + BitVec.ofNat 64 20 = p + 0x14#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 24 4 28 rfl
    (by rw [show p + BitVec.ofNat 64 24 = p + 0x18#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 28 4 32 rfl
    (by rw [show p + BitVec.ofNat 64 28 = p + 0x1c#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 32 4 36 rfl
    (by rw [show p + BitVec.ofNat 64 32 = p + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' p 36 4 40 rfl
    (by rw [show p + BitVec.ofNat 64 36 = p + 0x24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ hk
  sep_perm

set_option maxHeartbeats 400000 in
private theorem pack_sd0_sessionStructure
    (block : BitVec 64 → Nat → SepProp)
    (base oikBuf tikBuf rkBuf ekBuf pqBuf : BitVec 64)
    (pqCap : Nat) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (theirEk : PublicKey) (pqState scTail ppkTail pkbTail : List (BitVec 8))
    (hbase344 : base.toNat + 344 ≤ 2 ^ 64)
    (hoik33 : ourIk.serialize.length = 33) (hoikNe : oikBuf ≠ 0#64) (hoikBnd : oikBuf.toNat + 33 ≤ 2 ^ 64)
    (htik33 : theirIk.serialize.length = 33) (htikNe : tikBuf ≠ 0#64) (htikBnd : tikBuf.toNat + 33 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hrkNe : rkBuf ≠ 0#64) (hrkBnd : rkBuf.toNat + 32 ≤ 2 ^ 64)
    (hek33 : theirEk.serialize.length = 33) (hekNe : ekBuf ≠ 0#64) (hekBnd : ekBuf.toNat + 33 ≤ 2 ^ 64)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hscTail : scTail.length = 96) (hppkTail : ppkTail.length = 40) (hpkbTail : pkbTail.length = 24) :
    (ptsTo base .full (leBytes64 33#64 ++ leBytes64 oikBuf) ∗
      ptsTo (base + 0x10#64) .full (leBytes64 33#64 ++ leBytes64 33#64) ∗
      ptsTo (base + 0x20#64) .full (leBytes64 tikBuf ++ leBytes64 33#64) ∗
      ptsTo (base + 0x30#64) .full (leBytes64 32#64 ++ leBytes64 rkBuf) ∗
      ptsTo (base + 0x40#64) .full (leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0)) ∗
      ptsTo (base + 0x50#64) .full (leBytes64 8#64 ++ leBytes64 0#64) ∗
      ptsTo (base + 0x60#64) .full (leBytes64 33#64 ++ leBytes64 ekBuf) ∗
      ptsTo (base + 0x70#64) .full (leBytes64 33#64) ∗
      ptsTo (base + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsTo (base + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 pqState.length) ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + 0x98#64) .full scTail ∗
      ptsTo (base + 0xf8#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + 0x100#64) .full ppkTail ∗
      ptsTo (base + 0x128#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (base + 0x130#64) .full pkbTail ∗
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) ∗
      ptsTo oikBuf .full ourIk.serialize ∗ block oikBuf 33 ∗
      ptsTo tikBuf .full theirIk.serialize ∗ block tikBuf 33 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32 ∗
      ptsTo ekBuf .full theirEk.serialize ∗ block ekBuf 33 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqState ∗
         (ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
          block pqBuf pqCap))) ⊢
    SessionStructureOwn block base .full
      (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hcst480 : leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) =
      leBytes64 32#64 ++ leBytes64 0#64 := by decide
  have hcst490 : leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  have hsplit64 : ∀ (p : BitVec 64) (a b : BitVec 64),
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
        (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
    fun p a b => ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  have hsplit490 :
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
        (ptsToU32 (base + 0x148#64) .full 4#32 ∗
         ptsToU32 (base + 0x14c#64) .full 0#32 ∗
         ptsToU32 (base + 0x150#64) .full 0#32 ∗
         ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [hcst490,
        ptsTo_append (addr := base + 0x148#64) (by simp),
        show (leBytes32 4#32).length = 4 by simp,
        ptsTo_append (addr := (base + 0x148#64) + 4#64) (by simp),
        show (leBytes32 0#32).length = 4 by simp,
        ptsTo_append (addr := ((base + 0x148#64) + 4#64) + 4#64) (by simp),
        show (leBytes32 0#32).length = 4 by simp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hcst480, leBytes128_append64 pqBuf (BitVec.ofNat 64 pqCap), hsplit490,
      hsplit64 base, hsplit64 (base + 0x10#64), hsplit64 (base + 0x20#64),
      hsplit64 (base + 0x30#64), hsplit64 (base + 0x40#64), hsplit64 (base + 0x50#64),
      hsplit64 (base + 0x60#64), hsplit64 (base + 0x78#64), hsplit64 (base + 0x88#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik_vec := box33_to_vecU8 (block := block) (hdrPtr := base) (bufPtr := oikBuf)
    (bs := ourIk.serialize) (by omega) hoik33 hoikNe hoikBnd
  have htik_vec := box33_to_vecU8 (block := block) (hdrPtr := base + 0x18#64) (bufPtr := tikBuf)
    (bs := theirIk.serialize) (by bv_omega) htik33 htikNe htikBnd
  have hek_vec := box33_to_vecU8 (block := block) (hdrPtr := base + 0x60#64) (bufPtr := ekBuf)
    (bs := theirEk.serialize) (by bv_omega) hek33 hekNe hekBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik_vec htik_vec hek_vec
  have hrk_vec : (ptsToU64 (base + 0x30#64) .full 32#64 ∗
      ptsToU64 (base + 0x38#64) .full rkBuf ∗
      ptsToU64 (base + 0x40#64) .full 32#64 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32) ⊢
      RustVecU8Own block (base + 0x30#64) .full rk := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 32)
    refine Entails.trans ?_ (sepExists_intro _ rkBuf)
    simp only [hrk32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 32, by decide, hrkNe, hrkBnd⟩, emp_sepConj]
    sep_perm
  have hrch_vec : (ptsToU64 (base + 0x48#64) .full 0#64 ∗
      ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢
      VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩,
      emp_sepConj]
    sep_perm
  have hpq_vec : (ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (base + 0x80#64) .full pqBuf ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqState ∗
         (ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
          block pqBuf pqCap))) ⊢
      RustVecU8Own block (base + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]
    sep_perm
  have hsc_none : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x98#64) .full scTail) ⊢
      OptProtoChainOwn block (base + 0x90#64) .full none := by
    dsimp only [OptProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ scTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm
  have hppk_none : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none := by
    dsimp only [OptPendingPreKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ ppkTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm
  have hpkb_none : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none := by
    dsimp only [OptPendingKyberOwn]
    refine Entails.trans ?_ (sepExists_intro _ pkbTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm
  dsimp only [SessionStructureOwn, protoSessionNew, ptsToU64]
  have hv4 : (4#8 : BitVec 8).zeroExtend 32 = 4#32 := rfl
  rw [hv4, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik_vec]; sep_rw [htik_vec]; sep_rw [hrk_vec]; sep_rw [hrch_vec]
  sep_rw [hek_vec]; sep_rw [hpq_vec]; sep_rw [hsc_none]; sep_rw [hppk_none]; sep_rw [hpkb_none]
  sep_cancel

/-! ## 2. `Ok` Path Continuation (`+0x16c .. +0x254`: Inlined `SessionState::new` + `with_sender_chain`) -/

set_option maxHeartbeats 400000 in
/-- Post-`SPQR` `Ok` continuation (`+0x16c .. +0x254`) of `initialize_bob_session`:
constructs `SessionStructureOwn` (`protoSessionNew 4#8 ...`), invokes
`SessionState::with_sender_chain`, reclaims the `768`-byte stack frame, and returns via
`init_bob_epilogue_ok`. -/
theorem init_bob_ok_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r16c : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ourRatchetKpPtr : BitVec 64) (dqP dqRkp : Dfrac)
    (ourIk theirIk : IdentityKey) (theirEk : PublicKey)
    (rk pqrKey pqState : List (BitVec 8)) (ck : ChainKey)
    (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed pa2 sa2 subStack : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 768 ≤ rb0.sp.toNat)
    (hsn_tail : sessionStateWithSenderChainStackNeed m ≤ subStack)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32)
    (hpa2 : sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed ≤ pa2)
    (hsa2 : sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed ≤ sa2)
    (hpa_out : physAvail - physNeed ≤
      pa2 - sessionStateNewPhysNeed - sessionStateWithSenderChainPhysNeed)
    (hsa_out : slotsAvail - slotsNeed ≤
      sa2 - sessionStateNewSlotsNeed - sessionStateWithSenderChainSlotsNeed)
    (hpre : P ⊢ ctx ∗ regsOwn r16c ∗ StackBelow (rb0.sp - 768#64) subStack ∗
      ptsToU64 (rb0.sp - 768#64) .full 0#64 ∗
      RustVecU8Own m.Block ((rb0.sp - 768#64) + 8#64) .full pqState ∗
      ptsToUninit ((rb0.sp - 768#64) + 32#64) 80 ∗
      ptsTo ((rb0.sp - 768#64) + 0x70#64) .full rk ∗
      ChainKeyAt ((rb0.sp - 768#64) + 0x90#64) .full ck ∗
      ptsToUninit ((rb0.sp - 768#64) + 180#64) 12 ∗
      SpqrRawParamsOwn ((rb0.sp - 768#64) + 0x118#64) ((rb0.sp - 768#64) + 0xc0#64)
        .full .full pqrKey (if selfSess then 0xffffffff#32 else 25000#32)
        2000#32 1#32 1#32 1#32 ∗
      ptsToUninit ((rb0.sp - 768#64) + 224#64) 56 ∗
      ptsToUninit ((rb0.sp - 768#64) + 320#64) 352 ∗
      BobSavedRegs (rb0.sp - 768#64) rb0 ∗
      ptsToUninit sretPtr 344 ∗
      IdentityKeyAt paramsPtr dqP ourIk ∗
      IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
      PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
      KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
      m.Heap pa2 sa2 ∗ R)
    (hr_sp : r16c.sp = rb0.sp - 768#64)
    (hr19 : r16c.x19 = sretPtr)
    (hr20 : r16c.x20 = ourRatchetKpPtr)
    (hr21 : r16c.x21 = paramsPtr)
    (hr23 : r16c.x23 = rb0.sp - 768#64)
    (hr27 : r16c.x27 = (rb0.sp - 768#64) + 0x118#64)
    (hsimd0 : SimdCsEq rb0 r16c) :
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk pqState
    let newSc : DefsLayout.ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + 0x16c#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (768 + subStack) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureResultOwn m.Block sretPtr .full (.ok { sd0 with senderChain := some newSc }) ∗
          IdentityKeyAt paramsPtr dqP ourIk ∗
          IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
          m.Heap pa sa ∗ R)) := by
  dsimp only
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcst480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off480 hpl) (ro16_ptsTo_extract cst16_off480Atom pl)))
  have hcst490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes :=
    Entails.trans hrat (Entails.trans (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
      (ro16_ptsTo_extract cst16_off490Atom pl))
  have hv180 := hpl.no_veneers initializeBobSessionAtom.id 0x180
  have hv190 := hpl.no_veneers initializeBobSessionAtom.id 0x190
  have hv19c := hpl.no_veneers initializeBobSessionAtom.id 0x19c
  have hv1a8 := hpl.no_veneers initializeBobSessionAtom.id 0x1a8
  have hv1c0 := hpl.no_veneers initializeBobSessionAtom.id 0x1c0
  have hv234 := hpl.no_veneers initializeBobSessionAtom.id 0x234
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hsp_lt := rb0.sp.isLt
  have hsn_ser : 32 + m.mallocStackNeed ≤ subStack := by
    dsimp only [sessionStateWithSenderChainStackNeed] at hsn_tail
    simp only [Nat.max_eq_max] at hsn_tail; omega
  dsimp only [sessionStateNewPhysNeed, sessionStateNewSlotsNeed]
    at hpa2 hsa2 hpa_out hsa_out
  dsimp only [RustVecU8Own, IdentityKeyAt]
  sym_open_inv as ⟨pqCap, pqBuf, hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩
  have hpq_hdr16 :
      (ptsToU64 ((rb0.sp - 768#64) + 8#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (((rb0.sp - 768#64) + 8#64) + 8#64) .full pqBuf) =
      ptsTo ((rb0.sp - 768#64) + 8#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) :=
    (ptsTo_append (addr := (rb0.sp - 768#64) + 8#64) (dq := .full)
      (bs1 := leBytes64 _) (bs2 := leBytes64 _) (by simp)).symm
  sep_rw [Entails.of_eq hpq_hdr16]
  have hr_eq : r16c =
      { r16c with sp := rb0.sp - 768#64, x19 := sretPtr, x20 := ourRatchetKpPtr,
                  x21 := paramsPtr, x23 := rb0.sp - 768#64,
                  x27 := (rb0.sp - 768#64) + 0x118#64 } := by
    cases r16c; subst hr_sp hr19 hr20 hr21 hr23 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x174
  refine reaches_forget_ptsTo (rb0.sp - 768#64) 8
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 8#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 8#64) + 16#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 8 16 24 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 24 8 32 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 24 =
          ((rb0.sp - 768#64) + 8#64) + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x180
  -- 1. `ourIk.serialize`
  have hp1 : mallocPhysCost 33 ≤ pa2 ∧ mallocSlotsCost 33 ≤ sa2 := ⟨by omega, by omega⟩
  sym_call (public_key_serialize_sym_ok m paramsPtr dqP ourIk.publicKey pa2 sa2 hpl rt hcore hrt hm)
  have hsimd1 := simdCsEq_trans_csp hsimd0 ‹CalleeSavedPreserved _ _›
  let pa3 := pa2 - mallocPhysCost 33; let sa3 := sa2 - mallocSlotsCost 33
  have hoik33 : ourIk.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, ourIk.publicKey.bytes.toList_length]
  dsimp only [BoxSliceRegsOwn]; simp only [hoik33, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hoikNe, hoikBnd, hoikLenReg⟩
  let oikBuf := rb_ret.x0
  sym_steps to 0x190
  -- 2. `theirIk.serialize`
  have hp2 : mallocPhysCost 33 ≤ pa3 ∧ mallocSlotsCost 33 ≤ sa3 := ⟨by omega, by omega⟩
  sym_call (public_key_serialize_sym_ok m (paramsPtr + 0x80#64) dqP theirIk.publicKey pa3 sa3
    hpl rt hcore hrt hm)
  have hsimd2 := simdCsEq_trans_csp hsimd1 ‹CalleeSavedPreserved _ _›
  let pa4 := pa3 - mallocPhysCost 33; let sa4 := sa3 - mallocSlotsCost 33
  have htik33 : theirIk.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, theirIk.publicKey.bytes.toList_length]
  dsimp only [BoxSliceRegsOwn]; simp only [htik33, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, htikNe, htikBnd, htikLenReg⟩
  let tikBuf := rb_ret.x0
  sym_steps to 0x19c
  -- 3. `__rust_alloc(32, 1)` for `root_key`
  sym_call hshim
  have hsimd3 := simdCsEq_trans_csp hsimd2 ‹CalleeSavedPreserved _ _›
  sym_steps to 0x1a8
  have hpure_alloc32 : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
      mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa4 ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa4 := by
    change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧ mallocPhysCost 32 ≤ pa4 ∧ mallocSlotsCost 32 ≤ sa4
    exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call (rust_alloc_in_runtime_ctx m pa4 sa4 hpl.runtime hrt hm)
  have hsimd4 := simdCsEq_trans_csp hsimd3 ‹CalleeSavedPreserved _ _›
  let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
  sym_branch hoom
  · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let rkBuf := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := rkBuf) (n := 32)
      (by sep_frame; exact Entails.rfl) fun hrkNe _ hrkBufBnd => ?_
    have hrk_split :
        ptsTo ((rb0.sp - 768#64) + 0x70#64) .full rk =
          (ptsTo ((rb0.sp - 768#64) + 0x70#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
            ptsTo ((rb0.sp - 768#64) + 0x80#64) .full (leBytes128 (word128OfBytesLE rk 16))) := by
      conv_lhs => rw [← leBytes128_pair_of_len32 hrk32]
      rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
          show (leBytes128 (word128OfBytesLE rk 0)).length = 16 by
            simp [Carbon.Pure.leBytes128_length],
          show ((rb0.sp - 768#64) + 0x70#64) + BitVec.ofNat 64 16 =
            (rb0.sp - 768#64) + 0x80#64 by bv_omega]
    rw [hrk_split]
    sym_steps to 0x1c0
    rw [leBytes128_pair_of_len32 hrk32]
    -- 4. `theirEk.serialize`
    have hp4 : mallocPhysCost 33 ≤ pa5 ∧ mallocSlotsCost 33 ≤ sa5 := ⟨by omega, by omega⟩
    sym_bind_regs rbPre4
    have hsimd4' : SimdCsEq rb0 rbPre4 := simdCsEq_v8_15 hsimd4
    sym_call (public_key_serialize_sym_ok m (paramsPtr + 0xa0#64) dqP theirEk pa5 sa5
      hpl rt hcore hrt hm)
    have hsimd5 := simdCsEq_trans_csp hsimd4' ‹CalleeSavedPreserved _ _›
    let pa6 := pa5 - mallocPhysCost 33; let sa6 := sa5 - mallocSlotsCost 33
    have hek33 : theirEk.serialize.length = 33 := by
      simp [PublicKey.serialize, theirEk.bytes.toList_length]
    dsimp only [BoxSliceRegsOwn]; simp only [hek33, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_open_inv as ⟨_, hekNe, hekBnd, hekLenReg⟩
    let ekBuf := rb_ret.x0
    -- Reclaim `SpqrRawParamsOwn` and prepare `ptsToUninit (sp + 0x118) 344`
    refine forget_spqr_params ((rb0.sp - 768#64) + 0x118#64) ((rb0.sp - 768#64) + 0xc0#64)
      pqrKey (if selfSess then 0xffffffff#32 else 25000#32) hpqr32
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' ((rb0.sp - 768#64) + 0x118#64) 40 352 392 rfl
      (by rw [show ((rb0.sp - 768#64) + 0x118#64) + BitVec.ofNat 64 40 =
            (rb0.sp - 768#64) + 320#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_split_uninit ((rb0.sp - 768#64) + 0x118#64) 344 48 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1d0
    apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst480
    sym_step
    apply Carbon.Reaches.drop_discarded_after_regs
    sym_steps to 0x200
    apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst490
    sym_step
    apply Carbon.Reaches.drop_discarded_after_regs
    sym_steps to 0x234
    refine reaches_mat_uninit (((rb0.sp - 768#64) + 0x118#64) + 0x98#64) 96
      (by rw [show ((rb0.sp - 768#64) + 0x118#64) + 0x98#64 =
            (rb0.sp - 768#64) + 432#64 by bv_omega]; sep_frame; exact Entails.rfl)
      fun scTail hscTail => ?_
    refine reaches_mat_uninit (((rb0.sp - 768#64) + 0x118#64) + 0x100#64) 40
      (by rw [show ((rb0.sp - 768#64) + 0x118#64) + 0x100#64 =
            (rb0.sp - 768#64) + 536#64 by bv_omega]; sep_frame; exact Entails.rfl)
      fun ppkTail hppkTail => ?_
    refine reaches_mat_uninit (((rb0.sp - 768#64) + 0x118#64) + 0x130#64) 24
      (by rw [show ((rb0.sp - 768#64) + 0x118#64) + 0x130#64 =
            (rb0.sp - 768#64) + 584#64 by bv_omega]; sep_frame; exact Entails.rfl)
      fun pkbTail hpkbTail => ?_
    have hw32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
    have hw8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
    have hwn1 : (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord := rfl
    simp only [hw32, hw8, hwn1, hoikLenReg, htikLenReg, hekLenReg]
    have hpack_sd0 := pack_sd0_sessionStructure m.Block
      ((rb0.sp - 768#64) + 0x118#64) oikBuf tikBuf rkBuf ekBuf pqBuf pqCap
      ourIk theirIk rk theirEk pqState scTail ppkTail pkbTail
      (by bv_omega) hoik33 hoikNe hoikBnd htik33 htikNe htikBnd
      hrk32 hrkNe hrkBufBnd hek33 hekNe hekBnd hpqLe hpq63 hpqNe hpqBnd
      hscTail hppkTail hpkbTail
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_sd0 ⊢
    refine Reaches.mono_pre (by sep_rw [hpack_sd0]; exact Entails.rfl) ?_
    -- 5. `SessionState::with_sender_chain`
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk pqState
    have hwith := session_state_with_sender_chain_sym_ok m sretPtr
      ((rb0.sp - 768#64) + 280#64) ourRatchetKpPtr ((rb0.sp - 768#64) + 144#64)
      dqRkp .full sd0 ourRatchetKp ck
      pa6 sa6 sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
      (sessionStateWithSenderChainStackNeed m)
      hpl rt hcore hsess hdrop hrt hm (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have hp_with : sessionStateWithSenderChainPhysNeed ≤ pa6 ∧
        sessionStateWithSenderChainSlotsNeed ≤ sa6 := ⟨by omega, by omega⟩
    sym_bind_regs rbPre5
    have hsimd5' : SimdCsEq rb0 rbPre5 := simdCsEq_v8_15 hsimd5
    sym_call hwith
    have hsimd6 := simdCsEq_trans_csp hsimd5' ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨paOut, saOut, hpaOut, hsaOut⟩
    dsimp only [ChainKeyAt, ptsToU32]
    sym_open_inv as ⟨_⟩
    -- Reclaim all remaining stack cells into `ptsToUninit (rb0.sp - 768) 672`
    refine reaches_forget_ptsTo (rb0.sp - 768#64) 16
      (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 16#64) 8
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 112#64) 16
      (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 128#64) 16
      (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 144#64) 32
      (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
    refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 176#64) 4
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 16 8 24 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 24 8 32 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 32 80 112 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 112 16 128 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 128 16 144 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 144 32 176 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 176 4 180 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 180 12 192 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 192 32 224 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 224 56 280 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 280 344 624 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit' (rb0.sp - 768#64) 624 48 672 rfl (by sep_frame; exact Entails.rfl) ?_
    have hpack_post :
        (SessionStructureOwn m.Block sretPtr .full
          { sd0 with
            senderChain := some
              { senderRatchetKey := ourRatchetKp.publicKey.serialize
                senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey ck) } } ∗
          PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
          PublicKeyAt (paramsPtr + 0x80#64) dqP theirIk.publicKey ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
          m.Heap paOut saOut ∗ R) ⊢
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureResultOwn m.Block sretPtr .full
            (.ok
              { sd0 with
                senderChain := some
                  { senderRatchetKey := ourRatchetKp.publicKey.serialize
                    senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
                    messageKeys := []
                    chainKey := some (.ofChainKey ck) } }) ∗
          IdentityKeyAt paramsPtr dqP ourIk ∗
          IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
          m.Heap pa sa ∗ R := by
      refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) paOut)
      refine Entails.trans ?_ (sepExists_intro _ saOut)
      have hp_final : physAvail - physNeed ≤ paOut ∧ slotsAvail - slotsNeed ≤ saOut :=
        ⟨by dsimp only [pa6, pa5, pa4, pa3] at hpaOut; omega,
         by dsimp only [sa6, sa5, sa4, sa3] at hsaOut; omega⟩
      rw [pure_eq_emp hp_final, emp_sepConj]
      dsimp only [SessionStructureResultOwn, IdentityKeyAt]
      exact Entails.rfl
    refine Reaches.mono_pre (by sep_rw [hpack_post]; exact Entails.rfl) ?_
    sym_bind_regs rEnd
    refine init_bob_epilogue_ok (rEnd := rEnd) rb0 subStack hrat hsp0 hsp_bound ?_ rfl
      (simdCsEq_v8_15 hsimd6)
    dsimp only [IdentityKeyAt]
    sep_perm

end LibsignalBinary.Proofs.Protocol.Pqxdh4b
