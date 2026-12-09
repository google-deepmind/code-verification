/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild6a -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.ProtoSessionWithRecvChainDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild5a

/-!
# `SessionState::with_receiver_chain` (`Protocol.SessionBuild6`, `P059`)

Proves `0-sorry` `AbiCallOk` contracts (`session_state_with_receiver_chain_exact_atom_ok`,
`session_state_with_receiver_chain_exact_sym_ok`, `session_state_with_receiver_chain_atom_ok`,
and `session_state_with_receiver_chain_sym_ok`) for `P059` `SessionState::with_receiver_chain`
via `ProofLib.VDec` (`ProtoSessionWithRecvChainDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right sepImp_mp_symm bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.Lift (abiCallSpec abiCallSpecSret calleeEnvOfList calleeEntryOk_abi calleeEntryOk_data)
open VerifiedLibraries.MuslRust (memmoveAtom memcpyUninitSpec memmoveInBufSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey ChainKey)
open GeneratedLean.VDec.ProtoSessionWithRecvChainDecomp (
  protoSessionWithRecvChainMachCFG protoSessionWithRecvChainIR
  protoSessionWithRecvChainHints protoSessionWithRecvChain_decompiled
  protoSessionWithRecvChain_all64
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
  rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueVecMkSpec drop_glue_vec_message_key_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp RelocAt reloc_pair reloc_congr reloc_ptsTo reloc_pure reloc_frame_r reloc_exists
  reloc_protoChain reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (dealloc_no_refund_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (
  sessionWithReceiverChainAtom sessionStateWithReceiverChainSym
  chainGrow_le_max5_of_le5
  sessionStateWithReceiverChainExactPhysNeed sessionStateWithReceiverChainExactSlotsNeed
  sessionStateWithReceiverChainPhysNeed sessionStateWithReceiverChainSlotsNeed
  sessionStateWithReceiverChainStackNeed
  sessionStateWithReceiverChainSpec sessionStateWithReceiverChainExactSpec
  recvChains_exact_eq_drop_of_le5 protoChainSliceOwn_append
  writeSlice_erase_104 memmove_in_buf_in_ctx
)
open LibsignalBinary.Generated.Protocol (
  cst16_off170Atom cst16_off1d0Atom cst16_off1d0AtomId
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

private theorem subPState_lt_one_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 cap) 1#64) = false := by
  have hgen : ∀ x : BitVec 64, 1#64 ≤ x → x < 0x8000000000000000#64 →
      ConditionHolds .LT (AtomSep.subPState x 1#64) = false := by
    intro x ha hb
    simp only [ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]; bv_solve
  exact hgen _ (by simp [BitVec.le_def]; omega) (by simp [BitVec.lt_def]; omega)

private theorem subPState_lt_five_iff {len : Nat} (h63 : len < 2 ^ 63) :
    ((AtomSep.subPState (BitVec.ofNat 64 len) 5#64).n != (AtomSep.subPState (BitVec.ofNat 64 len) 5#64).v) = decide (len < 5) := by
  have hgen : ∀ x : BitVec 64, x < 0x8000000000000000#64 →
      ((AtomSep.subPState x 5#64).n != (AtomSep.subPState x 5#64).v) = decide (x < 5#64) := by
    intro x hx
    simp only [AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]; bv_solve
  rw [hgen _ (by simp [BitVec.lt_def]; omega)]
  have htn : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.lt_def, htn, show (5#64 : BitVec 64).toNat = 5 from rfl]

private theorem addPState_eq_ofNat64_add1 {x : Nat} (h63 : x < 2 ^ 63) :
    ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 x) 1#64) = false := by
  have hgen : ∀ v : BitVec 64, v < 0x8000000000000000#64 →
      ConditionHolds .EQ (AtomSep.addPState v 1#64) = false := by
    intro v hv
    simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true, ↓reduceIte]; bv_solve
  exact hgen _ (by simp [BitVec.lt_def]; omega)

private theorem unpack_protoChainSlice_any (block : BitVec 64 → Nat → SepProp) :
    ∀ (chs : List ProtoChainData) (src : BitVec 64), 104 * chs.length ≤ 2 ^ 64 →
      ProtoChainSliceOwn block src .full chs ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = 104 * chs.length ∧
            ∀ dst : BitVec 64, dst.toNat + 104 * chs.length ≤ 2 ^ 64 →
              (ptsTo dst .full bs ∗ H) ⊢ ProtoChainSliceOwn block dst .full chs⌝ ∗
          ptsTo src .full bs ∗ H := by
  have hunpack_u8 : ∀ (xs : List (BitVec 8)) (src : BitVec 64),
      RustVecU8Own block src .full xs ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = 24 ∧ ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ RustVecU8Own block dst .full xs⌝ ∗ ptsTo src .full bs ∗ H := by
    intro xs src; dsimp only [RustVecU8Own]
    refine sepExists_elim fun c => sepExists_elim fun p => pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4⟩ => ?_
    let bs := leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 p ++ leBytes64 (BitVec.ofNat 64 xs.length)
    let H : SepProp := if c = 0 then emp else ptsTo p .full xs ∗ (ptsToUninit (p + BitVec.ofNat 64 xs.length) (c - xs.length) ∗ block p c)
    have hjoin : ∀ a : BitVec 64, (ptsToU64 a .full (BitVec.ofNat 64 c) ∗ ptsToU64 (a + 8#64) .full p ∗ ptsToU64 (a + 16#64) .full (BitVec.ofNat 64 xs.length)) = ptsTo a .full bs := by
      intro a; dsimp only [bs, ptsToU64]
      rw [ptsTo_append (by simp), ptsTo_append (by simp)]; simp [AtomSep.sepConj_assoc]
    refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ H)
    have hpk : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ RustVecU8Own block dst .full xs := by
      intro dst hdst; dsimp only [RustVecU8Own]; rw [← hjoin dst]
      refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ p)
      rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4⟩, emp_sepConj]; dsimp only [H]; simp only [↓reduceIte]; sep_perm
    rw [pure_eq_emp ⟨by simp [bs], hpk⟩, emp_sepConj, ← hjoin src]; dsimp only [H]; simp only [↓reduceIte]; sep_perm
  have hunpack_mk : ∀ (mks : List DefsLayout.ProtoMessageKeyData) (src : BitVec 64),
      VecProtoMessageKeyOwn block src .full mks ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = 24 ∧ ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ VecProtoMessageKeyOwn block dst .full mks⌝ ∗ ptsTo src .full bs ∗ H := by
    intro mks src; dsimp only [VecProtoMessageKeyOwn]
    refine sepExists_elim fun c => sepExists_elim fun p => pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
    let bs := leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 p ++ leBytes64 (BitVec.ofNat 64 mks.length)
    let H : SepProp := if c = 0 then emp else DefsLayout.ProtoMessageKeySliceOwn block p .full mks ∗
      (ptsToUninit (p + BitVec.ofNat 64 (104 * mks.length)) (104 * (c - mks.length)) ∗ block p (104 * c))
    have hjoin : ∀ a : BitVec 64, (ptsToU64 a .full (BitVec.ofNat 64 c) ∗ ptsToU64 (a + 8#64) .full p ∗ ptsToU64 (a + 16#64) .full (BitVec.ofNat 64 mks.length)) = ptsTo a .full bs := by
      intro a; dsimp only [bs, ptsToU64]
      rw [ptsTo_append (by simp), ptsTo_append (by simp)]; simp [AtomSep.sepConj_assoc]
    refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ H)
    have hpk : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ VecProtoMessageKeyOwn block dst .full mks := by
      intro dst hdst; dsimp only [VecProtoMessageKeyOwn]; rw [← hjoin dst]
      refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ p)
      rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; dsimp only [H]; simp only [↓reduceIte]; sep_perm
    rw [pure_eq_emp ⟨by simp [bs], hpk⟩, emp_sepConj, ← hjoin src]; dsimp only [H]; simp only [↓reduceIte]; sep_perm
  have hunpack_ck : ∀ (opt : Option ProtoChainKeyData) (src : BitVec 64),
      OptProtoChainKeyOwn block src .full opt ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = 32 ∧ ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ OptProtoChainKeyOwn block dst .full opt⌝ ∗ ptsTo src .full bs ∗ H := by
    intro opt src; cases opt with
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
        intro a; dsimp only [bs, ptsToU32]
        rw [ptsTo_append (by simp [hb24, hpad]), ptsTo_append (by simp [hb24])]
        simp [hb24, AtomSep.sepConj_assoc]
      refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ H)
      have hpk : ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ OptProtoChainKeyOwn block dst .full (some ck) := by
        intro dst hdst; dsimp only [OptProtoChainKeyOwn]; rw [← hjoin dst]
        refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
        have := hpk24 dst (by omega); sep_rw [this]; sep_perm
      rw [pure_eq_emp ⟨by simp [bs, hb24, hpad], hpk⟩, emp_sepConj, ← hjoin src]; sep_perm
  have hunpack_pair : ∀ {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (src : BitVec 64), n1 + n2 ≤ 2 ^ 64 →
      (P1 src ⊢ ∃ₛ b1 H1, ⌜b1.length = n1 ∧ ∀ d, d.toNat + n1 ≤ 2 ^ 64 → (ptsTo d .full b1 ∗ H1) ⊢ P1 d⌝ ∗ ptsTo src .full b1 ∗ H1) →
      (P2 (src + BitVec.ofNat 64 n1) ⊢ ∃ₛ b2 H2, ⌜b2.length = n2 ∧ ∀ d, d.toNat + n2 ≤ 2 ^ 64 → (ptsTo d .full b2 ∗ H2) ⊢ P2 d⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) .full b2 ∗ H2) →
      (P1 src ∗ P2 (src + BitVec.ofNat 64 n1)) ⊢
        ∃ₛ bs H, ⌜bs.length = n1 + n2 ∧ ∀ d, d.toNat + (n1 + n2) ≤ 2 ^ 64 → (ptsTo d .full bs ∗ H) ⊢ P1 d ∗ P2 (d + BitVec.ofNat 64 n1)⌝ ∗ ptsTo src .full bs ∗ H := by
    intro n1 n2 P1 P2 src hn12 h1 h2
    refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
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
  have hunpack_ch : ∀ (ch : ProtoChainData) (src : BitVec 64),
      ProtoChainOwn block src .full ch ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
          ⌜bs.length = 104 ∧ ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ ProtoChainOwn block dst .full ch⌝ ∗ ptsTo src .full bs ∗ H := by
    intro ch src; dsimp only [ProtoChainOwn]; refine pure_sepConj_elim_left fun _ => ?_
    have h34 := hunpack_pair (n1 := 24) (n2 := 32) (P1 := fun p => VecProtoMessageKeyOwn block p .full ch.messageKeys)
      (P2 := fun p => OptProtoChainKeyOwn block p .full ch.chainKey) (src + 48#64) (by decide)
      (hunpack_mk ch.messageKeys (src + 48#64)) (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using hunpack_ck ch.chainKey (src + 72#64))
    have h234 := hunpack_pair (n1 := 24) (n2 := 56) (P1 := fun p => RustVecU8Own block p .full ch.senderRatchetKeyPrivate)
      (P2 := fun p => VecProtoMessageKeyOwn block p .full ch.messageKeys ∗ OptProtoChainKeyOwn block (p + 24#64) .full ch.chainKey)
      (src + 24#64) (by decide) (hunpack_u8 ch.senderRatchetKeyPrivate (src + 24#64))
      (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using h34)
    have h1234 := hunpack_pair (n1 := 24) (n2 := 80) (P1 := fun p => RustVecU8Own block p .full ch.senderRatchetKey)
      (P2 := fun p => RustVecU8Own block p .full ch.senderRatchetKeyPrivate ∗
        (VecProtoMessageKeyOwn block (p + 24#64) .full ch.messageKeys ∗ OptProtoChainKeyOwn block ((p + 24#64) + 24#64) .full ch.chainKey))
      src (by decide) (hunpack_u8 ch.senderRatchetKey src) (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using h234)
    refine Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (Entails.trans h1234 ?_)
    refine AtomSep.sepExists_mono fun bs => AtomSep.sepExists_mono fun H => ?_
    refine pure_sepConj_elim_left fun ⟨hbs, hpk⟩ => ?_
    have hfin : bs.length = 104 ∧ ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H) ⊢ ⌜dst.toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block dst .full ch.senderRatchetKey ∗
          RustVecU8Own block (dst + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn block (dst + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn block (dst + 72#64) .full ch.chainKey :=
      ⟨hbs, fun dst hdst => by
        rw [pure_eq_emp hdst, emp_sepConj]
        refine Entails.trans (hpk dst hdst) ?_; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm⟩
    rw [pure_eq_emp hfin, emp_sepConj]; exact Entails.rfl
  intro chs; induction chs with
  | nil =>
    intro src _; simp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun d _ => by rw [AtomSep.ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩, emp_sepConj, AtomSep.ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  | cons ch rest ih =>
    intro src hbnd; simp only [ProtoChainSliceOwn, List.length_cons] at hbnd ⊢
    have hpair := hunpack_pair (P1 := fun p => ProtoChainOwn block p .full ch)
      (P2 := fun p => ProtoChainSliceOwn block p .full rest) src (by omega)
      (hunpack_ch ch src) (ih (src + 104#64) (by omega))
    simpa [Nat.mul_add, Nat.add_comm] using hpair

private theorem reloc_protoChain_tail96 (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData)
    (cap1 : Nat) (ptr1 : BitVec 64) :
    RelocAt (fun p =>
      ptsToU64 p .full ptr1 ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      (if cap1 = 0 then emp else ptsTo ptr1 .full ch.senderRatchetKey ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap1 - ch.senderRatchetKey.length) ∗
        block ptr1 cap1) ∗
      RustVecU8Own block (p + 16#64) .full ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (p + 40#64) .full ch.messageKeys ∗
      OptProtoChainKeyOwn block (p + 64#64) .full ch.chainKey) .full 96 := by
  have h1 := reloc_pair (reloc_ptsTo .full (leBytes64 ptr1))
    (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)))
  have h2 := reloc_frame_r (if cap1 = 0 then emp else ptsTo ptr1 .full ch.senderRatchetKey ∗
      ptsToUninit (ptr1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap1 - ch.senderRatchetKey.length) ∗
      block ptr1 cap1) h1
  have h3 := reloc_pair (SessionClone0.reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
    (reloc_pair (SessionClone0.reloc_vecMk block .full ch.messageKeys)
      (SessionClone0.reloc_optChainKey block .full ch.chainKey))
  have h4 := reloc_pair h2 h3
  refine reloc_congr (fun p => ?_) h4
  dsimp only [ptsToU64]; simp only [AtomSep.Pure.leBytes64_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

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

private theorem split_96_to_6x16 (a : BitVec 64) {bs : List (BitVec 8)} (h96 : bs.length = 96) :
    ptsTo a .full bs =
      (ptsTo a .full (bs.take 16) ∗
       ptsTo (a + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (a + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (a + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (a + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (a + 80#64) .full (bs.drop 80)) := by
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

private theorem le128_w128_16 {xs : List (BitVec 8)} (h16 : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem merge_uninit_6 (a : BitVec 64) :
    (ptsToUninit a 56 ∗ ptsToUninit (a + 56#64) 8 ∗ ptsToUninit (a + 64#64) 16 ∗
     ptsToUninit (a + 80#64) 24 ∗ ptsToUninit (a + 104#64) 24 ∗ ptsToUninit (a + 128#64) 32 ∗
     ptsToUninit (a + 160#64) 96 ∗ ptsToUninit (a + 256#64) 16) ⊢ ptsToUninit a 272 := by
  have h : ptsToUninit a 272 =
      (ptsToUninit a 56 ∗ ptsToUninit (a + 56#64) 8 ∗ ptsToUninit (a + 64#64) 16 ∗
       ptsToUninit (a + 80#64) 24 ∗ ptsToUninit (a + 104#64) 24 ∗ ptsToUninit (a + 128#64) 32 ∗
       ptsToUninit (a + 160#64) 96 ∗ ptsToUninit (a + 256#64) 16) := by
    rw [ptsToUninit_add (addr := a) (m := 56) (n := 216) (by decide),
      ptsToUninit_add (addr := a + 56#64) (m := 8) (n := 208) (by decide),
      ptsToUninit_add (addr := a + 56#64 + 8#64) (m := 16) (n := 192) (by decide),
      ptsToUninit_add (addr := a + 56#64 + 8#64 + 16#64) (m := 24) (n := 168) (by decide),
      ptsToUninit_add (addr := a + 56#64 + 8#64 + 16#64 + 24#64) (m := 24) (n := 144) (by decide),
      ptsToUninit_add (addr := a + 56#64 + 8#64 + 16#64 + 24#64 + 24#64) (m := 32) (n := 112) (by decide),
      ptsToUninit_add (addr := a + 56#64 + 8#64 + 16#64 + 24#64 + 24#64 + 32#64) (m := 96) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq h.symm

/-! ## 2. VDec Proof of `SessionState::with_receiver_chain` -/

set_option maxHeartbeats 800000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro1d0 : ctx ⊢ RODataAtomLoaded cst16_off1d0Atom pl :=
    Entails.trans (Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)) (ro_alias_cst16_off1d0 hpl)
  have hcst1d0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded cst16_off1d0Atom.bytes :=
    Entails.trans hro1d0 (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let mcs : Nat := 112 + Nat.max (Nat.max 64 m.reallocStackNeed) (Nat.max m.mallocStackNeed m.freeStackNeed)
  have hsn_mcs : 368 + mcs ≤ stackNeed := by
    dsimp only [sessionStateWithReceiverChainStackNeed] at hsn; dsimp only [mcs]; omega
  let roMem : SepProp :=
    ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded cst16_off1d0Atom.bytes ∗
    ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64
  let baseSpec := sessionStateWithReceiverChainExactSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
    dqEk dqCk sd theirEk ck physAvail slotsAvail physNeed slotsNeed (368 + mcs)
  let spec0 : AbiSpec := { stackNeed := 368 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
  have hspec0 : AbiCallOk onExit (pl.atomAddr sessionWithReceiverChainAtom.id) ctx spec0 := by
    let callees := calleeEnvOfList pl protoSessionWithRecvChainMachCFG.symSigs
      [ fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
        fun s => ∃ ptr sz pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa sa m.freeStackNeed),
        fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
        fun _ => False,
        fun s => ∃ ptr dq pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m ptr dq pk pa sa),
        fun s => (∃ sp op pa sa, s = abiCallSpec 1 0 (rawVecGrowOneFreshSpec m.Heap m.Block sp op 104 pa sa m.mallocStackNeed)) ∨
          (∃ sp op oc bs pa sa, s = abiCallSpec 1 0 (rawVecGrowOneGrowSpec m.Heap m.Block sp op 104 oc bs pa sa (Nat.max 64 m.reallocStackNeed))),
        fun _ => False, fun _ => False,
        fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
        fun s => ∃ base bs dstOff srcOff, s = abiCallSpec 3 1 (memmoveInBufSpec base bs dstOff srcOff),
        fun s => ∃ hdr mks pa sa, s = abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block hdr mks pa sa m.freeStackNeed),
        fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
        fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
        fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False ]
    have hsym12 : callees.symAddr 12 = pl.atomAddr cst16_off1d0AtomId := by
      simp only [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoSessionWithRecvChainMachCFG,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
        BitVec.add_zero, cst16_off1d0AtomId]
    have hsym13 : callees.symAddr 13 = pl.symAddr maxLogLevelFilterSym := by
      simp only [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoSessionWithRecvChainMachCFG,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
        maxLogLevelFilterSym]
    refine VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
      sessionWithReceiverChainAtom protoSessionWithRecvChainMachCFG
      protoSessionWithRecvChainHints protoSessionWithRecvChainIR
      callees spec0 3 0 mcs hcode
      protoSessionWithRecvChain_decompiled protoSessionWithRecvChain_all64
      rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
      (VDec.Lift.calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec, mcs, Nat.max_def]; split_ifs <;> omega, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
        | 1 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨ptr, sz, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec, mcs, Nat.max_def]; split_ifs <;> omega, dealloc_no_refund_in_rt m ptr sz pa sa hpl hrt hm⟩
        | 2 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec, mcs]; omega, hshim⟩
        | 3 => by cases h; exact calleeEntryOk_data
        | 4 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨ptr, dq, pk, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec, mcs, Nat.max_def]; split_ifs <;> omega, public_key_serialize_sym_ok m ptr dq pk pa sa hpl rt hcore hrt hm⟩
        | 5 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ hs => by
                rcases hs with ⟨sp, op, pa, sa, rfl⟩ | ⟨sp, op, oc, bs, pa, sa, rfl⟩
                · exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rawVecGrowOneFreshSpec, mcs, Nat.max_def]; split_ifs <;> omega, grow_one_chain_fresh_sym_ok m sp op pa sa hpl hdrop hrt hm⟩
                · exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rawVecGrowOneGrowSpec, mcs, Nat.max_def]; split_ifs <;> omega, grow_one_chain_grow_sym_ok m sp op oc bs pa sa hpl hdrop hrt hm⟩
        | 6 => by cases h; exact calleeEntryOk_data
        | 7 => by cases h; exact calleeEntryOk_data
        | 8 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨dq, bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec, mcs]; omega, memcpy_in_rt dq bs hpl hrt⟩
        | 9 => by
            cases h
            exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨base, bs, dOff, sOff, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memmoveInBufSpec, mcs]; omega, memmove_in_buf_in_ctx base bs dOff sOff hpl hrt hmemmove hsym_memmove hndef_memcpy⟩
        | 10 => by
            cases h
            exact VDec.Lift.calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers sessionWithReceiverChainAtom.id r.offset)
              fun _ ⟨hdr, mks, pa, sa, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueVecMkSpec, mcs, Nat.max_def]; split_ifs <;> omega, drop_glue_vec_message_key_atom_ok m hdr mks pa sa hpl hdrop hrt hm⟩
        | 11 => by cases h; exact calleeEntryOk_data
        | 12 => by cases h; exact calleeEntryOk_data
        | 13 => by cases h; exact calleeEntryOk_data
        | 14 => by cases h; exact calleeEntryOk_data
        | 15 => by cases h; exact calleeEntryOk_data
        | 16 => by cases h; exact calleeEntryOk_data
        | 17 => by cases h; exact calleeEntryOk_data
        | 18 => by cases h; exact calleeEntryOk_data
        | 19 => by cases h; exact calleeEntryOk_data
        | 20 => by cases h; exact calleeEntryOk_data
        | 21 => by cases h; exact calleeEntryOk_data
        | 22 => by cases h; exact calleeEntryOk_data
        | 23 => by cases h; exact calleeEntryOk_data
        | 24 => by cases h; exact calleeEntryOk_data
        | 25 => by cases h; exact calleeEntryOk_data
        | 26 => by cases h; exact calleeEntryOk_data
        | _ + 27 => by cases h)
      ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [mcs]; omega))
    intro ab args hab
    have ⟨_, hab0_bnd⟩ := hab 0 272 rfl
    have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hab0_272 : (ab 0).toNat + 272 ≤ 2 ^ 64 := by omega
    rcases hpack : VDec.Lift.packArgsSret 3 args with _ | rb0
    · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 3 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | ⟨v1, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r2 with _ | ⟨v2, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r3 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    rename_i sretVal selfVal ekVal ckVal
    change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x8 := sretVal, x0 := selfVal, x1 := ekVal, x2 := ckVal } ∗ ptsToUninit (ab 0) 272 ∗ emp) _
    ir_sep_apply (show spec0.pre { x8 := sretVal, x0 := selfVal, x1 := ekVal, x2 := ckVal } ⊢
        roMem ∗
        ⌜sretVal = sretPtr ∧ selfVal = selfPtr ∧ ekVal = theirEkPtr ∧ ckVal = ckPtr ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full sd ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck ∗ m.Heap physAvail slotsAvail from by
      dsimp only [spec0, baseSpec, sessionStateWithReceiverChainExactSpec]; exact Entails.rfl)
    ir_pure_left ⟨hx8, hx0, hx1, hx2, _hsretAl, hsret344, hpAvail, hsAvail⟩
    subst sretVal selfVal ekVal ckVal
    have hunpack_sd : SessionStructureOwn m.Block selfPtr .full sd =
        (⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionReceiverFrame m.Block selfPtr sd ∗
         VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains) := by
      dsimp only [SessionStructureOwn, SessionReceiverFrame]; sep_perm
    ir_sep_apply (Entails.of_eq hunpack_sd); ir_pure_left hself344
    dsimp only [ChainKeyAt, roMem]; ir_pure_left hck36
    dsimp only [sessionStateWithReceiverChainExactPhysNeed, sessionStateWithReceiverChainExactSlotsNeed] at hpn hsln
    have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    have hpub33 : theirEk.serialize.length = 33 := by simp [PublicKey.serialize, theirEk.bytes.toList_length]
    let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
    let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
    let pa3 := pa2 - mallocPhysCost 33; let sa3 := sa2 - mallocSlotsCost 33
    let newRc : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize, senderRatchetKeyPrivate := [],
        messageKeys := [], chainKey := some (.ofChainKey ck) }
    let post := fun rv : List VDec.IR.Val =>
      (abiCallSpecSret 3 0 spec0).post [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] rv ∗
        VDec.IR.allocasUninit ab protoSessionWithRecvChainIR.allocas 0
    let finSd : ProtoSessionData :=
      { sd with receiverChains :=
          if 5 ≤ sd.receiverChains.length then sd.receiverChains.tail ++ [newRc]
          else sd.receiverChains ++ [newRc] }
    have hblk29 : ∀ pa4 sa4 : Nat, physAvail - physNeed ≤ pa4 → slotsAvail - slotsNeed ≤ sa4 →
        VDec.IR.IRReaches protoSessionWithRecvChainIR callees ab post 29
          [.i64 sretPtr, .i64 selfPtr]
          (ptsToUninit sretPtr 344 ∗ SessionStructureOwn m.Block selfPtr .full finSd ∗
           PublicKeyAt theirEkPtr dqEk theirEk ∗
           ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
           m.Heap pa4 sa4 ∗ ptsToUninit (ab 0) 272 ∗ roMem)
          (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] 0) := by
      intro pa4 sa4 hpa4 hsa4
      ir_sep_apply (reloc_sessionStructure m.Block .full finSd selfPtr sretPtr hsret344)
      ir_exists raw344; ir_pure_left hraw344
      ir_enter
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full raw344))
      · ir_pure_left _
        ir_sep_apply (sepImp_mp_symm (ptsTo sretPtr .full raw344) (SessionStructureOwn m.Block sretPtr .full finSd))
        ir_sep_rw [AtomSep.ptsTo_uninit_of_full selfPtr raw344]; rw [hraw344]
        ir_steps
        dsimp only [post, abiCallSpecSret, VDec.Lift.abiCallPostSret, spec0, baseSpec,
          sessionStateWithReceiverChainExactSpec, VDec.IR.allocasUninit, protoSessionWithRecvChainIR,
          ChainKeyAt, roMem]
        refine Entails.trans ?_ (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) pa4) Entails.rfl)
        refine Entails.trans ?_ (AtomSep.sepConj_mono (sepExists_intro _ sa4) Entails.rfl)
        rw [pure_eq_emp ⟨hpa4, hsa4⟩, pure_eq_emp hck36, emp_sepConj, emp_sepConj]; sep_cancel
      · exact ⟨.full, raw344, rfl⟩
    ir_enter; ir_steps
    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps
      ir_call (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
      · let ckBuf := r0
        rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]
        ir_pure_left ⟨hckNe, _, hckBnd⟩; ir_steps
        ir_branch hoom1; · exfalso; simp only [beq_iff_eq] at hoom1; exact hckNe hoom1
        ir_enter; ir_steps
        ir_call (abiCallSpec 1 2 (publicKeySerializeSpec m theirEkPtr dqEk theirEk pa1 sa1))
        · let tmpBuf := r0
          dsimp only [BoxSliceRegsOwn]; simp only [hpub33, show ¬(33 = 0) by decide, ↓reduceIte]
          ir_pure_left ⟨_, htmpNe, htmpBnd, htmpLen⟩; rw [htmpLen]; ir_steps
          ir_branch hb63; swap; · exfalso; revert hb63; decide
          ir_enter; ir_branch hlen0; · exfalso; revert hlen0; decide
          ir_enter
          ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
          · ir_steps
            ir_call (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed))
            · let pubBuf := r0
              rw [show (33#64 : BitVec 64).toNat = 33 from rfl]
              ir_pure_left ⟨hpubNe, _, hpubBnd⟩; ir_steps
              ir_branch hoom2; · exfalso; simp only [beq_iff_eq] at hoom2; exact hpubNe hoom2
              ir_enter
              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full theirEk.serialize))
              · ir_pure_left _; ir_steps
                ir_sep_rw [AtomSep.ptsTo_uninit_of_full tmpBuf theirEk.serialize]; rw [hpub33]
                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block tmpBuf 33 pa3 sa3 m.freeStackNeed))
                · dsimp only [VecProtoChainOwn]
                  ir_exists cap; ir_exists bufPtr; ir_pure_left ⟨hvec24, hlen_le, hcap63, hbuf104, hbufNe, hbufAl, hbufBnd⟩
                  simp only [BitVec.add_assoc]
                  have hblk7 : ∀ (cap' : Nat) (bufPtr' : BitVec 64) (pa4 sa4 : Nat),
                      sd.receiverChains.length + 1 ≤ cap' → cap' < 2 ^ 63 →
                      bufPtr' ≠ 0#64 → 104 * cap' < 2 ^ 63 → bufPtr'.toNat % 8 = 0 →
                      bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64 →
                      physAvail - physNeed ≤ pa4 → slotsAvail - slotsNeed ≤ sa4 →
                      VDec.IR.IRReaches protoSessionWithRecvChainIR callees ab post 7
                        [.i64 selfPtr, .i64 (BitVec.ofNat 64 sd.receiverChains.length), .i64 33#64,
                         .i64 pubBuf, .i64 ckBuf, .i64 (BitVec.zeroExtend 64 ck.index), .i64 sretPtr]
                        (ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                         ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                         ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                         ProtoChainSliceOwn m.Block bufPtr' .full sd.receiverChains ∗
                         ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
                         m.Block bufPtr' (104 * cap') ∗
                         ptsTo pubBuf .full theirEk.serialize ∗ m.Block pubBuf 33 ∗
                         ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32 ∗
                         SessionReceiverFrame m.Block selfPtr sd ∗
                         ptsToUninit sretPtr 344 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
                         ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
                         m.Heap pa4 sa4 ∗ ptsToUninit (ab 0) 272 ∗ roMem)
                        (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] 0) := by
                    intro cap' bufPtr' pa4 sa4 hcap' hcap'63 hbuf'Ne hbuf'104 hbuf'Al hbuf'Bnd hpa4 hsa4
                    ir_sep_apply (Entails.of_eq (split_uninit_104 bufPtr' sd.receiverChains.length cap' hcap' hbuf'Bnd))
                    ir_materialize_uninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 100#64) padCk hpadCk
                    have hsplit100 : ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) 100 =
                        (ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 16#64) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 32#64) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 48#64) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 64#64) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 80#64) 16 ∗
                         ptsToUninit ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 96#64) 4) := by
                      generalize bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length) = sp
                      rw [ptsToUninit_add (addr := sp) (m := 16) (n := 84) (by decide),
                        ptsToUninit_add (addr := sp + 16#64) (m := 16) (n := 68) (by decide),
                        ptsToUninit_add (addr := sp + 16#64 + 16#64) (m := 16) (n := 52) (by decide),
                        ptsToUninit_add (addr := sp + 16#64 + 16#64 + 16#64) (m := 16) (n := 36) (by decide),
                        ptsToUninit_add (addr := sp + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 20) (by decide),
                        ptsToUninit_add (addr := sp + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 4) (by decide)]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    ir_sep_apply (Entails.of_eq hsplit100)
                    have hmadd : bufPtr' + BitVec.ofNat 64 sd.receiverChains.length * BitVec.zeroExtend 64 104#32 =
                        bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length) := by
                      change bufPtr' + BitVec.ofNat 64 sd.receiverChains.length * BitVec.ofNat 64 104 = _
                      rw [← BitVec.ofNat_mul, Nat.mul_comm]
                    have hcst_q0 : leBytes128 (word128OfBytesLE cst16_off1d0Atom.bytes 0) = leBytes64 0#64 ++ leBytes64 32#64 := by decide
                    have hsplit_pair64 : ∀ (p a b : BitVec 64), ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
                      fun p a b => ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
                    ir_enter; dsimp only [roMem]; ir_steps
                    have hnew_rc : (ptsToU64 (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) .full 33#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 8#64) .full pubBuf ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 16#64) .full 33#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 24#64) .full 0#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 32#64) .full 1#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 40#64) .full 0#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 48#64) .full 0#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 56#64) .full 8#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 64#64) .full 0#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 72#64) .full 32#64 ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 80#64) .full ckBuf ∗
                        ptsToU64 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 88#64) .full 32#64 ∗
                        ptsToU32 ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 96#64) .full ck.index ∗
                        ptsTo ((bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) + 100#64) .full padCk ∗
                        ptsTo pubBuf .full theirEk.serialize ∗ m.Block pubBuf 33 ∗
                        ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ m.Block ckBuf 32) ⊢
                        ProtoChainOwn m.Block (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) .full newRc :=
                      pack_newRc_chainOwn m.Block bufPtr' pubBuf ckBuf sd.receiverChains.length cap' theirEk ck padCk
                        hcap' hbuf'Bnd hpub33 hpubNe hpubBnd.2 hck32 hckNe hckBnd.2 hpadCk
                    simp only [hcst_q0, hsplit_pair64, BitVec.add_assoc,
                      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, show BitVec.zeroExtend 64 8#32 = 8#64 from rfl,
                      show BitVec.zeroExtend 64 32#32 = 32#64 from rfl,
                      show BitVec.truncate 32 (BitVec.zeroExtend 64 ck.index) = ck.index by bv_solve,
                      show BitVec.ofNat 64 sd.receiverChains.length + 1#64 = BitVec.ofNat 64 (sd.receiverChains.length + 1) by
                        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
                    simp only [BitVec.add_assoc] at hnew_rc
                    have hslice_app : (ProtoChainSliceOwn m.Block bufPtr' .full sd.receiverChains ∗
                        ProtoChainOwn m.Block (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) .full newRc) ⊢
                        ProtoChainSliceOwn m.Block bufPtr' .full (sd.receiverChains ++ [newRc]) := by
                      rw [protoChainSliceOwn_append]; dsimp only [ProtoChainSliceOwn]; sep_perm
                    by_cases hlt5 : sd.receiverChains.length < 5
                    · ir_branch hbr
                      swap; · exfalso; rw [subPState_lt_five_iff (by omega), decide_eq_true hlt5] at hbr; exact Bool.noConfusion hbr
                      ir_sep_apply hnew_rc; ir_sep_apply hslice_app
                      have hpack_fin : (SessionReceiverFrame m.Block selfPtr sd ∗
                          ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                          ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                          ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 (sd.receiverChains.length + 1)) ∗
                          ProtoChainSliceOwn m.Block bufPtr' .full (sd.receiverChains ++ [newRc]) ∗
                          ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (sd.receiverChains.length + 1))) (104 * (cap' - (sd.receiverChains.length + 1))) ∗
                          m.Block bufPtr' (104 * cap')) ⊢ SessionStructureOwn m.Block selfPtr .full finSd := by
                        dsimp only [finSd]; simp only [show ¬(5 ≤ sd.receiverChains.length) by omega, ↓reduceIte]
                        dsimp only [SessionStructureOwn, SessionReceiverFrame, VecProtoChainOwn]
                        refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) cap') Entails.rfl)))))
                        refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro _ bufPtr') Entails.rfl)))))
                        simp only [List.length_append, List.length_singleton, show ¬(cap' = 0) by omega, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                        rw [pure_eq_emp hself344, pure_eq_emp ⟨by bv_omega, hcap', hcap'63, hbuf'104, hbuf'Ne, hbuf'Al, hbuf'Bnd⟩, emp_sepConj, emp_sepConj]
                        sep_perm
                      ir_sep_apply hpack_fin
                      refine (hblk29 pa4 sa4 hpa4 hsa4).conseq ?_; dsimp only [roMem]; sep_perm
                    · ir_branch hbr
                      · exfalso; rw [subPState_lt_five_iff (by omega), decide_eq_false hlt5] at hbr; exact Bool.noConfusion hbr
                      ir_sep_apply hnew_rc; ir_sep_apply hslice_app
                      ir_enter; ir_steps
                      ir_branch hcc; swap; · exfalso; revert hcc; decide
                      rcases hchs : sd.receiverChains with _ | ⟨ch0, tl⟩
                      · exfalso; simp [hchs] at hlt5
                      have hlen_tl : sd.receiverChains.length = tl.length + 1 := by simp [hchs]
                      have htl_app_len : (tl ++ [newRc]).length = sd.receiverChains.length := by simp [hlen_tl]
                      dsimp only [List.cons_append, ProtoChainSliceOwn]
                      dsimp only [ProtoChainOwn]; ir_pure_left hch0_104
                      conv in (RustVecU8Own m.Block bufPtr' .full ch0.senderRatchetKey) => dsimp only [RustVecU8Own]
                      ir_exists cap1; ir_exists ptr1; ir_pure_left ⟨_, hle1, h63_1, hne1, hbnd1⟩
                      simp only [↓reduceIte]
                      have hrel96 := reloc_protoChain_tail96 m.Block ch0 cap1 ptr1 (bufPtr' + 8#64) (ab 0 + 64#64) (by bv_omega)
                      dsimp only at hrel96; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrel96
                      ir_sep_apply hrel96
                      ir_exists bs96; ir_pure_left hbs96
                      ir_sep_apply (unpack_protoChainSlice_any m.Block (tl ++ [newRc]) (bufPtr' + 104#64) (by omega))
                      ir_exists tailBs; ir_exists Htail; ir_pure_left ⟨htailBs, hpack_tail⟩
                      ir_sep_apply (Entails.of_eq (split_96_to_6x16 (bufPtr' + 8#64) hbs96))
                      have hsp_ab : ptsToUninit (ab 0) 272 =
                          (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
                           ptsToUninit (ab 0 + 96#64) 32 ∗ ptsToUninit (ab 0 + 128#64) 32 ∗
                           ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
                           ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
                           ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗
                           ptsToUninit (ab 0 + 256#64) 16) := by
                        rw [ptsToUninit_add (addr := ab 0) (m := 56) (n := 216) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64) (m := 8) (n := 208) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64) (m := 32) (n := 176) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64) (m := 32) (n := 144) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64) (m := 32) (n := 112) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64) (m := 16) (n := 96) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64 + 16#64) (m := 16) (n := 80) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64) (m := 16) (n := 64) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 48) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
                          ptsToUninit_add (addr := ab 0 + 56#64 + 8#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      ir_sep_apply (Entails.of_eq hsp_ab)
                      simp only [BitVec.add_assoc]
                      ir_enter; ir_steps
                      have hjoin_ch0_buf : (ptsToU64 bufPtr' .full (BitVec.ofNat 64 cap1) ∗
                          ptsTo (bufPtr' + 8#64) .full (bs96.take 16) ∗
                          ptsTo (bufPtr' + 24#64) .full ((bs96.drop 16).take 16) ∗
                          ptsTo (bufPtr' + 40#64) .full ((bs96.drop 32).take 16) ∗
                          ptsTo (bufPtr' + 56#64) .full ((bs96.drop 48).take 16) ∗
                          ptsTo (bufPtr' + 72#64) .full ((bs96.drop 64).take 16) ∗
                          ptsTo (bufPtr' + 88#64) .full (bs96.drop 80) ∗
                          ptsTo (bufPtr' + 104#64) .full tailBs) ⊢
                          ptsTo bufPtr' .full ((leBytes64 (BitVec.ofNat 64 cap1) ++ bs96) ++ tailBs) := by
                        have h96 := (split_96_to_6x16 (bufPtr' + 8#64) hbs96).symm
                        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h96
                        sep_rw [Entails.of_eq h96]
                        dsimp only [ptsToU64]
                        have ha1 := (ptsTo_append (addr := bufPtr') (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap1)) (bs2 := bs96) (by simp [hbs96])).symm
                        have ha2 := (ptsTo_append (addr := bufPtr') (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap1) ++ bs96) (bs2 := tailBs) (by simp [hbs96, htailBs]; omega)).symm
                        simp only [AtomSep.Pure.leBytes64_length, List.length_append, hbs96] at ha1 ha2
                        sep_rw [Entails.of_eq ha1]; exact Entails.of_eq ha2
                      ir_sep_apply hjoin_ch0_buf
                      have hcl : (ch0 :: tl).length = sd.receiverChains.length := by rw [hchs]
                      have hmv_eq : 0xffffffffffffff98#64 + BitVec.ofNat 64 ((ch0 :: tl).length + 1) * BitVec.zeroExtend 64 104#32 =
                          BitVec.ofNat 64 (104 * (ch0 :: tl).length) := by
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                          show (0xffffffffffffff98#64 : BitVec 64).toNat = 2 ^ 64 - 104 from rfl,
                          show (BitVec.zeroExtend 64 104#32).toNat = 104 from rfl]
                        rw [Nat.mod_eq_of_lt (by omega : (ch0 :: tl).length + 1 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : ((ch0 :: tl).length + 1) * 104 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : 104 * (ch0 :: tl).length < 2 ^ 64)]
                        have : 2 ^ 64 - 104 + ((ch0 :: tl).length + 1) * 104 = 2 ^ 64 + 104 * (ch0 :: tl).length := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                      ir_call (abiCallSpec 3 1 (memmoveInBufSpec bufPtr' ((leBytes64 (BitVec.ofNat 64 cap1) ++ bs96) ++ tailBs) 0 104))
                      · obtain ⟨rem104, hrem104, hws⟩ := writeSlice_erase_104 (ch0Bs := leBytes64 (BitVec.ofNat 64 cap1) ++ bs96) (tailBs := tailBs) (by simp [hbs96])
                        have hmv_len : (0xffffffffffffff98#64 + BitVec.ofNat 64 ((ch0 :: tl).length + 1) * BitVec.zeroExtend 64 104#32).toNat = tailBs.length := by
                          rw [hmv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htailBs, htl_app_len, hchs]
                        rw [hmv_len, hws]
                        have hsp_mv : ptsTo bufPtr' .full (tailBs ++ rem104) =
                            (ptsTo bufPtr' .full tailBs ∗ ptsTo (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) .full rem104) := by
                          rw [ptsTo_append (by simp [htailBs, hrem104]; omega), htailBs, htl_app_len]
                        ir_sep_apply (Entails.of_eq hsp_mv)
                        ir_sep_apply (hpack_tail bufPtr' (by rw [htl_app_len]; omega))
                        ir_sep_rw [AtomSep.ptsTo_uninit_of_full (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) rem104]
                        rw [hrem104]
                        have hreun_tail : (ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) 104 ∗
                            ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ((ch0 :: tl).length + 1))) (104 * (cap' - ((ch0 :: tl).length + 1)))) ⊢
                            ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) := by
                          rw [hcl]
                          have h1 := (split_uninit_104 bufPtr' sd.receiverChains.length cap' hcap' hbuf'Bnd).symm
                          rw [← AtomSep.sepConj_assoc, ← ptsToUninit_add (addr := bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (m := 100) (n := 4) (by decide)] at h1
                          exact Entails.of_eq h1
                        ir_sep_apply hreun_tail
                        ir_steps
                        ir_branch hneg1
                        · exfalso; have h := addPState_eq_ofNat64_add1 (x := cap1) (by omega); dsimp only [ConditionHolds] at h; rw [h] at hneg1; exact Bool.noConfusion hneg1
                        ir_enter
                        rw [le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96]),
                          le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96]),
                          le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96])]
                        simp only [BitVec.add_assoc]; ir_steps
                        have hjoin_ab96 : (ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (bs96.take 16) 0)) ∗
                            ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((bs96.drop 16).take 16) 0)) ∗
                            ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((bs96.drop 32).take 16) 0)) ∗
                            ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((bs96.drop 48).take 16) 0)) ∗
                            ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE ((bs96.drop 64).take 16) 0)) ∗
                            ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE (bs96.drop 80) 0))) ⊢
                            ptsTo (ab 0 + 64#64) .full bs96 := by
                          rw [le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96]),
                            le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96]),
                            le128_w128_16 (by simp [hbs96]), le128_w128_16 (by simp [hbs96])]
                          exact Entails.of_eq (by simpa [BitVec.add_assoc, BitVec.reduceAdd] using (split_96_to_6x16 (ab 0 + 64#64) hbs96).symm)
                        have hclean_160 : (ptsTo (ab 0 + 160#64) .full (bs96.take 16) ∗
                            ptsTo (ab 0 + 176#64) .full ((bs96.drop 16).take 16) ∗
                            ptsTo (ab 0 + 192#64) .full ((bs96.drop 32).take 16) ∗
                            ptsTo (ab 0 + 208#64) .full ((bs96.drop 48).take 16) ∗
                            ptsTo (ab 0 + 224#64) .full ((bs96.drop 64).take 16) ∗
                            ptsTo (ab 0 + 240#64) .full (bs96.drop 80)) ⊢
                            |==> ptsToUninit (ab 0 + 160#64) 96 := by
                          have h96 : (ptsTo (ab 0 + 160#64) .full (bs96.take 16) ∗
                              ptsTo (ab 0 + 176#64) .full ((bs96.drop 16).take 16) ∗
                              ptsTo (ab 0 + 192#64) .full ((bs96.drop 32).take 16) ∗
                              ptsTo (ab 0 + 208#64) .full ((bs96.drop 48).take 16) ∗
                              ptsTo (ab 0 + 224#64) .full ((bs96.drop 64).take 16) ∗
                              ptsTo (ab 0 + 240#64) .full (bs96.drop 80)) = ptsTo (ab 0 + 160#64) .full bs96 := by
                            simpa [BitVec.add_assoc, BitVec.reduceAdd] using (split_96_to_6x16 (ab 0 + 160#64) hbs96).symm
                          rw [h96]; exact hbs96 ▸ AtomSep.ptsTo_uninit_of_full (ab 0 + 160#64) bs96
                        have hblk24 : VDec.IR.IRReaches protoSessionWithRecvChainIR callees ab post 24
                            [.i64 sretPtr, .i64 selfPtr]
                            (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
                             RustVecU8Own m.Block (ab 0 + 80#64) .full ch0.senderRatchetKeyPrivate ∗
                             VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
                             OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey ∗
                             ptsToUninit (ab 0 + 160#64) 96 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
                             ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                             ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                             ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                             ProtoChainSliceOwn m.Block bufPtr' .full (tl ++ [newRc]) ∗
                             ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
                             m.Block bufPtr' (104 * cap') ∗
                             SessionReceiverFrame m.Block selfPtr sd ∗
                             ptsToUninit sretPtr 344 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
                             ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
                             m.Heap pa4 sa4 ∗ roMem)
                            (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] 0) := by
                          dsimp only [RustVecU8Own]
                          ir_exists cap2; ir_exists ptr2; ir_pure_left ⟨_, hle2, h63_2, hne2, hbnd2⟩
                          simp only [BitVec.add_assoc, BitVec.reduceAdd]
                          have hfr_v2 : (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 cap2) ∗
                              ptsToU64 (ab 0 + 88#64) .full ptr2 ∗ ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 ch0.senderRatchetKeyPrivate.length)) ⊢
                              |==> ptsToUninit (ab 0 + 80#64) 24 := by
                            dsimp only [ptsToU64]
                            have h16 := (ptsTo_append (addr := ab 0 + 88#64) (dq := .full) (bs1 := leBytes64 ptr2) (bs2 := leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKeyPrivate.length)) (by simp)).symm
                            have h24 := (ptsTo_append (addr := ab 0 + 80#64) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap2)) (bs2 := leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKeyPrivate.length)) (by simp)).symm
                            simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h16 h24
                            rw [h16, h24]
                            exact (show (leBytes64 (BitVec.ofNat 64 cap2) ++ (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKeyPrivate.length))).length = 24 by simp) ▸
                              AtomSep.ptsTo_uninit_of_full (ab 0 + 80#64) _
                          have hblk26 : VDec.IR.IRReaches protoSessionWithRecvChainIR callees ab post 26
                              [.i64 sretPtr, .i64 selfPtr]
                              (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
                               ptsToUninit (ab 0 + 80#64) 24 ∗
                               VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
                               OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey ∗
                               ptsToUninit (ab 0 + 160#64) 96 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
                               ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                               ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                               ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                               ProtoChainSliceOwn m.Block bufPtr' .full (tl ++ [newRc]) ∗
                               ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
                               m.Block bufPtr' (104 * cap') ∗
                               SessionReceiverFrame m.Block selfPtr sd ∗
                               ptsToUninit sretPtr 344 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
                               ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
                               m.Heap pa4 sa4 ∗ roMem)
                              (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] 0) := by
                            have hblk28 : VDec.IR.IRReaches protoSessionWithRecvChainIR callees ab post 28
                                [.i64 sretPtr, .i64 selfPtr]
                                (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
                                 ptsToUninit (ab 0 + 80#64) 24 ∗
                                 VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
                                 ptsToUninit (ab 0 + 128#64) 32 ∗
                                 ptsToUninit (ab 0 + 160#64) 96 ∗ ptsToUninit (ab 0 + 256#64) 16 ∗
                                 ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                                 ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                                 ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                                 ProtoChainSliceOwn m.Block bufPtr' .full (tl ++ [newRc]) ∗
                                 ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
                                 m.Block bufPtr' (104 * cap') ∗
                                 SessionReceiverFrame m.Block selfPtr sd ∗
                                 ptsToUninit sretPtr 344 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
                                 ptsTo ckPtr dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) dqCk ck.index ∗
                                 m.Heap pa4 sa4 ∗ roMem)
                                (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sretPtr, .i64 selfPtr, .i64 theirEkPtr, .i64 ckPtr] 0) := by
                              ir_enter
                              ir_call (abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block (ab 0 + 104#64) ch0.messageKeys pa4 sa4 m.freeStackNeed))
                              · ir_steps
                                ir_sep_apply (merge_uninit_6 (ab 0))
                                have hpack_pop : (SessionReceiverFrame m.Block selfPtr sd ∗
                                    ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 cap') ∗
                                    ptsToU64 (selfPtr + 80#64) .full bufPtr' ∗
                                    ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
                                    ProtoChainSliceOwn m.Block bufPtr' .full (tl ++ [newRc]) ∗
                                    ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
                                    m.Block bufPtr' (104 * cap')) ⊢ SessionStructureOwn m.Block selfPtr .full finSd := by
                                  have hfin_rc : finSd.receiverChains = tl ++ [newRc] := by
                                    dsimp only [finSd]; rw [hchs]; simp only [show 5 ≤ (ch0 :: tl).length by omega, ↓reduceIte, List.tail_cons]
                                  dsimp only [SessionStructureOwn, SessionReceiverFrame, VecProtoChainOwn]
                                  rw [hfin_rc]
                                  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro (fun _ => ∃ₛ _, _) cap') Entails.rfl)))))
                                  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (sepExists_intro _ bufPtr') Entails.rfl)))))
                                  simp only [htl_app_len, show ¬(cap' = 0) by omega, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                  rw [pure_eq_emp hself344, pure_eq_emp ⟨by bv_omega, by omega, hcap'63, hbuf'104, hbuf'Ne, hbuf'Al, hbuf'Bnd⟩, emp_sepConj, emp_sepConj]
                                  sep_perm
                                ir_sep_apply hpack_pop
                                refine (hblk29 pa4 sa4 hpa4 hsa4).conseq ?_; dsimp only [roMem]; sep_perm
                              · exact ⟨ab 0 + 104#64, ch0.messageKeys, pa4, sa4, rfl⟩
                            cases hck0 : ch0.chainKey with
                            | none =>
                              dsimp only [OptProtoChainKeyOwn]
                              ir_exists ckt24; ir_pure_left ⟨_, hckt24⟩
                              ir_enter; ir_steps; ir_branch hlt; swap; · exfalso; revert hlt; decide
                              have hfr32 : (ptsToU64 (ab 0 + 128#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 128#64 + 8#64) .full ckt24) ⊢ |==> ptsToUninit (ab 0 + 128#64) 32 := by
                                dsimp only [ptsToU64]
                                have h32 := (ptsTo_append (addr := ab 0 + 128#64) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := ckt24) (by simp [hckt24])).symm
                                simp only [AtomSep.Pure.leBytes64_length] at h32; rw [h32]
                                exact (show (leBytes64 vecNoneNicheWord ++ ckt24).length = 32 by simp [hckt24]) ▸ AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64) _
                              ir_sep_rw [hfr32]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk28
                            | some ck0 =>
                              dsimp only [OptProtoChainKeyOwn]
                              ir_exists ckPad4; ir_pure_left ⟨_, hckPad4⟩
                              conv in (RustVecU8Own m.Block _ .full ck0.key) => dsimp only [RustVecU8Own]
                              ir_exists cap3; ir_exists ptr3; ir_pure_left ⟨_, hle3, h63_3, hne3, hbnd3⟩
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                              have hfr32 : (ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 cap3) ∗
                                  ptsToU64 (ab 0 + 136#64) .full ptr3 ∗ ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 ck0.key.length) ∗
                                  ptsToU32 (ab 0 + 152#64) .full ck0.index ∗ ptsTo (ab 0 + 156#64) .full ckPad4) ⊢ |==> ptsToUninit (ab 0 + 128#64) 32 := by
                                dsimp only [ptsToU64, ptsToU32]
                                have h8 := (ptsTo_append (addr := ab 0 + 152#64) (dq := .full) (bs1 := leBytes32 ck0.index) (bs2 := ckPad4) (by simp [hckPad4])).symm
                                have h16 := (ptsTo_append (addr := ab 0 + 144#64) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 ck0.key.length)) (bs2 := leBytes32 ck0.index ++ ckPad4) (by simp [hckPad4])).symm
                                have h24 := (ptsTo_append (addr := ab 0 + 136#64) (dq := .full) (bs1 := leBytes64 ptr3) (bs2 := leBytes64 (BitVec.ofNat 64 ck0.key.length) ++ (leBytes32 ck0.index ++ ckPad4)) (by simp [hckPad4])).symm
                                have h32 := (ptsTo_append (addr := ab 0 + 128#64) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap3)) (bs2 := leBytes64 ptr3 ++ (leBytes64 (BitVec.ofNat 64 ck0.key.length) ++ (leBytes32 ck0.index ++ ckPad4))) (by simp [hckPad4])).symm
                                simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd] at h8 h16 h24 h32
                                rw [h8, h16, h24, h32]
                                exact (show (leBytes64 (BitVec.ofNat 64 cap3) ++ (leBytes64 ptr3 ++ (leBytes64 (BitVec.ofNat 64 ck0.key.length) ++ (leBytes32 ck0.index ++ ckPad4)))).length = 32 by simp [hckPad4]) ▸ AtomSep.ptsTo_uninit_of_full (ab 0 + 128#64) _
                              ir_enter; ir_steps
                              by_cases hc3 : cap3 = 0
                              · subst hc3; simp only [↓reduceIte]
                                ir_branch hlt; swap; · exfalso; revert hlt; decide
                                ir_sep_rw [hfr32]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk28
                              · simp only [hc3, ↓reduceIte]
                                ir_branch hlt
                                · exfalso; have h := subPState_lt_one_false (by omega) h63_3; dsimp only [ConditionHolds] at h; rw [h] at hlt; exact Bool.noConfusion hlt
                                ir_enter; ir_steps
                                ir_sep_rw [AtomSep.ptsTo_uninit_of_full ptr3 ck0.key]
                                have hmb3 : (ptsToUninit ptr3 ck0.key.length ∗ ptsToUninit (ptr3 + BitVec.ofNat 64 ck0.key.length) (cap3 - ck0.key.length)) ⊢ ptsToUninit ptr3 cap3 := by
                                  conv_rhs => rw [show cap3 = ck0.key.length + (cap3 - ck0.key.length) by omega, ptsToUninit_add (by omega)]
                                  exact Entails.rfl
                                ir_sep_apply hmb3
                                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr3 cap3 pa4 sa4 m.freeStackNeed))
                                · ir_steps; ir_sep_rw [hfr32]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk28
                                · exact ⟨ptr3, cap3, pa4, sa4, rfl⟩
                          ir_enter; ir_steps
                          by_cases hc2 : cap2 = 0
                          · subst hc2; simp only [↓reduceIte]
                            ir_branch hz2; swap; · exfalso; revert hz2; decide
                            ir_sep_rw [hfr_v2]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk26
                          · simp only [hc2, ↓reduceIte]
                            ir_branch hz2
                            · exfalso; simp only [beq_iff_eq] at hz2
                              have := congrArg BitVec.toNat hz2; simp [BitVec.toNat_ofNat] at this; omega
                            ir_enter; ir_steps
                            ir_sep_rw [AtomSep.ptsTo_uninit_of_full ptr2 ch0.senderRatchetKeyPrivate]
                            have hmb2 : (ptsToUninit ptr2 ch0.senderRatchetKeyPrivate.length ∗ ptsToUninit (ptr2 + BitVec.ofNat 64 ch0.senderRatchetKeyPrivate.length) (cap2 - ch0.senderRatchetKeyPrivate.length)) ⊢ ptsToUninit ptr2 cap2 := by
                              conv_rhs => rw [show cap2 = ch0.senderRatchetKeyPrivate.length + (cap2 - ch0.senderRatchetKeyPrivate.length) by omega, ptsToUninit_add (by omega)]
                              exact Entails.rfl
                            ir_sep_apply hmb2
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr2 cap2 pa4 sa4 m.freeStackNeed))
                            · ir_steps; ir_sep_rw [hfr_v2]; exact VDec.IR.IRReaches.conseq (by sep_perm) hblk26
                            · exact ⟨ptr2, cap2, pa4, sa4, rfl⟩
                        have hfr_v1 : (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 cap1) ∗
                            ptsToU64 (ab 0 + 64#64) .full ptr1 ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length)) ⊢
                            |==> (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16) := by
                          dsimp only [ptsToU64]
                          have h16 := (ptsTo_append (addr := ab 0 + 64#64) (dq := .full) (bs1 := leBytes64 ptr1) (bs2 := leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKey.length)) (by simp)).symm
                          have h24 := (ptsTo_append (addr := ab 0 + 56#64) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap1)) (bs2 := leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKey.length)) (by simp)).symm
                          simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h16 h24
                          rw [h16, h24]
                          have h24u : ptsToUninit (ab 0 + 56#64) 24 = (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 16) := by
                            simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToUninit_add (addr := ab 0 + 56#64) (m := 8) (n := 16) (by decide)
                          rw [← h24u]
                          exact (show (leBytes64 (BitVec.ofNat 64 cap1) ++ (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 ch0.senderRatchetKey.length))).length = 24 by simp) ▸
                            AtomSep.ptsTo_uninit_of_full (ab 0 + 56#64) _
                        by_cases hc1 : cap1 = 0
                        · subst hc1
                          ir_branch hz1; swap; · exfalso; revert hz1; decide
                          simp only [BitVec.add_assoc, ↓reduceIte]
                          ir_sep_apply hjoin_ab96
                          ir_sep_apply (sepImp_mp_symm (ptsTo (ab 0 + 64#64) .full bs96)
                            (ptsToU64 (ab 0 + 64#64) .full ptr1 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length) ∗
                             emp ∗
                             RustVecU8Own m.Block (ab 0 + 80#64) .full ch0.senderRatchetKeyPrivate ∗
                             VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
                             OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey))
                          ir_sep_rw [hclean_160]
                          ir_sep_rw [hfr_v1]
                          exact VDec.IR.IRReaches.conseq (by dsimp only [roMem]; rw [hcl]; sep_cancel) hblk24
                        · ir_branch hz1
                          · exfalso; simp only [beq_iff_eq] at hz1
                            have := congrArg BitVec.toNat hz1; simp [BitVec.toNat_ofNat] at this; omega
                          simp only [BitVec.add_assoc, hc1, ↓reduceIte]
                          ir_sep_apply hjoin_ab96
                          ir_sep_apply (sepImp_mp_symm (ptsTo (ab 0 + 64#64) .full bs96)
                            (ptsToU64 (ab 0 + 64#64) .full ptr1 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 ch0.senderRatchetKey.length) ∗
                             (ptsTo ptr1 .full ch0.senderRatchetKey ∗
                              ptsToUninit (ptr1 + BitVec.ofNat 64 ch0.senderRatchetKey.length) (cap1 - ch0.senderRatchetKey.length) ∗
                              m.Block ptr1 cap1) ∗
                             RustVecU8Own m.Block (ab 0 + 80#64) .full ch0.senderRatchetKeyPrivate ∗
                             VecProtoMessageKeyOwn m.Block (ab 0 + 104#64) .full ch0.messageKeys ∗
                             OptProtoChainKeyOwn m.Block (ab 0 + 128#64) .full ch0.chainKey))
                          ir_sep_rw [hclean_160]
                          ir_enter; ir_steps
                          ir_sep_rw [AtomSep.ptsTo_uninit_of_full ptr1 ch0.senderRatchetKey]
                          have hmb1 : (ptsToUninit ptr1 ch0.senderRatchetKey.length ∗ ptsToUninit (ptr1 + BitVec.ofNat 64 ch0.senderRatchetKey.length) (cap1 - ch0.senderRatchetKey.length)) ⊢ ptsToUninit ptr1 cap1 := by
                            conv_rhs => rw [show cap1 = ch0.senderRatchetKey.length + (cap1 - ch0.senderRatchetKey.length) by omega, ptsToUninit_add (by omega)]
                            exact Entails.rfl
                          ir_sep_apply hmb1
                          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr1 cap1 pa4 sa4 m.freeStackNeed))
                          · ir_steps; ir_sep_rw [hfr_v1]
                            exact VDec.IR.IRReaches.conseq (by dsimp only [roMem]; rw [hcl]; sep_cancel) hblk24
                          · exact ⟨ptr1, cap1, pa4, sa4, rfl⟩
                      · exact ⟨bufPtr', (leBytes64 (BitVec.ofNat 64 cap1) ++ bs96) ++ tailBs, 0, 104, rfl⟩
                      · rw [hmv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 104 * (ch0 :: tl).length < 2 ^ 64)]
                        refine ⟨by simp, rfl, by simp [hbs96, htailBs, htl_app_len, hchs]; omega,
                          by simp [hbs96, htailBs, htl_app_len, hchs]; omega,
                          by simp; omega,
                          by simp [hbs96, htailBs, htl_app_len, hchs]; omega⟩
                  ir_steps
                  by_cases hfull : sd.receiverChains.length = cap
                  · ir_branch heq
                    swap; · exfalso; rw [hfull] at heq; simp at heq
                    have hmax_req := hgrow_cap cap hfull
                    by_cases hc0 : cap = 0
                    · subst hc0; simp only [↓reduceIte]
                      have hlen0' : sd.receiverChains.length = 0 := hfull
                      have hchs_nil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hlen0'
                      ir_enter
                      ir_call (abiCallSpec 1 0 (rawVecGrowOneFreshSpec m.Heap m.Block (selfPtr + 72#64) bufPtr 104 pa3 sa3 m.mallocStackNeed))
                      · ir_exists newBuf; ir_pure_left ⟨hnbNe, hnbAl, hnbBnd⟩
                        ir_steps
                        have hcg_p : mallocPhysCost (104 * 4) ≤ SessionBuild6a.chainGrowPhysNeed 0 := Nat.le_max_left _ _
                        have hcg_s : mallocSlotsCost (104 * 4) ≤ SessionBuild6a.chainGrowSlotsNeed 0 := Nat.le_max_left _ _
                        have hnbAl8 : newBuf.toNat % 8 = 0 := by omega
                        refine (hblk7 4 newBuf (pa3 - mallocPhysCost (104 * 4)) (sa3 - mallocSlotsCost (104 * 4))
                            (by omega) (by decide) hnbNe (by decide) hnbAl8 hnbBnd.2
                            (by dsimp only [pa3, pa2, pa1]; rw [hlen0'] at hpn; omega)
                            (by dsimp only [sa3, sa2, sa1]; rw [hlen0'] at hsln; omega)).conseq ?_
                        rw [hchs_nil]; dsimp only [ProtoChainSliceOwn, roMem]
                        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                      · exact Or.inl ⟨selfPtr + 72#64, bufPtr, pa3, sa3, rfl⟩
                      · have hcg_p : mallocPhysCost (104 * 4) ≤ SessionBuild6a.chainGrowPhysNeed 0 := Nat.le_max_left _ _
                        have hcg_s : mallocSlotsCost (104 * 4) ≤ SessionBuild6a.chainGrowSlotsNeed 0 := Nat.le_max_left _ _
                        exact ⟨rfl, by bv_omega, hmax_req,
                          by dsimp only [pa3, pa2, pa1]; rw [hlen0'] at hpn; omega,
                          by dsimp only [sa3, sa2, sa1]; rw [hlen0'] at hsln; omega⟩
                    · simp only [hc0, ↓reduceIte]
                      ir_sep_apply (unpack_protoChainSlice_any m.Block sd.receiverChains bufPtr (by omega))
                      ir_exists oldBs; ir_exists Hold; ir_pure_left ⟨holdBs, hpack_old⟩
                      have huninit_eq : ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap - sd.receiverChains.length)) =
                          ptsToUninit (bufPtr + BitVec.ofNat 64 oldBs.length) (104 * cap - oldBs.length) := by
                        rw [holdBs, hfull, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
                      rw [huninit_eq]
                      ir_enter
                      ir_call (abiCallSpec 1 0 (rawVecGrowOneGrowSpec m.Heap m.Block (selfPtr + 72#64) bufPtr 104 cap oldBs pa3 sa3 (Nat.max 64 m.reallocStackNeed)))
                      · ir_exists newBuf; ir_pure_left ⟨hnbNe, hnbAl16, _, hnbBnd⟩
                        ir_steps
                        let newCap := rawVecGrowOneCap cap
                        have hcap_plus1 : sd.receiverChains.length + 1 ≤ newCap :=
                          Nat.le_trans (by omega : sd.receiverChains.length + 1 ≤ 2 * cap) (Nat.le_max_left (2 * cap) 4)
                        have hnbAl8 : newBuf.toNat % 8 = 0 := by omega
                        have hnew104_lt63 : 104 * newCap < 2 ^ 63 := by
                          have : MAX_MALLOC_REQ < 2 ^ 63 := by decide
                          omega
                        have hnewCap_lt63 : newCap < 2 ^ 63 := by omega
                        ir_sep_apply (hpack_old newBuf (by omega))
                        have huninit_new : ptsToUninit (newBuf + BitVec.ofNat 64 oldBs.length) (104 * newCap - oldBs.length) =
                            ptsToUninit (newBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (newCap - sd.receiverChains.length)) := by
                          rw [holdBs, Nat.mul_sub]
                        rw [huninit_new]
                        have hcg_p : reallocPhysCost (104 * rawVecGrowOneCap cap) ≤ SessionBuild6a.chainGrowPhysNeed cap := Nat.le_max_right _ _
                        have hcg_s : reallocSlotsCost (104 * rawVecGrowOneCap cap) ≤ SessionBuild6a.chainGrowSlotsNeed cap := Nat.le_max_right _ _
                        refine (hblk7 newCap newBuf
                            (pa3 - reallocPhysCost (104 * newCap) + VerifiedLibraries.Mallocng.Pure.freePhysRefund (104 * cap))
                            (sa3 - reallocSlotsCost (104 * newCap))
                            hcap_plus1 hnewCap_lt63 hnbNe hnew104_lt63 hnbAl8 hnbBnd
                            (by dsimp only [pa3, pa2, pa1, newCap]; rw [hfull] at hpn; omega)
                            (by dsimp only [sa3, sa2, sa1, newCap]; rw [hfull] at hsln; omega)).conseq ?_
                        dsimp only [roMem]; simp only [BitVec.add_assoc]; sep_perm
                      · exact Or.inr ⟨selfPtr + 72#64, bufPtr, cap, oldBs, pa3, sa3, rfl⟩
                      · have hcg_p : reallocPhysCost (104 * rawVecGrowOneCap cap) ≤ SessionBuild6a.chainGrowPhysNeed cap := Nat.le_max_right _ _
                        have hcg_s : reallocSlotsCost (104 * rawVecGrowOneCap cap) ≤ SessionBuild6a.chainGrowSlotsNeed cap := Nat.le_max_right _ _
                        exact ⟨rfl, by bv_omega, by omega, hbufNe, by omega, hmax_req,
                          by dsimp only [pa3, pa2, pa1]; rw [hfull] at hpn; omega,
                          by dsimp only [sa3, sa2, sa1]; rw [hfull] at hsln; omega⟩
                  · ir_branch heq
                    · exfalso
                      simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : sd.receiverChains.length < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at heq
                      exact hfull heq
                    have hc_ne0 : cap ≠ 0 := by omega
                    simp only [hc_ne0, ↓reduceIte]
                    refine (hblk7 cap bufPtr pa3 sa3 (by omega) hcap63 hbufNe hbuf104 hbufAl hbufBnd
                        (by dsimp only [pa3, pa2, pa1]; omega) (by dsimp only [sa3, sa2, sa1]; omega)).conseq ?_
                    dsimp only [roMem]; sep_perm
                · exact ⟨tmpBuf, 33, pa3, sa3, rfl⟩
              · exact ⟨.full, theirEk.serialize, rfl⟩
              · exact ⟨by simpa using hpub33, by simpa using hpubBnd.2, by simpa using htmpBnd⟩
            · exact ⟨pa2, sa2, rfl⟩
            · exact ⟨by decide, by decide, by decide, by decide,
                by change mallocPhysCost 33 ≤ pa2; dsimp only [pa2, pa1]; omega,
                by change mallocSlotsCost 33 ≤ sa2; dsimp only [sa2, sa1]; omega⟩
          · exact rfl
        · exact ⟨theirEkPtr, dqEk, theirEk, pa1, sa1, rfl⟩
        · exact ⟨by bv_solve, by dsimp only [pa1]; omega, by dsimp only [sa1]; omega⟩
      · exact ⟨physAvail, slotsAvail, rfl⟩
      · exact ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 32 ≤ physAvail; omega, by change mallocSlotsCost 32 ≤ slotsAvail; omega⟩
    · exact rfl
  intro rb reqStack hsp hstack_ge
  have h1 := hspec0 rb reqStack hsp (by dsimp only [spec0, mcs, sessionStateWithReceiverChainExactSpec] at hstack_ge ⊢; omega)
  refine AtomSep.Reaches.mono_pre ?_ h1
  dsimp only [spec0, baseSpec, roMem, sessionStateWithReceiverChainExactSpec]
  have hro_both : ctx ⊢ ctx ∗ roMem := by
    conv_lhs => rw [AtomSep.pers_dup ctx]
    refine AtomSep.sepConj_mono Entails.rfl ?_
    conv_lhs => rw [AtomSep.pers_dup ctx]
    exact AtomSep.sepConj_mono hcst1d0 hlog
  sep_rw [hro_both]; dsimp only [roMem]; sep_perm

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
