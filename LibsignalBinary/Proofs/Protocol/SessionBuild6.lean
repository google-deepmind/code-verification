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
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.SessionBuild6b

/-!
# `SessionState::with_receiver_chain` (`Protocol.SessionBuild6`, `P059`)

Proves `0-sorry` `AbiCallOk` contracts (`session_state_with_receiver_chain_exact_atom_ok`,
`session_state_with_receiver_chain_exact_sym_ok`, `session_state_with_receiver_chain_atom_ok`,
and `session_state_with_receiver_chain_sym_ok`) for `P059` `SessionState::with_receiver_chain`
(`0x265c7c`, `248` insns total / `206` live under `MaxLogOffCtx pl`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved StackBelow CodeAtomLoaded RODataAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro
  emp_sepConj sepConj_mono_left sepConj_mono_right
  sepImp_mp_symm bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memmoveAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey ChainKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolAllocDropCtx
  ro_alias_cst16_off1d0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainKeyData ProtoChainData ProtoSessionData
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo
  reaches_strip_alloc_pure
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
  reloc_sessionStructure memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  dealloc_no_refund_in_rt reaches_bind_framed reaches_push_past_ctx_regs exact_vecU8_own
)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (
  sessionWithReceiverChainAtom sessionStateWithReceiverChainSym
  chainGrow_le_max5_of_le5
  sessionStateWithReceiverChainExactPhysNeed sessionStateWithReceiverChainExactSlotsNeed
  sessionStateWithReceiverChainPhysNeed sessionStateWithReceiverChainSlotsNeed
  sessionStateWithReceiverChainStackNeed
  sessionStateWithReceiverChainSpec sessionStateWithReceiverChainExactSpec
  recvChains_exact_eq_drop_of_le5 SessionReceiverFrame protoChainSliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionBuild6b (
  with_receiver_pop_front with_receiver_reserve_one
)
open LibsignalBinary.Generated.Protocol (
  cst16_off170Atom cst16_off1d0Atom cst16_off1d0AtomId
)

/-! ## 1. Pure & Framing Helpers -/

private theorem reaches_extract_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left hk)

private theorem le128_pair_32 {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero]
  have h16 : List.take 16 (List.drop 16 bs) = List.drop 16 bs :=
    List.take_of_length_le (by simp [h32])
  rw [h16, List.take_append_drop]

private theorem add_self_off_bnd {p : BitVec 64} {off k : Nat}
    (hp : p.toNat + 344 ≤ 2 ^ 64) (ho : off < 2 ^ 64 := by decide)
    (hk : off + k ≤ 344 := by decide) :
    (p + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  by_cases hk0 : k = 0
  · subst hk0; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
    have hlt : p.toNat + (BitVec.ofNat 64 off).toNat < 2 ^ 64 := by rw [hoff]; omega
    rw [BitVec.toNat_add_of_lt hlt, hoff]; omega

private theorem slot_off_bnd {bufPtr : BitVec 64} {len cap' off k : Nat}
    (hcap : len + 1 ≤ cap') (hbuf : bufPtr.toNat + 104 * cap' ≤ 2 ^ 64)
    (hk : off + k ≤ 104 := by decide) :
    ((bufPtr + BitVec.ofNat 64 (104 * len)) + BitVec.ofNat 64 off).toNat + k ≤ 2 ^ 64 := by
  have heq : (bufPtr + BitVec.ofNat 64 (104 * len)) + BitVec.ofNat 64 off =
      bufPtr + BitVec.ofNat 64 (104 * len + off) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [heq]
  by_cases hk0 : k = 0
  · subst hk0; have := (bufPtr + BitVec.ofNat 64 (104 * len + off)).isLt; omega
  · have ho_lt : 104 * len + off < 2 ^ 64 := by omega
    have hoff : (BitVec.ofNat 64 (104 * len + off)).toNat = 104 * len + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]
    have hlt : bufPtr.toNat + (BitVec.ofNat 64 (104 * len + off)).toNat < 2 ^ 64 := by
      rw [hoff]; omega
    rw [BitVec.toNat_add_of_lt hlt, hoff]; omega

private theorem madd_slot_ptr (bufPtr : BitVec 64) (len : Nat) :
    let w8 := BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)
    bufPtr + BitVec.ofNat 64 len * w8 = bufPtr + BitVec.ofNat 64 (104 * len) ∧
    BitVec.ofNat 64 len * w8 + bufPtr = bufPtr + BitVec.ofNat 64 (104 * len) := by
  intro w8
  have hmul : BitVec.ofNat 64 len * w8 = BitVec.ofNat 64 (104 * len) := by
    change BitVec.ofNat 64 len * BitVec.ofNat 64 104 = BitVec.ofNat 64 (104 * len)
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  rw [hmul]
  exact ⟨rfl, BitVec.add_comm _ _⟩

private theorem slt_five_eq_true_iff {len : Nat} (h63 : len < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 len) 5#64 = true ↔ len < 5 := by
  have htn : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (5#64 : BitVec 64).toNat = 5 from rfl,
    decide_eq_true_eq]
  omega

private theorem pack_newRc_chainOwn (block : BitVec 64 → Nat → SepProp)
    (bufPtr pubBuf ckBuf : BitVec 64) (len cap' : Nat)
    (theirEk : PublicKey) (ck : ChainKey) (padCk : List (BitVec 8))
    (hcap : len + 1 ≤ cap') (hbuf : bufPtr.toNat + 104 * cap' ≤ 2 ^ 64)
    (hpub33 : theirEk.serialize.length = 33) (hpubNe : pubBuf ≠ 0#64)
    (hpubBnd : pubBuf.toNat + 33 ≤ 2 ^ 64) (hck32 : (keyToBytes32 ck.key).length = 32)
    (hckNe : ckBuf ≠ 0#64) (hckBnd : ckBuf.toNat + 32 ≤ 2 ^ 64) (hpadCk : padCk.length = 4) :
    let slotPtr := bufPtr + BitVec.ofNat 64 (104 * len)
    (ptsTo slotPtr .full (leBytes64 33#64 ++ leBytes64 pubBuf) ∗
     ptsTo (slotPtr + 0x10#64) .full (leBytes64 33#64 ++ leBytes64 0#64) ∗
     ptsTo (slotPtr + 0x20#64) .full
       (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) ++ leBytes64 0#64) ∗
     ptsTo (slotPtr + 0x30#64) .full
       (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))) ∗
     ptsTo (slotPtr + 0x40#64) .full (leBytes128 (word128OfBytesLE cst16_off1d0Atom.bytes 0)) ∗
     ptsTo (slotPtr + 0x50#64) .full
       (leBytes64 ckBuf ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64))) ∗
     ptsTo (slotPtr + 0x60#64) .full (leBytes32 ck.index) ∗ ptsTo (slotPtr + 0x64#64) .full padCk ∗
     ptsTo pubBuf .full theirEk.serialize ∗ block pubBuf 33 ∗
     ptsTo ckBuf .full (keyToBytes32 ck.key) ∗ block ckBuf 32) ⊢
    ProtoChainOwn block (bufPtr + BitVec.ofNat 64 (104 * len)) .full
      (ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))) := by
  dsimp only
  have hsl_0 : (bufPtr + BitVec.ofNat 64 (104 * len)).toNat + 104 ≤ 2 ^ 64 := by
    have h := slot_off_bnd hcap hbuf (off := 0) (k := 104)
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl; rwa [h0, BitVec.add_zero] at h
  have hsl_18 := slot_off_bnd hcap hbuf (off := 0x18) (k := 24)
  have hsl_30 := slot_off_bnd hcap hbuf (off := 0x30) (k := 24)
  have hsl_48_24 := slot_off_bnd hcap hbuf (off := 0x48) (k := 24)
  have hsl_48_32 := slot_off_bnd hcap hbuf (off := 0x48) (k := 32)
  generalize bufPtr + BitVec.ofNat 64 (104 * len) = slotPtr
    at hsl_0 hsl_18 hsl_30 hsl_48_24 hsl_48_32 ⊢
  have hcst_q0 : leBytes128 (word128OfBytesLE cst16_off1d0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide
  have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  have hw8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
  have hw32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
  have hsplit_pair64 : ∀ (p : BitVec 64) (a b : BitVec 64),
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := fun p a b =>
    ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [hcst_q0, hw1, hw8, hw32, hsplit_pair64 slotPtr, hsplit_pair64 (slotPtr + 0x10#64),
      hsplit_pair64 (slotPtr + 0x20#64), hsplit_pair64 (slotPtr + 0x30#64),
      hsplit_pair64 (slotPtr + 0x40#64), hsplit_pair64 (slotPtr + 0x50#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv_pub := exact_vecU8_own (block := block) (hdrPtr := slotPtr) (bufPtr := pubBuf)
    (bs := theirEk.serialize) (n := 33) (by omega) hpub33 (by decide) (by decide) hpubNe hpubBnd
  have hv_priv : (ptsToU64 (slotPtr + 0x18#64) .full 0#64 ∗
      ptsToU64 (slotPtr + 0x20#64) .full 1#64 ∗ ptsToU64 (slotPtr + 0x28#64) .full 0#64) ⊢
      RustVecU8Own block (slotPtr + 0x18#64) .full [] := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨hsl_18, Nat.le_refl 0, by decide, by decide, by decide⟩, emp_sepConj]; sep_perm
  have hv_mk : (ptsToU64 (slotPtr + 0x30#64) .full 0#64 ∗
      ptsToU64 (slotPtr + 0x38#64) .full 8#64 ∗ ptsToU64 (slotPtr + 0x40#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block (slotPtr + 0x30#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨hsl_30, Nat.le_refl 0, by decide, by decide,
          by decide, by decide, by decide⟩, emp_sepConj]; sep_perm
  have hv_ck := exact_vecU8_own (block := block) (hdrPtr := slotPtr + 0x48#64) (bufPtr := ckBuf)
    (bs := keyToBytes32 ck.key) (n := 32) hsl_48_24 hck32 (by decide) (by decide)
    hckNe hckBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv_ck
  have hv_optCk : (RustVecU8Own block (slotPtr + 0x48#64) .full (keyToBytes32 ck.key) ∗
      ptsTo (slotPtr + 0x60#64) .full (leBytes32 ck.index) ∗ ptsTo (slotPtr + 0x64#64) .full padCk) ⊢
      OptProtoChainKeyOwn block (slotPtr + 0x48#64) .full (some (.ofChainKey ck)) := by
    dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ padCk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨hsl_48_32, hpadCk⟩, emp_sepConj]; sep_perm
  dsimp only [ProtoChainOwn]
  rw [pure_eq_emp hsl_0, emp_sepConj]
  sep_rw [hv_pub]; sep_rw [hv_priv]; sep_rw [hv_mk]; sep_rw [hv_ck]; sep_rw [hv_optCk]
  sep_perm

/-! ## 2. Shared Epilogue (`+0x390 .. +0x3bc`) & Main `AbiCallOk` Contracts -/

private theorem split_slot_rem (slotPtr bufPtr : BitVec 64) {len cap' : Nat}
    (hsl : slotPtr = bufPtr + BitVec.ofNat 64 (104 * len))
    (hcap : len + 1 ≤ cap') (h63 : 104 * cap' < 2 ^ 63) :
    ptsToUninit slotPtr (104 * (cap' - len)) =
    (ptsToUninit slotPtr 16 ∗
     ptsToUninit (slotPtr + 0x10#64) 16 ∗
     ptsToUninit (slotPtr + 0x20#64) 16 ∗
     ptsToUninit (slotPtr + 0x30#64) 16 ∗
     ptsToUninit (slotPtr + 0x40#64) 16 ∗
     ptsToUninit (slotPtr + 0x50#64) 16 ∗
     ptsToUninit (slotPtr + 0x60#64) 4 ∗
     ptsToUninit (slotPtr + 0x64#64) 4 ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
  have hsz : 104 * (cap' - len) = 104 + 104 * (cap' - (len + 1)) := by omega
  have hbnd : 104 + 104 * (cap' - (len + 1)) ≤ 2 ^ 64 := by omega
  have hoff : slotPtr + 104#64 = bufPtr + BitVec.ofNat 64 (104 * (len + 1)) := by
    rw [hsl, BitVec.add_assoc]; apply congrArg (bufPtr + ·)
    have h104 : (104#64 : BitVec 64) = BitVec.ofNat 64 104 := rfl
    rw [h104, ← BitVec.ofNat_add, show 104 * len + 104 = 104 * (len + 1) by omega]
  rw [hsz, ptsToUninit_add hbnd, hoff,
      ptsToUninit_add (addr := slotPtr) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64 + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64 + 16#64 + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := slotPtr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem stack_sub_bounds {r m f req : Nat}
    (h : 480 + Nat.max (Nat.max 64 r) (Nat.max m f) ≤ req) :
    368 ≤ req ∧ 112 + Nat.max (Nat.max 64 r) m ≤ req - 368 ∧ 48 + f ≤ req - 368 := by
  have h1 : m ≤ Nat.max m f := Nat.le_max_left _ _
  have h2 : f ≤ Nat.max m f := Nat.le_max_right _ _
  have h3 : Nat.max 64 r ≤ Nat.max (Nat.max 64 r) (Nat.max m f) := Nat.le_max_left _ _
  have h4 : Nat.max m f ≤ Nat.max (Nat.max 64 r) (Nat.max m f) := Nat.le_max_right _ _
  have h5 : Nat.max (Nat.max 64 r) m ≤ Nat.max (Nat.max 64 r) (Nat.max m f) :=
    Nat.max_le.mpr ⟨h3, Nat.le_trans h1 h4⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem budget_chain_bounds {avail need c32 c33 cgrow a4 : Nat}
    (hneed : c32 + 2 * c33 + cgrow ≤ need) (havail : need ≤ avail)
    (ha4 : avail - c32 - c33 - c33 - cgrow ≤ a4) :
    c32 ≤ avail ∧ c33 ≤ avail - c32 ∧ c33 ≤ avail - c32 - c33 ∧
    cgrow ≤ avail - c32 - c33 - c33 ∧ avail - need ≤ a4 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem with_receiver_finish_epilogue {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb rbE : MachineRegs)
    (dqEk dqCk : Dfrac) (newSd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (reqStack physAvail slotsAvail physNeed slotsNeed pa4 sa4 : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_al : (rb.sp - 368#64).toNat % 16 = 0)
    (hreq368 : 368 ≤ reqStack) (hsp_req : reqStack ≤ rb.sp.toNat)
    (hsret344 : rb.x8.toNat + 344 ≤ 2 ^ 64) (hself344 : rb.x0.toNat + 344 ≤ 2 ^ 64)
    (hck36 : rb.x2.toNat + 36 ≤ 2 ^ 64)
    (hpa4 : physAvail - physNeed ≤ pa4) (hsa4 : slotsAvail - slotsNeed ≤ sa4)
    (hsp_e : rbE.sp = rb.sp - 368#64) (hx19_e : rbE.x19 = rb.x0)
    (hx20_e : rbE.x20 = rb.x8) (hx27_e : rbE.x27 = rb.x27) (hsimd_e : SimdCsEq rb rbE) :
    Reaches onExit (pl.atomAddr sessionWithReceiverChainAtom.id + 0x390#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow (rb.sp - 368#64) (reqStack - 368) ∗
        ptsToUninit (rb.sp - 368#64) 56 ∗ ptsToUninit ((rb.sp - 368#64) + 56#64) 104 ∗
        ptsToUninit ((rb.sp - 368#64) + 160#64) 96 ∗ ptsToUninit ((rb.sp - 368#64) + 256#64) 16 ∗
        ptsTo ((rb.sp - 368#64) + 272#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 368#64) + 288#64) .full (leBytes64 rb.x28) ∗
        ptsToUninit ((rb.sp - 368#64) + 296#64) 8 ∗
        ptsTo ((rb.sp - 368#64) + 304#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 368#64) + 320#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 368#64) + 336#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 368#64) + 352#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit rb.x8 344 ∗ SessionStructureOwn m.Block rb.x0 .full newSd ∗
        PublicKeyAt rb.x1 dqEk theirEk ∗ ptsTo rb.x2 dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (rb.x2 + 0x20#64) dqCk ck.index ∗ m.Heap pa4 sa4)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp reqStack ∗
        ∃ₛ pa sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureOwn m.Block rb.x8 .full newSd ∗ ptsToUninit rb.x0 344 ∗
          PublicKeyAt rb.x1 dqEk theirEk ∗ ChainKeyAt rb.x2 dqCk ck ∗
          m.Heap pa sa) := by
  have hv39c := hpl.no_veneers sessionWithReceiverChainAtom.id 0x39c
  have _ := hsp; have _ := hsp_al; have _ := hreq368; have _ := hsp_req
  have hrE : rbE = { rbE with sp := rb.sp - 368#64, x19 := rb.x0, x20 := rb.x8, x27 := rb.x27 } := by
    cases rbE; dsimp only at hsp_e hx19_e hx20_e hx27_e
    subst hx19_e hx20_e; cases hsp_e; cases hx27_e; rfl
  rw [hrE]
  have hreloc := reloc_sessionStructure m.Block .full newSd rb.x0 rb.x8 hsret344
  dsimp only at hreloc
  sep_rw [hreloc]
  refine reaches_push_past_ctx_regs ?_
  sym_open_inv as ⟨raw344, hraw344⟩
  sym_steps to 0x39c
  have hsret_bnd' : rb.x8.toNat ≤ 18446744073709551272 := by omega
  have hself_bnd' : rb.x0.toNat ≤ 18446744073709551272 := by omega
  sym_call (memcpy_in_rt .full raw344 hpl hrt)
  have hsimd_mc := simdCsEq_step hsimd_e ‹CalleeSavedPreserved _ _›
  have hwand : (ptsTo rb.x8 .full raw344 ∗
      (ptsTo rb.x8 .full raw344 -∗ SessionStructureOwn m.Block rb.x8 .full newSd)) ⊢
      SessionStructureOwn m.Block rb.x8 .full newSd := sepImp_mp_symm _ _
  sep_rw [hwand]
  refine reaches_forget_ptsTo rb.x0 344 (by sep_frame; exact Entails.rfl) hraw344 ?_
  refine reaches_push_past_ctx_regs ?_
  refine reaches_push_past_ctx_regs ?_
  sym_steps
  stack_frame join (rb.sp - 368#64)
  sym_stack_free
  rcases simdCsEq_v8_15 hsimd_mc with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa4)
  refine Entails.trans ?_ (sepExists_intro _ sa4)
  dsimp only [ChainKeyAt]
  rw [pure_eq_emp ⟨hpa4, hsa4⟩, pure_eq_emp hck36, emp_sepConj, emp_sepConj]
  sep_cancel

set_option maxHeartbeats 400000 in
theorem session_state_with_receiver_chain_exact_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hgrow_cap : ∀ cap, sd.receiverChains.length = cap → 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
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
  have hcode : ctx ⊢ CodeAtomLoaded sessionWithReceiverChainAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hro1d0 : ctx ⊢ RODataAtomLoaded cst16_off1d0Atom pl :=
    Entails.trans hro170 (ro_alias_cst16_off1d0 hpl)
  have hcst1d0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off1d0AtomId) .discarded cst16_off1d0Atom.bytes :=
    Entails.trans hro1d0 (Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide))
  have hv34 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x34
  have hv40 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x40
  have hv58 := hpl.no_veneers sessionWithReceiverChainAtom.id 0x58
  have hv7c := hpl.no_veneers sessionWithReceiverChainAtom.id 0x7c
  have hv8c := hpl.no_veneers sessionWithReceiverChainAtom.id 0x8c
  have hva0 := hpl.no_veneers sessionWithReceiverChainAtom.id 0xa0
  have hvb0 := hpl.no_veneers sessionWithReceiverChainAtom.id 0xb0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  intro rb reqStack hsp hstack_ge
  dsimp only [sessionStateWithReceiverChainExactSpec] at hstack_ge
  dsimp only [sessionStateWithReceiverChainExactPhysNeed,
    sessionStateWithReceiverChainExactSlotsNeed, sessionStateWithReceiverChainStackNeed] at hpn hsln hsn
  rcases stack_sub_bounds (Nat.le_trans hsn hstack_ge) with ⟨hreq368, hgrow_le, hfree_le⟩
  dsimp only [sessionStateWithReceiverChainExactSpec]
  have hfold_sd : SessionStructureOwn m.Block selfPtr .full sd =
      (⌜selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SessionReceiverFrame m.Block selfPtr sd ∗
       VecProtoChainOwn m.Block (selfPtr + 0x48#64) .full sd.receiverChains) := by
    dsimp only [SessionStructureOwn, SessionReceiverFrame]; sep_perm
  rw [hfold_sd]; dsimp only [ChainKeyAt]
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, _hsretAl, hsret344, hpAvail, hsAvail, hself344, hck36⟩
  subst hx8 hx0 hx1 hx2
  rcases budget_chain_bounds hpn hpAvail (Nat.le_refl _) with ⟨hp_c32, hp_c33_1, hp_c33_2, hp_cg, _⟩
  rcases budget_chain_bounds hsln hsAvail (Nat.le_refl _) with ⟨hs_c32, hs_c33_1, hs_c33_2, hs_cg, _⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hpub33 : theirEk.serialize.length = 33 := by simp [PublicKey.serialize, theirEk.bytes.toList_length]
  have hsp_ge_req : StackBelow rb.sp reqStack ⊢ ⌜reqStack ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp reqStack := by
    rw [Carbon.stackBelow_split_bottom (sp := rb.sp) (Nat.le_refl reqStack), Nat.sub_self, ptsToUninit_zero]
    sep_perm
  refine reaches_extract_pure (φ := reqStack ≤ rb.sp.toNat)
    (by sep_rw [hsp_ge_req]; sep_frame; exact Entails.rfl) fun hsp_req => ?_
  sym_stack_alloc 368
  have hsp_al : (rb.sp - 368#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 368 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 368) % 16 = 0; omega
  have hsp_bnd : (rb.sp - 368#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 368 ≤ rb.sp.toNat; omega)]
    have := rb.sp.isLt; change (rb.sp.toNat - 368) + 368 ≤ 2 ^ 64; omega
  stack_frame split (rb.sp - 368#64) [56, 104, 96, 16, 16, 8, 8, 16, 16, 16, 16]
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
    exact ⟨by decide, by decide, by decide, by decide, hp_c32, hs_c32⟩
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
    rw [le128_pair_32 hck32]
    -- 2. `theirEk.serialize` (`+0x058`) + `__rust_alloc(33, 1)` + `memcpy` + `dealloc` (`+0x05c .. +0x0b4`)
    have hp_pub_ser : mallocPhysCost 33 ≤ pa1 ∧ mallocSlotsCost 33 ≤ sa1 := ⟨hp_c33_1, hs_c33_1⟩
    sym_bind_regs rbPrePub
    have hsimd2' : SimdCsEq rb rbPrePub := simdCsEq_v8_15 hsimd2
    sym_call (public_key_serialize_sym_ok m rb.x1 dqEk theirEk pa1 sa1 hpl rt hcore hrt hm)
    have hsimd3 := simdCsEq_step hsimd2' ‹CalleeSavedPreserved _ _›
    let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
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
      exact ⟨by decide, by decide, by decide, by decide, hp_c33_2, hs_c33_2⟩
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
      have hpubBnd' : rb_ret.x0.toNat ≤ 18446744073709551583 :=
        Nat.le_of_add_le_add_right (b := 33) hpubBnd
      have htmpPubBnd' : tmpPubBuf.toNat ≤ 18446744073709551583 :=
        Nat.le_of_add_le_add_right (b := 33) htmpPubBnd
      sym_call (memcpy_in_rt .full theirEk.serialize hpl hrt)
      have hsimd6 := simdCsEq_step hsimd5 ‹CalleeSavedPreserved _ _›
      refine reaches_forget_ptsTo tmpPubBuf 33 (by sep_frame; exact Entails.rfl) hpub33 ?_
      refine reaches_push_past_ctx_regs ?_
      sym_steps to 0xb0
      sym_call (dealloc_no_refund_in_rt m tmpPubBuf 33 pa3 sa3 hpl hrt hm)
      have hsimd7 := simdCsEq_step hsimd6 ‹CalleeSavedPreserved _ _›
      -- 3. Reserve 1 slot in `sd.receiverChains` (`+0x0b4 .. +0x0c4`)
      sym_bind_regs rbPreRes
      let growStack := 112 + Nat.max (Nat.max 64 m.reallocStackNeed) m.mallocStackNeed
      rw [Carbon.stackBelow_split_bottom (sp := rb.sp - 368#64) hgrow_le]
      refine reaches_extract_pure (φ := reqStack - 368 ≤ (rb.sp - 368#64).toNat)
        (by sep_frame; exact Entails.rfl) fun hsp_rem => ?_
      have hsb_res_back :
          (StackBelow (rb.sp - 368#64) growStack ∗
            ptsToUninit (rb.sp - 368#64 - BitVec.ofNat 64 (reqStack - 368))
              (reqStack - 368 - growStack)) ⊢
          StackBelow (rb.sp - 368#64) (reqStack - 368) := by
        rw [Carbon.stackBelow_split_bottom (sp := rb.sp - 368#64) hgrow_le]
        sep_cancel
      have hres := with_receiver_reserve_one m pa3 sa3 hpl hcode hdrop hrt hm
        (rb.sp - 368#64) rb.x0 rbPreRes sd.receiverChains hsp_al hgrow_cap
        hp_cg hs_cg rfl rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hres ?_
      sym_open_inv as ⟨rbRes, cap', bufPtr, pa4, sa4,
        hcsRes, hx21_res, hcap_ge, hcap63, h104_63, hbufNe, hbufAl, hbufBnd, hpa4_ge, hsa4_ge⟩
      sep_rw [hsb_res_back]
      refine reaches_push_past_ctx_regs ?_
      have hsimd8 : SimdCsEq rb rbRes := simdCsEq_step hsimd7 hcsRes
      let len := sd.receiverChains.length
      have hrbRes : rbRes =
          { rbRes with sp := rb.sp - 368#64, x19 := rb.x0, x20 := rb.x8, x21 := BitVec.ofNat 64 len
                       x23 := ckBuf, x24 := 33#64, x25 := pubBuf, x26 := BitVec.zeroExtend 64 ck.index
                       x27 := rb.x27, x29 := (rb.sp - 368#64) + 272#64 } := by
        cases rbRes
        have hspR := hcsRes.sp_eq; have hx19R := hcsRes.x19_eq; have hx20R := hcsRes.x20_eq
        have hx21R := hcsRes.x21_eq; have hx23R := hcsRes.x23_eq; have hx24R := hcsRes.x24_eq
        have hx25R := hcsRes.x25_eq; have hx26R := hcsRes.x26_eq; have hx27R := hcsRes.x27_eq
        have hx29R := hcsRes.x29_eq
        dsimp only [rbPreRes] at hspR hx19R hx20R hx21R hx23R hx24R hx25R hx26R hx27R hx29R
        dsimp only [len] at hx21R ⊢
        rw [hspR, hx19R, hx20R, hx21R, hx23R, hx24R, hx25R, hx26R, hx27R, hx29R]
      rw [hrbRes]
      -- 4. Write `newRc` at `bufPtr + 104 * len` (`+0x0c4 .. +0x10c`)
      sym_steps to 0xd4
      rw [(madd_slot_ptr bufPtr len).1]
      dsimp only [len]
      generalize hsl_eq : bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length) = slotPtr
      rw [split_slot_rem slotPtr bufPtr hsl_eq.symm hcap_ge h104_63]
      sym_steps to 0xe4
      apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst1d0
      sym_step
      apply Carbon.Reaches.drop_discarded_after_regs
      sym_steps to 0x10c
      have hlen_add1 : BitVec.ofNat 64 sd.receiverChains.length + 1#64 =
          BitVec.ofNat 64 (sd.receiverChains.length + 1) := by
        have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        rw [h1, ← BitVec.ofNat_add]
      rw [hlen_add1]
      refine reaches_mat_uninit (slotPtr + 0x64#64) 4 (by sep_frame; exact Entails.rfl)
        fun padCk hpadCk => ?_
      subst hsl_eq
      let newRc : ProtoChainData :=
        ProtoChainData.mk theirEk.serialize [] [] (some (.ofChainKey ck))
      have hpack_rc := pack_newRc_chainOwn m.Block bufPtr pubBuf ckBuf len cap'
        theirEk ck padCk hcap_ge hbufBnd hpub33 hpubNe hpubBnd
        hck32 hckNe hckBnd hpadCk
      dsimp only [len, pubBuf, ckBuf] at hpack_rc ⊢
      sep_rw [hpack_rc]
      have happ_chs :
          (ProtoChainSliceOwn m.Block bufPtr .full sd.receiverChains ∗
           ProtoChainOwn m.Block (bufPtr + BitVec.ofNat 64 (104 * len)) .full newRc) ⊢
          ProtoChainSliceOwn m.Block bufPtr .full (sd.receiverChains ++ [newRc]) := by
        dsimp only [len]
        rw [protoChainSliceOwn_append m.Block bufPtr .full sd.receiverChains [newRc]]
        dsimp only [ProtoChainSliceOwn]; sep_perm
      sep_rw [happ_chs]
      refine reaches_push_past_ctx_regs ?_
      have hpa4_fin := (budget_chain_bounds hpn hpAvail hpa4_ge).2.2.2.2
      have hsa4_fin := (budget_chain_bounds hsln hsAvail hsa4_ge).2.2.2.2
      have hlen_lt63 : len < 2 ^ 63 := Nat.lt_of_lt_of_le hcap_ge (Nat.le_of_lt hcap63)
      have hcap_nz : cap' ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hcap_ge)
      -- 5. Branch on `len < 5` (`+0x10c: b.lt +0x390`) vs `5 ≤ len` (`+0x110 .. +0x390`)
      sym_branch hlt5
      · -- `len < 5`: jump straight to `+0x390`
        have hlt_nat : sd.receiverChains.length < 5 :=
          (slt_five_eq_true_iff hlen_lt63).mp hlt5
        have hnot5 : ¬ (5 ≤ sd.receiverChains.length) := Nat.not_le_of_gt hlt_nat
        simp only [hnot5, ↓reduceIte]
        sym_bind_regs rbFast
        have hsimd_fast : SimdCsEq rb rbFast := simdCsEq_v8_15 hsimd8
        have hpack_vec :
            (ptsToU64 (rb.x0 + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
             ptsToU64 (rb.x0 + 0x50#64) .full bufPtr ∗
             ptsToU64 (rb.x0 + 0x58#64) .full (BitVec.ofNat 64 (len + 1)) ∗
             ProtoChainSliceOwn m.Block bufPtr .full (sd.receiverChains ++ [newRc]) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
             m.Block bufPtr (104 * cap')) ⊢
            VecProtoChainOwn m.Block (rb.x0 + 0x48#64) .full (sd.receiverChains ++ [newRc]) := by
          dsimp only [VecProtoChainOwn, len]
          refine Entails.trans ?_ (sepExists_intro _ cap')
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          simp only [List.length_append, List.length_singleton, hcap_nz, ↓reduceIte,
            BitVec.add_assoc, BitVec.reduceAdd]
          rw [pure_eq_emp ⟨add_self_off_bnd hself344, hcap_ge, hcap63, h104_63,
                hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
          sep_perm
        sep_rw [hpack_vec]
        have hpack_sd :
            (SessionReceiverFrame m.Block rb.x0 sd ∗
             VecProtoChainOwn m.Block (rb.x0 + 0x48#64) .full (sd.receiverChains ++ [newRc])) ⊢
            SessionStructureOwn m.Block rb.x0 .full { sd with receiverChains := sd.receiverChains ++ [newRc] } := by
          dsimp only [SessionStructureOwn, SessionReceiverFrame]; rw [pure_eq_emp hself344, emp_sepConj]; sep_perm
        sep_rw [hpack_sd]
        exact Reaches.mono_pre (by sep_perm)
          (with_receiver_finish_epilogue m rb rbFast dqEk dqCk
            { sd with receiverChains := sd.receiverChains ++ [newRc] } theirEk ck
            reqStack physAvail slotsAvail physNeed slotsNeed pa4 sa4
            hpl hcode hrt hsp hsp_al hreq368 hsp_req hsret344 hself344 hck36
            hpa4_fin hsa4_fin rfl rfl rfl rfl hsimd_fast)
      · -- `5 ≤ len`: pop front (`+0x110 .. +0x390`), then epilogue (`+0x390 .. +0x3bc`)
        have hge5 : 5 ≤ sd.receiverChains.length := by
          by_contra hlt
          have htrue := (slt_five_eq_true_iff hlen_lt63).mpr (Nat.lt_of_not_le hlt)
          rw [htrue] at hlt5; cases hlt5
        simp only [hge5, ↓reduceIte]
        cases hchs_eq : sd.receiverChains with
        | nil => simp [hchs_eq] at hge5
        | cons ch0 tailChs =>
          simp only [List.tail_cons]
          have hslice_cons :
              ProtoChainSliceOwn m.Block bufPtr .full ((ch0 :: tailChs) ++ [newRc]) =
              (ProtoChainOwn m.Block bufPtr .full ch0 ∗
               ProtoChainSliceOwn m.Block (bufPtr + 104#64) .full (tailChs ++ [newRc])) := rfl
          rw [hslice_cons]
          let clen := (ch0 :: tailChs).length
          have hclen_ge : clen + 1 ≤ cap' := by dsimp only [clen]; rwa [← hchs_eq]
          have htail_len : (tailChs ++ [newRc]).length = clen := by simp [clen]
          sym_bind_regs rbPrePop
          have hsimd_prePop : SimdCsEq rb rbPrePop := simdCsEq_v8_15 hsimd8
          rw [Carbon.stackBelow_split_bottom (sp := rb.sp - 368#64) hfree_le]
          refine reaches_extract_pure (φ := reqStack - 368 ≤ (rb.sp - 368#64).toNat)
            (by sep_frame; exact Entails.rfl) fun _ => ?_
          have hsb_pop_back :
              (StackBelow (rb.sp - 368#64) (48 + m.freeStackNeed) ∗
                ptsToUninit (rb.sp - 368#64 - BitVec.ofNat 64 (reqStack - 368))
                  (reqStack - 368 - (48 + m.freeStackNeed))) ⊢
              StackBelow (rb.sp - 368#64) (reqStack - 368) := by
            rw [Carbon.stackBelow_split_bottom (sp := rb.sp - 368#64) hfree_le]
            sep_cancel
          have hpop := with_receiver_pop_front m pa4 sa4 hpl hcode hdrop hrt hm hlog hmemmove
            (rb.sp - 368#64) rb.x0 bufPtr rbPrePop clen cap' ch0 (tailChs ++ [newRc])
            hsp_al hsp_bnd hclen_ge h104_63 hbufBnd htail_len
            rfl rfl rfl rfl rfl rfl hsym_memmove hndef_memcpy hlog_align hlog_bnd
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hpop ?_
          sym_open_inv as ⟨rbPop, hspPop, hx19Pop, hx20Pop, hx27Pop, hsimdPop⟩
          sep_rw [hsb_pop_back]
          refine reaches_push_past_ctx_regs ?_
          have hsimd_afterPop : SimdCsEq rb rbPop := by
            rcases hsimd_prePop with ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩
            rcases hsimdPop with ⟨b8, b9, b10, b11, b12, b13, b14, b15⟩
            exact ⟨b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
                   b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15⟩
          have hlen_le_cap : clen ≤ cap' := Nat.le_of_succ_le hclen_ge
          have hpack_vec2 :
              (ptsToU64 (rb.x0 + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
               ptsToU64 (rb.x0 + 0x50#64) .full bufPtr ∗
               ptsToU64 (rb.x0 + 0x58#64) .full (BitVec.ofNat 64 clen) ∗
               ProtoChainSliceOwn m.Block bufPtr .full (tailChs ++ [newRc]) ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * clen)) (104 * (cap' - clen)) ∗
               m.Block bufPtr (104 * cap')) ⊢
              VecProtoChainOwn m.Block (rb.x0 + 0x48#64) .full (tailChs ++ [newRc]) := by
            dsimp only [VecProtoChainOwn, clen]
            refine Entails.trans ?_ (sepExists_intro _ cap')
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            simp only [htail_len, hcap_nz, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
            rw [pure_eq_emp ⟨add_self_off_bnd hself344, hlen_le_cap, hcap63, h104_63,
                  hbufNe, hbufAl, hbufBnd⟩, emp_sepConj]
            sep_perm
          sep_rw [hpack_vec2]
          have hpack_sd2 :
              (SessionReceiverFrame m.Block rb.x0 sd ∗
               VecProtoChainOwn m.Block (rb.x0 + 0x48#64) .full (tailChs ++ [newRc])) ⊢
              SessionStructureOwn m.Block rb.x0 .full { sd with receiverChains := tailChs ++ [newRc] } := by
            dsimp only [SessionStructureOwn, SessionReceiverFrame]; rw [pure_eq_emp hself344, emp_sepConj]; sep_perm
          sep_rw [hpack_sd2]
          exact Reaches.mono_pre (by sep_perm)
            (with_receiver_finish_epilogue m rb rbPop dqEk dqCk
              { sd with receiverChains := tailChs ++ [newRc] } theirEk ck
              reqStack physAvail slotsAvail physNeed slotsNeed pa4 sa4
              hpl hcode hrt hsp hsp_al hreq368 hsp_req hsret344 hself344 hck36
              hpa4_fin hsa4_fin hspPop hx19Pop hx20Pop hx27Pop hsimd_afterPop)

theorem session_state_with_receiver_chain_exact_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hgrow_cap : ∀ cap, sd.receiverChains.length = cap → 104 * rawVecGrowOneCap cap ≤ MAX_MALLOC_REQ)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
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
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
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
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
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
