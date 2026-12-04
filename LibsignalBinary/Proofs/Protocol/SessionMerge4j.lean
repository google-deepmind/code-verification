/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge3h
import LibsignalBinary.Proofs.Protocol.SessionMerge3
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4e
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) Tag 6 (`sender_chain`) (`SessionMerge4j`)

Proves `reaches_with_cst16_off0`, `pack_empty_chain`, `reaches_errLe_nz`, and `ss_arm_tag6_at_108`
(`tag = 6`, `sender_chain : Option<Chain>` at `+0x90`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4j

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  RODataAtomLoaded roDataAtomLoaded_extract_slice pers_dup
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  ptsTo_append sepExists_intro sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_right
  pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn VecProtoChainOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyChain mergeChain
  mergeSessionStructureField chainMergePhys chainMergeSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (optChainMkLen ssMaxVecLen ProstDecodeErrLeOwn
  prostDecodeErrLe_peek_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeAtom
  chainMergeSubStack reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (pack_empty_vec_u8 ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3h (reaches_peek_vecU8_cap)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_unified_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (ChainCapMode ProtoChainModeOwn
  protoChainModeOwn_to_own pack_empty_chain_fresh ProtoMergeEnv SsMergeUnifiedPost
  uChainMergeSpec_frameX16 uChainMergeSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea
  ss_uninit160_8_8_144 reaches_ss_err_from_tier ss_ok_ret_at_760 ss_err_push_le2_at_758)
open LibsignalBinary.Proofs.Protocol.SessionMerge4e (cap_add1_ne_zero)
open LibsignalBinary.Generated.Protocol (cst16_off0Atom cst16_off6d0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_155Atom)

attribute [local simp] mov_w_trunc8 mov_w_trunc32 uChainMergeSpec_frameX16 uChainMergeSpec_frameX30
attribute [local irreducible] chainMergeSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. `cst16_off0Atom` Extraction, `pack_empty_chain`, & `SsWithoutSenderOwn` -/

private theorem cst16_off0_slice :
    0 + 16 ≤ cst16_off0Atom.size ∧
    (cst16_off0Atom.bytes.drop 0).take 16 = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
  decide

theorem reaches_with_cst16_off0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx P R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) (hperm : R ⊢ ctx ∗ P)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
        (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ P) post) :
    Reaches onExit pc R post := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl :=
    Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  obtain ⟨hsub, htake⟩ := cst16_off0_slice
  have hslice : RODataAtomLoaded cst16_off0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
        (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) := by
    have h := roDataAtomLoaded_extract_slice (atom := cst16_off0Atom) (pl := pl) hsub
    rwa [BitVec.add_zero, htake] at h
  have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
      (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hslice))
  exact Reaches.mono_pre (Entails.trans hperm
    (Entails.trans (sepConj_mono_left P hdup) (by rw [sepConj_assoc]; exact Entails.rfl))) hk

theorem reaches_drop_ro16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
      (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗ R)
    (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_elim_right _ R)) hk

theorem reaches_errLe_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp}
    (maxEntries : Nat) (errPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstDecodeErrLeOwn block maxEntries errPtr ∗ F)
    (hk : errPtr ≠ 0#64 → Reaches onExit pc (ProstDecodeErrLeOwn block maxEntries errPtr ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (prostDecodeErrLe_peek_nz block maxEntries errPtr)))
    (by rw [sepConj_assoc]; exact Reaches.pure_left hk)

theorem pack_empty_chain_fresh_pairs (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64)
    (tail24 : List (BitVec 8)) (h104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (htail24 : tail24.length = 24) :
    (ptsTo chainPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (chainPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (chainPtr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
     ptsTo (chainPtr + 48#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (chainPtr + 64#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (chainPtr + 80#64) .full tail24) ⊢
    ProtoChainModeOwn .fresh block chainPtr .full emptyChain := by
  have h24_24 : (chainPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h48_24 : (chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h72_32 : (chainPtr + 72#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [ptsTo_pair64_split chainPtr 0#64 1#64 (by omega),
      ptsTo_pair64_split (chainPtr + 16#64) 0#64 0#64 (by
        rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega),
      ptsTo_pair64_split (chainPtr + 32#64) 1#64 0#64 (by
        rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega),
      ptsTo_pair64_split (chainPtr + 48#64) 0#64 8#64 (by omega),
      ptsTo_pair64_split (chainPtr + 64#64) 0#64 vecNoneNicheWord (by
        rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)]
  simp only [show (chainPtr + 16#64) + 8#64 = chainPtr + 24#64 by bv_omega,
             show (chainPtr + 32#64) + 8#64 = chainPtr + 40#64 by bv_omega,
             show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
             show (chainPtr + 64#64) + 8#64 = chainPtr + 72#64 by bv_omega]
  have hv1 := pack_empty_vec_u8 block chainPtr (by omega)
  have hv2 := pack_empty_vec_u8 block (chainPtr + 24#64) h24_24
  simp only [show (chainPtr + 24#64) + 8#64 = chainPtr + 32#64 by bv_omega,
             show (chainPtr + 24#64) + 16#64 = chainPtr + 40#64 by bv_omega] at hv2
  have hpf := pack_empty_chain_fresh block chainPtr h104 h48_24 h72_32 tail24 htail24
  dsimp only [ptsToU64] at hv1 hv2 hpf ⊢
  sep_rw [hv1]; sep_rw [hv2]
  exact Entails.trans (by sep_frame) hpf

theorem pack_empty_chain (block : BitVec 64 → Nat → SepProp) (chainPtr : BitVec 64)
    (tail24 : List (BitVec 8)) (h104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (htail24 : tail24.length = 24) :
    (ptsTo chainPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (chainPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (chainPtr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
     ptsTo (chainPtr + 48#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (chainPtr + 64#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (chainPtr + 80#64) .full tail24) ⊢
    ProtoChainOwn block chainPtr .full emptyChain :=
  Entails.trans (pack_empty_chain_fresh_pairs block chainPtr tail24 h104 htail24)
    (protoChainModeOwn_to_own .fresh block chainPtr .full emptyChain)

/-- All 12 non-`senderChain` fields of `SessionStructureOwn`. -/
@[expose] def SsWithoutSenderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_sender (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutSenderOwn block ptr sd ∗
        OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain := by
  unfold SessionStructureOwn SsWithoutSenderOwn
  apply pure_sepConj_elim_left; intro h344
  exact pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_sender (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ch : ProtoChainData) (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) :
    (SsWithoutSenderOwn block selfPtr sd ∗
     ProtoChainOwn block (selfPtr + 0x90#64) .full ch) ⊢
    SessionStructureOwn block selfPtr .full { sd with senderChain := some ch } := by
  unfold SessionStructureOwn SsWithoutSenderOwn OptProtoChainOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutSenderOwn

/-! ## 2. `Option<Chain>` Niche Init (`+0x108`) & `ss_arm_tag6_at_108` -/

private theorem sender_mk_cap_of_ssMax {cap : Nat} {sd : ProtoSessionData} {bs : List (BitVec 8)}
    (hmax : ssMaxVecLen sd + bs.length ≤ cap) :
    (sd.senderChain.getD emptyChain).messageKeys.length + bs.length ≤ cap := by
  have hinit : (sd.senderChain.getD emptyChain).messageKeys.length = optChainMkLen sd.senderChain := by
    cases sd.senderChain <;> rfl
  rw [hinit]; unfold ssMaxVecLen at hmax
  simp only [Nat.max_def] at hmax; split at hmax <;> omega

private theorem init_opt_sender_at_108 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (rb : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
    (hk : ∀ r1 : MachineRegs, SsSavedRegs rb r1 →
      r1.x1 = selfPtr + 0x90#64 → r1.x2 = r.x2 → r1.x3 = r.x3 → r1.x4 = r.x4 →
      (selfPtr.toNat + 344 ≤ 2 ^ 64) →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x13c#64)
        (ctx ∗ regsOwn r1 ∗ SsSavedArea rb (E.ssSubStack depth) ∗
          SsWithoutSenderOwn E.Block selfPtr sd ∗
          ProtoChainModeOwn (if sd.senderChain.isNone then .fresh else .any) E.Block
            (selfPtr + 0x90#64) .full (sd.senderChain.getD emptyChain) ∗
          Frame) post) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x108#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗ Frame) post := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by
    rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have _hsp0_bd := ss_sub240_bound hsp240
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl
  rw [hr_eq]
  sep_rw [unpack_session_sender E.Block selfPtr sd]
  sym_open_inv as ⟨h344⟩; dsimp only [SsSavedArea]
  cases hsc : sd.senderChain with
  | none =>
    simp only [hsc, Option.getD_none, Option.isNone_none, ↓reduceIte] at hk ⊢
    dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨tail, hch104, htail96⟩
    have hl72 : (tail.take 72).length = 72 := List.length_take_of_le (by omega)
    have hl24 : (tail.drop 72).length = 24 := by simp [htail96]
    have hsplit_t : ptsTo (selfPtr + 0x98#64) .full tail =
        (ptsTo (selfPtr + 0x98#64) .full (tail.take 72) ∗
         ptsTo (selfPtr + 0xe0#64) .full (tail.drop 72)) := by
      conv_lhs => rw [(List.take_append_drop 72 tail).symm]
      have ha := ptsTo_append (addr := selfPtr + 0x98#64) (dq := .full)
        (bs1 := tail.take 72) (bs2 := tail.drop 72) (by simp [hl72, hl24])
      rwa [hl72, show (selfPtr + 0x98#64) + 72#64 = selfPtr + 0xe0#64 by bv_omega] at ha
    simp only [show (selfPtr + 0x90#64) + 8#64 = selfPtr + 0x98#64 by bv_omega]
    rw [hsplit_t]; sym_steps to 0x118
    have hcomb80 : (ptsToU64 (selfPtr + 0x90#64) .full vecNoneNicheWord ∗
        ptsTo (selfPtr + 0x98#64) .full (tail.take 72)) =
        ptsTo (selfPtr + 0x90#64) .full (leBytes64 vecNoneNicheWord ++ tail.take 72) := by
      have h := (ptsTo_append (addr := selfPtr + 0x90#64) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 72) (by simp [leBytes64, hl72])).symm
      rwa [show (leBytes64 vecNoneNicheWord).length = 8 by simp,
           show (selfPtr + 0x90#64) + 8#64 = selfPtr + 0x98#64 by bv_omega] at h
    sep_rw [Entails.of_eq hcomb80]
    refine reaches_forget_any (selfPtr + 0x90#64) (leBytes64 vecNoneNicheWord ++ tail.take 72) 80
      (by simp [leBytes64, hl72]) (by sep_frame; exact Entails.rfl) ?_
    have hu80 : ptsToUninit (selfPtr + 0x90#64) 80 =
        (ptsToUninit (selfPtr + 0x90#64) 16 ∗ ptsToUninit (selfPtr + 0xa0#64) 16 ∗
         ptsToUninit (selfPtr + 0xb0#64) 16 ∗ ptsToUninit (selfPtr + 0xc0#64) 16 ∗
         ptsToUninit (selfPtr + 0xd0#64) 16) := by
      have h0 : ptsToUninit (selfPtr + 0x90#64) 80 = ptsToUninit ((selfPtr + 0x90#64) + 0#64) (80 - 0) := by
        rw [BitVec.add_zero]
      rw [h0, uninit_split (selfPtr + 0x90#64) 0 16 80 (by omega) (by omega),
          uninit_split (selfPtr + 0x90#64) 16 16 80 (by omega) (by omega),
          uninit_split (selfPtr + 0x90#64) 32 16 80 (by omega) (by omega),
          uninit_split (selfPtr + 0x90#64) 48 16 80 (by omega) (by omega), BitVec.add_zero]
      simp only [show (selfPtr + 0x90#64) + 16#64 = selfPtr + 0xa0#64 by bv_omega,
                 show (selfPtr + 0x90#64) + 32#64 = selfPtr + 0xb0#64 by bv_omega,
                 show (selfPtr + 0x90#64) + 48#64 = selfPtr + 0xc0#64 by bv_omega,
                 show (selfPtr + 0x90#64) + 64#64 = selfPtr + 0xd0#64 by bv_omega]
    rw [hu80]
    refine reaches_with_cst16_off0 hmro (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x13c; sym_bind_regs r1
    refine reaches_drop_ro16 (by sep_frame; exact Entails.rfl) ?_
    have hz1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    have hz8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
    rw [hz1, hz8]
    have hpack := pack_empty_chain_fresh_pairs E.Block (selfPtr + 0x90#64) (tail.drop 72) hch104 hl24
    simp only [show (selfPtr + 0x90#64) + 16#64 = selfPtr + 0xa0#64 by bv_omega,
               show (selfPtr + 0x90#64) + 32#64 = selfPtr + 0xb0#64 by bv_omega,
               show (selfPtr + 0x90#64) + 48#64 = selfPtr + 0xc0#64 by bv_omega,
               show (selfPtr + 0x90#64) + 64#64 = selfPtr + 0xd0#64 by bv_omega,
               show (selfPtr + 0x90#64) + 80#64 = selfPtr + 0xe0#64 by bv_omega] at hpack
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hpack]; sep_frame)
      (hk r1 (ssSavedRegs_upd r1 hs) rfl rfl rfl rfl h344)
  | some ch =>
    simp only [hsc, Option.getD_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; sym_open_inv as ⟨hch104⟩
    refine reaches_peek_vecU8_cap (selfPtr + 0x90#64) ch.senderRatchetKey (by sep_frame; exact Entails.rfl)
      fun cap ptr h24_bd hle_c hc63 hp_ne hbd_c => ?_
    sym_steps; sym_branch hne_niche
    · sym_bind_regs r1
      have hv : (ptsToU64 (selfPtr + 0x90#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((selfPtr + 0x90#64) + 8#64) .full ptr ∗
          ptsToU64 ((selfPtr + 0x90#64) + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          (if cap = 0 then emp else ptsTo ptr .full ch.senderRatchetKey ∗
            ptsToUninit (ptr + BitVec.ofNat 64 ch.senderRatchetKey.length) (cap - ch.senderRatchetKey.length) ∗
            E.Block ptr cap)) ⊢
          RustVecU8Own E.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey := by
        unfold RustVecU8Own; simp only [↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ ptr)
        exact pure_sepConj_intro_left ⟨h24_bd, hle_c, hc63, hp_ne, hbd_c⟩ Entails.rfl
      have hpc : (RustVecU8Own E.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey ∗
          RustVecU8Own E.Block ((selfPtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn E.Block ((selfPtr + 0x90#64) + 48#64) .full ch.messageKeys ∗
          OptProtoChainKeyOwn E.Block ((selfPtr + 0x90#64) + 72#64) .full ch.chainKey) ⊢
          ProtoChainModeOwn .any E.Block (selfPtr + 0x90#64) .full ch :=
        pure_sepConj_intro_left hch104 (by sep_frame)
      refine Reaches.mono_pre
        (by dsimp only [SsSavedArea]; sep_rw [hv]; sep_rw [hpc]; sep_frame)
        (hk r1 (ssSavedRegs_upd r1 hs) rfl rfl rfl rfl h344)
    · exfalso
      have hne_t := cap_add1_ne_zero hc63
      simp only [bne_eq_false_iff_eq] at hne_niche
      rw [hne_niche] at hne_t; simp at hne_t

set_option maxHeartbeats 400000 in
/-- `tag = 6` (`+0x108`, `sender_chain : Option<Chain>` at `+0x90`). -/
theorem ss_arm_tag6_at_108 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ E.lenCap)
    (hmax : ssMaxVecLen sd + bs.length ≤ E.lenCap)
    (hpa_in : E.ssFieldP depth sd 6 wt bs ≤ paCur)
    (hsa_in : E.ssFieldS depth sd 6 wt bs ≤ saCur)
    (hpa_out : physOut ≤ paCur - E.ssFieldP depth sd 6 wt bs)
    (hsa_out : slotsOut ≤ saCur - E.ssFieldS depth sd 6 wt bs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
    (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx3 : r.x3 = bufPtrPtr) (hx4 : r.x4.truncate 32 = BitVec.ofNat 32 depth) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x108#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 6 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by
    rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_cm := (E.ssSubStack_bounds depth hd2).1
  have hv148 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x148
  refine Reaches.mono_pre (by sep_frame)
    (init_opt_sender_at_108 E depth selfPtr sd rb
      (ptsToUninit (rb.sp - 240#64) 160 ∗
       ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 6 wt bs) physOut slotsOut rb)
      hsp512 hcode hmro hs hx0 (fun r1 hs1 hx1_1 hx2_1 hx3_1 hx4_1 h344 => ?_))
  let mode : ChainCapMode := if sd.senderChain.isNone then .fresh else .any
  let ch0 := sd.senderChain.getD emptyChain
  have hmodeP : E.chainMergeP mode depth wt ch0 bs = E.ssFieldP depth sd 6 wt bs := by
    dsimp only [mode, ch0]; unfold ProtoMergeEnv.ssFieldP; cases sd.senderChain <;> rfl
  have hmodeS : E.chainMergeS mode depth wt ch0 bs = E.ssFieldS depth sd 6 wt bs := by
    dsimp only [mode, ch0]; unfold ProtoMergeEnv.ssFieldS; cases sd.senderChain <;> rfl
  have hpa_cm : E.chainMergeP mode depth wt ch0 bs ≤ paCur := hmodeP ▸ hpa_in
  have hsa_cm : E.chainMergeS mode depth wt ch0 bs ≤ saCur := hmodeS ▸ hsa_in
  have hmk_cap : ch0.messageKeys.length + bs.length ≤ E.lenCap := sender_mk_cap_of_ssMax hmax
  have hx2_wt : r1.x2.truncate 8 = BitVec.ofNat 8 wt.toNat := hx2_1 ▸ hx2
  have hx4_d : r1.x4.truncate 32 = BitVec.ofNat 32 depth := hx4_1 ▸ hx4
  have hsp1 := hs1.1; have hx29_1 := hs1.2.1
  have hr1_eq : r1 = { r1 with
      x1 := selfPtr + 0x90#64, x3 := bufPtrPtr,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    rw [hx3] at hx3_1; cases r1; dsimp at hsp1 hx29_1 hx1_1 hx3_1
    subst hsp1 hx29_1 hx1_1 hx3_1; rfl
  rw [hr1_eq]; dsimp only [SsSavedArea]; sym_steps
  sym_call (chain_merge_unified_ok E mode wt depth (selfPtr + 0x90#64) bufPtrPtr slicePtr dataPtr
    dq ch0 bs paCur saCur hpl hcm hrt)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  cases hmc : mergeChain depth wt ch0 bs with
  | some p =>
    rcases p with ⟨ch', bs'⟩; dsimp only
    sym_open_inv as ⟨hx0_0⟩
    rw [hx0_0]; sym_steps to 0x760; sym_bind_regs rOk
    have hch_own := protoChainModeOwn_to_own mode E.Block (selfPtr + 0x90#64) .full ch'
    have hpack := pack_session_with_sender E.Block selfPtr sd ch' h344
    refine Reaches.mono_pre ?_
      (ss_ok_ret_at_760 (r := rOk) E depth selfPtr bufPtrPtr slicePtr dataPtr dq
        { sd with senderChain := some ch' } bs bs'
        (mergeSessionStructureField depth sd 6 wt bs)
        ((paCur - E.chainMergeP mode depth wt ch0 bs) + E.errPushP)
        ((saCur - E.chainMergeS mode depth wt ch0 bs) + E.errPushS)
        physOut slotsOut rb
        hsp hsp512 (by simp [mergeSessionStructureField, ch0, hmc])
        (by rw [hmodeP]; omega) (by rw [hmodeS]; omega)
        hcode (ssSavedRegs_post_call rOk hs1 hcall_cs) rfl)
    dsimp only [SsSavedArea]; sep_rw [hch_own]; sep_rw [hpack]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨chErr⟩
    refine reaches_errLe_nz 2 rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]
      sym_steps to 0x758; sym_bind_regs rErr
      have hpack := pack_session_with_sender E.Block selfPtr sd chErr h344
      refine reaches_ss_err_from_tier E 1 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 6 wt bs)
        ((paCur - E.chainMergeP mode depth wt ch0 bs) + E.errPushP)
        ((saCur - E.chainMergeS mode depth wt ch0 bs) + E.errPushS)
        physOut slotsOut rb (by decide)
        (by simp [mergeSessionStructureField, ch0, hmc])
        (by rw [hmodeP]; omega) (by rw [hmodeS]; omega)
        (by sep_frame; exact Entails.rfl)
        fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ hpaE hsaE => ?_
      refine Reaches.mono_pre ?_
        (ss_err_push_le2_at_758 (r := rErr) mErr depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
          (pl.atomAddr cst16_off6d0Atom.id) 16#64
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_155Atom.id) 12#64
          dq { sd with senderChain := some chErr } bs
          (mergeSessionStructureField depth sd 6 wt bs) paE saE paFloorE saFloorE rb
          hsp (by rw [hCh]; exact hsp512) hd2 (by simp [mergeSessionStructureField, ch0, hmc])
          (by omega) (by omega) (by omega) (by omega)
          hpl hcode hext (ssSavedRegs_post_call rErr hs1 hcall_cs) rfl rfl rfl rfl rfl)
      sep_rw [hpack]; rw [hSub, hBlk]; dsimp only [SsSavedArea, ptsToU64]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge4j
