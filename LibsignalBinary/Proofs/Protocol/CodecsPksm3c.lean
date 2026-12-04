/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3b -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a

/-!
# `P028` (`PreKeySignalMessage::try_from`) Post-Decode Validation & Kyber Handling (`Protocol.CodecsPksm3c`)

Proves the `+0x474..+0x8a8` post-decode validation pipeline (required-field checks,
`PublicKey::deserialize`, `kyberOk` / `Vec::into_boxed_slice`) and `OptVecHeapOwn` borrow helpers
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches StackBelow emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_intro
  bupd_mono bupd_frame_r sepConj_assoc emp_sepConj sepConj_mono_left sepExists sepExists_intro sepExists_elim
  pers_dup pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto kyberOk kyberPayloadOf pksmParse)
open LibsignalBinary.Generated.Protocol (cst16_off560Atom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCoreCtx ProtocolAllocDropCtx ProtocolCodecsCtx maxLogLevelFilterSym ro_alias_cst16_off560)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30 public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand zext64_trunc8 trunc16_zext64 w64_off8 le16_w16 le32_w32 le64_w64 deser_cases dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30 drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk vecIntoBoxedPhysCost vecIntoBoxedSlotsCost vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30 vec_into_boxed_slice_budget_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmFieldsBounded pksmPostPhys pksmPostSlots pksmSubStackNeed
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmPostLoopRegs vb_lt_48_iff vb_gt_79_iff vb_ge_64_iff
  cmn2_ne_niche cmn2_ne_cap cmn1_eq_cap_false reaches_with_roData)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs reaches_sep_pure reaches_sep_exists)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (add_off_bd)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (OptVecHeapOwn CleanupVecOwn SomeCleanupVecOwn OptBoxSliceRegOwn
  PksmFrameAt84c PksmFrameAtAac PksmCleanupEnv pksm_post_subStack_bounds pksm_post_heap_bounds
  repack_rustVecU8_from_heapOwn reaches_rw_regs reaches_bupd_rest reaches_entails_rest reaches_forget_bytes_r
  reaches_forget_u64_r reaches_forget_u32_r reaches_merge_uninit_r reaches_optU32_to_flat_r reaches_optVecU8_unpack_r
  reaches_optVecHeap_to_cleanup_r reaches_optVecHeap_some_to_cleanup_r simd9To15_of_v9_15 simd9To15_of_simd_eq
  simd9To15_after_call_simd pksm_cleanup_from_84c pksm_cleanup_from_83c)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3b (pksmParse_none_of_missing pksmParse_none_of_deser_err
  pksmParse_none_of_kyber_false PksmBaseKeySpill PksmAt8acStack PksmAt8acCont reaches_materialize_r
  reaches_ro_front pack_cst16_560_sret pksm_missing_bk_at_624 pksm_missing_ik_at_67c pksm_err_68_at_7a0
  pksm_err_54_at_a1c pksm_finish_deser_err_at_828)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (cmn1_false_of_lt63)

attribute [local simp] dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30

attribute [local irreducible] PreKeySignalMessageOptOwn PksmCalleeSavedArea

/-! ## 1. `OptVecHeapOwn` Borrow & Stack-Collapse Combinators -/

@[expose] def VecBorrowRest (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptrW : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap

theorem reaches_optVecHeap_info_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) (hperm : Rest ⊢ OptVecHeapOwn block capW ptrW opt ∗ F)
    (hk : ((opt = none ∧ capW = vecNoneNicheWord) ∨ (∃ bs cap, opt = some bs ∧ capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63)) → Reaches onExit pc (ctx ∗ regsOwn r ∗ (OptVecHeapOwn block capW ptrW opt ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  let InfoProp : Prop := (opt = none ∧ capW = vecNoneNicheWord) ∨ (∃ bs cap, opt = some bs ∧ capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63)
  have hinfo : OptVecHeapOwn block capW ptrW opt ⊢ ⌜InfoProp⌝ ∗ OptVecHeapOwn block capW ptrW opt := by
    cases opt with
    | none => dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun hc => pure_sepConj_intro_left (Or.inl ⟨rfl, hc⟩) (pure_sepConj_intro_left hc Entails.rfl)
    | some bs =>
      let H : Nat → SepProp := fun c => ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗ (if c = 0 then emp else ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block ptrW c)
      dsimp only [OptVecHeapOwn]; refine sepExists_elim fun cap => pure_sepConj_elim_left fun hp => ?_
      exact pure_sepConj_intro_left (Or.inr ⟨bs, cap, rfl, hp.1, hp.2.1, hp.2.2.1⟩) (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro H cap))
  exact reaches_entails_rest (Entails.trans hperm (sepConj_mono_left F hinfo)) (reaches_sep_pure InfoProp (by sep_frame; exact Entails.rfl) fun hor => Reaches.mono_pre (by sep_perm) (hk hor))

theorem reaches_borrow_optVecHeap_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (bs : List (BitVec 8)) (hperm : Rest ⊢ OptVecHeapOwn block capW ptrW (some bs) ∗ F)
    (hk : ∀ cap : Nat, capW = BitVec.ofNat 64 cap → bs.length ≤ cap → cap < 2 ^ 63 → ptrW ≠ 0#64 → ptrW.toNat + cap ≤ 2 ^ 64 → ptrW.toNat + bs.length ≤ 2 ^ 64 → Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo ptrW .full bs ∗ VecBorrowRest block cap ptrW bs ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  let B : Nat → SepProp := fun c => ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64 ∧ ptrW.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo ptrW .full bs ∗ VecBorrowRest block c ptrW bs)
  have hex : OptVecHeapOwn block capW ptrW (some bs) ⊢ sepExists B := by
    dsimp only [OptVecHeapOwn]; refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, h63, hnz, hbnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro B cap); dsimp only [B, VecBorrowRest]; refine pure_sepConj_intro_left ⟨hcw, hle, h63, hnz, hbnd, by omega⟩ ?_
    by_cases h0 : cap = 0
    · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0 hbs0; simp only [↓reduceIte, Carbon.ptsTo_nil, emp_sepConj]; exact Entails.rfl
    · simp only [h0, ↓reduceIte]; exact Entails.rfl
  refine reaches_entails_rest (Entails.trans hperm (sepConj_mono_left F hex)) <| reaches_sep_exists B (by sep_frame; exact Entails.rfl) fun cap => ?_
  dsimp only [B]; exact reaches_sep_pure (capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + bs.length ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun ⟨hcw, hle, h63, hnz, hbnd, hbs_bnd⟩ => Reaches.mono_pre (by sep_perm) (hk cap hcw hle h63 hnz hbnd hbs_bnd)

theorem reaches_close_borrow_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hcw : capW = BitVec.ofNat 64 cap) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64)
    (hperm : Rest ⊢ (ptsTo ptrW .full bs ∗ VecBorrowRest block cap ptrW bs) ∗ F) (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (SomeCleanupVecOwn block capW ptrW ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  let C : Nat → SepProp := fun ac => ⌜(ac = 0 ∧ capW = 0#64) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗ (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
  have hcl : ptsTo ptrW .full bs ∗ VecBorrowRest block cap ptrW bs ⊢ |==> SomeCleanupVecOwn block capW ptrW := by
    dsimp only [VecBorrowRest, SomeCleanupVecOwn]
    by_cases h0 : cap = 0
    · have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0 hbs0; simp only [↓reduceIte, Carbon.ptsTo_nil, emp_sepConj] at hcw ⊢
      exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
    · simp only [h0, ↓reduceIte]; refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptrW bs)) (bupd_frame_r _ _)) (bupd_mono ?_)
      rw [← sepConj_assoc, ← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
      have hp : (cap = 0 ∧ capW = 0#64) ∨ (1 ≤ cap ∧ cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64) := Or.inr ⟨by omega, h63, hcw, hnz, hbnd⟩
      exact Entails.trans (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (h0 h)]; exact pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro C cap)
  exact reaches_bupd_rest (Entails.trans hperm (Entails.trans (sepConj_mono_left F hcl) (bupd_frame_r _ F))) hk

theorem reaches_drop_optVecHeap_none_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (hperm : Rest ⊢ OptVecHeapOwn block capW ptrW none ∗ F) (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  have hd : OptVecHeapOwn block capW ptrW none ⊢ emp := by dsimp only [OptVecHeapOwn]; exact pure_sepConj_elim_left fun _ => Entails.rfl
  exact reaches_entails_rest (Entails.trans hperm (Entails.trans (sepConj_mono_left F hd) (by simp only [emp_sepConj]; exact Entails.rfl))) hk

theorem merge_uninit_80_slots (spF : BitVec 64) (hsp : spF.toNat + 608 ≤ 2 ^ 64) :
    (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x0c#64) 4 ∗ ptsToUninit (spF + 0x10#64) 4 ∗ ptsToUninit (spF + 0x14#64) 4 ∗
      ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
      ptsToUninit (spF + 0x30#64) 4 ∗ ptsToUninit (spF + 0x34#64) 4 ∗ ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
      ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 8) = ptsToUninit spF 80 := by
  have _ := hsp; conv_rhs =>
    rw [ptsToUninit_add (addr := spF) (m := 12) (n := 68) (by decide), ptsToUninit_add (addr := spF + 12#64) (m := 4) (n := 64) (by decide), ptsToUninit_add (addr := (spF + 12#64) + 4#64) (m := 4) (n := 60) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 20#64) (m := 4) (n := 56) (by decide), ptsToUninit_add (addr := (spF + 20#64) + 4#64) (m := 4) (n := 52) (by decide), ptsToUninit_add (addr := ((spF + 20#64) + 4#64) + 4#64) (m := 4) (n := 48) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 32#64) (m := 8) (n := 40) (by decide), ptsToUninit_add (addr := (spF + 32#64) + 8#64) (m := 8) (n := 32) (by decide), ptsToUninit_add (addr := ((spF + 32#64) + 8#64) + 8#64) (m := 4) (n := 28) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 52#64) (m := 4) (n := 24) (by decide), ptsToUninit_add (addr := spF + 52#64 + 4#64) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := spF + 52#64 + 4#64 + 8#64) (m := 4) (n := 12) (by decide), ptsToUninit_add (addr := spF + 52#64 + 4#64 + 8#64 + 4#64) (m := 4) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem merge_uninit_400_slots (spF : BitVec 64) (hsp : spF.toNat + 608 ≤ 2 ^ 64) :
    (ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 1 ∗ ptsToUninit (spF + 0x69#64) 7 ∗
      ptsToUninit (spF + 0x70#64) 4 ∗ ptsToUninit (spF + 0x74#64) 2 ∗ ptsToUninit (spF + 0x76#64) 2 ∗
      ptsToUninit (spF + 0x78#64) 7 ∗ ptsToUninit (spF + 0x7f#64) 1 ∗ ptsToUninit (spF + 0x80#64) 368) = ptsToUninit (spF + 0x60#64) 400 := by
  have _ := hsp; conv_rhs =>
    rw [ptsToUninit_add (addr := spF + 0x60#64) (m := 8) (n := 392) (by decide), ptsToUninit_add (addr := spF + 0x60#64 + 8#64) (m := 1) (n := 391) (by decide), ptsToUninit_add (addr := spF + 0x60#64 + 8#64 + 1#64) (m := 7) (n := 384) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 0x70#64) (m := 4) (n := 380) (by decide), ptsToUninit_add (addr := spF + 0x70#64 + 4#64) (m := 2) (n := 378) (by decide), ptsToUninit_add (addr := spF + 0x70#64 + 4#64 + 2#64) (m := 2) (n := 376) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 0x78#64) (m := 7) (n := 369) (by decide), ptsToUninit_add (addr := spF + 0x78#64 + 7#64) (m := 1) (n := 368) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem forget_slots_10_48_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w28 w38 : BitVec 64) (hsp608 : spF.toNat + 608 ≤ 2 ^ 64)
    (hperm : Rest ⊢ (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x0c#64) 4 ∗ ptsToU32 (spF + 0x10#64) .full w10 ∗ ptsToU32 (spF + 0x14#64) .full w14 ∗
      ptsToU32 (spF + 0x18#64) .full w18 ∗ ptsToU32 (spF + 0x1c#64) .full w1c ∗ ptsToU64 (spF + 0x20#64) .full w20 ∗ ptsToU64 (spF + 0x28#64) .full w28 ∗
      ptsToU32 (spF + 0x30#64) .full w30 ∗ ptsToU32 (spF + 0x34#64) .full w34 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
      ptsToU32 (spF + 0x44#64) .full w44 ∗ ptsToUninit (spF + 0x48#64) 8) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit spF 80 ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm <| reaches_forget_u32_r (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x14#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (spF + 0x18#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x1c#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u64_r (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (spF + 0x28#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x34#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u64_r (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x44#64) _ (by sep_frame; exact Entails.rfl) ?_
  exact reaches_entails_rest (by sep_rw [Entails.of_eq (merge_uninit_80_slots spF hsp608)]; sep_perm) hk

private theorem trunc32_zext64_8 (b : BitVec 8) : BitVec.truncate 32 (b.zeroExtend 64) = b.zeroExtend 32 := by revert b; decide

private theorem raw73c_to_frameAac_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w28 w38 w48 ptrBk ptrMsg ptrIk : BitVec 64)
    (s60 s68 s70 s74 s78 : List (BitVec 8)) (hsp608 : spF.toNat + 608 ≤ 2 ^ 64)
    (l60 : s60.length = 8) (l68 : s68.length = 1) (l70 : s70.length = 4) (l74 : s74.length = 2) (l78 : s78.length = 7)
    (hperm : Rest ⊢ (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x0c#64) 4 ∗ ptsToU32 (spF + 0x10#64) .full w10 ∗ ptsToU32 (spF + 0x14#64) .full w14 ∗
      ptsToU32 (spF + 0x18#64) .full w18 ∗ ptsToU32 (spF + 0x1c#64) .full w1c ∗ ptsToU64 (spF + 0x20#64) .full w20 ∗ ptsToU64 (spF + 0x28#64) .full w28 ∗
      ptsToU32 (spF + 0x30#64) .full w30 ∗ ptsToU32 (spF + 0x34#64) .full w34 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
      ptsToU32 (spF + 0x44#64) .full w44 ∗ ptsToU64 (spF + 0x48#64) .full w48 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗ ptsToU64 (spF + 0x58#64) .full ptrMsg ∗
      ptsTo (spF + 0x60#64) .full s60 ∗ ptsTo (spF + 0x68#64) .full s68 ∗ ptsToUninit (spF + 0x69#64) 7 ∗ ptsTo (spF + 0x70#64) .full s70 ∗
      ptsTo (spF + 0x74#64) .full s74 ∗ ptsToUninit (spF + 0x76#64) 2 ∗ ptsTo (spF + 0x78#64) .full s78 ∗ ptsToUninit (spF + 0x7f#64) 1 ∗
      ptsToUninit (spF + 0x80#64) 368 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (PksmFrameAtAac spF ptrBk ptrMsg ptrIk ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm <| reaches_forget_u64_r (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) <|
    forget_slots_10_48_r spF _ _ _ _ _ _ _ _ _ _ hsp608 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x60#64) _ 8 l60 (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (spF + 0x68#64) _ 1 l68 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x70#64) _ 4 l70 (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (spF + 0x74#64) _ 2 l74 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x78#64) _ 7 l78 (by sep_frame; exact Entails.rfl) ?_
  exact reaches_entails_rest (by unfold PksmFrameAtAac; sep_rw [Entails.of_eq (merge_uninit_400_slots spF hsp608)]; sep_perm) hk

private theorem raw5ac_to_frameAac_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w28 w38 w48 w128 ptrBk ptrMsg ptrIk : BitVec 64) (hsp608 : spF.toNat + 608 ≤ 2 ^ 64)
    (hperm : Rest ⊢ (ptsToUninit spF 16 ∗ ptsToU32 (spF + 0x10#64) .full w10 ∗ ptsToU32 (spF + 0x14#64) .full w14 ∗ ptsToU32 (spF + 0x18#64) .full w18 ∗
      ptsToU32 (spF + 0x1c#64) .full w1c ∗ ptsToU64 (spF + 0x20#64) .full w20 ∗ ptsToU64 (spF + 0x28#64) .full w28 ∗ ptsToU32 (spF + 0x30#64) .full w30 ∗
      ptsToU32 (spF + 0x34#64) .full w34 ∗ ptsToU64 (spF + 0x38#64) .full w38 ∗ ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU32 (spF + 0x44#64) .full w44 ∗
      ptsToU64 (spF + 0x48#64) .full w48 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗ ptsToU64 (spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (spF + 0x60#64) 200 ∗
      ptsToU64 (spF + 0x128#64) .full w128 ∗ ptsToUninit (spF + 0x130#64) 40 ∗ ptsToUninit (spF + 0x158#64) 152 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (PksmFrameAtAac spF ptrBk ptrMsg ptrIk ∗ F)) post) : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm ?_; rw [ptsToUninit_add (addr := spF) (m := 12) (n := 4) (by decide)]
  refine reaches_forget_u64_r (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) <|
    forget_slots_10_48_r spF _ _ _ _ _ _ _ _ _ _ hsp608 (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (spF + 0x128#64) _ (by sep_frame; exact Entails.rfl) ?_
  have hm400 : (ptsToUninit (spF + 0x60#64) 200 ∗ ptsToUninit (spF + 0x128#64) 8 ∗ ptsToUninit (spF + 0x130#64) 40 ∗ ptsToUninit (spF + 0x158#64) 152) = ptsToUninit (spF + 0x60#64) 400 := by
    conv_rhs =>
      rw [ptsToUninit_add (addr := spF + 0x60#64) (m := 200) (n := 200) (by decide), ptsToUninit_add (addr := spF + 0x60#64 + 200#64) (m := 8) (n := 192) (by decide),
          ptsToUninit_add (addr := spF + 0x60#64 + 200#64 + 8#64) (m := 40) (n := 152) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact reaches_entails_rest (by unfold PksmFrameAtAac; sep_rw [Entails.of_eq hm400]; sep_perm) hk

/-! ## 2. `+0x5f8` `PublicKey::deserialize` Error Epilogue (`pksm_deser_err_at_5f8`) -/

set_option maxHeartbeats 350000 in
private theorem pksm_deser_err_at_5f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64) (err : SignalProtocolError)
    (herr_shape : err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n))
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64)
    (hx19 : r.x19 = sretPtr) (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x5f8#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 80 ∗
        ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x60#64) 200 ∗ CurvePubKeyResultOwn (e.spF + 0x128#64) .full (.error err) ∗
        ptsToUninit (e.spF + 0x150#64) 160 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have h130_8 : (e.spF + 0x130#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x130) (by omega)
  let z7 : List (BitVec 8) := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
  have hu64_sp : ∀ (w : BitVec 64) (b : BitVec 8), leBytes64 w = b :: z7 →
      ptsToU64 (e.spF + 0x130#64) .full w = (ptsTo (e.spF + 0x130#64) .full [b] ∗ ptsTo (e.spF + 0x131#64) .full z7) := by
    dsimp only [ptsToU64]; intro w b hw; rw [hw, show b :: z7 = [b] ++ z7 from rfl]
    have h := ptsTo_append (addr := e.spF + 0x130#64) (dq := .full) (bs1 := [b]) (bs2 := z7) (by dsimp [z7]; omega)
    rwa [show ([b] : List (BitVec 8)).length = 1 from rfl, show (e.spF + 0x130#64) + 1#64 = e.spF + 0x131#64 by bv_omega] at h
  have hm408 : (ptsToUninit (e.spF + 0x58#64) 8 ∗ ptsToUninit (e.spF + 0x60#64) 200 ∗ ptsToUninit (e.spF + 0x128#64) 40 ∗ ptsToUninit (e.spF + 0x150#64) 160) = ptsToUninit (e.spF + 0x58#64) 408 := by
    conv_rhs =>
      rw [ptsToUninit_add (addr := e.spF + 0x58#64) (m := 8) (n := 400) (by decide), ptsToUninit_add (addr := e.spF + 0x58#64 + 8#64) (m := 200) (n := 200) (by decide),
          ptsToUninit_add (addr := e.spF + 0x58#64 + 8#64 + 200#64) (m := 40) (n := 160) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hfin : ∀ (r1 : MachineRegs) (tag : Nat), isSpeCopyTag tag = true → r1.sp = e.spF → r1.x29 = e.spF + 0x200#64 →
      r1.x19 = sretPtr → r1.x0 = ptrMsg → r1.x9 = speTagBaseWord + BitVec.ofNat 64 tag →
      r1.x22 = r.x22 → r1.x26 = r.x26 → r1.x23 = r.x23 → r1.x28 = r.x28 → r1.x25 = r.x25 → r1.simd = r.simd →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x828#64)
        (ctx ∗ regsOwn r1 ∗ ptsToUninit (e.spF + 0x58#64) 8 ∗ ptsToUninit (e.spF + 0x128#64) 40 ∗
          StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 80 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
          ptsToUninit (e.spF + 0x60#64) 200 ∗ ptsToUninit (e.spF + 0x150#64) 160 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗
          PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗
          SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
          SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
    intro r1 tag htag hsp1 hx29_1 hx19_1 hx0_1 hx9_1 h22 h26 h23 h28 h25 hsm; rw [← h22, ← h26, ← h23, ← h28, ← h25]
    exact Reaches.mono_pre (by unfold PksmFrameAt84c; sep_rw [Entails.of_eq hm408]; sep_perm)
      (pksm_finish_deser_err_at_828 e r1 sretPtr ptrBk ptrMsg ptrIk tag hsret htag hsp1 hx29_1 hx19_1 hx0_1 hx9_1 (simd9To15_of_simd_eq hsimd hsm) hPost)
  refine reaches_rw_regs (show r = { r with
      x29 := e.spF + 0x200#64, x19 := sretPtr, sp := e.spF } by cases r; dsimp at hx29 hx19 hsp_r; subst hx29 hx19 hsp_r; rfl) ?_
  rcases herr_shape with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail24, _, hp7, ht24⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_entails_rest (by sep_rw [Entails.of_eq (hu64_sp 0#64 0#8 rfl)]; exact Entails.rfl) ?_; sym_steps to 0x828
    refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x128#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x129#64) pad7 7 hp7 (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x130#64) [0#8] 1 rfl (by sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x131#64) z7 7 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x138#64) tail24 24 ht24 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : (ptsToUninit (e.spF + 0x128#64) 1 ∗ ptsToUninit (e.spF + 0x129#64) 7 ∗ ptsToUninit (e.spF + 0x130#64) 1 ∗ ptsToUninit (e.spF + 0x131#64) 7 ∗ ptsToUninit (e.spF + 0x138#64) 24) = ptsToUninit (e.spF + 0x128#64) 40 := by
      conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64) (m := 1) (n := 31) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64 + 1#64) (m := 7) (n := 24) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by sep_rw [Entails.of_eq hm40]; sep_perm) (hfin r1 7 (by decide) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; rfl) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]))
  · dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail30, _, hp7, ht30⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h1t : ptsTo (e.spF + 0x130#64) .full [1#8, t] = (ptsTo (e.spF + 0x130#64) .full [1#8] ∗ ptsTo (e.spF + 0x131#64) .full [t]) := by
      have h := ptsTo_append (addr := e.spF + 0x130#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by dsimp; omega)
      rwa [show ([1#8] : List (BitVec 8)).length = 1 from rfl, show (e.spF + 0x130#64) + 1#64 = e.spF + 0x131#64 by bv_omega] at h
    refine reaches_entails_rest (by sep_rw [Entails.of_eq h1t]; exact Entails.rfl) ?_; sym_steps to 0x828
    refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x128#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x129#64) pad7 7 hp7 (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x130#64) [1#8] 1 rfl (by sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x131#64) [t] 1 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x132#64) tail30 30 ht30 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : (ptsToUninit (e.spF + 0x128#64) 1 ∗ ptsToUninit (e.spF + 0x129#64) 7 ∗ ptsToUninit (e.spF + 0x130#64) 1 ∗ ptsToUninit (e.spF + 0x131#64) 1 ∗ ptsToUninit (e.spF + 0x132#64) 30) = ptsToUninit (e.spF + 0x128#64) 40 := by
      conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64) (m := 1) (n := 31) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64 + 1#64) (m := 1) (n := 30) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by sep_rw [Entails.of_eq hm40]; sep_perm) (hfin r1 8 (by decide) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; rfl) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]))
  · dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, tail16, _, hp7, ht16⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_entails_rest (by sep_rw [Entails.of_eq (hu64_sp 2#64 2#8 rfl)]; exact Entails.rfl) ?_; sym_steps to 0x828
    refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x128#64) [1#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x129#64) pad7 7 hp7 (by sep_frame; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x130#64) [2#8] 1 rfl (by sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x131#64) z7 7 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x138#64) _ (by sep_frame; exact Entails.rfl) <|
      reaches_forget_bytes_r (e.spF + 0x140#64) tail16 16 ht16 (by sep_frame; exact Entails.rfl) ?_
    have hm40 : (ptsToUninit (e.spF + 0x128#64) 1 ∗ ptsToUninit (e.spF + 0x129#64) 7 ∗ ptsToUninit (e.spF + 0x130#64) 1 ∗ ptsToUninit (e.spF + 0x131#64) 7 ∗ ptsToUninit (e.spF + 0x138#64) 8 ∗ ptsToUninit (e.spF + 0x140#64) 16) = ptsToUninit (e.spF + 0x128#64) 40 := by
      conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 1) (n := 39) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64) (m := 7) (n := 32) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64) (m := 1) (n := 31) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64 + 1#64) (m := 7) (n := 24) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 1#64 + 7#64 + 1#64 + 7#64) (m := 8) (n := 16) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by sep_rw [Entails.of_eq hm40]; sep_perm) (hfin r1 9 (by decide) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; rfl) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]))

/-! ## 3. `+0x6f8..+0x8a8` `baseKey` Spill, `kyberOk`, & `into_boxed_slice` (`pksm_kyber_from_6f8`) -/

private theorem split_6f8_uninit (spF : BitVec 64) : (ptsToUninit spF 16 ∗ ptsToUninit (spF + 0x60#64) 200) =
    (ptsToUninit spF 12 ∗ ptsToUninit (spF + 12#64) 4 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 1 ∗ ptsToUninit (spF + 0x69#64) 7 ∗
      ptsToUninit (spF + 0x70#64) 4 ∗ ptsToUninit (spF + 0x74#64) 2 ∗ ptsToUninit (spF + 0x76#64) 2 ∗ ptsToUninit (spF + 0x78#64) 4 ∗ ptsToUninit (spF + 0x7c#64) 3 ∗ ptsToUninit (spF + 0x7f#64) 1 ∗ ptsToUninit (spF + 0x80#64) 168) := by
  rw [ptsToUninit_add (addr := spF) (m := 12) (n := 4) (by decide), ptsToUninit_add (addr := spF + 0x60#64) (m := 8) (n := 192) (by decide), ptsToUninit_add (addr := spF + 0x60#64 + 8#64) (m := 1) (n := 191) (by decide), ptsToUninit_add (addr := spF + 0x60#64 + 8#64 + 1#64) (m := 7) (n := 184) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x70#64) (m := 4) (n := 180) (by decide), ptsToUninit_add (addr := spF + 0x70#64 + 4#64) (m := 2) (n := 178) (by decide), ptsToUninit_add (addr := spF + 0x70#64 + 4#64 + 2#64) (m := 2) (n := 176) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x78#64) (m := 4) (n := 172) (by decide), ptsToUninit_add (addr := spF + 0x78#64 + 4#64) (m := 3) (n := 169) (by decide), ptsToUninit_add (addr := spF + 0x78#64 + 4#64 + 3#64) (m := 1) (n := 168) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem merge_6f8_368 (spF : BitVec 64) : (ptsToUninit (spF + 0x80#64) 168 ∗ ptsToUninit (spF + 0x128#64) 1 ∗ ptsToUninit (spF + 0x129#64) 32 ∗ ptsToUninit (spF + 0x149#64) 167) = ptsToUninit (spF + 0x80#64) 368 := by
  conv_rhs => rw [ptsToUninit_add (addr := spF + 0x80#64) (m := 168) (n := 200) (by decide), ptsToUninit_add (addr := spF + 0x80#64 + 168#64) (m := 1) (n := 199) (by decide), ptsToUninit_add (addr := spF + 0x80#64 + 168#64 + 1#64) (m := 32) (n := 167) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 350000 in
private theorem pksm_kyber_none_at_798 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (vb : BitVec 8) (protoBs bkBs ikBs msgBs s60 s68 s70 s74 s78 : List (BitVec 8))
    (sid kpkVal pkVal regVal tag44 w12 w8 : BitVec 32) (w48 x11 capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) (pOut : ProtoPreKeySignalMessage) (baseKey : PublicKey)
    (smPhys smSlots pa sa : Nat) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hmalloc_stk : m.mallocStackNeed ≤ e.stackCap - 608)
    (hlo : ¬ (vb.zeroExtend 32 < 48#32)) (hhi : ¬ (79#32 < vb.zeroExtend 32)) (hlo' : ¬ (vb >>> 4 < preKyberVersion)) (hhi' : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto protoBs = some pOut) (hbk : pOut.baseKey = some bkBs) (hik : pOut.identityKey = some ikBs) (hmsg : pOut.message = some msgBs) (hsid : pOut.signedPreKeyId = some sid)
    (hkpk : pOut.kyberPreKeyId = none) (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey) (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k)
    (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v) (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v)
    (l60 : s60.length = 8) (l68 : s68.length = 1) (l70 : s70.length = 4) (l74 : s74.length = 2) (l78 : s78.length = 7)
    (hspill : (ptsToU32 (e.spF + 0x0c#64) .full w12 ∗ ptsToU32 (e.spF + 0x44#64) .full w8 ∗ ptsToU64 (e.spF + 0x48#64) .full x11 ∗ ptsTo (e.spF + 0x60#64) .full s60 ∗ ptsTo (e.spF + 0x68#64) .full s68 ∗ ptsTo (e.spF + 0x70#64) .full s70 ∗ ptsTo (e.spF + 0x74#64) .full s74 ∗ ptsTo (e.spF + 0x78#64) .full s78) = PksmBaseKeySpill e.spF baseKey.bytes.toList)
    (hpa : pksmPostPhys (vb :: protoBs).length + smPhys + e.pa ≤ pa) (hsa : pksmPostSlots + smSlots + e.sa ≤ sa) (hregs : PksmPostLoopRegs e.rb0 r e.spF sretPtr slicePtr (vb :: protoBs).length vb)
    (hx28 : r.x28 = capKct) (hx25 : r.x25 = ptrKct) (hx22 : r.x22 = capMsg) (hx23 : r.x23 = capBk) (hx24 : r.x24 = e.spF + 0x128#64) (hx26 : r.x26 = capIk) (hx12 : r.x12 = w12.zeroExtend 64) (hx8 : r.x8 = w8.zeroExtend 64) (hx11 : r.x11 = x11)
    (hPostNone : pksmParse (vb :: protoBs) = none → PreKeySignalMessageOptOwn m.Block sretPtr none ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody)
    (h8ac : PksmAt8acCont ctx m e.rb0 e.spF sretPtr slicePtr dqSlice vb protoBs pOut (e.stackCap - 608) smPhys smSlots e.pa e.sa PostRest e.retPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x798#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 12 ∗ ptsToUninit (e.spF + 0x0c#64) 4 ∗ ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗ ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗
        ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗ ptsToU64 (e.spF + 0x28#64) .full lenKct ∗ ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full regVal ∗ ptsToU64 (e.spF + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
        ptsToU32 (e.spF + 0x44#64) .full tag44 ∗ ptsToU64 (e.spF + 0x48#64) .full w48 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsTo (e.spF + 0x60#64) .full s60 ∗ ptsTo (e.spF + 0x68#64) .full s68 ∗ ptsToUninit (e.spF + 0x69#64) 7 ∗
        ptsTo (e.spF + 0x70#64) .full s70 ∗ ptsTo (e.spF + 0x74#64) .full s74 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsTo (e.spF + 0x78#64) .full s78 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗ ptsToUninit (e.spF + 0x80#64) 368 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗ SomeCleanupVecOwn m.Block capBk ptrBk ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗ OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗ OptVecHeapOwn m.Block capKct ptrKct pOut.kyberCiphertext ∗ m.Heap pa sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hlen_ne0 : (vb :: protoBs).length ≠ 0 := by simp
  have hbds0 := pksm_post_heap_bounds (bsLen := (vb :: protoBs).length) ([] : List (BitVec 8)) (Nat.zero_le _); simp only [hlen_ne0, ↓reduceIte] at hbds0
  rcases hregs with ⟨hsp_r, hx29_r, hx19_r, hx20_r, hx21_r, hx27_r, hsimd_r⟩
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (vb :: protoBs).length, x21 := slicePtr, x22 := capMsg, x23 := capBk, x24 := e.spF + 0x128#64, x25 := ptrKct, x26 := capIk, x27 := vb.zeroExtend 64, x28 := capKct, x12 := w12.zeroExtend 64, x8 := w8.zeroExtend 64, x11 := x11, sp := e.spF } by
    cases r; dsimp at hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx24 hx25 hx26 hx27_r hx28 hx12 hx8 hx11 hsp_r; subst hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx24 hx25 hx26 hx27_r hx28 hx12 hx8 hx11 hsp_r; rfl) ?_
  sym_steps to 0x79c
  cases hkct : pOut.kyberCiphertext with
  | some kctBs =>
    have hkyb_f : kyberOk (vb >>> 4) pOut = false := by unfold kyberOk; simp [hkpk, hkct]
    refine reaches_optVecHeap_info_r m.Block capKct ptrKct (some kctBs) (by sep_frame; exact Entails.rfl) fun hinfo => ?_
    rcases hinfo with ⟨hc, _⟩ | ⟨_, _, _, hcw, _, hcap63⟩; · cases hc
    sym_branch hb_eq
    · rw [hcw, cmn1_false_of_lt63 hcap63] at hb_eq; cases hb_eq
    · refine reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct (some kctBs) (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <|
        reaches_optVecHeap_some_to_cleanup_r m.Block capMsg ptrMsg msgBs (by sep_frame; exact Entails.rfl) <|
        raw73c_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk _ _ _ _ _ hsp608 l60 l68 l70 l74 l78 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
      rw [show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1], show capMsg = r1.x22 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_err_68_at_7a0 (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk pa sa
        hsret hmalloc_stk (by omega) (by omega) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd_r (by rw [hr1])) (hPostNone (pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f)))
  | none =>
    refine reaches_optVecHeap_info_r m.Block capKct ptrKct none (by sep_frame; exact Entails.rfl) fun hinfo => ?_
    rcases hinfo with ⟨_, hcw⟩ | ⟨_, _, hc, _⟩; swap; · cases hc
    conv in regsOwn _ => rw [hcw]
    sym_branch hb_eq; sym_steps to 0x898; sym_branch hb_hs
    · have hv_ge : 64#32 ≤ vb.zeroExtend 32 := by simpa only [trunc32_zext64_8, show BitVec.truncate 32 64#64 = 64#32 from rfl, decide_eq_true_eq] using hb_hs
      have hkyb_f : kyberOk (vb >>> 4) pOut = false := by unfold kyberOk; simp [(vb_ge_64_iff hlo hhi).mp hv_ge, hkpk]
      refine reaches_drop_optVecHeap_none_r m.Block capKct ptrKct (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <|
        reaches_optVecHeap_some_to_cleanup_r m.Block capMsg ptrMsg msgBs (by sep_frame; exact Entails.rfl) <|
        raw73c_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk _ _ _ _ _ hsp608 l60 l68 l70 l74 l78 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
      rw [show capMsg = r1.x22 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_err_54_at_a1c (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk pa sa
        hsret hmalloc_stk (by omega) (by omega) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd_r (by rw [hr1])) (hPostNone (pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f)))
    · have hv_lt : ¬ (64#32 ≤ vb.zeroExtend 32) := by simpa only [trunc32_zext64_8, show BitVec.truncate 32 64#64 = 64#32 from rfl, decide_eq_false_iff_not] using hb_hs
      have hkyb_t : kyberOk (vb >>> 4) pOut = true := by unfold kyberOk; simp [Classical.byContradiction fun h => hv_lt ((vb_ge_64_iff hlo hhi).mpr h), hkpk, hkct]
      refine reaches_drop_optVecHeap_none_r m.Block capKct ptrKct (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x8ac
      refine reaches_forget_u64_r (e.spF + 0x28#64) _ (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun rEnd hrEnd => ?_
      have hregs_end : PksmPostLoopRegs e.rb0 rEnd e.spF sretPtr slicePtr (vb :: protoBs).length vb :=
        ⟨by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], simd9To15_of_simd_eq hsimd_r (by rw [hrEnd])⟩
      have hkp_eq : kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext = none := by simp [kyberPayloadOf, hkpk]
      have h0c_eq : ptsTo (e.spF + 0x0c#64) .full (leBytes32 w12) = ptsToU32 (e.spF + 0x0c#64) .full w12 := rfl
      refine Reaches.mono_pre ?_ (h8ac rEnd bkBs ikBs msgBs sid kpkVal pkVal regVal capBk ptrBk capIk ptrIk capMsg ptrMsg baseKey pa sa
        hregs_end (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]) hbk hik hmsg hsid hkyb_t hdes_bk hkpk_v hpk_v hreg_v (by omega) (by omega))
      rw [hkp_eq]; dsimp only [OptBoxSliceRegOwn]; sep_rw [Entails.of_eq h0c_eq]; sep_rw [Entails.of_eq hspill]; unfold PksmAt8acStack; dsimp only [ptsToU32]
      refine Entails.trans (by rw [← emp_sepConj (ctx ∗ _)]; exact Entails.rfl) ?_
      sep_rw [show emp ⊢ ⌜rEnd.x28 = 0#64⌝ ∗ emp from pure_sepConj_intro_left (show rEnd.x28 = 0#64 by rw [hrEnd]) Entails.rfl]; sep_perm

set_option maxHeartbeats 400000 in
private theorem pksm_kyber_from_6f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (vb : BitVec 8) (protoBs bkBs ikBs msgBs : List (BitVec 8))
    (sid kpkVal pkVal regVal : BitVec 32) (capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64)
    (pOut : ProtoPreKeySignalMessage) (baseKey : PublicKey) (smStack smPhys smSlots pa sa : Nat) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hshrink : RdlReallocShrinkOk ctx m)
    (hsub : pksmSubStackNeed m smStack ≤ e.stackCap - 608) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbs32 : (vb :: protoBs).length < 2 ^ 32)
    (hlo : ¬ (vb.zeroExtend 32 < 48#32)) (hhi : ¬ (79#32 < vb.zeroExtend 32)) (hdec : decodeProto protoBs = some pOut) (hpb : PksmFieldsBounded (vb :: protoBs).length pOut)
    (hbk : pOut.baseKey = some bkBs) (hik : pOut.identityKey = some ikBs) (hmsg : pOut.message = some msgBs) (hsid : pOut.signedPreKeyId = some sid) (hdes_bk : PublicKey.deserialize bkBs = .ok baseKey)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k) (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v) (hkct_len : ∀ v, pOut.kyberCiphertext = some v → lenKct = BitVec.ofNat 64 v.length)
    (hpa : pksmPostPhys (vb :: protoBs).length + smPhys + e.pa ≤ pa) (hsa : pksmPostSlots + smSlots + e.sa ≤ sa)
    (hregs : PksmPostLoopRegs e.rb0 r e.spF sretPtr slicePtr (vb :: protoBs).length vb)
    (hx28 : r.x28 = capKct) (hx25 : r.x25 = ptrKct) (hx22 : r.x22 = capMsg) (hx23 : r.x23 = capBk) (hx26 : r.x26 = capIk)
    (hPostNone : pksmParse (vb :: protoBs) = none → PreKeySignalMessageOptOwn m.Block sretPtr none ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody)
    (h8ac : PksmAt8acCont ctx m e.rb0 e.spF sretPtr slicePtr dqSlice vb protoBs pOut (e.stackCap - 608) smPhys smSlots e.pa e.sa PostRest e.retPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x6f8#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 16 ∗ ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗
        ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗ ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗
        ptsToU64 (e.spF + 0x28#64) .full lenKct ∗ ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗ ptsToU32 (e.spF + 0x34#64) .full regVal ∗
        ptsToU64 (e.spF + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗ ptsToU32 (e.spF + 0x44#64) .full (optU32Tag pOut.kyberPreKeyId) ∗
        ptsToU64 (e.spF + 0x48#64) .full (BitVec.ofNat 64 bkBs.length) ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x60#64) 200 ∗ ptsToU8 (e.spF + 0x128#64) .full 0#8 ∗ PublicKeyAt (e.spF + 0x129#64) .full baseKey ∗ ptsToUninit (e.spF + 0x149#64) 167 ∗
        ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗ OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
        OptVecHeapOwn m.Block capKct ptrKct pOut.kyberCiphertext ∗ m.Heap pa sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv764 := e.hpl.no_veneers pksmTryFromAtom.id 0x764; have hstk_bds := pksm_post_subStack_bounds m hsub; have _ := hbs32
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have h78_7 : (e.spF + 0x78#64).toNat + 7 ≤ 2 ^ 64 := add_off_bd (off := 0x78) (by omega)
  have hlo' : ¬ (vb >>> 4 < preKyberVersion) := fun h => hlo ((vb_lt_48_iff vb).mpr h)
  have hhi' : ¬ (currentVersion < vb >>> 4) := fun h => hhi ((vb_gt_79_iff vb).mpr h)
  have hlen_ne0 : (vb :: protoBs).length ≠ 0 := by simp
  have hbds0 := pksm_post_heap_bounds (bsLen := (vb :: protoBs).length) ([] : List (BitVec 8)) (Nat.zero_le _); simp only [hlen_ne0, ↓reduceIte] at hbds0
  dsimp only [PublicKeyAt]; sym_open_inv as ⟨_⟩
  rcases list_len32_expand baseKey.bytes.toList_length with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hbs_eq⟩
  rw [hbs_eq]; refine reaches_entails_rest (by sep_rw [Entails.of_eq (split_6f8_uninit e.spF)]; exact Entails.rfl) ?_
  rcases hregs with ⟨hsp_r, hx29_r, hx19_r, hx20_r, hx21_r, hx27_r, hsimd_r⟩
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (vb :: protoBs).length, x21 := slicePtr, x22 := capMsg, x23 := capBk, x25 := ptrKct, x26 := capIk, x27 := vb.zeroExtend 64, x28 := capKct, sp := e.spF } by
    cases r; dsimp at hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx25 hx26 hx27_r hx28 hsp_r; subst hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx25 hx26 hx27_r hx28 hsp_r; rfl) ?_
  sym_steps to 0x71c; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [w64_off8, le32_w32, le64_w64]
  have hsp78 : ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3] = (ptsTo (e.spF + 0x78#64) .full [b0, b1, b2] ∗ ptsTo (e.spF + 0x7b#64) .full [b3]) := by
    have h := ptsTo_append (addr := e.spF + 0x78#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by dsimp; omega)
    rwa [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl, show (e.spF + 0x78#64) + 3#64 = e.spF + 0x7b#64 by bv_omega] at h
  refine reaches_entails_rest (by sep_rw [Entails.of_eq hsp78]; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x7b#64) [b3] 1 rfl (by sep_frame; exact Entails.rfl) <|
    reaches_merge_uninit_r (e.spF + 0x7b#64) 1 3 (by decide) (by rw [show (e.spF + 0x7b#64) + 1#64 = e.spF + 0x7c#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x73c; dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.headD]; simp only [zext64_trunc8, trunc16_zext64, le16_w16, le32_w32]
  have hjoin7 : (ptsTo (e.spF + 0x78#64) .full [b0, b1, b2] ∗ ptsTo (e.spF + 0x7b#64) .full [b3, b4, b5, b6]) = ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
    have h := (ptsTo_append (addr := e.spF + 0x78#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by dsimp; omega)).symm
    rwa [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl, show (e.spF + 0x78#64) + 3#64 = e.spF + 0x7b#64 by bv_omega] at h
  refine reaches_entails_rest (by sep_rw [Entails.of_eq hjoin7]; exact Entails.rfl) <| reaches_forget_bytes_r (e.spF + 0x128#64) [0#8] 1 rfl (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x129#64) _ 32 rfl (by sep_frame; exact Entails.rfl) <| reaches_entails_rest (by sep_rw [Entails.of_eq (merge_6f8_368 e.spF)]; exact Entails.rfl) ?_
  have hspill_pack : (ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) ∗ ptsToU32 (e.spF + 0x44#64) .full (b8.zeroExtend 32) ∗
      ptsTo (e.spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗ ptsTo (e.spF + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
      ptsTo (e.spF + 0x68#64) .full [b31] ∗ ptsTo (e.spF + 0x70#64) .full [b9, b10, b11, b12] ∗ ptsTo (e.spF + 0x74#64) .full [b13, b14] ∗
      ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6]) = PksmBaseKeySpill e.spF baseKey.bytes.toList := by unfold PksmBaseKeySpill; rw [hbs_eq]; rfl
  have h48_eq : ptsToU64 (e.spF + 0x48#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 0) = ptsTo (e.spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] := by dsimp only [ptsToU64]; rw [le64_w64]
  have h0c_eq : ptsTo (e.spF + 0x0c#64) .full (leBytes32 (b7.zeroExtend 32)) = ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) := rfl
  cases hkpk : pOut.kyberPreKeyId with
  | some kpkId =>
      dsimp only [optU32Tag]; sym_branch hb_ne; sym_steps to 0x744
      cases hkct : pOut.kyberCiphertext with
      | none =>
        have hkyb_f : kyberOk (vb >>> 4) pOut = false := by unfold kyberOk; simp [hkpk, hkct]
        refine reaches_optVecHeap_info_r m.Block capKct ptrKct none (by sep_frame; exact Entails.rfl) fun hinfo => ?_
        rcases hinfo with ⟨_, hcw⟩ | ⟨_, _, hcontra, _⟩; swap; · cases hcontra
        sym_branch hb_eq
        · refine reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct none (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <|
            reaches_optVecHeap_some_to_cleanup_r m.Block capMsg ptrMsg msgBs (by sep_frame; exact Entails.rfl) <|
            raw73c_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk _ _ _ _ _ hsp608 rfl rfl rfl rfl rfl (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
          rw [show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1], show capMsg = r1.x22 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1]]
          exact Reaches.mono_pre (by sep_perm) (pksm_err_68_at_7a0 (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk pa sa
            hsret hstk_bds.2.2.2.2.1 (by omega) (by omega) (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
            (simd9To15_of_simd_eq hsimd_r (by rw [hr1])) (hPostNone (pksmParse_none_of_kyber_false hlo' hhi' hdec hbk hik hmsg hsid hkyb_f)))
        · exfalso; rw [hcw] at hb_eq; exact absurd hb_eq (by decide)
      | some kctBs =>
        have hkyb_t : kyberOk (vb >>> 4) pOut = true := by unfold kyberOk; simp [hkpk, hkct]
        have hkct_le : kctBs.length ≤ (vb :: protoBs).length := hpb.1 kctBs hkct
        have hkct_max : kctBs.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
        have hbds := pksm_post_heap_bounds kctBs hkct_le; simp only [hlen_ne0, ↓reduceIte] at hbds
        refine reaches_optVecHeap_info_r m.Block capKct ptrKct (some kctBs) (by sep_frame; exact Entails.rfl) fun hinfo => ?_
        rcases hinfo with ⟨hcontra, _⟩ | ⟨_, capK, _, hcw, _, hcap63⟩; · cases hcontra
        sym_branch hb_eq
        · rw [hcw, cmn1_false_of_lt63 hcap63] at hb_eq; cases hb_eq
        · rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 168) (n := 200) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64) (m := 16) (n := 184) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64 + 16#64) (m := 8) (n := 176) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x764
          have hsp128_24 : (e.spF + 0x128#64).toNat + 24 ≤ 2 ^ 64 := add_off_bd (off := 0x128) (by omega)
          have h128_split : ptsTo (e.spF + 0x128#64) .full (leBytes64 capKct ++ leBytes64 ptrKct) = (ptsToU64 (e.spF + 0x128#64) .full capKct ∗ ptsToU64 ((e.spF + 0x128#64) + 8#64) .full ptrKct) := by
            rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 capKct).length = 8 from rfl]; rfl
          have hrep_vec := repack_rustVecU8_from_heapOwn m.Block (hdr := e.spF + 0x128#64) (capW := capKct) (ptrW := ptrKct) (bs := kctBs) hsp128_24
          rw [hkct_len kctBs hkct, show e.spF + 0x138#64 = (e.spF + 0x128#64) + 16#64 by bv_omega]
          refine reaches_entails_rest (by sep_rw [Entails.of_eq h128_split]; sep_rw [hrep_vec]; exact Entails.rfl) ?_
          have hp_box : vecIntoBoxedPhysCost kctBs ≤ pa ∧ vecIntoBoxedSlotsCost kctBs ≤ sa := ⟨by omega, by omega⟩
          have hstk_box : 32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ e.stackCap - 608 := hstk_bds.2.2.2.1
          conv in regsOwn _ => rw [show (e.spF + 0x200#64) - 0xd8#64 = e.spF + 0x128#64 by bv_omega]
          sym_call (vec_into_boxed_slice_budget_atom_ok m (e.spF + 0x128#64) kctBs pa sa e.hpl halloc e.hrt e.hm hshrink)
          have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨pa_b, sa_b, hpa_b, hsa_b⟩
          sym_steps to 0x8ac; refine reaches_forget_u64_r (e.spF + 0x28#64) _ (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun rEnd hrEnd => ?_
          have hm368' : (ptsToUninit (e.spF + 0x80#64) 168 ∗ ptsToUninit (e.spF + 0x128#64) 24 ∗ ptsToUninit (e.spF + 0x140#64) 176) = ptsToUninit (e.spF + 0x80#64) 368 := by
            conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 168) (n := 200) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 168#64) (m := 24) (n := 176) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hregs_end : PksmPostLoopRegs e.rb0 rEnd e.spF sretPtr slicePtr (vb :: protoBs).length vb :=
            ⟨by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], by rw [hrEnd], simd9To15_after_call_simd hsimd_r hcs rfl (by rw [hrEnd])⟩
          have hkp_eq : kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext = some { preKeyId := kpkId, ciphertext := kctBs } := by simp [kyberPayloadOf, hkpk, hkct]
          refine Reaches.mono_pre ?_ (h8ac rEnd bkBs ikBs msgBs sid kpkVal pkVal regVal capBk ptrBk capIk ptrIk capMsg ptrMsg baseKey pa_b sa_b
            hregs_end (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]) hbk hik hmsg hsid hkyb_t hdes_bk hkpk_v hpk_v hreg_v (by omega) (by omega))
          rw [hkp_eq]; dsimp only [OptBoxSliceRegOwn]
          have hbox_eq : BoxSliceRetOwn m.Block rb_ret.x0 rb_ret.x1 kctBs = BoxSliceRetOwn m.Block rEnd.x28 rEnd.x25 kctBs := by rw [hrEnd]
          sep_rw [Entails.of_eq h48_eq]; sep_rw [Entails.of_eq h0c_eq]; sep_rw [Entails.of_eq hspill_pack]; sep_rw [Entails.of_eq hm368']; sep_rw [Entails.of_eq hbox_eq]; unfold PksmAt8acStack; dsimp only [ptsToU32]; sep_perm
  | none =>
      dsimp only [optU32Tag]; sym_branch hb_ne; refine reaches_with_regs fun r798 hr798 => ?_
      have hregs_798 : PksmPostLoopRegs e.rb0 r798 e.spF sretPtr slicePtr (vb :: protoBs).length vb :=
        ⟨by rw [hr798], by rw [hr798], by rw [hr798], by rw [hr798], by rw [hr798], by rw [hr798], simd9To15_of_simd_eq hsimd_r (by rw [hr798])⟩
      exact Reaches.mono_pre (by dsimp only [optU32Tag]; sep_perm) (pksm_kyber_none_at_798 e r798 sretPtr slicePtr dqSlice vb protoBs bkBs ikBs msgBs [b23, b24, b25, b26, b27, b28, b29, b30] [b31] [b9, b10, b11, b12] [b13, b14] [b0, b1, b2, b3, b4, b5, b6] sid kpkVal pkVal regVal 0#32 (b7.zeroExtend 32) (b8.zeroExtend 32) (BitVec.ofNat 64 bkBs.length) (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] 0) capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg pOut baseKey smPhys smSlots pa sa
        hsret hstk_bds.2.2.2.2.1 hlo hhi hlo' hhi' hdec hbk hik hmsg hsid hkpk hdes_bk hkpk_v hpk_v hreg_v rfl rfl rfl rfl rfl (by rw [h48_eq]; exact hspill_pack) hpa hsa hregs_798
        (by rw [hr798]) (by rw [hr798]) (by rw [hr798]) (by rw [hr798]) (by rw [hr798]; bv_omega) (by rw [hr798]) (by rw [hr798]; bv_omega) (by rw [hr798]; bv_omega) (by rw [hr798]) hPostNone h8ac)

/-! ## 4. `+0x474..+0x5f8` Required-Field Checks & `PublicKey::deserialize` (`pksm_decode_ok_at_474`) -/

private theorem deser_ok_or_err (bs : List (BitVec 8)) :
    (∃ pk, PublicKey.deserialize bs = .ok pk) ∨ (∃ err, PublicKey.deserialize bs = .error err ∧ (err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n))) := by
  rcases deser_cases bs with ⟨pk, h⟩ | h0 | ⟨t, ht⟩ | ⟨n, hn⟩
  exacts [Or.inl ⟨pk, h⟩, Or.inr ⟨_, h0, Or.inl rfl⟩, Or.inr ⟨_, ht, Or.inr (Or.inl ⟨t, rfl⟩)⟩, Or.inr ⟨_, hn, Or.inr (Or.inr ⟨n, rfl⟩)⟩]

private theorem pksm_missing_msg_at_6d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr)
    (hsimd : Simd9To15Eq e.rb0 r) (hOut : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x6d4#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro560 : ctx ⊢ RODataAtomLoaded cst16_off560Atom pl := Entails.trans (Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) (ro_alias_cst16_off560 e.hpl)
  have _ := e.sp608_bd; unfold PksmFrameAtAac
  refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) <|
    reaches_merge_uninit_r (e.spF + 0x58#64) 8 400 (by decide) (by rw [show (e.spF + 0x58#64) + 8#64 = e.spF + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide)]
  refine reaches_rw_regs (show r = { r with x19 := sretPtr, sp := e.spF, x29 := e.spF + 0x200#64 } by cases r; dsimp at hx19 hsp_r hx29; subst hx19 hsp_r hx29; rfl) <|
    reaches_materialize_r (sretPtr + 16#64) 232 (by sep_frame; exact Entails.rfl) fun tail232 ht232 =>
    reaches_with_roData hcode hro560 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub_ro _ _ => reaches_ro_front ?_
  let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub_ro e.hcodecs, hrt := Entails.trans hsub_ro e.hrt, hm := Entails.trans hsub_ro e.hm }
  sym_steps to 0x84c; refine reaches_with_regs fun r1 hr1 => ?_
  rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1], show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1]]
  exact Reaches.mono_pre (by unfold PksmFrameAt84c; sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
    (pksm_cleanup_from_84c (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out)
      e' r1 ptrBk ptrIk (by rw [hr1]; rfl) (by rw [hr1]; rfl) (simd9To15_of_v9_15 hsimd (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hOut)

private theorem pksm_missing_sid_at_6e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr)
    (hsimd : Simd9To15Eq e.rb0 r) (hOut : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x6e4#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro560 : ctx ⊢ RODataAtomLoaded cst16_off560Atom pl := Entails.trans (Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) (ro_alias_cst16_off560 e.hpl)
  have _ := e.sp608_bd; have _ := e.spF_al; have h58_8 : (e.spF + 0x58#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x58) (by omega)
  unfold PksmFrameAtAac; rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide)]
  refine reaches_rw_regs (show r = { r with x19 := sretPtr, sp := e.spF, x29 := e.spF + 0x200#64 } by cases r; dsimp at hx19 hsp_r hx29; subst hx19 hsp_r hx29; rfl) <|
    reaches_materialize_r (sretPtr + 16#64) 232 (by sep_frame; exact Entails.rfl) fun tail232 ht232 =>
    reaches_with_roData hcode hro560 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub_ro _ _ => reaches_ro_front ?_
  let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub_ro e.hcodecs, hrt := Entails.trans hsub_ro e.hrt, hm := Entails.trans hsub_ro e.hm }
  sym_steps to 0x83c
  refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) <|
    reaches_merge_uninit_r (e.spF + 0x58#64) 8 400 (by decide) (by rw [show (e.spF + 0x58#64) + 8#64 = e.spF + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
  rw [show r.x22 = r1.x22 by rw [hr1], show ptrMsg = r1.x0 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1], show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1]]
  exact Reaches.mono_pre (by unfold PksmFrameAt84c; sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
    (pksm_cleanup_from_83c (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out)
      e' r1 ptrBk ptrIk (by rw [hr1]; rfl) (by rw [hr1]; rfl) (simd9To15_of_v9_15 hsimd (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hOut)

set_option maxHeartbeats 350000 in
private theorem pksm_deser_bk_at_5e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (protoBs bkBs ikBs msgBs : List (BitVec 8)) (sid kpkVal pkVal regVal : BitVec 32)
    (capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) (pOut : ProtoPreKeySignalMessage) (smStack smPhys smSlots pa sa : Nat)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsub : pksmSubStackNeed m smStack ≤ e.stackCap - 608) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbs32 : (vb :: protoBs).length < 2 ^ 32)
    (hlo : ¬ (vb.zeroExtend 32 < 48#32)) (hhi : ¬ (79#32 < vb.zeroExtend 32)) (hdec : decodeProto protoBs = some pOut) (hpb : PksmFieldsBounded (vb :: protoBs).length pOut)
    (hbk : pOut.baseKey = some bkBs) (hik : pOut.identityKey = some ikBs) (hmsg : pOut.message = some msgBs) (hsid : pOut.signedPreKeyId = some sid)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k) (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hreg_v : ∀ v, pOut.registrationId = some v → regVal = v) (hkct_len : ∀ v, pOut.kyberCiphertext = some v → lenKct = BitVec.ofNat 64 v.length)
    (hpa : pksmPostPhys (vb :: protoBs).length + smPhys + e.pa ≤ pa) (hsa : pksmPostSlots + smSlots + e.sa ≤ sa)
    (hregs : PksmPostLoopRegs e.rb0 r e.spF sretPtr slicePtr (vb :: protoBs).length vb)
    (hx28 : r.x28 = capKct) (hx25 : r.x25 = ptrKct) (hx22 : r.x22 = capMsg) (hx23 : r.x23 = capBk) (hx26 : r.x26 = capIk)
    (hPostNone : pksmParse (vb :: protoBs) = none → PreKeySignalMessageOptOwn m.Block sretPtr none ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody)
    (h8ac : PksmAt8acCont ctx m e.rb0 e.spF sretPtr slicePtr dqSlice vb protoBs pOut (e.stackCap - 608) smPhys smSlots e.pa e.sa PostRest e.retPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x5e4#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 16 ∗ ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗
        ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗ ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgBs.length) ∗
        ptsToU64 (e.spF + 0x28#64) .full lenKct ∗ ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗
        ptsToU32 (e.spF + 0x34#64) .full regVal ∗ ptsToU64 (e.spF + 0x38#64) .full (BitVec.ofNat 64 ikBs.length) ∗
        ptsToUninit (e.spF + 0x40#64) 4 ∗ ptsToU32 (e.spF + 0x44#64) .full (optU32Tag pOut.kyberPreKeyId) ∗
        ptsToU64 (e.spF + 0x48#64) .full (BitVec.ofNat 64 bkBs.length) ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 200 ∗
        ptsToU64 (e.spF + 0x128#64) .full (speTagBaseWord + 2#64) ∗ ptsToUninit (e.spF + 0x130#64) 40 ∗
        ptsToUninit (e.spF + 0x158#64) 152 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
        OptVecHeapOwn m.Block capBk ptrBk (some bkBs) ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗
        OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗ OptVecHeapOwn m.Block capKct ptrKct pOut.kyberCiphertext ∗
        m.Heap pa sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv5e8 := e.hpl.no_veneers pksmTryFromAtom.id 0x5e8; have hv5f4 := e.hpl.no_veneers pksmTryFromAtom.id 0x5f4
  have hstk_bds := pksm_post_subStack_bounds m hsub; have hstk32 : 32 ≤ e.stackCap - 608 := hstk_bds.2.2.1; have hstk96 : 96 ≤ e.stackCap - 608 := hstk_bds.2.2.2.2.2.1
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have h128_48 : (e.spF + 0x128#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x128) (by omega)
  have h128_40 : (e.spF + 0x128#64).toNat + 40 ≤ 2 ^ 64 := by omega
  have hx0_128 : (e.spF + 0x200#64) - 0xd8#64 = e.spF + 0x128#64 := by bv_omega
  have hlo' : ¬ (vb >>> 4 < preKyberVersion) := fun h => hlo ((vb_lt_48_iff vb).mpr h)
  have hhi' : ¬ (currentVersion < vb >>> 4) := fun h => hhi ((vb_gt_79_iff vb).mpr h)
  have hheap_sub : m.Heap pa sa ⊢ m.Heap e.pa e.sa := m.Heap_mono (by omega) (by omega)
  rcases hregs with ⟨hsp_r, hx29_r, hx19_r, hx20_r, hx21_r, hx27_r, hsimd_r⟩
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (vb :: protoBs).length, x21 := slicePtr, x22 := capMsg, x23 := capBk, x25 := ptrKct, x26 := capIk, x27 := vb.zeroExtend 64, x28 := capKct, sp := e.spF } by
    cases r; dsimp at hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx25 hx26 hx27_r hx28 hsp_r; subst hx29_r hx19_r hx20_r hx21_r hx22 hx23 hx25 hx26 hx27_r hx28 hsp_r; rfl) <|
    reaches_materialize_r (e.spF + 0x130#64) 40 (by sep_frame; exact Entails.rfl) fun p40_4 hp40_4 => ?_
  sym_steps to 0x5e8; conv in regsOwn _ => rw [hx0_128]
  sym_call (drop_glue_spe_copy_le27_atom_ok (e.spF + 0x128#64) 2 p40_4 halloc)
  have hcs4 : CalleeSavedPreserved _ _ := ‹_›; have hsimd4 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd_r hcs4 rfl rfl
  rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 40) (n := 8) (by decide)]
  have h150_160 : (ptsToUninit ((e.spF + 0x128#64) + 40#64) 8 ∗ ptsToUninit (e.spF + 0x158#64) 152) = ptsToUninit (e.spF + 0x150#64) 160 := by
    rw [show (e.spF + 0x128#64) + 40#64 = e.spF + 0x150#64 by bv_omega, ptsToUninit_add (addr := e.spF + 0x150#64) (m := 8) (n := 152) (by decide), show (e.spF + 0x150#64) + 8#64 = e.spF + 0x158#64 by bv_omega]
  refine reaches_entails_rest (by sep_rw [Entails.of_eq h150_160]; exact Entails.rfl) <|
    reaches_borrow_optVecHeap_r m.Block capBk ptrBk bkBs (by sep_frame; exact Entails.rfl) fun allocBk hcw_a hle_a h63_a hnz_a hbnd_a hbs_bnd_a => ?_
  have hbk_lt63 : bkBs.length < 2 ^ 63 := Nat.lt_of_le_of_lt (hpb.2.1 bkBs hbk) (Nat.lt_trans hbs32 (by decide))
  sym_steps to 0x5f4
  sym_call (public_key_deserialize_sym_ok (e.spF + 0x128#64) ptrBk .full bkBs e.hpl hcore hlog hlog_align hlog_bnd)
  have hcs5 : CalleeSavedPreserved _ _ := ‹_›; have hsimd5 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd4 hcs5 rfl rfl
  refine Reaches.mono_pre (by rw [← sepConj_assoc]; exact Entails.rfl) <|
    reaches_close_borrow_r m.Block capBk ptrBk allocBk bkBs hcw_a hle_a h63_a hnz_a hbnd_a (by sep_frame; exact Entails.rfl) ?_
  rcases deser_ok_or_err bkBs with ⟨baseKey, hdes_ok⟩ | ⟨err, herr, hsh⟩
  · rw [hdes_ok]; dsimp only [CurvePubKeyResultOwn]; sym_open_inv as ⟨pad7, _, hp7⟩; sym_steps to 0x5fc; sym_branch hb_ok
    refine reaches_forget_bytes_r (e.spF + 0x149#64) pad7 7 hp7 (by rw [show (e.spF + 0x128#64) + 33#64 = e.spF + 0x149#64 by bv_omega]; sep_frame; exact Entails.rfl) <|
      reaches_merge_uninit_r (e.spF + 0x149#64) 7 160 (by decide) (by rw [show (e.spF + 0x149#64) + 7#64 = e.spF + 0x150#64 by bv_omega]; sep_frame; exact Entails.rfl) <| reaches_with_regs fun r6f8 hr6f8 => ?_
    have hregs_6f8 : PksmPostLoopRegs e.rb0 r6f8 e.spF sretPtr slicePtr (vb :: protoBs).length vb :=
      ⟨by rw [hr6f8], by rw [hr6f8], by rw [hr6f8], by rw [hr6f8], by rw [hr6f8], by rw [hr6f8], simd9To15_of_simd_eq hsimd5 (by rw [hr6f8])⟩
    rw [show (e.spF + 0x128#64) + 1#64 = e.spF + 0x129#64 by bv_omega]
    exact Reaches.mono_pre (by sep_perm) (pksm_kyber_from_6f8 e r6f8 sretPtr slicePtr dqSlice vb protoBs bkBs ikBs msgBs sid kpkVal pkVal regVal capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg
      pOut baseKey smStack smPhys smSlots pa sa halloc hshrink hsub hsret hbs32 hlo hhi hdec hpb hbk hik hmsg hsid hdes_ok hkpk_v hpk_v hreg_v hkct_len hpa hsa hregs_6f8
      (by rw [hr6f8]) (by rw [hr6f8]) (by rw [hr6f8]) (by rw [hr6f8]) (by rw [hr6f8]) hPostNone h8ac)
  · rw [herr]
    refine reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capMsg ptrMsg msgBs (by sep_frame; exact Entails.rfl) <|
      reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct _ (by sep_frame; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := e.spF) (m := 12) (n := 4) (by decide)]
    refine reaches_forget_u64_r (e.spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) <|
      forget_slots_10_48_r e.spF _ _ _ _ _ _ _ _ _ _ hsp608 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
    rw [show capMsg = r1.x22 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1], show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1]]
    exact Reaches.mono_pre (by sep_perm) (pksm_deser_err_at_5f8 (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest)
      e r1 sretPtr ptrBk ptrMsg ptrIk err hsh hsret (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
      (simd9To15_of_simd_eq hsimd5 (by rw [hr1])) (hPostNone (pksmParse_none_of_deser_err hlo' hhi' hdec hbk hik hmsg hsid herr)))

private theorem merge_474_hi (spF : BitVec 64) :
    (ptsToUninit (spF + 0x130#64) 8 ∗ ptsToUninit (spF + 0x138#64) 8 ∗ ptsToUninit (spF + 0x140#64) 16 ∗ ptsToUninit (spF + 0x150#64) 8 ∗ ptsToUninit (spF + 0x158#64) 16 ∗ ptsToUninit (spF + 0x168#64) 8 ∗ ptsToUninit (spF + 0x170#64) 16 ∗ ptsToUninit (spF + 0x180#64) 8 ∗
      ptsToUninit (spF + 0x188#64) 4 ∗ ptsToUninit (spF + 0x18c#64) 4 ∗ ptsToUninit (spF + 0x190#64) 4 ∗ ptsToUninit (spF + 0x194#64) 4 ∗ ptsToUninit (spF + 0x198#64) 4 ∗ ptsToUninit (spF + 0x19c#64) 4 ∗ ptsToUninit (spF + 0x1a0#64) 4 ∗ ptsToUninit (spF + 0x1a4#64) 4 ∗ ptsToUninit (spF + 0x1a8#64) 72) =
      (ptsToUninit (spF + 0x130#64) 40 ∗ ptsToUninit (spF + 0x158#64) 152) := by
  conv_rhs =>
    rw [ptsToUninit_add (addr := spF + 0x130#64) (m := 8) (n := 32) (by decide), ptsToUninit_add (addr := spF + 0x130#64 + 8#64) (m := 8) (n := 24) (by decide), ptsToUninit_add (addr := spF + 0x130#64 + 8#64 + 8#64) (m := 16) (n := 8) (by decide), ptsToUninit_add (addr := spF + 0x158#64) (m := 16) (n := 136) (by decide), ptsToUninit_add (addr := spF + 0x158#64 + 16#64) (m := 8) (n := 128) (by decide), ptsToUninit_add (addr := spF + 0x158#64 + 16#64 + 8#64) (m := 16) (n := 112) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 0x180#64) (m := 8) (n := 104) (by decide), ptsToUninit_add (addr := spF + 0x180#64 + 8#64) (m := 4) (n := 100) (by decide), ptsToUninit_add (addr := spF + 0x180#64 + 8#64 + 4#64) (m := 4) (n := 96) (by decide), ptsToUninit_add (addr := spF + 0x180#64 + 8#64 + 4#64 + 4#64) (m := 4) (n := 92) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := spF + 0x194#64) (m := 4) (n := 88) (by decide), ptsToUninit_add (addr := spF + 0x194#64 + 4#64) (m := 4) (n := 84) (by decide), ptsToUninit_add (addr := spF + 0x194#64 + 4#64 + 4#64) (m := 4) (n := 80) (by decide), ptsToUninit_add (addr := spF + 0x194#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 76) (by decide), ptsToUninit_add (addr := spF + 0x194#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 72) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem split_spF_280_at_570 (spF : BitVec 64) : ptsToUninit spF 280 =
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 8 ∗ ptsToUninit (spF + 24#64) 8 ∗ ptsToUninit (spF + 32#64) 16 ∗ ptsToUninit (spF + 48#64) 8 ∗
      ptsToUninit (spF + 56#64) 8 ∗ ptsToUninit (spF + 64#64) 4 ∗ ptsToUninit (spF + 68#64) 4 ∗ ptsToUninit (spF + 72#64) 16 ∗ ptsToUninit (spF + 88#64) 8 ∗ ptsToUninit (spF + 96#64) 184) := by
  rw [ptsToUninit_add (addr := spF) (m := 16) (n := 264) (by decide), ptsToUninit_add (addr := spF + 16#64) (m := 8) (n := 256) (by decide), ptsToUninit_add (addr := spF + 16#64 + 8#64) (m := 8) (n := 248) (by decide), ptsToUninit_add (addr := spF + 16#64 + 8#64 + 8#64) (m := 16) (n := 232) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 48#64) (m := 8) (n := 224) (by decide), ptsToUninit_add (addr := spF + 48#64 + 8#64) (m := 8) (n := 216) (by decide), ptsToUninit_add (addr := spF + 48#64 + 8#64 + 8#64) (m := 4) (n := 212) (by decide), ptsToUninit_add (addr := spF + 48#64 + 8#64 + 8#64 + 4#64) (m := 4) (n := 208) (by decide), ptsToUninit_add (addr := spF + 48#64 + 8#64 + 8#64 + 4#64 + 4#64) (m := 16) (n := 192) (by decide), ptsToUninit_add (addr := spF + 48#64 + 8#64 + 8#64 + 4#64 + 4#64 + 16#64) (m := 8) (n := 184) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 400000 in
theorem pksm_decode_ok_at_474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (protoBs : List (BitVec 8)) (pOut : ProtoPreKeySignalMessage) (smStack smPhys smSlots pa sa : Nat)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsub : pksmSubStackNeed m smStack ≤ e.stackCap - 608) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbs32 : (vb :: protoBs).length < 2 ^ 32)
    (hlo : ¬ (vb.zeroExtend 32 < 48#32)) (hhi : ¬ (79#32 < vb.zeroExtend 32)) (hdec : decodeProto protoBs = some pOut) (hpb : PksmFieldsBounded (vb :: protoBs).length pOut)
    (hpa : pksmPostPhys (vb :: protoBs).length + smPhys + e.pa ≤ pa) (hsa : pksmPostSlots + smSlots + e.sa ≤ sa)
    (hregs : PksmPostLoopRegs e.rb0 r e.spF sretPtr slicePtr (vb :: protoBs).length vb) (hx24_0 : r.x24 = 0#64)
    (hPostNone : pksmParse (vb :: protoBs) = none → PreKeySignalMessageOptOwn m.Block sretPtr none ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody)
    (h8ac : PksmAt8acCont ctx m e.rb0 e.spF sretPtr slicePtr dqSlice vb protoBs pOut (e.stackCap - 608) smPhys smSlots e.pa e.sa PostRest e.retPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x474#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit e.spF 280 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block e.spF pOut ∗
        ptsToUninit (e.spF + 0x1a8#64) 72 ∗ ptsToUninit (e.spF + 0x1f8#64) 8 ∗ ptsToUninit sretPtr 248 ∗
        ptsTo slicePtr dqSlice (vb :: protoBs) ∗ m.Heap pa sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv598 := e.hpl.no_veneers pksmTryFromAtom.id 0x598; have hv5b4 := e.hpl.no_veneers pksmTryFromAtom.id 0x5b4; have hv5d0 := e.hpl.no_veneers pksmTryFromAtom.id 0x5d0
  have hstk32 : 32 ≤ e.stackCap - 608 := (pksm_post_subStack_bounds m hsub).2.2.1; have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have h128_48 : (e.spF + 0x128#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x128) (by omega)
  have h128_40 : (e.spF + 0x128#64).toNat + 40 ≤ 2 ^ 64 := by omega
  have hx0_128 : (e.spF + 0x200#64) - 0xd8#64 = e.spF + 0x128#64 := by bv_omega
  have h130_eq : (e.spF + 0x128#64) + 8#64 = e.spF + 0x130#64 := by bv_omega
  have hlo' : ¬ (vb >>> 4 < preKyberVersion) := fun h => hlo ((vb_lt_48_iff vb).mpr h)
  have hhi' : ¬ (currentVersion < vb >>> 4) := fun h => hhi ((vb_gt_79_iff vb).mpr h)
  have hheap_sub : m.Heap pa sa ⊢ m.Heap e.pa e.sa := m.Heap_mono (by omega) (by omega); unfold PksmProtoFieldsOwn
  refine reaches_optVecU8_unpack_r m.Block (e.spF + 0x128#64) pOut.kyberCiphertext (by sep_frame; exact Entails.rfl) fun capKct ptrKct lenKct _ hkct_len =>
    reaches_optVecU8_unpack_r m.Block (e.spF + 0x140#64) pOut.baseKey (by sep_frame; exact Entails.rfl) fun capBk ptrBk lenBk _ hbk_len =>
    reaches_optVecU8_unpack_r m.Block (e.spF + 0x158#64) pOut.identityKey (by sep_frame; exact Entails.rfl) fun capIk ptrIk lenIk _ hik_len =>
    reaches_optVecU8_unpack_r m.Block (e.spF + 0x170#64) pOut.message (by sep_frame; exact Entails.rfl) fun capMsg ptrMsg lenMsg _ hmsg_len =>
    reaches_optU32_to_flat_r (e.spF + 0x188#64) pOut.registrationId (by sep_frame; exact Entails.rfl) fun regVal _ hreg_v =>
    reaches_optU32_to_flat_r (e.spF + 0x190#64) pOut.preKeyId (by sep_frame; exact Entails.rfl) fun pkVal _ hpk_v =>
    reaches_optU32_to_flat_r (e.spF + 0x198#64) pOut.signedPreKeyId (by sep_frame; exact Entails.rfl) fun spkVal _ hspk_v =>
    reaches_optU32_to_flat_r (e.spF + 0x1a0#64) pOut.kyberPreKeyId (by sep_frame; exact Entails.rfl) fun kpkVal _ hkpk_v => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; rcases hregs with ⟨hsp_r, hx29_r, hx19_r, hx20_r, hx21_r, hx27_r, hsimd_r⟩
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (vb :: protoBs).length, x21 := slicePtr, x24 := 0#64, x27 := vb.zeroExtend 64, sp := e.spF } by
    cases r; dsimp at hx29_r hx19_r hx20_r hx21_r hx24_0 hx27_r hsp_r; subst hx29_r hx19_r hx20_r hx21_r hx24_0 hx27_r hsp_r; rfl) <|
    reaches_optVecHeap_info_r m.Block capKct ptrKct pOut.kyberCiphertext (by sep_frame; exact Entails.rfl) fun hkct_info => ?_
  sym_steps to 0x500
  have hkct_cmn2 : ConditionHolds .NE (Carbon.addPState capKct 2#64) = true := hkct_info.elim (fun ⟨_, h⟩ => h ▸ cmn2_ne_niche) (fun ⟨_, _, _, h, _, h63⟩ => h ▸ cmn2_ne_cap h63)
  sym_branch hb_500; sym_steps to 0x570
  have h128_split : ptsTo (e.spF + 0x128#64) .full (leBytes64 (speTagBaseWord + 2#64) ++ leBytes64 ptrKct) = (ptsToU64 (e.spF + 0x128#64) .full (speTagBaseWord + 2#64) ∗ ptsToU64 (e.spF + 0x130#64) .full ptrKct) := by
    rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 (speTagBaseWord + 2#64)).length = 8 from rfl, show (e.spF + 0x128#64) + 8#64 = e.spF + 0x130#64 by bv_omega]; rfl
  refine reaches_entails_rest (by sep_rw [Entails.of_eq h128_split]; exact Entails.rfl) <|
    reaches_forget_u64_r (e.spF + 0x130#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x138#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x140#64) _ 16 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x150#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x158#64) _ 16 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x168#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x170#64) _ 16 rfl (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x180#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (e.spF + 0x188#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (e.spF + 0x18c#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (e.spF + 0x190#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (e.spF + 0x194#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (e.spF + 0x198#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (e.spF + 0x19c#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (e.spF + 0x1a0#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (e.spF + 0x1a4#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_entails_rest (by sep_rw [Entails.of_eq (merge_474_hi e.spF)]; exact Entails.rfl) ?_
  cases hbk : pOut.baseKey with
  | none =>
    refine reaches_optVecHeap_info_r m.Block capBk ptrBk none (by sep_frame; exact Entails.rfl) fun hbk_i => ?_
    rcases hbk_i with ⟨_, hcw_bk⟩ | ⟨_, _, hc, _⟩; swap; · cases hc
    sym_branch hb_bk
    · refine reaches_drop_optVecHeap_none_r m.Block capBk ptrBk (by sep_frame; exact Entails.rfl) <| reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) <|
        reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct _ (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_to_cleanup_r m.Block capIk ptrIk _ (by sep_frame; exact Entails.rfl) <|
        reaches_optVecHeap_to_cleanup_r m.Block capMsg ptrMsg _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (e.spF + 0x128#64) _ (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
      have hm496 : (ptsToUninit e.spF 280 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗ ptsToUninit (e.spF + 0x128#64) 8 ∗ ptsToUninit (e.spF + 0x130#64) 40 ∗ ptsToUninit (e.spF + 0x158#64) 152) = ptsToUninit e.spF 496 := by
        conv_rhs => rw [ptsToUninit_add (addr := e.spF) (m := 280) (n := 216) (by decide), ptsToUninit_add (addr := e.spF + 280#64) (m := 16) (n := 200) (by decide), ptsToUninit_add (addr := e.spF + 280#64 + 16#64) (m := 8) (n := 192) (by decide), ptsToUninit_add (addr := e.spF + 280#64 + 16#64 + 8#64) (m := 40) (n := 152) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capMsg = r1.x22 by rw [hr1], show ptrMsg = r1.x0 by rw [hr1]]
      exact Reaches.mono_pre (by sep_rw [Entails.of_eq hm496]; sep_perm) (pksm_missing_bk_at_624 (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrIk hsret (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd_r (by rw [hr1])) (hPostNone (pksmParse_none_of_missing hlo' hhi' hdec (Or.inl hbk))))
    · exfalso; rw [hcw_bk] at hb_bk; exact absurd hb_bk (by decide)
  | some bkBs =>
    refine reaches_optVecHeap_info_r m.Block capBk ptrBk (some bkBs) (by sep_frame; exact Entails.rfl) fun hbk_i => ?_
    rcases hbk_i with ⟨hc, _⟩ | ⟨_, _, _, hcw_bk, _, h63_bk⟩; · cases hc
    sym_branch hb_bk
    · rw [hcw_bk, cmn1_false_of_lt63 h63_bk] at hb_bk; cases hb_bk
    · rw [split_spF_280_at_570 e.spF]
      refine reaches_merge_uninit_r (e.spF + 0x60#64) 184 16 (by decide) (by rw [show (e.spF + 0x60#64) + 184#64 = e.spF + 0x118#64 by bv_omega]; sep_frame; exact Entails.rfl) <| reaches_materialize_r (e.spF + 0x130#64) 40 (by sep_frame; exact Entails.rfl) fun p40_1 hp40_1 => ?_
      sym_steps to 0x598
      have hp_sp : ∀ {a : BitVec 64} {u v : BitVec 32}, ptsTo a .full (leBytes32 u ++ leBytes32 v) = (ptsToU32 a .full u ∗ ptsToU32 (a + 4#64) .full v) := fun {a _ _} => by rw [ptsTo_append (addr := a) (by dsimp [leBytes32]; omega), show (leBytes32 _).length = 4 from rfl]; rfl
      have hp_sp64 : ∀ {a : BitVec 64} {u v : BitVec 64}, ptsTo a .full (leBytes64 u ++ leBytes64 v) = (ptsToU64 a .full u ∗ ptsToU64 (a + 8#64) .full v) := fun {a _ _} => by rw [ptsTo_append (addr := a) (by dsimp [leBytes64]; omega), show (leBytes64 _).length = 8 from rfl]; rfl
      refine reaches_entails_rest (by sep_rw [Entails.of_eq (hp_sp (a := e.spF + 0x10#64))]; sep_rw [Entails.of_eq (hp_sp (a := e.spF + 0x18#64))]; sep_rw [Entails.of_eq (hp_sp64 (a := e.spF + 0x20#64))]; sep_rw [Entails.of_eq (hp_sp (a := e.spF + 0x30#64))]; sep_rw [Entails.of_eq (hp_sp64 (a := e.spF + 0x48#64))]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
      conv in regsOwn _ => rw [hx0_128]
      sym_call (drop_glue_spe_copy_le27_atom_ok (e.spF + 0x128#64) 2 p40_1 halloc)
      have hcs1 : CalleeSavedPreserved _ _ := ‹_›; have hsimd1 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd_r hcs1 rfl rfl
      rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 8) (n := 40) (by decide), h130_eq]; sym_steps to 0x5ac
      cases hik : pOut.identityKey with
      | none =>
        refine reaches_optVecHeap_info_r m.Block capIk ptrIk none (by sep_frame; exact Entails.rfl) fun hik_i => ?_
        rcases hik_i with ⟨_, hcw_ik⟩ | ⟨_, _, hc, _⟩; swap; · cases hc
        sym_branch hb_ik
        · refine reaches_drop_optVecHeap_none_r m.Block capIk ptrIk (by sep_frame; exact Entails.rfl) <| reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) <|
            reaches_optVecHeap_some_to_cleanup_r m.Block capBk ptrBk bkBs (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct _ (by sep_frame; exact Entails.rfl) <|
            reaches_optVecHeap_to_cleanup_r m.Block capMsg ptrMsg _ (by sep_frame; exact Entails.rfl) <| raw5ac_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk hsp608 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
          rw [show capBk = r1.x23 by rw [hr1], show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1], show capMsg = r1.x22 by rw [hr1]]
          exact Reaches.mono_pre (by sep_perm) (pksm_missing_ik_at_67c (PostRest := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk
            hsret (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd1 (by rw [hr1])) (hPostNone (pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inl hik)))))
        · exfalso; rw [hcw_ik] at hb_ik; exact absurd hb_ik (by decide)
      | some ikBs =>
        refine reaches_optVecHeap_info_r m.Block capIk ptrIk (some ikBs) (by sep_frame; exact Entails.rfl) fun hik_i => ?_
        rcases hik_i with ⟨hc, _⟩ | ⟨_, _, _, hcw_ik, _, h63_ik⟩; · cases hc
        sym_branch hb_ik
        · rw [hcw_ik, cmn1_false_of_lt63 h63_ik] at hb_ik; cases hb_ik
        · refine reaches_materialize_r (e.spF + 0x130#64) 40 (by sep_frame; exact Entails.rfl) fun p40_2 hp40_2 => ?_
          sym_steps to 0x5b4; conv in regsOwn _ => rw [hx0_128]
          sym_call (drop_glue_spe_copy_le27_atom_ok (e.spF + 0x128#64) 2 p40_2 halloc)
          have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hsimd2 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd1 hcs2 rfl rfl
          rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 8) (n := 40) (by decide), h130_eq]; sym_steps to 0x5c8
          cases hmsg : pOut.message with
          | none =>
            refine reaches_optVecHeap_info_r m.Block capMsg ptrMsg none (by sep_frame; exact Entails.rfl) fun hmsg_i => ?_
            rcases hmsg_i with ⟨_, hcw_msg⟩ | ⟨_, _, hc, _⟩; swap; · cases hc
            sym_branch hb_msg
            · refine reaches_drop_optVecHeap_none_r m.Block capMsg ptrMsg (by sep_frame; exact Entails.rfl) <| reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) <|
                reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capBk ptrBk bkBs (by sep_frame; exact Entails.rfl) <|
                reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct _ (by sep_frame; exact Entails.rfl) <| raw5ac_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk hsp608 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
              rw [show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1], show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1]]
              exact Reaches.mono_pre (by sep_perm) (pksm_missing_msg_at_6d4 (Out := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk
                hsret (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd2 (by rw [hr1])) (by rw [sepConj_assoc]; exact hPostNone (pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inr (Or.inl hmsg))))))
            · exfalso; rw [hcw_msg] at hb_msg; exact absurd hb_msg (by decide)
          | some msgBs =>
            refine reaches_optVecHeap_info_r m.Block capMsg ptrMsg (some msgBs) (by sep_frame; exact Entails.rfl) fun hmsg_i => ?_
            rcases hmsg_i with ⟨hc, _⟩ | ⟨_, _, _, hcw_msg, _, h63_msg⟩; · cases hc
            sym_branch hb_msg
            · rw [hcw_msg, cmn1_false_of_lt63 h63_msg] at hb_msg; cases hb_msg
            · refine reaches_materialize_r (e.spF + 0x130#64) 40 (by sep_frame; exact Entails.rfl) fun p40_3 hp40_3 => ?_
              sym_steps to 0x5d0; conv in regsOwn _ => rw [hx0_128]
              sym_call (drop_glue_spe_copy_le27_atom_ok (e.spF + 0x128#64) 2 p40_3 halloc)
              have hcs3 : CalleeSavedPreserved _ _ := ‹_›; have hsimd3 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd2 hcs3 rfl rfl
              rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 8) (n := 40) (by decide), h130_eq]; sym_steps to 0x5e0
              cases hsid : pOut.signedPreKeyId with
              | none =>
                dsimp only [optU32Tag]; sym_branch hb_sid
                refine reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capMsg ptrMsg msgBs (by sep_frame; exact Entails.rfl) <|
                  reaches_optVecHeap_some_to_cleanup_r m.Block capIk ptrIk ikBs (by sep_frame; exact Entails.rfl) <| reaches_optVecHeap_some_to_cleanup_r m.Block capBk ptrBk bkBs (by sep_frame; exact Entails.rfl) <|
                  reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct _ (by sep_frame; exact Entails.rfl) <| raw5ac_to_frameAac_r e.spF _ _ _ _ _ _ _ _ _ _ _ _ ptrBk ptrMsg ptrIk hsp608 (by sep_frame; exact Entails.rfl) <| reaches_with_regs fun r1 hr1 => ?_
                rw [show capMsg = r1.x22 by rw [hr1], show capIk = r1.x26 by rw [hr1], show capBk = r1.x23 by rw [hr1], show capKct = r1.x28 by rw [hr1], show ptrKct = r1.x25 by rw [hr1]]
                exact Reaches.mono_pre (by sep_perm) (pksm_missing_sid_at_6e4 (Out := ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) e r1 sretPtr ptrBk ptrMsg ptrIk
                  hsret (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd3 (by rw [hr1])) (by rw [sepConj_assoc]; exact hPostNone (pksmParse_none_of_missing hlo' hhi' hdec (Or.inr (Or.inr (Or.inr hsid))))))
              | some sid =>
                  dsimp only [optU32Tag]; sym_branch hb_sid; refine reaches_with_regs fun r5e4 hr5e4 => ?_
                  rw [hbk_len bkBs hbk, hik_len ikBs hik, hmsg_len msgBs hmsg, hspk_v sid hsid]
                  have hregs_5e4 : PksmPostLoopRegs e.rb0 r5e4 e.spF sretPtr slicePtr (vb :: protoBs).length vb :=
                    ⟨by rw [hr5e4], by rw [hr5e4], by rw [hr5e4], by rw [hr5e4], by rw [hr5e4], by rw [hr5e4], simd9To15_of_simd_eq hsimd3 (by rw [hr5e4])⟩
                  exact Reaches.mono_pre (by sep_perm) (pksm_deser_bk_at_5e4 e r5e4 sretPtr slicePtr dqSlice vb protoBs bkBs ikBs msgBs sid kpkVal pkVal regVal capKct ptrKct lenKct capBk ptrBk capIk ptrIk capMsg ptrMsg
                    pOut smStack smPhys smSlots pa sa hcore halloc hlog hshrink hlog_align hlog_bnd hsub hsret hbs32 hlo hhi hdec hpb hbk hik hmsg hsid hkpk_v hpk_v hreg_v hkct_len hpa hsa hregs_5e4
                    (by rw [hr5e4]) (by rw [hr5e4]) (by rw [hr5e4]) (by rw [hr5e4]) (by rw [hr5e4]) hPostNone h8ac)

end LibsignalBinary.Proofs.Protocol.CodecsPksm3c
