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
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4b
import LibsignalBinary.Proofs.Protocol.SessionMerge4e
import LibsignalBinary.Proofs.Protocol.SessionMerge4i
import LibsignalBinary.Proofs.Protocol.SessionMerge4j
import LibsignalBinary.Proofs.Protocol.SessionMerge4l
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `SessionMerge` Top-Level Entry & Exports (`P031` `Chain::merge` & `P029` `SessionStructure::merge_field`)

Completes `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`, entry
`+0x000..+0x03c` and `15`-entry `.rodata` jump table) and publicly exports `chainMergeSpec`,
`chain_merge_atom_ok`, `sessionStructureMergeFieldSpec`, and `session_structure_merge_field_ok`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk StackBelow MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches pers_dup roDataAtomLoaded_extract_slice
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_mono sepExists_sepConj_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx
  ProtocolSessionCtx ProtocolCarvedCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  skipUnknownAt mergeSessionStructureField
  ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec
  uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (
  stackBelow_peek chain_merge_atom_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  ProtoMergeEnv SsMergeUnifiedPost ofMallocng_ssFieldP_eq ofMallocng_ssFieldS_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldJtAtom
  sessionStructureMergeFieldSpec sessionStructureMergeFieldSpec_frameX16
  sessionStructureMergeFieldSpec_frameX30
  uSessionStructureMergeFieldSpec uSessionStructureMergeFieldSpec_frameX16
  uSessionStructureMergeFieldSpec_frameX30
  ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd SsSavedArea ss_tail_skip_at_1f8)
open LibsignalBinary.Proofs.Protocol.SessionMerge4b (
  ss_arm_tag1_at_040 ss_arm_tag2_at_24c ss_arm_tag3_at_220 ss_arm_tag4_at_1c0
  ss_arm_tag5_at_0a4 ss_arm_tag10_at_3a0 ss_arm_tag11_at_374
  ss_arm_tag13_at_06c ss_arm_tag15_at_0d0)
open LibsignalBinary.Proofs.Protocol.SessionMerge4e (ss_arm_tag14_at_174)
open LibsignalBinary.Proofs.Protocol.SessionMerge4i (ss_arm_tag9_at_31c)
open LibsignalBinary.Proofs.Protocol.SessionMerge4j (ss_arm_tag6_at_108)
open LibsignalBinary.Proofs.Protocol.SessionMerge4l (ss_arm_tag7_at_278)
open LibsignalBinary.Generated.Protocol (
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId)

abbrev sessionStructureMergeFieldJtAtomId :=
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtomId

export LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec)
export LibsignalBinary.Proofs.Protocol.SessionMerge3 (
  chain_merge_atom_ok chain_merge_plus128_ok chain_merge_unified_ok)
export LibsignalBinary.Proofs.Protocol.SessionMerge4a (
  sessionStructureMergeFieldAtom sessionStructureMergeFieldSpec
  sessionStructureMergeFieldSpec_frameX16 sessionStructureMergeFieldSpec_frameX30)

attribute [local irreducible] chainMergeSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. Prologue Peeking, Tag Arithmetic, & Jump-Table Helpers -/

private theorem reaches_peek_stack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sp : BitVec 64} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ StackBelow sp n ∗ R)
    (hk : n ≤ sp.toNat → Reaches onExit pc (StackBelow sp n ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hp (sepConj_mono_left R (stackBelow_peek sp n)))
    (by rw [sepConj_assoc]; exact Reaches.pure_left hk)

private theorem reaches_peek_cursor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bp sp dp : BitVec 64} {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ProstBufCursorOwn bp sp dp bs ∗ R)
    (hk : dp.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc (ProstBufCursorOwn bp sp dp bs ∗ R) post) :
    Reaches onExit pc P post := by
  have hpk : ProstBufCursorOwn bp sp dp bs ⊢
      ⌜dp.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bp sp dp bs := by
    unfold ProstBufCursorOwn
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
      pure_sepConj_intro_left h3 (pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
  exact Reaches.mono_pre (Entails.trans hp (sepConj_mono_left R hpk))
    (by rw [sepConj_assoc]; exact Reaches.pure_left hk)

private theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc1 pc2 : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : pc1 = pc2) (hk : Reaches onExit pc2 P post) :
    Reaches onExit pc1 P post := h ▸ hk

private theorem trunc32_zext64 (v : BitVec 32) : (BitVec.zeroExtend 64 v).truncate 32 = v := by
  ext i; simp

private theorem tag_sub1_toNat {tag : Nat} (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    (BitVec.ofNat 32 tag - 1#32).toNat = tag - 1 := by
  have h32 : (2 : Nat) ^ 29 < 2 ^ 32 := by decide
  have hle : (1#32 : BitVec 32) ≤ BitVec.ofNat 32 tag := by
    rw [BitVec.le_def, show (1#32 : BitVec 32).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ht1
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (1#32 : BitVec 32).toNat = 1 from rfl]

private theorem tag_sub1_zext64 {x1 : BitVec 64} {tag : Nat}
    (hx1 : x1.truncate 32 = BitVec.ofNat 32 tag) (ht1 : 1 ≤ tag) (ht29 : tag < 2 ^ 29) :
    BitVec.zeroExtend 64 (x1.truncate 32 - 1#32) = BitVec.ofNat 64 (tag - 1) := by
  rw [hx1]
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 29 < 2 ^ 64 := by decide
  rw [BitVec.toNat_setWidth, tag_sub1_toNat ht1 ht29,
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ssMerge_ge16_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {depth : Nat} {sd : ProtoSessionData} {tag : Nat}
    {wt : WireType} {bs : List (BitVec 8)} (hge16 : 16 ≤ tag) :
    mergeSessionStructureField depth sd tag wt bs =
      (skipUnknownAt depth tag wt bs).map (fun r' => (sd, r')) ∧
    E.ssFieldP depth sd tag wt bs = E.errP ∧
    E.ssFieldS depth sd tag wt bs = E.errS := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega
  | _ + 16 => exact ⟨rfl, rfl, rfl⟩

private def ssJtByte : Nat → BitVec 8
  | 0 => 0x00#8 | 1 => 0x83#8 | 2 => 0x78#8 | 3 => 0x60#8 | 4 => 0x19#8
  | 5 => 0x32#8 | 6 => 0x8e#8 | 7 => 0x6e#8 | 8 => 0xb7#8 | 9 => 0xd8#8
  | 10 => 0xcd#8 | 11 => 0x6e#8 | 12 => 0x0b#8 | 13 => 0x4d#8 | _ => 0x24#8

private def ssJtTargetOff : Nat → BitVec 64
  | 0 => 0x040#64 | 1 => 0x24c#64 | 2 => 0x220#64 | 3 => 0x1c0#64 | 4 => 0x0a4#64
  | 5 => 0x108#64 | 6 => 0x278#64 | 7 => 0x1f8#64 | 8 => 0x31c#64 | 9 => 0x3a0#64
  | 10 => 0x374#64 | 11 => 0x1f8#64 | 12 => 0x06c#64 | 13 => 0x174#64 | _ => 0x0d0#64

private theorem ss_jt_slice_eq {idx : Nat} (hle : idx ≤ 14) :
    idx + 1 ≤ sessionStructureMergeFieldJtAtom.size ∧
    (sessionStructureMergeFieldJtAtom.bytes.drop idx).take 1 =
      [sessionStructureMergeFieldJtAtom.bytes.getD idx 0#8] ∧
    sessionStructureMergeFieldJtAtom.bytes.getD idx 0#8 = ssJtByte idx := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
  | _ + 15 => omega

private theorem reaches_with_ss_jt_byte {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx P : SepProp} {post : BitVec 64 → SepProp} [SepPersistent ctx]
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl)
    (idx : Nat) (hle : idx ≤ 14)
    (hk : Reaches onExit pc
      (ctx ∗ ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtomId + BitVec.ofNat 64 idx)
        .discarded [ssJtByte idx] ∗ P) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  obtain ⟨hsub, htake, hbyte⟩ := ss_jt_slice_eq hle
  have hslice : RODataAtomLoaded sessionStructureMergeFieldJtAtom pl ⊢
      ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtomId + BitVec.ofNat 64 idx)
        .discarded [ssJtByte idx] := by
    change RODataAtomLoaded sessionStructureMergeFieldJtAtom pl ⊢
      ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtom.id + BitVec.ofNat 64 idx)
        .discarded [ssJtByte idx]
    rw [← hbyte, ← htake]; exact roDataAtomLoaded_extract_slice hsub
  have hdup : ctx ⊢ ctx ∗
      ptsTo (pl.atomAddr sessionStructureMergeFieldJtAtomId + BitVec.ofNat 64 idx)
        .discarded [ssJtByte idx] :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hjt hslice))
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left P hdup)
    (by rw [sepConj_assoc]; exact Entails.rfl)) hk

private theorem ss_jt_at_028 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (idx : Nat) (hle : idx ≤ 14) (rb : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl)
    (hs : SsSavedRegs rb r) (hx8 : r.x8 = BitVec.ofNat 64 idx)
    (hk : ∀ r' : MachineRegs, SsSavedRegs rb r' →
      r'.x0 = r.x0 → r'.x1 = r.x1 → r'.x2 = r.x2 → r'.x3 = r.x3 → r'.x4 = r.x4 →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + ssJtTargetOff idx)
        (ctx ∗ regsOwn r' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x028#64)
      (ctx ∗ regsOwn r ∗ Frame) post := by
  refine reaches_with_ss_jt_byte hjt idx hle ?_
  have hr_eq : r = { r with x8 := BitVec.ofNat 64 idx } := by cases r; dsimp at hx8; subst hx8; rfl
  rw [hr_eq]
  sym_steps to 0x03c; sym_step; sym_bind_regs r'
  refine reaches_congr_pc ?_
    (Reaches.mono_pre (by sep_frame) (hk r' (ssSavedRegs_upd r' hs hs.1 hs.2.1) rfl rfl rfl rfl rfl))
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    dsimp only [ssJtByte, ssJtTargetOff]; bv_omega
  | _ + 15 => omega

/-! ## 2. Unified & Legacy Top-Level `P029` Contracts -/

set_option maxHeartbeats 400000 in
/-- Unified `AbiCallOk` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`,
`703i`) parameterized by `ProtoMergeEnv`. -/
theorem session_structure_merge_field_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded sessionStructureMergeFieldJtAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [uSessionStructureMergeFieldSpec]
  sym_open_inv as ⟨hx0_s, hx1_t, hx2_w, hx3_b, hx4_d, ht1, ht29, hd2, hd32,
    hbs_cap, hmax, hpa_in, hsa_in⟩
  have hbs_cap_p : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_cap E.lenCap_le
  change Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) _
    (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
      (mergeSessionStructureField depth sd tag wt bs)
      (physAvail - E.ssFieldP depth sd tag wt bs)
      (slotsAvail - E.ssFieldS depth sd tag wt bs) rb)
  refine reaches_peek_stack (by sep_frame; exact Entails.rfl) fun hsp512 => ?_
  refine reaches_peek_cursor (by sep_frame; exact Entails.rfl) fun hbnd => ?_
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by
    rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have _hsp_al := ss_sp0_aligned hsp hsp240
  sym_stack_alloc 240
  rw [show 512 + E.chainSubStack depth - 240 = E.ssSubStack depth by
    rw [← E.ss_stackNeed_eq]; omega]
  have hu240 : ptsToUninit (rb.sp - 240#64) 240 =
      (ptsToUninit (rb.sp - 240#64) 160 ∗
       ptsToUninit (rb.sp - 240#64 + 160#64) 8 ∗ ptsToUninit (rb.sp - 240#64 + 168#64) 8 ∗
       ptsToUninit (rb.sp - 240#64 + 176#64) 16 ∗ ptsToUninit (rb.sp - 240#64 + 192#64) 16 ∗
       ptsToUninit (rb.sp - 240#64 + 208#64) 16 ∗ ptsToUninit (rb.sp - 240#64 + 224#64) 16) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 240 =
        ptsToUninit ((rb.sp - 240#64) + 0#64) (240 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 240#64) 0 160 240 (by omega) (by omega),
        uninit_split (rb.sp - 240#64) 160 8 240 (by omega) (by omega),
        uninit_split (rb.sp - 240#64) 168 8 240 (by omega) (by omega),
        uninit_split (rb.sp - 240#64) 176 16 240 (by omega) (by omega),
        uninit_split (rb.sp - 240#64) 192 16 240 (by omega) (by omega),
        uninit_split (rb.sp - 240#64) 208 16 240 (by omega) (by omega), BitVec.add_zero]
  rw [hu240]
  sym_steps to 0x024; sym_branch hbhi
  · have hge16 : 16 ≤ tag := by
      have hlt : 14#32 < (BitVec.zeroExtend 64 (rb.x1.truncate 32 - 1#32)).truncate 32 := by
        simpa using hbhi
      rw [trunc32_zext64, hx1_t, BitVec.lt_def,
          show (14#32 : BitVec 32).toNat = 14 from rfl, tag_sub1_toNat ht1 ht29] at hlt
      omega
    obtain ⟨hm_eq, hp_eq, hs_eq⟩ := ssMerge_ge16_eq E (depth := depth) (sd := sd)
      (wt := wt) (bs := bs) hge16
    sym_bind_regs rHi
    have hsHi : SsSavedRegs rb rHi :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
      (ss_tail_skip_at_1f8 (r := rHi) E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        (mergeSessionStructureField depth sd tag wt bs) physAvail slotsAvail _ _ rb
        hsp hsp512 ht29 hd2 hd32 hbs_cap_p hbnd
        (hp_eq ▸ hpa_in) (hs_eq ▸ hsa_in) hm_eq
        (by rw [hp_eq]) (by rw [hs_eq])
        hpl hcode hsHi hx1_t hx2_w hx3_b hx4_d)
  · have hle15 : tag ≤ 15 := by
      have hnlt : ¬ (14#32 < (BitVec.zeroExtend 64 (rb.x1.truncate 32 - 1#32)).truncate 32) := by
        simpa using hbhi
      rw [trunc32_zext64, hx1_t, BitVec.lt_def,
          show (14#32 : BitVec 32).toNat = 14 from rfl, tag_sub1_toNat ht1 ht29] at hnlt
      omega
    sym_bind_regs rLo
    have hsLo : SsSavedRegs rb rLo :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hx8_lo : rLo.x8 = BitVec.ofNat 64 (tag - 1) := tag_sub1_zext64 hx1_t ht1 ht29
    refine Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
      (ss_jt_at_028 (r := rLo) (tag - 1) (by omega) rb
        (SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
         SessionStructureOwn E.Block selfPtr .full sd ∗
         ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
         ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
          (mergeSessionStructureField depth sd tag wt bs)
          (physAvail - E.ssFieldP depth sd tag wt bs)
          (slotsAvail - E.ssFieldS depth sd tag wt bs) rb)
        hcode hjt hsLo hx8_lo fun rArm hsArm hx0A hx1A hx2A hx3A hx4A => ?_)
    have hx0' : rArm.x0 = selfPtr := hx0A.trans hx0_s
    have hx1' : rArm.x1.truncate 32 = BitVec.ofNat 32 tag :=
      (congrArg (fun x => x.truncate 32) hx1A).trans hx1_t
    have hx2' : rArm.x2.truncate 8 = BitVec.ofNat 8 wt.toNat :=
      (congrArg (fun x => x.truncate 8) hx2A).trans hx2_w
    have hx3' : rArm.x3 = bufPtrPtr := hx3A.trans hx3_b
    have hx4' : rArm.x4.truncate 32 = BitVec.ofNat 32 depth :=
      (congrArg (fun x => x.truncate 32) hx4A).trans hx4_d
    match tag with
    | 0 => omega
    | 1 =>
      exact ss_arm_tag1_at_040 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 2 =>
      exact ss_arm_tag2_at_24c E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 3 =>
      exact ss_arm_tag3_at_220 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 4 =>
      exact ss_arm_tag4_at_1c0 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 5 =>
      exact ss_arm_tag5_at_0a4 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 6 =>
      exact ss_arm_tag6_at_108 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hd32 hbs_cap hmax
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _)
        hpl hcode hcm hmro hrt hsArm hx0' hx2' hx3' hx4'
    | 7 =>
      exact ss_arm_tag7_at_278 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hd32 hbs_cap hmax
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _)
        hpl hcode hcm halloc hmro hrt hsArm hx0' hx2' hx3' hx4'
    | 8 =>
      exact ss_tail_skip_at_1f8 E depth 8 wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        (mergeSessionStructureField depth sd 8 wt bs) physAvail slotsAvail _ _ rb
        hsp hsp512 ht29 hd2 hd32 hbs_cap_p hbnd hpa_in hsa_in rfl
        (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx1' hx2' hx3' hx4'
    | 9 =>
      exact ss_arm_tag9_at_31c E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hd32 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _)
        hpl hcode hmro hsArm hx0' hx2' hx3' hx4'
    | 10 =>
      exact ss_arm_tag10_at_3a0 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 11 =>
      exact ss_arm_tag11_at_374 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 12 =>
      exact ss_tail_skip_at_1f8 E depth 12 wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        (mergeSessionStructureField depth sd 12 wt bs) physAvail slotsAvail _ _ rb
        hsp hsp512 ht29 hd2 hd32 hbs_cap_p hbnd hpa_in hsa_in rfl
        (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx1' hx2' hx3' hx4'
    | 13 =>
      exact ss_arm_tag13_at_06c E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | 14 =>
      exact ss_arm_tag14_at_174 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hd32 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3' hx4'
    | 15 =>
      exact ss_arm_tag15_at_0d0 E depth wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs
        physAvail slotsAvail _ _ rb hsp hsp512 hd2 hbs_cap_p hbnd
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) hpl hcode hsArm hx0' hx2' hx3'
    | _ + 16 => omega

/-- Top-level `AbiCallOk` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`). -/
theorem session_structure_merge_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_ssFieldP_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hS := ofMallocng_ssFieldS_eq m hext hpl halloc hrt hm depth sd tag wt bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uSessionStructureMergeFieldSpec E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail)
    (by dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec]; omega)
    (fun rb => ?_) (fun _ rb' => ?_)
    (session_structure_merge_field_unified_ok E depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs physAvail slotsAvail hpl halloc hcodecs hsess hmro hrt)
  · dsimp only [sessionStructureMergeFieldSpec, uSessionStructureMergeFieldSpec, E]
    rw [hP, hS]; exact Entails.rfl
  · dsimp only [uSessionStructureMergeFieldSpec, sessionStructureMergeFieldSpec, E]
    rw [hP, hS]
    cases mergeSessionStructureField depth sd tag wt bs with
    | some p =>
      rcases p with ⟨sd', bs'⟩; dsimp only
      refine pure_sepConj_elim_left fun hr0 => ?_
      let pa0 := physAvail - ssMergeFieldPhys depth sd tag wt bs
      let sa0 := slotsAvail - ssMergeFieldSlots depth sd tag wt bs
      let qSa : Nat → SepProp := fun sa =>
        ⌜rb'.x0 = 0#64 ∧ pa0 ≤ pa0 ∧ sa0 ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa0 sa
      let qPa : Nat → SepProp := fun pa => ∃ₛ sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ pa0 ≤ pa ∧ sa0 ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
      have h1 : (SessionStructureOwn m.Block selfPtr .full sd' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa0 sa0) ⊢ qSa sa0 :=
        pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
      exact Entails.trans h1 (Entails.trans (sepExists_intro qSa sa0) (sepExists_intro qPa pa0))
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]
      refine sepExists_mono fun sdErr => ?_
      refine Entails.trans (by sep_perm :
        (SessionStructureOwn m.Block selfPtr .full sdErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗
          (∃ₛ pa sa : Nat,
            ⌜physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
              slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
            m.Heap pa sa)) ⊢
        ((∃ₛ pa sa : Nat,
            ⌜physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
              slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
            m.Heap pa sa) ∗
          (SessionStructureOwn m.Block selfPtr .full sdErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 rb'.x0))) ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pa => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun sa => ?_
      sep_perm

/-- Convenience `ProtocolCarvedCtx` wrapper for `P029` `session_structure_merge_field_ok`. -/
theorem session_structure_merge_field_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs physAvail slotsAvail) :=
  session_structure_merge_field_ok m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
    dq sd bs physAvail slotsAvail hpl
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    (Entails.trans hcarved ProtocolCarvedCtx.toCodecs)
    (Entails.trans hcarved ProtocolCarvedCtx.toSession)
    hmro hrt hm hext

/-- Convenience `ProtocolCarvedCtx` wrapper for `P031` `chain_merge_atom_ok`. -/
theorem chain_merge_carved_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcarved : ctx ⊢ ProtocolCarvedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) :=
  chain_merge_atom_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail
    hpl
    (Entails.trans (Entails.trans hcarved ProtocolCarvedCtx.toCodecs)
      (by unfold ProtocolCodecsCtx; sep_cancel))
    (Entails.trans hcarved ProtocolCarvedCtx.toAllocDrop)
    hrt hm hext

end LibsignalBinary.Proofs.Protocol.SessionMerge
