/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.HandshakeClone2

/-!
# `<session_structure::Chain as Clone>::clone` Contract (`Cli.HandshakeClone`)

Proves `0-sorry` `AbiCallOk` contract (`handshake_chain_clone_hrm_ok`) for
`handshakeChainCloneAtom` (`0x25fadc`, `218i`) matching `Protocol.SessionClone1.protoChainCloneSpec`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeClone

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit sepExists_intro emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_contradict_false reaches_pure_4th
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  reaches_strip_alloc_pure SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_step
  vecU8ClonePhysCost vecU8CloneSlotsCost
  vecMkClonePhysCost vecMkCloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  protoChainClonePhysCost protoChainCloneSlotsCost ProtoMessageKeyCloneBounded
  ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty
  pack_rustVecU8Src alloc_u8_pure memcpy_u8_pure
  ClonedOptCkParts ze64_trunc32 ite_true_of ite_false_of
  protoChainCloneSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeChainCloneAtom hrm_ctx_chain_clone hrm_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Cli.HandshakeClone2 (handshake_chain_clone_stage4)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

private theorem reaches_strip_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜a = b⌝ ∗ R) (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left fun _ => hk)

/-! ## 1. `<session_structure::Chain as Clone>::clone` (`handshake_chain_clone_hrm_ok`) -/

set_option maxHeartbeats 400000 in
private theorem handshake_chain_clone_stage3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (ch : ProtoChainData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 : MachineRegs) (hsp_bound : 208 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 208#64).toNat % 16 = 0)
    (hsret104 : rb0.x0.toNat + 104 ≤ 2 ^ 64)
    (hckMax : match ch.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hpa2_cost : pa2 - optChainKeyClonePhysCost ch.chainKey - vecMkClonePhysCost ch.messageKeys =
      physAvail - protoChainClonePhysCost ch)
    (hsa2_cost : sa2 - optChainKeyCloneSlotsCost ch.chainKey - vecMkCloneSlotsCost ch.messageKeys =
      slotsAvail - protoChainCloneSlotsCost ch)
    (hpa2_le : optChainKeyClonePhysCost ch.chainKey + vecMkClonePhysCost ch.messageKeys ≤ pa2)
    (hsa2_le : optChainKeyCloneSlotsCost ch.chainKey + vecMkCloneSlotsCost ch.messageKeys ≤ sa2)
    (c3 : Nat) (b3 : BitVec 64) (hle3 : ch.messageKeys.length ≤ c3) (Src12 : SepProp)
    (hpackSrcChain :
      (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗
        ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
        ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          if dq = .full then
            ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3)
          else emp) ∗
        (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)) ⊢
      ProtoChainOwn srcBlock rb0.x1 dq ch)
    (rb2 : MachineRegs) (o1 o2 : BitVec 64)
    (e_sp : rb2.sp = rb0.sp - 208#64) (e_29 : rb2.x29 = (rb0.sp - 208#64) + 112#64)
    (e_19 : rb2.x19 = rb0.x0) (e_26 : rb2.x26 = rb0.x1)
    (e_21 : rb2.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length) (e_22 : rb2.x22 = o1)
    (e_23 : rb2.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (e_24 : rb2.x24 = o2)
    (hsimd2 : SimdCsEq rb0 rb2) :
    let spF := rb0.sp - 208#64
    Reaches onExit
      (pl.atomAddr handshakeChainCloneAtom.id +
        match ch.chainKey with | none => 0xf4#64 | some _ => 0x94#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow spF m.mallocStackNeed ∗ ptsToUninit rb0.x0 104 ∗
        ClonedVecParts m.Block o1 ch.senderRatchetKey ∗
        ClonedVecParts m.Block o2 ch.senderRatchetKeyPrivate ∗ ptsToUninit spF 112 ∗
        (ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗
          ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
          ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
            if dq = .full then
              ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3)
            else emp) ∗
          (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)) ∗ m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (208 + m.mallocStackNeed) ∗
        (ProtoChainOwn m.Block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗
          m.Heap (physAvail - protoChainClonePhysCost ch)
            (slotsAvail - protoChainCloneSlotsCost ch))) := by
  intro spF
  have hven_s3 := hpl.no_veneers handshakeChainCloneAtom.id 0xa4
  have hven_a3 := hpl.no_veneers handshakeChainCloneAtom.id 0xb0
  have hven_m3 := hpl.no_veneers handshakeChainCloneAtom.id 0xc4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := pa2 - optChainKeyClonePhysCost ch.chainKey
  let sa3 := sa2 - optChainKeyCloneSlotsCost ch.chainKey
  let SrcKeep := Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey
  have hpa3_le : vecMkClonePhysCost ch.messageKeys ≤ pa3 := by dsimp only [pa3]; omega
  have hsa3_le : vecMkCloneSlotsCost ch.messageKeys ≤ sa3 := by dsimp only [sa3]; omega
  have hr2 : rb2 = { rb2 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2 } := by
    cases rb2; dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 e_24 ⊢
    rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23, e_24]
  cases hck : ch.chainKey with
  | none =>
    rw [hr2]
    have hp3 : pa3 = pa2 := by simp [pa3, optChainKeyClonePhysCost, hck]
    have hs3 : sa3 = sa2 := by simp [sa3, optChainKeyCloneSlotsCost, hck]
    have hck_n : emp ⊢ ClonedOptCkParts m.Block vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32) none := by
      dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    sym_steps to 0x100
    sym_branch hbr_m
    · have hm0 : ch.messageKeys.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_m
      sym_bind_regs rb3
      have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
        hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
        hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
        rb3 o1 o2 vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
      dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hck_n]; sep_frame) hs4_step
    · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
      sym_bind_regs rb3
      have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
        hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
        hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
        rb3 o1 o2 vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
      dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hck_n]; sep_frame) hs4_step
  | some ck =>
    have hck_lenMax : ck.key.length ≤ MAX_MALLOC_REQ := by simpa [hck] using hckMax
    rw [hr2]; dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    sym_open_inv as ⟨srcCkPad, cCk, bCk, hsCk32, hsrcCkPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackSrcCk :
        (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗
          ptsToU64 (rb0.x1 + 80#64) dq bCk ∗
          ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗
          (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗
            if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗
          ptsToU32 (rb0.x1 + 96#64) dq ck.index ∗ ptsTo (rb0.x1 + 100#64) dq srcCkPad) ⊢
        OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ srcCkPad)
      rw [pure_eq_emp ⟨hsCk32, hsrcCkPad⟩, emp_sepConj]
      have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk)
        (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk
      sep_rw [pk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    by_cases hck0 : ck.key.length = 0
    · have hck_nil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
      have hp3 : pa3 = pa2 := by simp [pa3, optChainKeyClonePhysCost, hck, vecU8ClonePhysCost, hck0]
      have hs3 : sa3 = sa2 := by simp [sa3, optChainKeyCloneSlotsCost, hck, vecU8CloneSlotsCost, hck0]
      have hck_p : emp ⊢ ClonedOptCkParts m.Block (BitVec.ofNat 64 ck.key.length) 1#64 ck.index (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
        exact hck_nil ▸ clonedVecParts_empty m.Block
      sym_steps to 0x9c; sym_branch hbr_ck
      · sym_steps to 0x2d8
        sym_branch hbr_m
        · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
          sym_bind_regs rb3
          have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
            hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
            hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
            rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) 1#64 ck.index
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd2 rfl)
          dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
        · have hm0 : ch.messageKeys.length = 0 := by
            simp only [bne_eq_false_iff_eq] at hbr_m
            exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
          sym_bind_regs rb3
          have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
            hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
            hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
            rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) 1#64 ck.index
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd2 rfl)
          dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
      · exfalso; simp [hck0] at hbr_ck
    · have hcCk_ne : cCk ≠ 0 := by omega
      simp only [hcCk_ne, ↓reduceIte] at hpackSrcCk ⊢
      sym_steps to 0x9c; sym_branch hbr_ck
      · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_ck)
      · sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2)
          (by omega : 1 ≤ ck.key.length) hck_lenMax
          (by dsimp only [optChainKeyClonePhysCost, vecU8ClonePhysCost] at hpa2_le; simp only [hck, hck0, ↓reduceIte] at hpa2_le; omega)
          (by dsimp only [optChainKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa2_le; simp only [hck, hck0, ↓reduceIte] at hsa2_le; omega)
        sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
        have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let oCk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oCk) (n := ck.key.length)
            (by sep_frame; exact Entails.rfl) fun hoCkNe _ hoCkBnd => ?_
          sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hck_lenMax hoCkBnd (by omega)
          sym_call (hrm_memcpy_uninit_ok dq ck.key hpl hctx)
          have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
          refine reaches_strip_eq (a := rb_ret.x0) (b := oCk) (by sep_frame; exact Entails.rfl) ?_
          have hp3 : pa3 = pa2 - mallocPhysCost ck.key.length := by
            simp [pa3, optChainKeyClonePhysCost, hck, vecU8ClonePhysCost, hck0]
          have hs3 : sa3 = sa2 - mallocSlotsCost ck.key.length := by
            simp [sa3, optChainKeyCloneSlotsCost, hck, vecU8CloneSlotsCost, hck0]
          have hck_p : (ptsTo oCk .full ck.key ∗ m.Block oCk ck.key.length) ⊢
              ClonedOptCkParts m.Block (BitVec.ofNat 64 ck.key.length) oCk ck.index (some ck) := by
            dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
            exact clonedVecParts_nonempty hck0 (by omega) hoCkNe hoCkBnd
          sym_steps to 0xd0
          sym_branch hbr_m
          · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
            sym_bind_regs rb3
            have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
              hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
              hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
              rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) oCk ck.index
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck, hp3, hs3]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
          · have hm0 : ch.messageKeys.length = 0 := by
              simp only [bne_eq_false_iff_eq] at hbr_m
              exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
            sym_step; sym_bind_regs rb3
            have hs4_step := handshake_chain_clone_stage4 m srcBlock dq ch hpl hctx hcode hrt hm rb0
              hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3
              hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain
              rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) oCk ck.index
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck, hp3, hs3]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step

set_option maxHeartbeats 400000 in
theorem handshake_chain_clone_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl := hrm_ctx_chain_clone hctx
  have hven_s1 := hpl.no_veneers handshakeChainCloneAtom.id 0x34
  have hven_a1 := hpl.no_veneers handshakeChainCloneAtom.id 0x40
  have hven_m1 := hpl.no_veneers handshakeChainCloneAtom.id 0x54
  have hven_s2 := hpl.no_veneers handshakeChainCloneAtom.id 0x64
  have hven_a2 := hpl.no_veneers handshakeChainCloneAtom.id 0x70
  have hven_m2 := hpl.no_veneers handshakeChainCloneAtom.id 0x84
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [protoChainCloneSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hsret104, ⟨hsrkMax, hsrkPrivMax, hckMax, hmks104Max, hmksAll⟩, hpa0, hsa0⟩ => ?_
  subst hx0 hx1
  let FinalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (208 + m.mallocStackNeed) ∗
      (ProtoChainOwn m.Block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗
        m.Heap (physAvail - protoChainClonePhysCost ch)
          (slotsAvail - protoChainCloneSlotsCost ch))
  change Reaches _ _ _ FinalPost
  dsimp only [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, hsrc104,
    hs1_24, hle1, hc1_63, hne1, hbnd1,
    hs2_24, hle2, hc2_63, hne2, hbnd2,
    hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_stack_alloc 208
  let spF := rb0.sp - 208#64
  have hsp_al : spF.toNat % 16 = 0 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb0.sp.toNat - 208) % 16 = 0; omega
  dsimp only [protoChainClonePhysCost, protoChainCloneSlotsCost] at hpa0 hsa0
  let pa1 := physAvail - vecU8ClonePhysCost ch.senderRatchetKey
  let sa1 := slotsAvail - vecU8CloneSlotsCost ch.senderRatchetKey
  let pa2 := pa1 - vecU8ClonePhysCost ch.senderRatchetKeyPrivate
  let sa2 := sa1 - vecU8CloneSlotsCost ch.senderRatchetKeyPrivate
  let SavedRegs : SepProp :=
    ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let Src12 : SepProp :=
    ptsToU64 rb0.x1 dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 8#64) dq b1 ∗
    ptsToU64 (rb0.x1 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
    (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗
      if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
    ptsToU64 (rb0.x1 + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 32#64) dq b2 ∗
    ptsToU64 (rb0.x1 + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
    (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗
      if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp)
  let SrcVecs : SepProp :=
    ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
    ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
    (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
      if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
    (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)
  have hpackSrcChain : SrcVecs ⊢ ProtoChainOwn srcBlock rb0.x1 dq ch := by
    dsimp only [SrcVecs, Src12, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
    have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1) (bufPtr := b1) (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
    have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
    have p3 :
        (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
          ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
            if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢
        VecProtoMessageKeyOwn srcBlock (rb0.x1 + 48#64) dq ch.messageKeys := by
      dsimp only [VecProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3)
      refine Entails.trans ?_ (sepExists_intro _ b3)
      rw [pure_eq_emp ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at p2
    sep_rw [p1]; sep_rw [p2]; sep_rw [p3]; sep_frame
  have hpa2_cost : pa2 - optChainKeyClonePhysCost ch.chainKey - vecMkClonePhysCost ch.messageKeys =
      physAvail - protoChainClonePhysCost ch := by dsimp only [pa2, pa1, protoChainClonePhysCost]; omega
  have hsa2_cost : sa2 - optChainKeyCloneSlotsCost ch.chainKey - vecMkCloneSlotsCost ch.messageKeys =
      slotsAvail - protoChainCloneSlotsCost ch := by dsimp only [sa2, sa1, protoChainCloneSlotsCost]; omega
  have hpa2_le : optChainKeyClonePhysCost ch.chainKey + vecMkClonePhysCost ch.messageKeys ≤ pa2 := by
    dsimp only [pa2, pa1]; omega
  have hsa2_le : optChainKeyCloneSlotsCost ch.chainKey + vecMkCloneSlotsCost ch.messageKeys ≤ sa2 := by
    dsimp only [sa2, sa1]; omega
  have hstage2 : ∀ (rb1 : MachineRegs) (o1 : BitVec 64),
      rb1.sp = spF → rb1.x29 = spF + 112#64 → rb1.x19 = rb0.x0 → rb1.x26 = rb0.x1 →
      rb1.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length → rb1.x22 = o1 →
      rb1.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length → SimdCsEq rb0 rb1 →
      Reaches onExit
        (pl.atomAddr handshakeChainCloneAtom.id +
          if ch.senderRatchetKeyPrivate.length = 0 then 0xe4#64 else 0x60#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF m.mallocStackNeed ∗ ptsToUninit rb0.x0 104 ∗
          ClonedVecParts m.Block o1 ch.senderRatchetKey ∗ ptsToUninit spF 112 ∗
          SavedRegs ∗ SrcVecs ∗ m.Heap pa1 sa1) FinalPost := by
    intro rb1 o1 e_sp e_29 e_19 e_26 e_21 e_22 e_23 hsimd1
    have hr1 : rb1 = { rb1 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length } := by
      cases rb1; dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 ⊢
      rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23]
    by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · have hp_nil : ch.senderRatchetKeyPrivate = [] := List.eq_nil_of_length_eq_zero hp0
      rw [ite_true_of hp0, hr1]; dsimp only [SrcVecs, Src12]
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8ClonePhysCost, hp0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, hp0]
      have hc2_e : emp ⊢ ClonedVecParts m.Block 1#64 ch.senderRatchetKeyPrivate :=
        hp_nil ▸ clonedVecParts_empty m.Block
      cases hck : ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨ckTail, hsCk32, hckTail⟩
        have hpackCkN :
            (ptsToU64 (rb0.x1 + 72#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 72#64) + 8#64) dq ckTail) ⊢
            OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq none := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail)
          rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_frame
        sym_steps to 0xf0; sym_branch hbr_ck
        sym_bind_regs rb2
        have hs3_step := handshake_chain_clone_stage3 m srcBlock dq ch hpl hctx hcode hrt hm rb0
          hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2
          hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain
          rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
        dsimp only at hs3_step; rw [hck] at hs3_step
        exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hpackCkN]; sep_rw [hc2_e]; sep_frame) hs3_step
      | some ck =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
        sym_open_inv as ⟨ckPad, cCk, bCk, hsCk32, hckPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        have hpackCkS :
            (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((rb0.x1 + 72#64) + 8#64) dq bCk ∗
              ptsToU64 ((rb0.x1 + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
              (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗
              ptsToU32 ((rb0.x1 + 72#64) + 24#64) dq ck.index ∗ ptsTo ((rb0.x1 + 72#64) + 28#64) dq ckPad) ⊢
            OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad)
          rw [pure_eq_emp ⟨hsCk32, hckPad⟩, emp_sepConj]
          have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
          sep_rw [pk]; sep_frame
        sym_steps to 0xf0; sym_branch hbr_ck
        · sym_bind_regs rb2
          have hs3_step := handshake_chain_clone_stage3 m srcBlock dq ch hpl hctx hcode hrt hm rb0
            hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2
            hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain
            rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
          dsimp only at hs3_step; rw [hck] at hs3_step
          exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hpackCkS]; sep_rw [hc2_e]; sep_frame) hs3_step
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr_ck
          have := ofNat64_add_one_ne_zero hcCk63; rw [beq_iff_eq.mpr hbr_ck] at this; cases this
    · have hc2_ne : c2 ≠ 0 := by omega
      rw [ite_false_of hp0, hr1]; dsimp only [SrcVecs, Src12]; simp only [hc2_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1)
        (by omega : 1 ≤ ch.senderRatchetKeyPrivate.length) hsrkPrivMax
        (by dsimp only [pa1, vecU8ClonePhysCost] at hpa0 ⊢; simp only [hp0, ↓reduceIte] at hpa0 ⊢; omega)
        (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa0 ⊢; simp only [hp0, ↓reduceIte] at hsa0 ⊢; omega)
      sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
      have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o2) (n := ch.senderRatchetKeyPrivate.length)
          (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
        sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsrkPrivMax ho2Bnd (by omega)
        sym_call (hrm_memcpy_uninit_ok dq ch.senderRatchetKeyPrivate hpl hctx)
        have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := o2) (by sep_frame; exact Entails.rfl) ?_
        have hp2 : pa2 = pa1 - mallocPhysCost ch.senderRatchetKeyPrivate.length := by
          simp [pa2, vecU8ClonePhysCost, hp0]
        have hs2 : sa2 = sa1 - mallocSlotsCost ch.senderRatchetKeyPrivate.length := by
          simp [sa2, vecU8CloneSlotsCost, hp0]
        have hc2_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o2) hp0 (by omega) ho2Ne ho2Bnd
        cases hck : ch.chainKey with
        | none =>
          dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨ckTail, hsCk32, hckTail⟩
          have hpackCkN :
              (ptsToU64 (rb0.x1 + 72#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 72#64) + 8#64) dq ckTail) ⊢
              OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq none := by
            dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail)
            rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_frame
          sym_steps to 0x90; sym_branch hbr_ck
          sym_bind_regs rb2
          have hs3_step := handshake_chain_clone_stage3 m srcBlock dq ch hpl hctx hcode hrt hm rb0
            hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2
            hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain
            rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          dsimp only at hs3_step; rw [hck] at hs3_step
          exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpackCkN]; sep_rw [hc2_p]; sep_frame) hs3_step
        | some ck =>
          dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
          sym_open_inv as ⟨ckPad, cCk, bCk, hsCk32, hckPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
          have hpackCkS :
              (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((rb0.x1 + 72#64) + 8#64) dq bCk ∗
                ptsToU64 ((rb0.x1 + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
                (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗
                ptsToU32 ((rb0.x1 + 72#64) + 24#64) dq ck.index ∗ ptsTo ((rb0.x1 + 72#64) + 28#64) dq ckPad) ⊢
              OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
            dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad)
            rw [pure_eq_emp ⟨hsCk32, hckPad⟩, emp_sepConj]
            have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
            sep_rw [pk]; sep_frame
          sym_steps to 0x90; sym_branch hbr_ck
          · exfalso; rw [ofNat64_add_one_ne_zero hcCk63] at hbr_ck; cases hbr_ck
          · sym_bind_regs rb2
            have hs3_step := handshake_chain_clone_stage3 m srcBlock dq ch hpl hctx hcode hrt hm rb0
              hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2
              hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain
              rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs3_step; rw [hck] at hs3_step
            exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpackCkS]; sep_rw [hc2_p]; sep_frame) hs3_step
  by_cases hs0 : ch.senderRatchetKey.length = 0
  · have hs_nil : ch.senderRatchetKey = [] := List.eq_nil_of_length_eq_zero hs0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8ClonePhysCost, hs0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8CloneSlotsCost, hs0]
    have hc1_e : emp ⊢ ClonedVecParts m.Block 1#64 ch.senderRatchetKey :=
      hs_nil ▸ clonedVecParts_empty m.Block
    sym_steps to 0x2c; sym_branch hbr_s
    · sym_steps to 0xe0; sym_branch hbr_p
      · have hp0 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h0 => by simp [h0] at hbr_p
        sym_bind_regs rb1
        have hs2_step := hstage2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_false_of hp0] at hs2_step
        exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [Nat.add_sub_cancel_left]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
      · have hp0 : ch.senderRatchetKeyPrivate.length = 0 := by
          simp only [bne_eq_false_iff_eq] at hbr_p
          exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_p)
        sym_bind_regs rb1
        have hs2_step := hstage2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_true_of hp0] at hs2_step
        exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [Nat.add_sub_cancel_left]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
    · exfalso; simp [hs0] at hbr_s
  · have hc1_ne : c1 ≠ 0 := by omega
    simp only [hc1_ne, ↓reduceIte]
    sym_steps to 0x2c; sym_branch hbr_s
    · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_s)
    · sym_steps; sym_call hshim; have hs_a := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := physAvail) (sa := slotsAvail)
        (by omega : 1 ≤ ch.senderRatchetKey.length) hsrkMax
        (by dsimp only [vecU8ClonePhysCost] at hpa0; simp only [hs0, ↓reduceIte] at hpa0; omega)
        (by dsimp only [vecU8CloneSlotsCost] at hsa0; simp only [hs0, ↓reduceIte] at hsa0; omega)
      sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
      have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o1) (n := ch.senderRatchetKey.length)
          (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
        sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsrkMax ho1Bnd (by omega)
        sym_call (hrm_memcpy_uninit_ok dq ch.senderRatchetKey hpl hctx)
        have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        have hp1 : pa1 = physAvail - mallocPhysCost ch.senderRatchetKey.length := by
          simp [pa1, vecU8ClonePhysCost, hs0]
        have hs1 : sa1 = slotsAvail - mallocSlotsCost ch.senderRatchetKey.length := by
          simp [sa1, vecU8CloneSlotsCost, hs0]
        have hc1_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o1) hs0 (by omega) ho1Ne ho1Bnd
        sym_steps to 0x5c; sym_branch hbr_p
        · have hp0 : ch.senderRatchetKeyPrivate.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_p
          sym_bind_regs rb1
          have hs2_step := hstage2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_true_of hp0] at hs2_step
          exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [hc1_ne, ↓reduceIte, hp1, hs1, Nat.add_sub_cancel_left]; sep_rw [hc1_p]; sep_frame) hs2_step
        · have hp0 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h0 => by simp [h0] at hbr_p
          sym_bind_regs rb1
          have hs2_step := hstage2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_false_of hp0] at hs2_step
          exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [hc1_ne, ↓reduceIte, hp1, hs1, Nat.add_sub_cancel_left]; sep_rw [hc1_p]; sep_frame) hs2_step

end LibsignalBinary.Proofs.Cli.HandshakeClone
