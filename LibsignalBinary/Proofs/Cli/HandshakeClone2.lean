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
import LibsignalBinary.Proofs.Cli.HandshakeClone1

/-!
# `<session_structure::Chain as Clone>::clone` Stage 4 Helper (`Cli.HandshakeClone2`)

Proves `handshake_chain_clone_stage4` (`messageKeys` vector allocation, loop, and epilogue) for
`handshakeChainCloneAtom` (`0x25fadc`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeClone2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit emp_sepConj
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
  ProtoMessageKeySliceOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo
  reaches_merge_uninit ptsToU64_pair_eq ofNat64_toNat
  reaches_strip_alloc_pure SimdCsEq simdCsEq_upd simdCsEq_step
  mkSliceClonePhysCost mkSliceCloneSlotsCost
  vecMkClonePhysCost vecMkCloneSlotsCost
  protoChainClonePhysCost protoChainCloneSlotsCost ProtoMessageKeyCloneBounded
  ClonedVecParts max_malloc_req_lt_pow63
  pack_clonedVecParts
  ClonedOptCkParts pack_clonedOptCkParts ClonedVecMkParts pack_clonedVecMkParts
  ze64_trunc32 ite_true_of ite_false_of mul_104_bv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone1 (clone_mk_loop)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

set_option maxHeartbeats 400000 in
theorem handshake_chain_clone_stage4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (ch : ProtoChainData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 : MachineRegs) (hsp_bound : 208 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 208#64).toNat % 16 = 0)
    (hsret104 : rb0.x0.toNat + 104 ≤ 2 ^ 64)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ)
    (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (physAvail slotsAvail pa3 sa3 : Nat)
    (hpa3_cost : pa3 - vecMkClonePhysCost ch.messageKeys = physAvail - protoChainClonePhysCost ch)
    (hsa3_cost : sa3 - vecMkCloneSlotsCost ch.messageKeys = slotsAvail - protoChainCloneSlotsCost ch)
    (hpa3_le : vecMkClonePhysCost ch.messageKeys ≤ pa3)
    (hsa3_le : vecMkCloneSlotsCost ch.messageKeys ≤ sa3)
    (c3 : Nat) (b3 : BitVec 64) (hle3 : ch.messageKeys.length ≤ c3) (SrcKeep : SepProp)
    (hpackSrcChain :
      (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗
        ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
        ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
          if dq = .full then
            ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3)
          else emp) ∗ SrcKeep) ⊢
      ProtoChainOwn srcBlock rb0.x1 dq ch)
    (rb3 : MachineRegs) (o1 o2 wCkCap wCkBuf : BitVec 64) (wCkIdx : BitVec 32)
    (e_sp : rb3.sp = rb0.sp - 208#64) (e_29 : rb3.x29 = (rb0.sp - 208#64) + 112#64)
    (e_19 : rb3.x19 = rb0.x0) (e_26 : rb3.x26 = rb0.x1)
    (e_21 : rb3.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length) (e_22 : rb3.x22 = o1)
    (e_23 : rb3.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (e_24 : rb3.x24 = o2)
    (e_25 : rb3.x25 = wCkCap) (e_28 : rb3.x28 = wCkBuf)
    (e_27 : rb3.x27.truncate 32 = wCkIdx)
    (e_20 : rb3.x20 = BitVec.ofNat 64 ch.messageKeys.length)
    (hsimd3 : SimdCsEq rb0 rb3) :
    let spF := rb0.sp - 208#64
    Reaches onExit
      (pl.atomAddr handshakeChainCloneAtom.id +
        if ch.messageKeys.length = 0 then 0x2dc#64 else 0x104#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF m.mallocStackNeed ∗ ptsToUninit rb0.x0 104 ∗
        ClonedVecParts m.Block o1 ch.senderRatchetKey ∗
        ClonedVecParts m.Block o2 ch.senderRatchetKeyPrivate ∗
        ClonedOptCkParts m.Block wCkCap wCkBuf wCkIdx ch.chainKey ∗
        ptsToUninit spF 64 ∗
        ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
        ptsToUninit (spF + 72#64) 40 ∗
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
            else emp) ∗ SrcKeep) ∗ m.Heap pa3 sa3)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (208 + m.mallocStackNeed) ∗
        (ProtoChainOwn m.Block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗
          m.Heap (physAvail - protoChainClonePhysCost ch)
            (slotsAvail - protoChainCloneSlotsCost ch))) := by
  intro spF
  have hven_s4 := hpl.no_veneers handshakeChainCloneAtom.id 0x124
  have hven_a4 := hpl.no_veneers handshakeChainCloneAtom.id 0x130
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa4 := pa3 - vecMkClonePhysCost ch.messageKeys
  let sa4 := sa3 - vecMkCloneSlotsCost ch.messageKeys
  let SavedRegs : SepProp :=
    ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
    ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let MkSrc : SepProp :=
    ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
    ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
    (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
      if dq = .full then
        ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3)
      else emp) ∗ SrcKeep
  let FinalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (208 + m.mallocStackNeed) ∗
      (ProtoChainOwn m.Block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗
        m.Heap (physAvail - protoChainClonePhysCost ch)
          (slotsAvail - protoChainCloneSlotsCost ch))
  have hepilogue : ∀ (rbE : MachineRegs) (oMks : BitVec 64),
      rbE.sp = spF → rbE.x29 = spF + 112#64 → rbE.x19 = rb0.x0 →
      rbE.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length → rbE.x22 = o1 →
      rbE.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length → rbE.x24 = o2 →
      rbE.x25 = wCkCap → rbE.x28 = wCkBuf → rbE.x27.truncate 32 = wCkIdx →
      rbE.x9 = oMks → SimdCsEq rb0 rbE →
      Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x2e0#64)
        (ctx ∗ regsOwn rbE ∗ StackBelow spF m.mallocStackNeed ∗ ptsToUninit rb0.x0 104 ∗
          ClonedVecParts m.Block o1 ch.senderRatchetKey ∗
          ClonedVecParts m.Block o2 ch.senderRatchetKeyPrivate ∗
          ClonedOptCkParts m.Block wCkCap wCkBuf wCkIdx ch.chainKey ∗
          ClonedVecMkParts m.Block oMks ch.messageKeys ∗ ptsToUninit spF 64 ∗
          ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
          ptsToUninit (spF + 72#64) 40 ∗ SavedRegs ∗ MkSrc ∗ m.Heap pa4 sa4) FinalPost := by
    intro rbE oMks s_sp s_29 s_19 s_21 s_22 s_23 s_24 s_25 s_28 s_27 s_9 hsimdE
    have hrE : rbE = { rbE with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2, x25 := wCkCap, x28 := wCkBuf, x9 := oMks } := by
      cases rbE; dsimp only at s_sp s_29 s_19 s_21 s_22 s_23 s_24 s_25 s_28 s_9 ⊢
      rw [s_sp, s_29, s_19, s_21, s_22, s_23, s_24, s_25, s_28, s_9]
    rw [hrE]; dsimp only [SavedRegs, spF, FinalPost]; sym_steps; sym_stack_free
    repeat rw [← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [s_27]
    refine reaches_mat_uninit (rb0.x0 + 100#64) 4 (by sep_frame; exact Entails.rfl) fun outCkPad houtCkPad => ?_
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimdE; sym_ret
    have q1 := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0) (outBuf := o1)
      (bs := ch.senderRatchetKey) (by omega)
    have q2 := pack_clonedVecParts (block := m.Block) (hdrPtr := rb0.x0 + 24#64) (outBuf := o2)
      (bs := ch.senderRatchetKeyPrivate)
      (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
    have q3 := pack_clonedVecMkParts (block := m.Block) (hdrPtr := rb0.x0 + 48#64) (outBuf := oMks)
      (mks := ch.messageKeys)
      (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
    have q4 := pack_clonedOptCkParts (block := m.Block) (hdrPtr := rb0.x0 + 72#64)
      (wCap := wCkCap) (wBuf := wCkBuf) (wIdx := wCkIdx) (pad := outCkPad) (opt := ch.chainKey)
      (by rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
      houtCkPad
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at q2 q3 q4
    rw [show pa4 = physAvail - protoChainClonePhysCost ch from hpa3_cost,
      show sa4 = slotsAvail - protoChainCloneSlotsCost ch from hsa3_cost]
    have hpackDst :
        (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          ptsToU64 (rb0.x0 + 8#64) .full o1 ∗
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          ClonedVecParts m.Block o1 ch.senderRatchetKey ∗
          ptsToU64 (rb0.x0 + 24#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          ptsToU64 (rb0.x0 + 32#64) .full o2 ∗
          ptsToU64 (rb0.x0 + 40#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          ClonedVecParts m.Block o2 ch.senderRatchetKeyPrivate ∗
          ptsToU64 (rb0.x0 + 48#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ptsToU64 (rb0.x0 + 56#64) .full oMks ∗
          ptsToU64 (rb0.x0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ClonedVecMkParts m.Block oMks ch.messageKeys ∗
          ptsToU64 (rb0.x0 + 72#64) .full wCkCap ∗
          ptsToU64 (rb0.x0 + 80#64) .full wCkBuf ∗
          ptsToU64 (rb0.x0 + 88#64) .full wCkCap ∗
          ptsTo (rb0.x0 + 96#64) .full (leBytes32 wCkIdx) ∗
          ptsTo (rb0.x0 + 100#64) .full outCkPad ∗
          ClonedOptCkParts m.Block wCkCap wCkBuf wCkIdx ch.chainKey) ⊢
        ProtoChainOwn m.Block rb0.x0 .full ch := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]
      sep_rw [q1]; sep_rw [q2]; sep_rw [q3]; sep_rw [q4]; sep_frame
    dsimp only [MkSrc]; sep_rw [hpackDst]; sep_rw [hpackSrcChain]; sep_frame
  have hr3 : rb3 = { rb3 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2, x25 := wCkCap, x28 := wCkBuf, x20 := BitVec.ofNat 64 ch.messageKeys.length } := by
    cases rb3
    dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 e_24 e_25 e_28 e_20 ⊢
    rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23, e_24, e_25, e_28, e_20]
  by_cases hm0 : ch.messageKeys.length = 0
  · have hm_nil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
    rw [ite_true_of hm0, hr3]; sym_step; sym_bind_regs rbE
    have hp4 : pa4 = pa3 := by simp [pa4, vecMkClonePhysCost, hm0]
    have hs4 : sa4 = sa3 := by simp [sa4, vecMkCloneSlotsCost, hm0]
    have hmk_e : emp ⊢ ClonedVecMkParts m.Block 8#64 ch.messageKeys := by
      rw [hm_nil]; dsimp only [ClonedVecMkParts]
      rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
      simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
    exact Reaches.mono_pre (by dsimp only [SavedRegs, MkSrc]; rw [← hp4, ← hs4, ← emp_sepConj (m.Heap pa4 sa4)]; sep_rw [hmk_e]; sep_frame)
      (hepilogue rbE 8#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl e_27 rfl (simdCsEq_upd hsimd3 rfl))
  · have hc3_ne : c3 ≠ 0 := by omega
    have h104_lt63 : 104 * ch.messageKeys.length < 2 ^ 63 := by omega
    have h104_tn : (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat = 104 * ch.messageKeys.length :=
      ofNat64_toNat (by omega)
    rw [ite_false_of hm0, hr3]; simp only [hc3_ne, ↓reduceIte]
    sym_steps; rw [e_27]; sym_call hshim; have hs_a := simdCsEq_step hsimd3 ‹CalleeSavedPreserved _ _›; sym_steps
    rw [mul_104_bv (by omega)]
    have hpure_alloc :
        1 ≤ (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ∧
        (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ MAX_MALLOC_REQ ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤
          (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ pa3 ∧
        mallocSlotsCost (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ sa3 := by
      rw [h104_tn, show (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 from rfl]
      dsimp only [vecMkClonePhysCost, vecMkCloneSlotsCost] at hpa3_le hsa3_le
      simp only [hm0, ↓reduceIte] at hpa3_le hsa3_le
      exact ⟨by omega, hmks104Max, by decide, by omega, by omega, by omega⟩
    obtain ⟨_, _, _, _, _, _⟩ := hpure_alloc
    sym_call (rust_alloc_in_runtime_ctx m pa3 sa3 hpl.runtime hrt hm)
    have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›
    sym_steps to 0x138; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let outMksBuf := rb_ret.x0; rw [h104_tn]
      refine reaches_strip_alloc_pure (o := outMksBuf) (n := 104 * ch.messageKeys.length)
        (by sep_frame; exact Entails.rfl) fun hmksNe hmksAl16 hmksBnd => ?_
      sym_steps to 0x198; rw [mul_104_bv (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_bind_regs rbLoop
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbLoop ∗ StackBelow spF m.mallocStackNeed ∗
        ptsToUninit (outMksBuf + BitVec.ofNat 64 0) (104 * ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗
        ptsTo (spF + 72#64) .full (leBytes64 outMksBuf) ∗
        ptsTo (spF + 80#64) .full (leBytes64 (BitVec.ofNat 64 (0 + 104 * ch.messageKeys.length))) ∗
        ptsToUninit (spF + 88#64) 24 ∗
        m.Heap (pa3 - mallocPhysCost (104 * ch.messageKeys.length))
          (sa3 - mallocSlotsCost (104 * ch.messageKeys.length)) ∗
        (ptsToUninit rb0.x0 104 ∗ ClonedVecParts m.Block o1 ch.senderRatchetKey ∗
          ClonedVecParts m.Block o2 ch.senderRatchetKeyPrivate ∗
          ClonedOptCkParts m.Block wCkCap wCkBuf wCkIdx ch.chainKey ∗
          m.Block outMksBuf (104 * ch.messageKeys.length) ∗
          ptsTo spF .full (leBytes64 wCkBuf) ∗ ptsToUninit (spF + 8#64) 4 ∗
          ptsTo (spF + 12#64) .full (leBytes32 wCkIdx) ∗
          ptsTo (spF + 16#64) .full (leBytes64 wCkCap ++ leBytes64 o2) ∗
          ptsTo (spF + 32#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ++ leBytes64 o1) ∗
          ptsTo (spF + 48#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length) ++ leBytes64 rb0.x0) ∗
          ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
          SavedRegs ∗ ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗
          ptsToU64 (rb0.x1 + 56#64) dq b3 ∗
          ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if dq = .full then
            ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length))
              (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3)
          else emp) ∗ SrcKeep))
        (by dsimp only [SavedRegs]; simp only [Nat.zero_add, BitVec.add_zero]; sep_frame) ?_
      exact clone_mk_loop m srcBlock dq hpl hctx hcode hrt hm spF outMksBuf rb0 hsp_al 0 ch.messageKeys b3
        (pa3 - mallocPhysCost (104 * ch.messageKeys.length))
        (sa3 - mallocSlotsCost (104 * ch.messageKeys.length)) rbLoop _ _
        (fun hnil => hm0 (by simp [hnil])) (by omega) (by omega) hmksAll
        (by dsimp only [vecMkClonePhysCost] at hpa3_le; simp only [hm0, ↓reduceIte] at hpa3_le; omega)
        (by dsimp only [vecMkCloneSlotsCost] at hsa3_le; simp only [hm0, ↓reduceIte] at hsa3_le; omega)
        rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_b rfl)
        (fun rbDone e_spD e_29D e_19D hsimdD => by
          have hrD : rbDone = { rbDone with sp := spF, x29 := spF + 112#64, x19 := outMksBuf } := by
            cases rbDone; dsimp only at e_spD e_29D e_19D ⊢; rw [e_spD, e_29D, e_19D]
          rw [hrD]; simp only [Nat.zero_add, BitVec.add_zero]; sym_steps to 0x2e0
          refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) (by simp)
            (reaches_forget_ptsTo (spF + 12#64) 4 (by sep_frame; exact Entails.rfl) (by simp)
              (reaches_forget_ptsTo (spF + 16#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
                (reaches_forget_ptsTo (spF + 32#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
                  (reaches_forget_ptsTo (spF + 48#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
          refine reaches_merge_uninit spF 8 4 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit spF 12 4 (by decide) (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit spF 16 16 (by decide) (by sep_frame; exact Entails.rfl)
                (reaches_merge_uninit spF 32 16 (by decide) (by sep_frame; exact Entails.rfl)
                  (reaches_merge_uninit spF 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_))))
          refine reaches_forget_ptsTo (spF + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp)
            (reaches_forget_ptsTo (spF + 80#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_)
          refine reaches_merge_uninit (spF + 72#64) 8 8 (by decide)
            (by rw [show (spF + 72#64) + BitVec.ofNat 64 8 = spF + 80#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 72#64) 16 24 (by decide)
            (by rw [show (spF + 72#64) + BitVec.ofNat 64 16 = spF + 88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
          have hpackMks :
              (ProtoMessageKeySliceOwn m.Block outMksBuf .full ch.messageKeys ∗
                m.Block outMksBuf (104 * ch.messageKeys.length)) ⊢
              ClonedVecMkParts m.Block outMksBuf ch.messageKeys := by
            dsimp only [ClonedVecMkParts]
            rw [pure_eq_emp ⟨by omega, h104_lt63, hmksNe, by omega, hmksBnd⟩, emp_sepConj]
            simp only [hm0, ↓reduceIte]; exact Entails.rfl
          have hp4_eq : pa3 - mallocPhysCost (104 * ch.messageKeys.length) - mkSliceClonePhysCost ch.messageKeys = pa4 := by
            simp [pa4, vecMkClonePhysCost, hm0, Nat.sub_sub]
          have hs4_eq : sa3 - mallocSlotsCost (104 * ch.messageKeys.length) - mkSliceCloneSlotsCost ch.messageKeys = sa4 := by
            simp [sa4, vecMkCloneSlotsCost, hm0, Nat.sub_sub]
          rw [hp4_eq, hs4_eq]; sym_bind_regs rbE
          refine Reaches.mono_pre ?_
            (hepilogue rbE outMksBuf rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimdD rfl))
          dsimp only [MkSrc]; simp only [hc3_ne, ↓reduceIte]; sep_rw [hpackMks]; sep_frame)

end LibsignalBinary.Proofs.Cli.HandshakeClone2
