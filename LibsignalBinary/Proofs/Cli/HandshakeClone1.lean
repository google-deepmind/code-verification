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

/-!
# `<session_structure::Chain as Clone>::clone` `MessageKey` Loop Helpers (`Cli.HandshakeClone1`)

Proves `0-sorry` slice-clone loop helpers (`clone_mk_tail` and `clone_mk_loop`) for
`handshakeChainCloneAtom` (`0x25fadc`, `218i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeClone1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsToUninit_zero
  sepExists_intro emp_sepConj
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
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit reaches_forget_ptsTo
  reaches_merge_uninit ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff
  reaches_strip_alloc_pure SimdCsEq simdCsEq_upd simdCsEq_step
  vecU8ClonePhysCost vecU8CloneSlotsCost mkClonePhysCost mkCloneSlotsCost
  mkSliceClonePhysCost mkSliceCloneSlotsCost ProtoMessageKeyCloneBounded
  ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty
  pack_clonedVecParts pack_rustVecU8Src alloc_u8_pure memcpy_u8_pure
  ze64_trunc32 ite_true_of ite_false_of
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom hrm_memcpy_uninit_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. `ProtoMessageKey` Slice-Clone Loop (`clone_mk_tail` & `clone_mk_loop`) -/

set_option maxHeartbeats 400000 in
theorem clone_mk_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame outMksBuf outElemPtr srcElemPtr : BitVec 64) (rb0 : MachineRegs)
    (hsp_al : spFrame.toNat % 16 = 0)
    (doneBytes totBytes : Nat) (mk : ProtoMessageKeyData) (remLen : BitVec 64) (pa2 sa2 : Nat)
    (houtE : outMksBuf + BitVec.ofNat 64 doneBytes = outElemPtr)
    (houtElem104 : outElemPtr.toNat + 104 ≤ 2 ^ 64)
    (hiMax : mk.iv.length ≤ MAX_MALLOC_REQ) (hsMax : mk.seed.length ≤ MAX_MALLOC_REQ)
    (hpa2 : vecU8ClonePhysCost mk.iv + vecU8ClonePhysCost mk.seed ≤ pa2)
    (hsa2 : vecU8CloneSlotsCost mk.iv + vecU8CloneSlotsCost mk.seed ≤ sa2)
    (c3 c4 : Nat) (b3 b4 : BitVec 64)
    (hle3 : mk.iv.length ≤ c3) (hc3_63 : c3 < 2 ^ 63) (hbnd3 : b3.toNat + c3 ≤ 2 ^ 64)
    (hle4 : mk.seed.length ≤ c4) (hc4_63 : c4 < 2 ^ 63) (hbnd4 : b4.toNat + c4 ≤ 2 ^ 64)
    (o1 o2 : BitVec 64) (rb2 : MachineRegs) (SrcTail : SepProp) (finalPost : BitVec 64 → SepProp)
    (e_sp : rb2.sp = spFrame) (e_29 : rb2.x29 = spFrame + 112#64)
    (e_19 : rb2.x19 = outMksBuf) (e_26 : rb2.x26 = srcElemPtr)
    (e_27 : rb2.x27 = remLen) (e_28 : rb2.x28 = BitVec.ofNat 64 doneBytes)
    (e_25 : rb2.x25 = BitVec.ofNat 64 mk.macKey.length)
    (e_21 : rb2.x21 = o2) (e_23 : rb2.x23 = BitVec.ofNat 64 mk.iv.length)
    (hsimd_2 : SimdCsEq rb0 rb2)
    (hk_next : ∀ rbN : MachineRegs,
      rbN.sp = spFrame → rbN.x29 = spFrame + 112#64 → rbN.x19 = outMksBuf →
      rbN.x26 = srcElemPtr + 104#64 → rbN.x27 = remLen - 1#64 →
      rbN.x28 = BitVec.ofNat 64 doneBytes + 104#64 → SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x194#64)
        (ctx ∗ regsOwn rbN ∗ StackBelow spFrame m.mallocStackNeed ∗
          ProtoMessageKeyOwn m.Block outElemPtr .full mk ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗
          ptsToUninit (spFrame + 88#64) 24 ∗
          m.Heap (pa2 - vecU8ClonePhysCost mk.iv - vecU8ClonePhysCost mk.seed)
            (sa2 - vecU8CloneSlotsCost mk.iv - vecU8CloneSlotsCost mk.seed) ∗
          (ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
            ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
            ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
            (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
              if dq = .full then
                ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3
              else emp) ∗
            ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
            ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
            ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
            (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
              if dq = .full then
                ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗
                  srcBlock b4 c4
              else emp) ∗ SrcTail)) finalPost) :
    Reaches onExit
      (pl.atomAddr handshakeChainCloneAtom.id + if mk.iv.length = 0 then 0x274#64 else 0x21c#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit outElemPtr 104 ∗
        ClonedVecParts m.Block o1 mk.cipherKey ∗ ClonedVecParts m.Block o2 mk.macKey ∗
        ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
        ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗
        ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗
        ptsToUninit (spFrame + 96#64) 4 ∗
        ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗
        ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ m.Heap pa2 sa2 ∗
        (ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
          ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
          ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
          (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
            if dq = .full then
              ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3
            else emp) ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
          ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
          ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
          (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
            if dq = .full then
              ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗
                srcBlock b4 c4
            else emp) ∗ SrcTail)) finalPost := by
  have hven_s3 := hpl.no_veneers handshakeChainCloneAtom.id 0x220
  have hven_a3 := hpl.no_veneers handshakeChainCloneAtom.id 0x22c
  have hven_m3 := hpl.no_veneers handshakeChainCloneAtom.id 0x240
  have hven_s4 := hpl.no_veneers handshakeChainCloneAtom.id 0x284
  have hven_a4 := hpl.no_veneers handshakeChainCloneAtom.id 0x290
  have hven_m4 := hpl.no_veneers handshakeChainCloneAtom.id 0x2a4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := pa2 - vecU8ClonePhysCost mk.iv; let sa3 := sa2 - vecU8CloneSlotsCost mk.iv
  let pa4 := pa3 - vecU8ClonePhysCost mk.seed; let sa4 := sa3 - vecU8CloneSlotsCost mk.seed
  let IvSeedSrc :=
    ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗
    ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
    ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
    (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗
      if dq = .full then
        ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3
      else emp) ∗
    ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗
    ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
    ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
    (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗
      if dq = .full then
        ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4
      else emp) ∗ SrcTail
  have hstore : ∀ (rb4 : MachineRegs) (o3 o4 : BitVec 64),
      rb4.sp = spFrame → rb4.x29 = spFrame + 112#64 → rb4.x19 = outMksBuf →
      rb4.x26 = srcElemPtr → rb4.x27 = remLen → rb4.x28 = BitVec.ofNat 64 doneBytes →
      rb4.x25 = BitVec.ofNat 64 mk.macKey.length → rb4.x21 = o2 →
      rb4.x23 = BitVec.ofNat 64 mk.iv.length → rb4.x20 = o3 →
      rb4.x24 = BitVec.ofNat 64 mk.seed.length → rb4.x22 = o4 → SimdCsEq rb0 rb4 →
      Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit outElemPtr 104 ∗
          ClonedVecParts m.Block o1 mk.cipherKey ∗ ClonedVecParts m.Block o2 mk.macKey ∗
          ClonedVecParts m.Block o3 mk.iv ∗ ClonedVecParts m.Block o4 mk.seed ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗
          ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗
          ptsToUninit (spFrame + 96#64) 4 ∗
          ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗
          ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ m.Heap pa4 sa4 ∗ IvSeedSrc) finalPost := by
    intro rb4 o3 o4 hsp4 hx29_4 hx19_4 hx26_4 hx27_4 hx28_4 hx25_4 hx21_4 hx23_4 hx20_4 hx24_4 hx22_4 hsimd4
    have hr4 : rb4 = { rb4 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length, x20 := o3, x24 := BitVec.ofNat 64 mk.seed.length, x22 := o4 } := by
      cases rb4
      dsimp only at hsp4 hx29_4 hx19_4 hx26_4 hx27_4 hx28_4 hx25_4 hx21_4 hx23_4 hx20_4 hx24_4 hx22_4 ⊢
      rw [hsp4, hx29_4, hx19_4, hx26_4, hx27_4, hx28_4, hx25_4, hx21_4, hx23_4, hx20_4, hx24_4, hx22_4]
    rw [hr4]; sym_steps to 0x168; rw [houtE]; sym_steps to 0x194
    repeat rw [← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo (spFrame + 88#64) 8 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (spFrame + 100#64) 4 (by sep_frame; exact Entails.rfl) (by simp)
        (reaches_forget_ptsTo (spFrame + 104#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_))
    refine reaches_merge_uninit (spFrame + 88#64) 8 4 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spFrame + 88#64) 12 4 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spFrame + 88#64) 16 8 (by decide)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
    refine reaches_mat_uninit (outElemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl) fun mkPad hmkPad => ?_
    have hpackOutMk :
        (ptsToU64 outElemPtr .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ptsToU64 (outElemPtr + 8#64) .full o1 ∗
          ptsToU64 (outElemPtr + 16#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ClonedVecParts m.Block o1 mk.cipherKey ∗
          ptsToU64 (outElemPtr + 24#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
          ptsToU64 (outElemPtr + 32#64) .full o2 ∗
          ptsToU64 (outElemPtr + 40#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
          ClonedVecParts m.Block o2 mk.macKey ∗
          ptsToU64 (outElemPtr + 48#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
          ptsToU64 (outElemPtr + 56#64) .full o3 ∗
          ptsToU64 (outElemPtr + 64#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
          ClonedVecParts m.Block o3 mk.iv ∗
          ptsToU64 (outElemPtr + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
          ptsToU64 (outElemPtr + 80#64) .full o4 ∗
          ptsToU64 (outElemPtr + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
          ClonedVecParts m.Block o4 mk.seed ∗
          ptsTo (outElemPtr + 96#64) .full (leBytes32 mk.index) ∗
          ptsTo (outElemPtr + 100#64) .full mkPad) ⊢
        ProtoMessageKeyOwn m.Block outElemPtr .full mk := by
      dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad)
      rw [pure_eq_emp ⟨houtElem104, hmkPad⟩, emp_sepConj]
      have q1 := pack_clonedVecParts (block := m.Block) (hdrPtr := outElemPtr) (outBuf := o1)
        (bs := mk.cipherKey) (by omega)
      have q2 := pack_clonedVecParts (block := m.Block) (hdrPtr := outElemPtr + 24#64) (outBuf := o2)
        (bs := mk.macKey) (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      have q3 := pack_clonedVecParts (block := m.Block) (hdrPtr := outElemPtr + 48#64) (outBuf := o3)
        (bs := mk.iv) (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      have q4 := pack_clonedVecParts (block := m.Block) (hdrPtr := outElemPtr + 72#64) (outBuf := o4)
        (bs := mk.seed) (by rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at q2 q3 q4
      sep_rw [q1]; sep_rw [q2]; sep_rw [q3]; sep_rw [q4]; sep_frame
    sep_rw [hpackOutMk]; sym_bind_regs rbN
    exact Reaches.mono_pre (by dsimp only [IvSeedSrc, pa4, sa4, pa3, sa3]; simp only [Nat.reduceAdd]; sep_frame)
      (hk_next rbN rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd4 rfl))
  have hstep4 : ∀ (rb3 : MachineRegs) (o3 : BitVec 64),
      rb3.sp = spFrame → rb3.x29 = spFrame + 112#64 → rb3.x19 = outMksBuf →
      rb3.x26 = srcElemPtr → rb3.x27 = remLen → rb3.x28 = BitVec.ofNat 64 doneBytes →
      rb3.x25 = BitVec.ofNat 64 mk.macKey.length → rb3.x21 = o2 →
      rb3.x23 = BitVec.ofNat 64 mk.iv.length → rb3.x20 = o3 →
      rb3.x24 = BitVec.ofNat 64 mk.seed.length → SimdCsEq rb0 rb3 →
      Reaches onExit
        (pl.atomAddr handshakeChainCloneAtom.id + if mk.seed.length = 0 then 0x158#64 else 0x280#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit outElemPtr 104 ∗
          ClonedVecParts m.Block o1 mk.cipherKey ∗ ClonedVecParts m.Block o2 mk.macKey ∗
          ClonedVecParts m.Block o3 mk.iv ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗
          ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗
          ptsToUninit (spFrame + 96#64) 4 ∗
          ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗
          ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ m.Heap pa3 sa3 ∗ IvSeedSrc) finalPost := by
    intro rb3 o3 s_sp s_29 s_19 s_26 s_27 s_28 s_25 s_21 s_23 s_20 s_24 hsimd_3
    have hr3 : rb3 = { rb3 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length, x20 := o3, x24 := BitVec.ofNat 64 mk.seed.length } := by
      cases rb3
      dsimp only at s_sp s_29 s_19 s_26 s_27 s_28 s_25 s_21 s_23 s_20 s_24 ⊢
      rw [s_sp, s_29, s_19, s_26, s_27, s_28, s_25, s_21, s_23, s_20, s_24]
    by_cases hs0 : mk.seed.length = 0
    · have hs_nil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
      rw [ite_true_of hs0, hr3]; sym_step; sym_bind_regs rb4
      have hp4 : pa4 = pa3 := by simp [pa4, vecU8ClonePhysCost, hs0]
      have hs4 : sa4 = sa3 := by simp [sa4, vecU8CloneSlotsCost, hs0]
      have hc4_e : emp ⊢ ClonedVecParts m.Block 1#64 mk.seed := hs_nil ▸ clonedVecParts_empty m.Block
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp4, ← hs4, ← emp_sepConj (m.Heap pa4 sa4)]; sep_rw [hc4_e]; sep_frame)
        (hstore rb4 o3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_3 rfl))
    · have hc4_ne : c4 ≠ 0 := by omega
      rw [ite_false_of hs0, hr3]; dsimp only [IvSeedSrc]; simp only [hc4_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_3 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa3) (sa := sa3)
        (by omega : 1 ≤ mk.seed.length) hsMax
        (by dsimp only [pa3, vecU8ClonePhysCost] at hpa2 ⊢; simp only [hs0, ↓reduceIte] at hpa2 ⊢; omega)
        (by dsimp only [sa3, vecU8CloneSlotsCost] at hsa2 ⊢; simp only [hs0, ↓reduceIte] at hsa2 ⊢; omega)
      sym_call (rust_alloc_in_runtime_ctx m pa3 sa3 hpl.runtime hrt hm)
      have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let o4 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o4) (n := mk.seed.length)
          (by sep_frame; exact Entails.rfl) fun ho4Ne _ ho4Bnd => ?_
        sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsMax ho4Bnd (by omega)
        sym_call (hrm_memcpy_uninit_ok dq mk.seed hpl hctx)
        have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        sym_steps to 0x15c; sym_bind_regs rb4
        have hp4 : pa4 = pa3 - mallocPhysCost mk.seed.length := by simp [pa4, vecU8ClonePhysCost, hs0]
        have hs4 : sa4 = sa3 - mallocSlotsCost mk.seed.length := by simp [sa4, vecU8CloneSlotsCost, hs0]
        have hc4_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o4) hs0 (by omega) ho4Ne ho4Bnd
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc4_ne, ↓reduceIte, hp4, hs4]; sep_rw [hc4_p]; sep_frame)
          (hstore rb4 o3 o4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl))
  have hr2 : rb2 = { rb2 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length } := by
    cases rb2
    dsimp only at e_sp e_29 e_19 e_26 e_27 e_28 e_25 e_21 e_23 ⊢
    rw [e_sp, e_29, e_19, e_26, e_27, e_28, e_25, e_21, e_23]
  by_cases hi0 : mk.iv.length = 0
  · have hi_nil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
    rw [ite_true_of hi0, hr2]
    have hp3 : pa3 = pa2 := by simp [pa3, vecU8ClonePhysCost, hi0]
    have hs3 : sa3 = sa2 := by simp [sa3, vecU8CloneSlotsCost, hi0]
    have hc3_e : emp ⊢ ClonedVecParts m.Block 1#64 mk.iv := hi_nil ▸ clonedVecParts_empty m.Block
    sym_steps to 0x27c; sym_branch hbr_s
    · have hs0 : mk.seed.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_s
      sym_bind_regs rb3
      have hs4_step := hstep4 rb3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_2 rfl)
      rw [ite_true_of hs0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hc3_e]; sep_frame) hs4_step
    · have hs0 : mk.seed.length ≠ 0 := fun h0 => by simp [h0] at hbr_s
      sym_bind_regs rb3
      have hs4_step := hstep4 rb3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_2 rfl)
      rw [ite_false_of hs0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp3, ← hs3, ← emp_sepConj (m.Heap pa3 sa3)]; sep_rw [hc3_e]; sep_frame) hs4_step
  · have hc3_ne : c3 ≠ 0 := by omega
    rw [ite_false_of hi0, hr2]; simp only [hc3_ne, ↓reduceIte]
    sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_2 ‹CalleeSavedPreserved _ _›; sym_steps
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2)
      (by omega : 1 ≤ mk.iv.length) hiMax
      (by dsimp only [vecU8ClonePhysCost] at hpa2; simp only [hi0, ↓reduceIte] at hpa2; omega)
      (by dsimp only [vecU8CloneSlotsCost] at hsa2; simp only [hi0, ↓reduceIte] at hsa2; omega)
    sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
    have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := o3) (n := mk.iv.length)
        (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
      sym_steps
      obtain ⟨_, _, _⟩ := memcpy_u8_pure hiMax ho3Bnd (by omega)
      sym_call (hrm_memcpy_uninit_ok dq mk.iv hpl hctx)
      have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
      have hp3 : pa3 = pa2 - mallocPhysCost mk.iv.length := by simp [pa3, vecU8ClonePhysCost, hi0]
      have hs3 : sa3 = sa2 - mallocSlotsCost mk.iv.length := by simp [sa3, vecU8CloneSlotsCost, hi0]
      have hc3_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o3) hi0 (by omega) ho3Ne ho3Bnd
      sym_steps to 0x248; sym_branch hbr_s
      · have hs0 : mk.seed.length ≠ 0 := fun h0 => by simp [h0] at hbr_s
        sym_bind_regs rb3
        have hs4_step := hstep4 rb3 o3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
        rw [ite_false_of hs0] at hs4_step
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc3_ne, ↓reduceIte, hp3, hs3]; sep_rw [hc3_p]; sep_frame) hs4_step
      · have hs0 : mk.seed.length = 0 := by
          simp only [bne_eq_false_iff_eq] at hbr_s
          exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_s)
        sym_step; sym_bind_regs rb3
        have hs4_step := hstep4 rb3 o3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
        rw [ite_true_of hs0] at hs4_step
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc3_ne, ↓reduceIte, hp3, hs3]; sep_rw [hc3_p]; sep_frame) hs4_step

set_option maxHeartbeats 400000 in
theorem clone_mk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame outMksBuf : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (doneBytes : Nat) (rem : List ProtoMessageKeyData) (srcElemPtr : BitVec 64)
      (pa sa : Nat) (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rem ≠ [] → doneBytes + 104 * rem.length < 2 ^ 63 →
      outMksBuf.toNat + doneBytes + 104 * rem.length ≤ 2 ^ 64 →
      (∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk) →
      mkSliceClonePhysCost rem ≤ pa → mkSliceCloneSlotsCost rem ≤ sa →
      rb.sp = spFrame → rb.x29 = spFrame + 112#64 → rb.x19 = outMksBuf →
      rb.x26 = srcElemPtr → rb.x27 = BitVec.ofNat 64 rem.length →
      rb.x28 = BitVec.ofNat 64 doneBytes → SimdCsEq rb0 rb →
      (∀ rb' : MachineRegs, rb'.sp = spFrame → rb'.x29 = spFrame + 112#64 →
        rb'.x19 = outMksBuf → SimdCsEq rb0 rb' →
        Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x2b0#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow spFrame m.mallocStackNeed ∗
            ProtoMessageKeySliceOwn m.Block (outMksBuf + BitVec.ofNat 64 doneBytes) .full rem ∗
            ProtoMessageKeySliceOwn srcBlock srcElemPtr dq rem ∗
            ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
            ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * rem.length))) ∗
            ptsToUninit (spFrame + 88#64) 24 ∗
            m.Heap (pa - mkSliceClonePhysCost rem) (sa - mkSliceCloneSlotsCost rem) ∗ Frame) finalPost) →
      Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x198#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.mallocStackNeed ∗
          ptsToUninit (outMksBuf + BitVec.ofNat 64 doneBytes) (104 * rem.length) ∗
          ProtoMessageKeySliceOwn srcBlock srcElemPtr dq rem ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * rem.length))) ∗
          ptsToUninit (spFrame + 88#64) 24 ∗ m.Heap pa sa ∗ Frame) finalPost
  | _, [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | doneBytes, mk :: mks, srcElemPtr, pa, sa, rb, Frame, finalPost, _, htot63, houtBnd, hallBnd,
      hpa, hsa, hsp, hx29, hx19, hx26, hx27, hx28, hsimd0, hcont => by
    have hven_s1 := hpl.no_veneers handshakeChainCloneAtom.id 0x1b4
    have hven_a1 := hpl.no_veneers handshakeChainCloneAtom.id 0x1c0
    have hven_m1 := hpl.no_veneers handshakeChainCloneAtom.id 0x1d4
    have hven_s2 := hpl.no_veneers handshakeChainCloneAtom.id 0x1e8
    have hven_a2 := hpl.no_veneers handshakeChainCloneAtom.id 0x1f4
    have hven_m2 := hpl.no_veneers handshakeChainCloneAtom.id 0x208
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
    have hlt63 := max_malloc_req_lt_pow63
    obtain ⟨hcMax, hmMax, hiMax, hsMax⟩ := hallBnd mk (List.mem_cons_self ..)
    have hrem63 : (mk :: mks).length < 2 ^ 63 := by simp only [List.length_cons] at htot63 ⊢; omega
    have htot_ne : BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length) ≠ BitVec.ofNat 64 doneBytes := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)] at ht
      simp only [List.length_cons] at ht; omega
    generalize houtE : outMksBuf + BitVec.ofNat 64 doneBytes = outElemPtr at hcont ⊢
    have houtElem104 : outElemPtr.toNat + 104 ≤ 2 ^ 64 := by
      rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega),
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]
      simp only [List.length_cons] at houtBnd; omega
    have hcarve104 : ptsToUninit outElemPtr (104 * (mk :: mks).length) =
        (ptsToUninit outElemPtr 104 ∗ ptsToUninit (outElemPtr + 104#64) (104 * mks.length)) := by
      have htot_out : outElemPtr.toNat + 104 * (mk :: mks).length ≤ 2 ^ 64 := by
        rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega),
          Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]
        exact houtBnd
      have := ptsToUninit_add (addr := outElemPtr) (m := 104) (n := 104 * mks.length)
        (by simp only [List.length_cons] at htot_out; omega)
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using this
    dsimp only [ProtoMessageKeySliceOwn]; sep_rw [Entails.of_eq hcarve104]
    dsimp only [ProtoMessageKeyOwn, RustVecU8Own]
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow spFrame m.mallocStackNeed ∗
      (∃ₛ pad : List (BitVec 8), ⌜srcElemPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜srcElemPtr.toNat + 24 ≤ 2 ^ 64 ∧ mk.cipherKey.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c) ∗ ptsToU64 (srcElemPtr + 8#64) dq b ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ if c = 0 then emp else ptsTo b dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.cipherKey.length) (c - mk.cipherKey.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.macKey.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 24#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 24#64) + 16#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ if c = 0 then emp else ptsTo b dq mk.macKey ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.macKey.length) (c - mk.macKey.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 48#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 48#64) + 16#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ if c = 0 then emp else ptsTo b dq mk.iv ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.iv.length) (c - mk.iv.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 72#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ if c = 0 then emp else ptsTo b dq mk.seed ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.seed.length) (c - mk.seed.length) ∗ srcBlock b c else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq pad) ∗
      ptsToUninit outElemPtr 104 ∗ ptsToUninit (outElemPtr + 104#64) (104 * mks.length) ∗
      ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq mks ∗
      ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
      ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗
      ptsToUninit (spFrame + 88#64) 24 ∗ m.Heap pa sa ∗ Frame) (by sep_frame) ?_
    sym_open_inv as ⟨srcPad, c1, b1, c2, b2, c3, b3, c4, b4, hsrc104, hsrcPad,
      hs1_24, hle1, hc1_63, hne1, hbnd1, hs2_24, hle2, hc2_63, hne2, hbnd2,
      hs3_24, hle3, hc3_63, hne3, hbnd3, hs4_24, hle4, hc4_63, hne4, hbnd4⟩
    have hpackSrcMk :
        (ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗
          ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
          (if c1 = 0 then emp else ptsTo b1 dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗
          ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 ((srcElemPtr + 24#64) + 8#64) dq b2 ∗
          ptsToU64 ((srcElemPtr + 24#64) + 16#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
          (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
          ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 ((srcElemPtr + 48#64) + 8#64) dq b3 ∗
          ptsToU64 ((srcElemPtr + 48#64) + 16#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
          (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 ((srcElemPtr + 72#64) + 8#64) dq b4 ∗
          ptsToU64 ((srcElemPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
          (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
          ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad) ⊢
        ProtoMessageKeyOwn srcBlock srcElemPtr dq mk := by
      dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ srcPad)
      rw [pure_eq_emp ⟨hsrc104, hsrcPad⟩, emp_sepConj]
      have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr) (bufPtr := b1) (dq := dq) (cap := c1) (bs := mk.cipherKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
      have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := mk.macKey) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
      have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 48#64) (bufPtr := b3) (dq := dq) (cap := c3) (bs := mk.iv) ⟨hs3_24, hle3, hc3_63, hne3, hbnd3⟩
      have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 72#64) (bufPtr := b4) (dq := dq) (cap := c4) (bs := mk.seed) ⟨hs4_24, hle4, hc4_63, hne4, hbnd4⟩
      sep_rw [p1]; sep_rw [p2]; sep_rw [p3]; sep_rw [p4]; sep_frame
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackSrcMk ⊢
    have hrb_in : rb = { rb with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := BitVec.ofNat 64 (mk :: mks).length, x28 := BitVec.ofNat 64 doneBytes } := by
      cases rb; dsimp only at hsp hx29 hx19 hx26 hx27 hx28 ⊢
      rw [hsp, hx29, hx19, hx26, hx27, hx28]
    rw [hrb_in]
    simp only [mkSliceClonePhysCost, mkSliceCloneSlotsCost, mkClonePhysCost, mkCloneSlotsCost] at hpa hsa
    let pa1 := pa - vecU8ClonePhysCost mk.cipherKey; let sa1 := sa - vecU8CloneSlotsCost mk.cipherKey
    let pa2 := pa1 - vecU8ClonePhysCost mk.macKey; let sa2 := sa1 - vecU8CloneSlotsCost mk.macKey
    let pa4 := pa2 - vecU8ClonePhysCost mk.iv - vecU8ClonePhysCost mk.seed
    let sa4 := sa2 - vecU8CloneSlotsCost mk.iv - vecU8CloneSlotsCost mk.seed
    let SrcRest :=
      ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗
      ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
      (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
      ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗
      ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
      (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
      (ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗
        ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
        (if c1 = 0 then emp else ptsTo b1 dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗
        ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcElemPtr + 32#64) dq b2 ∗
        ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
        (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗
        ptsToUninit (outElemPtr + 104#64) (104 * mks.length) ∗
        ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq mks ∗ Frame)
    have hk_iter : ∀ rbN : MachineRegs, rbN.sp = spFrame → rbN.x29 = spFrame + 112#64 →
        rbN.x19 = outMksBuf → rbN.x26 = srcElemPtr + 104#64 →
        rbN.x27 = BitVec.ofNat 64 (mk :: mks).length - 1#64 →
        rbN.x28 = BitVec.ofNat 64 doneBytes + 104#64 → SimdCsEq rb0 rbN →
        Reaches onExit (pl.atomAddr handshakeChainCloneAtom.id + 0x194#64)
          (ctx ∗ regsOwn rbN ∗ StackBelow spFrame m.mallocStackNeed ∗
            ProtoMessageKeyOwn m.Block outElemPtr .full mk ∗
            ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
            ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗
            ptsToUninit (spFrame + 88#64) 24 ∗ m.Heap pa4 sa4 ∗ SrcRest) finalPost := by
      intro rbN n_sp n_29 n_19 n_26 n_27 n_28 hsimdN
      have hlen1 : (mk :: mks).length < 2 ^ 64 := by omega
      have hsub1 : BitVec.ofNat 64 (mk :: mks).length - 1#64 = BitVec.ofNat 64 mks.length := by
        apply BitVec.eq_of_toNat_eq
        have hle : 1#64 ≤ BitVec.ofNat 64 (mk :: mks).length := by
          rw [BitVec.le_def, ofNat64_toNat hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl]
          simp only [List.length_cons]; omega
        rw [BitVec.toNat_sub_of_le hle, ofNat64_toNat hlen1,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          ofNat64_toNat (by simp only [List.length_cons] at hlen1; omega)]
        simp only [List.length_cons]; omega
      have hadd104 : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega),
          show (104#64 : BitVec 64).toNat = 104 from rfl,
          Nat.mod_eq_of_lt (by simp only [List.length_cons] at htot63; omega),
          ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)]
      rw [hsub1] at n_27; rw [hadd104] at n_28
      have hrN : rbN = { rbN with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr + 104#64, x27 := BitVec.ofNat 64 mks.length, x28 := BitVec.ofNat 64 (doneBytes + 104) } := by
        cases rbN; dsimp only at n_sp n_29 n_19 n_26 n_27 n_28 ⊢
        rw [n_sp, n_29, n_19, n_26, n_27, n_28]
      rw [hrN]; dsimp only [SrcRest]; sep_rw [hpackSrcMk]
      cases mks with
      | nil =>
        simp only [List.length_nil] at *; sym_branch hbr_done
        sym_bind_regs rbEnd
        refine Reaches.mono_pre ?_ (hcont rbEnd rfl rfl rfl (simdCsEq_upd hsimdN rfl))
        dsimp only [ProtoMessageKeySliceOwn, mkSliceClonePhysCost, mkSliceCloneSlotsCost,
          mkClonePhysCost, mkCloneSlotsCost, pa4, sa4, pa2, sa2, pa1, sa1]
        simp only [Nat.mul_zero, Nat.add_zero, ptsToUninit_zero, Nat.sub_sub]; sep_frame
      | cons mk2 mks2 =>
        have hlen_ne : (BitVec.ofNat 64 (mks2.length + 1) == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz
          have := (ofNat64_eq_zero_iff (by simp only [List.length_cons] at hrem63; omega)).mp hz; omega
        sym_branch hbr_done
        have htot_eq : doneBytes + 104 * (mk :: mk2 :: mks2).length =
            (doneBytes + 104) + 104 * (mk2 :: mks2).length := by simp only [List.length_cons]; omega
        have hout_next : outElemPtr + 104#64 = outMksBuf + BitVec.ofNat 64 (doneBytes + 104) := by
          rw [← houtE, BitVec.add_assoc, hadd104]
        rw [htot_eq, hout_next]
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spFrame m.mallocStackNeed ∗
          ptsToUninit (outMksBuf + BitVec.ofNat 64 (doneBytes + 104)) (104 * (mk2 :: mks2).length) ∗
          ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq (mk2 :: mks2) ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
          ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 ((doneBytes + 104) + 104 * (mk2 :: mks2).length))) ∗
          ptsToUninit (spFrame + 88#64) 24 ∗ m.Heap pa4 sa4 ∗
          (ProtoMessageKeyOwn m.Block outElemPtr .full mk ∗
            ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗ Frame)) (by sep_frame) ?_
        exact clone_mk_loop m srcBlock dq hpl hctx hcode hrt hm spFrame outMksBuf rb0 hsp_al
          (doneBytes + 104) (mk2 :: mks2) (srcElemPtr + 104#64) pa4 sa4 _ _ finalPost
          (List.cons_ne_nil _ _) (by omega) (by omega)
          (fun u hu => hallBnd u (List.mem_cons_of_mem _ hu))
          (by dsimp only [pa4, pa2, pa1]; omega) (by dsimp only [sa4, sa2, sa1]; omega)
          rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimdN rfl)
          (fun rb' e1 e2 e3 es => Reaches.mono_pre (by
            rw [← hout_next, ← htot_eq]
            dsimp only [ProtoMessageKeySliceOwn, mkSliceClonePhysCost, mkSliceCloneSlotsCost,
              mkClonePhysCost, mkCloneSlotsCost, pa4, sa4, pa2, sa2, pa1, sa1]
            simp only [Nat.sub_sub]; sep_frame) (hcont rb' e1 e2 e3 es))
    have hstep2 : ∀ (rb1 : MachineRegs) (o1 : BitVec 64),
        rb1.sp = spFrame → rb1.x29 = spFrame + 112#64 → rb1.x19 = outMksBuf →
        rb1.x26 = srcElemPtr → rb1.x27 = BitVec.ofNat 64 (mk :: mks).length →
        rb1.x28 = BitVec.ofNat 64 doneBytes → rb1.x22 = BitVec.ofNat 64 mk.cipherKey.length →
        rb1.x24.truncate 32 = mk.index → rb1.x25 = BitVec.ofNat 64 mk.macKey.length →
        SimdCsEq rb0 rb1 →
        Reaches onExit
          (pl.atomAddr handshakeChainCloneAtom.id + if mk.macKey.length = 0 then 0x260#64 else 0x1e4#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame m.mallocStackNeed ∗ ptsToUninit outElemPtr 104 ∗
            ClonedVecParts m.Block o1 mk.cipherKey ∗
            ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗
            ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗
            ptsToUninit (spFrame + 88#64) 16 ∗ ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗
            m.Heap pa1 sa1 ∗ SrcRest) finalPost := by
      intro rb1 o1 e_sp e_29 e_19 e_26 e_27 e_28 e_22 e_24 e_25 hsimd_1
      have hr1 : rb1 = { rb1 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := BitVec.ofNat 64 (mk :: mks).length, x28 := BitVec.ofNat 64 doneBytes, x22 := BitVec.ofNat 64 mk.cipherKey.length, x25 := BitVec.ofNat 64 mk.macKey.length } := by
        cases rb1; dsimp only at e_sp e_29 e_19 e_26 e_27 e_28 e_22 e_25 ⊢
        rw [e_sp, e_29, e_19, e_26, e_27, e_28, e_22, e_25]
      by_cases hm0 : mk.macKey.length = 0
      · have hm_nil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0
        rw [ite_true_of hm0, hr1]; dsimp only [SrcRest]
        have hp2 : pa2 = pa1 := by simp [pa2, vecU8ClonePhysCost, hm0]
        have hs2 : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, hm0]
        have hc2_e : emp ⊢ ClonedVecParts m.Block 1#64 mk.macKey := hm_nil ▸ clonedVecParts_empty m.Block
        sym_steps to 0x270; rw [e_24]; sym_branch hbr_i
        · have hi0 : mk.iv.length ≠ 0 := fun h0 => by simp [h0] at hbr_i
          sym_bind_regs rb2
          have hs3_step := clone_mk_tail m srcBlock dq hpl hctx hcode hrt hm spFrame outMksBuf
            outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk
            (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax
            (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
            c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 1#64 rb2 _ finalPost
            rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_1 rfl) hk_iter
          rw [ite_false_of hi0] at hs3_step
          exact Reaches.mono_pre (by rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hc2_e]; sep_frame) hs3_step
        · have hi0 : mk.iv.length = 0 := by
            simp only [bne_eq_false_iff_eq] at hbr_i
            exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_i)
          sym_bind_regs rb2
          have hs3_step := clone_mk_tail m srcBlock dq hpl hctx hcode hrt hm spFrame outMksBuf
            outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk
            (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax
            (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
            c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 1#64 rb2 _ finalPost
            rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_1 rfl) hk_iter
          rw [ite_true_of hi0] at hs3_step
          exact Reaches.mono_pre (by rw [← hp2, ← hs2, ← emp_sepConj (m.Heap pa2 sa2)]; sep_rw [hc2_e]; sep_frame) hs3_step
      · have hc2_ne : c2 ≠ 0 := by omega
        rw [ite_false_of hm0, hr1]; dsimp only [SrcRest]; simp only [hc2_ne, ↓reduceIte]
        sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_1 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1)
          (by omega : 1 ≤ mk.macKey.length) hmMax
          (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [hm0, ↓reduceIte] at hpa ⊢; omega)
          (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [hm0, ↓reduceIte] at hsa ⊢; omega)
        sym_call (rust_alloc_in_runtime_ctx m pa1 sa1 hpl.runtime hrt hm)
        have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := mk.macKey.length)
            (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
          sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hmMax ho2Bnd (by omega)
          sym_call (hrm_memcpy_uninit_ok dq mk.macKey hpl hctx)
          have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
          have hp2 : pa2 = pa1 - mallocPhysCost mk.macKey.length := by simp [pa2, vecU8ClonePhysCost, hm0]
          have hs2 : sa2 = sa1 - mallocSlotsCost mk.macKey.length := by simp [sa2, vecU8CloneSlotsCost, hm0]
          have hc2_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o2) hm0 (by omega) ho2Ne ho2Bnd
          sym_steps to 0x218; rw [e_24]; sym_branch hbr_i
          · have hi0 : mk.iv.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_i
            sym_bind_regs rb2
            have hs3_step := clone_mk_tail m srcBlock dq hpl hctx hcode hrt hm spFrame outMksBuf
              outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk
              (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax
              (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
              c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 o2 rb2 _ finalPost
              rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl) hk_iter
            rw [ite_true_of hi0] at hs3_step
            exact Reaches.mono_pre (by simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hc2_p]; sep_frame) hs3_step
          · have hi0 : mk.iv.length ≠ 0 := fun h0 => by simp [h0] at hbr_i
            sym_bind_regs rb2
            have hs3_step := clone_mk_tail m srcBlock dq hpl hctx hcode hrt hm spFrame outMksBuf
              outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk
              (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax
              (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
              c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 o2 rb2 _ finalPost
              rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl) hk_iter
            rw [ite_false_of hi0] at hs3_step
            exact Reaches.mono_pre (by simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hc2_p]; sep_frame) hs3_step
    sym_steps to 0x1a0; sym_branch hbr_eq
    · exfalso; simp only [beq_iff_eq] at hbr_eq; exact htot_ne hbr_eq
    · by_cases hc0 : mk.cipherKey.length = 0
      · have hc_nil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
        have hp1 : pa1 = pa := by simp [pa1, vecU8ClonePhysCost, hc0]
        have hs1 : sa1 = sa := by simp [sa1, vecU8CloneSlotsCost, hc0]
        have hc1_e : emp ⊢ ClonedVecParts m.Block 1#64 mk.cipherKey := hc_nil ▸ clonedVecParts_empty m.Block
        sym_steps to 0x1ac; sym_branch hbr_c
        · sym_steps to 0x25c; sym_branch hbr_m
          · have hm0 : mk.macKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
            sym_bind_regs rb1
            have hs2_step := hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd0 rfl)
            rw [ite_false_of hm0] at hs2_step
            exact Reaches.mono_pre (by dsimp only [SrcRest]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
          · have hm0 : mk.macKey.length = 0 := by
              simp only [bne_eq_false_iff_eq] at hbr_m
              exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
            sym_bind_regs rb1
            have hs2_step := hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd0 rfl)
            rw [ite_true_of hm0] at hs2_step
            exact Reaches.mono_pre (by dsimp only [SrcRest]; rw [← hp1, ← hs1, ← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
        · exfalso; simp [hc0] at hbr_c
      · have hc1_ne : c1 ≠ 0 := by omega
        simp only [hc1_ne, ↓reduceIte]
        sym_steps to 0x1ac; sym_branch hbr_c
        · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_c)
        · sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd0 ‹CalleeSavedPreserved _ _›; sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa)
            (by omega : 1 ≤ mk.cipherKey.length) hcMax
            (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [hc0, ↓reduceIte] at hpa; omega)
            (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [hc0, ↓reduceIte] at hsa; omega)
          sym_call (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
          have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
          · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
          · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := o1) (n := mk.cipherKey.length)
              (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
            sym_steps
            obtain ⟨_, _, _⟩ := memcpy_u8_pure hcMax ho1Bnd (by omega)
            sym_call (hrm_memcpy_uninit_ok dq mk.cipherKey hpl hctx)
            have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
            have hp1 : pa1 = pa - mallocPhysCost mk.cipherKey.length := by simp [pa1, vecU8ClonePhysCost, hc0]
            have hs1 : sa1 = sa - mallocSlotsCost mk.cipherKey.length := by simp [sa1, vecU8CloneSlotsCost, hc0]
            have hc1_p := clonedVecParts_nonempty (block := m.Block) (outBuf := o1) hc0 (by omega) ho1Ne ho1Bnd
            sym_steps to 0x1e0; sym_branch hbr_m
            · have hm0 : mk.macKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_m
              sym_bind_regs rb1
              have hs2_step := hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
              rw [ite_true_of hm0] at hs2_step
              exact Reaches.mono_pre (by dsimp only [SrcRest]; simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hc1_p]; sep_frame) hs2_step
            · have hm0 : mk.macKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
              sym_bind_regs rb1
              have hs2_step := hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
              rw [ite_false_of hm0] at hs2_step
              exact Reaches.mono_pre (by dsimp only [SrcRest]; simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hc1_p]; sep_frame) hs2_step

end LibsignalBinary.Proofs.Cli.HandshakeClone1
