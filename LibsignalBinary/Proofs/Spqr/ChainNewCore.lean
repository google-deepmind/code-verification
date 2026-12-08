/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrChainNewDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# SPQR v1.6.0 `Chain::new` (`LibsignalBinary.Proofs.Spqr.ChainNewCore`)

Proves the `0-sorry` `AbiCallOk` contract `chain_new_atom_ok` for `Chain::new` (`chainNewAtom`)
via `ProofLib.VDec`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ChainNewCore

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left ptsTo_append ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction ChainParamsPB ChainEpoch Chain chainStartInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochOwn ChainEpochSliceOwn
  VecDequeChainEpochOwn ChainOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom hkdfToSliceAtom chainStartInfoAtom cst16Offf0Atom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx roDataAtomLoaded_ptsTo_bounds
  chainStartInfoAtom_bytes cst32Off0Atom_bytes cst16Offf0Atom_bytes128
  spqrHkdfWith_length hkdfToSliceCallSpec VecDequeChainEpochWithCapOwn
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  vecDequeGrowPhysCost vecDequeGrowSlotsCost vecDequeChainEpochGrowSpec
  vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (
  split_bytes96_as_u128x6 pack_new_chainEpochOwn
)
open GeneratedLean.VDec.SpqrChainNewDecomp (
  spqrChainNewMachCFG spqrChainNewHints spqrChainNewIR
  spqrChainNew_decompiled spqrChainNew_all64 spqrChainNew_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallSpec abiCallPost irFnOkAllocaCtx_abi6 liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx
)

public section

/-- Physical heap budget required by `Chain::new`. -/
@[expose] def chainNewPhysCost : Nat :=
  2 * mallocPhysCost 72 + 3 * mallocPhysCost 32 + mallocPhysCost 448

/-- Slot heap budget required by `Chain::new`. -/
@[expose] def chainNewSlotsCost : Nat :=
  2 * mallocSlotsCost 72 + 3 * mallocSlotsCost 32 + mallocSlotsCost 448

/-- AAPCS64 contract for `Chain::new` (`chainNewAtom`):
`Chain::new(sret @ x0, ikmPtr @ x1, ikmLen @ x2, dir @ w3, maxJump @ w4, maxOooKeys @ w5)`. -/
@[expose] def chainNewSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 368 + hkdfStackNeed + allocStackNeed + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = ikmPtr ∧
      rb.x2 = BitVec.ofNat 64 initialKey.length ∧
      rb.x3.truncate 32 = dir.toI32 ∧
      rb.x4.truncate 32 = params.maxJump ∧
      rb.x5.truncate 32 = params.maxOooKeys ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      initialKey.length < 2 ^ 60 ∧
      ikmPtr.toNat + initialKey.length ≤ 2 ^ 64 ∧
      chainNewPhysCost ≤ physAvail ∧
      chainNewSlotsCost ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    ptsTo ikmPtr dqIkm initialKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ChainResultOwn block sretPtr .full
      (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
    ptsTo ikmPtr dqIkm initialKey ∗
    heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost)

#derive_abi_frames chainNewSpec

end

/-! ## VDec Proof of `chain_new_atom_ok` -/

private theorem rodata_extract_3 {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (a1 a2 a3 : ObjDataAtom)
    (h1 : ctx ⊢ RODataAtomLoaded a1 pl) (h2 : ctx ⊢ RODataAtomLoaded a2 pl) (h3 : ctx ⊢ RODataAtomLoaded a3 pl)
    (hr1 : a1.relocs = [] := by rfl) (hl1 : a1.bytes.length = a1.size := by decide)
    (hr2 : a2.relocs = [] := by rfl) (hl2 : a2.bytes.length = a2.size := by decide)
    (hr3 : a3.relocs = [] := by rfl) (hl3 : a3.bytes.length = a3.size := by decide) :
    ctx ⊢
      ⌜(pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧
       (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48 ∧
       (pl.atomAddr a3.id).toNat + a3.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes ∗
      ptsTo (pl.atomAddr a3.id) .discarded a3.bytes := by
  have hb1 := Entails.trans h1 (roDataAtomLoaded_ptsTo_bounds (atom := a1) (pl := pl) hr1 hl1)
  have hb2 := Entails.trans h2 (roDataAtomLoaded_ptsTo_bounds (atom := a2) (pl := pl) hr2 hl2)
  have hb3 := Entails.trans h3 (roDataAtomLoaded_ptsTo_bounds (atom := a3) (pl := pl) hr3 hl3)
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx (Entails.of_eq (AtomSep.pers_dup ctx)))
  refine Entails.trans hdup (Entails.trans (AtomSep.sepConj_mono hb1 (AtomSep.sepConj_mono hb2 hb3)) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr a1.id).toNat % a1.align.max 1 = 0 ∧ (pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr a2.id).toNat % a2.align.max 1 = 0 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr a3.id).toNat % a3.align.max 1 = 0 ∧ (pl.atomAddr a3.id).toNat + a3.size ≤ 2 ^ 48⌝ ∗
    ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes ∗
    ptsTo (pl.atomAddr a3.id) .discarded a3.bytes) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, h1b⟩ => AtomSep.pure_sepConj_elim_left fun ⟨_, h2b⟩ =>
    AtomSep.pure_sepConj_elim_left fun ⟨_, h3b⟩ => pure_sepConj_intro_left ⟨h1b, h2b, h3b⟩ Entails.rfl

private theorem pack_vecDeque0 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
     ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full 0#64) ⊢
    VecDequeChainEpochWithCapOwn block p .full 0 [] := by
  dsimp only [VecDequeChainEpochWithCapOwn]
  refine Entails.trans ?_ (sepExists_intro (fun head => ∃ₛ bufPtr : BitVec 64,
    ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ ([] : List ChainEpoch).length ≤ 0 ∧ 0 * 112 < 2 ^ 63 ∧
     (0 = 0 → head = 0) ∧ (0 < 0 → head < 0) ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 0 * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 head) ∗ ptsToU64 (p + 24#64) .full 0#64 ∗
    (if 0 = 0 then emp else _)) 0)
  refine Entails.trans ?_ (sepExists_intro (fun bufPtr =>
    ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ ([] : List ChainEpoch).length ≤ 0 ∧ 0 * 112 < 2 ^ 63 ∧
     (0 = 0 → 0 = 0) ∧ (0 < 0 → 0 < 0) ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 0 * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full 0#64 ∗ emp) 8#64)
  refine pure_sepConj_intro_left
    ⟨hbnd, Nat.zero_le _, by decide, by decide, fun h => h, by decide, by decide, by decide⟩ ?_
  sep_perm

private theorem join_u64_pair (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
    ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  rw [ptsTo_append (by simp)]; rfl

private theorem extract_lo32 (a b : BitVec 32) (off : Nat) (h : off + 8 ≤ 32) :
    BitVec.extractLsb' off 8 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
    BitVec.extractLsb' off 8 a := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp [BitVec.getElem_extractLsb', show off + j < 32 by omega, show off + j < 64 by omega]

private theorem extract_hi32 (a b : BitVec 32) (off : Nat) (h : off + 8 ≤ 32) :
    BitVec.extractLsb' (32 + off) 8 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
    BitVec.extractLsb' off 8 b := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp [BitVec.getElem_extractLsb', show ¬(32 + off + j < 32) by omega, show 32 ≤ 32 + off + j by omega,
    show 32 + off + j - 32 = off + j by omega, show off + j < 32 by omega,
    show 32 + off + j < 64 by omega]

private theorem split_u64_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    ptsToU64 p .full (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b <<< 32) =
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  rw [show ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b = ptsTo p .full (leBytes32 a ++ leBytes32 b) by
    rw [ptsTo_append (by simp)]; rfl]
  unfold ptsToU64; congr 1
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append,
    extract_lo32 a b 0 (by omega), extract_lo32 a b 8 (by omega),
    extract_lo32 a b 16 (by omega), extract_lo32 a b 24 (by omega),
    extract_hi32 a b 0 (by omega), extract_hi32 a b 8 (by omega),
    extract_hi32 a b 16 (by omega), extract_hi32 a b 24 (by omega)]

private theorem join_u128_copy (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs off)) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs (off + 16))) 0))) =
    ptsTo p .full (leBytes128 (word128OfBytesLE bs off) ++ leBytes128 (word128OfBytesLE bs (off + 16))) := by
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128,
    ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]

local macro "ir_shim" : tactic => `(tactic| (
  apply VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpec 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec)
  · rfl
  · dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre, VerifiedLibraries.RustStd.rustNoAllocShimSpec]
    exact AtomSep.Entails.of_eq (AtomSep.emp_sepConj _).symm
  dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost, VerifiedLibraries.RustStd.rustNoAllocShimSpec]
  simp only []
  rw [AtomSep.emp_sepConj]
  ir_steps))

local macro "ir_alloc" m:term "," pa:term "," sa:term "," stk:term "," hpure:term "with" ptr:ident : tactic => `(tactic| (
  apply VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 2 1 (VerifiedLibraries.RustStd.rdlAllocSpec ($m).Heap ($m).Block $pa $sa $stk))
  · exact ⟨$pa, $sa, rfl⟩
  · ir_abi_simp; dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec]
    simp only [show (BitVec.zeroExtend 64 (0x48#32 : BitVec 32)).toNat = 72 from rfl,
      show (BitVec.zeroExtend 64 (0x20#32 : BitVec 32)).toNat = 32 from rfl,
      show (BitVec.zeroExtend 64 (0x1#32 : BitVec 32)).toNat = 1 from rfl]
    exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left $hpure AtomSep.Entails.rfl))
  intro $ptr:ident
  ir_abi_simp; dsimp only [VDec.Lift.abiCallPost, VerifiedLibraries.RustStd.rdlAllocSpec]
  rw [AtomSep.sepConj_assoc]))

private theorem chain_new_pack_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (sretPtr ikmPtr pRoot pNextS pPrevS pNextR pPrevR vdBuf slotPtr : BitVec 64)
    (initialKey padS padR padChain : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (vdHead physAvail slotsAvail : Nat)
    (hsret_bnd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpadS : padS.length = 4) (hpadR : padR.length = 4) (hpadChain : padChain.length = 4)
    (hvdHead_lt4 : vdHead < 4)
    (hvdBuf_ne : vdBuf ≠ 0#64) (hvdBuf_al8 : vdBuf.toNat % 8 = 0) (hvdBuf_bnd : vdBuf.toNat + 4 * 112 ≤ 2 ^ 64)
    (hslot_def : slotPtr = vdBuf + BitVec.ofNat 64 (vdHead * 112))
    (hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
    (Ppers : SepProp) [SepPersistent Ppers] :
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
    (ptsTo pNextR .full (Chain.cedForDirection genr8r dir.switch).next ∗
     ptsTo pNextS .full (Chain.cedForDirection genr8r dir).next ∗
     ptsTo pRoot .full (genr8r.take 32) ∗
     ptsToU32 (sretPtr + 80#64) .full dir.toI32 ∗
     ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (leBytes64 4#64 ++ leBytes64 vdBuf) 0)) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 (0#64 + 1#64)) 0)) ∗
     ptsToU32 (sretPtr + 72#64) .full params.maxJump ∗
     ptsToU32 (sretPtr + 76#64) .full params.maxOooKeys ∗
     ptsToU64 (sretPtr + 48#64) .full 32#64 ∗
     ptsToU64 (sretPtr + 56#64) .full 0#64 ∗
     ptsToU64 (sretPtr + 64#64) .full 0#64 ∗
     ptsToU64 (sretPtr + 32#64) .full 32#64 ∗
     ptsToU64 (sretPtr + 40#64) .full pRoot ∗
     ptsTo (sretPtr + 84#64) .full padChain ∗
     ptsTo (slotPtr + 108#64) .full padR ∗
     ptsTo (slotPtr + 52#64) .full padS ∗
     m.Block pRoot 32 ∗
     m.Heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost) ∗
     ptsToU32 (slotPtr + 104#64) .full 0#32 ∗
     ptsToU64 (slotPtr + 88#64) .full pPrevR ∗
     ptsToU64 (slotPtr + 96#64) .full 0#64 ∗
     ptsTo (slotPtr + 72#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
     ptsToU64 (slotPtr + 56#64) .full 32#64 ∗
     ptsToU64 (slotPtr + 64#64) .full pNextR ∗
     ptsToU32 (slotPtr + 48#64) .full 0#32 ∗
     ptsToU64 (slotPtr + 32#64) .full pPrevS ∗
     ptsToU64 (slotPtr + 40#64) .full 0#64 ∗
     ptsTo (slotPtr + 16#64) .full (leBytes128 0x0000000000000048_0000000000000020#128) ∗
     ptsToU64 slotPtr .full 32#64 ∗
     ptsToU64 (slotPtr + 8#64) .full pNextS ∗
     ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112) ∗
     ptsToUninit vdBuf (vdHead * 112) ∗
     m.Block vdBuf (4 * 112) ∗
     m.Block pNextR 32 ∗ ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
     m.Block pNextS 32 ∗ ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
     ptsTo ikmPtr dqIkm initialKey ∗ Ppers ∗ ctx) ⊢
    (ChainResultOwn m.Block sretPtr .full (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
     ptsTo ikmPtr dqIkm initialKey ∗ m.Heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost)) := by
  intro genr8r
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  have h_sr0 : (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (leBytes64 4#64 ++ leBytes64 vdBuf) 0)) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 (0#64 + 1#64)) 0))) =
      (ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full vdBuf ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 vdHead) ∗ ptsToU64 (sretPtr + 24#64) .full 1#64) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
      List.drop_zero, List.take_of_length_le (by simp), List.drop_zero, List.take_of_length_le (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
      AtomSep.Pure.leBytes64_length, BitVec.add_assoc, AtomSep.sepConj_assoc]
    rfl
  let ep0 : ChainEpoch := { send := Chain.cedForDirection genr8r dir, recv := Chain.cedForDirection genr8r dir.switch }
  have hep0 := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
    genr8r padS padR dir hslot_bnd hgen_len hpadS hpadR
    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  have hpack_vd : (ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full vdBuf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 vdHead) ∗
      ptsToU64 (sretPtr + 24#64) .full 1#64 ∗
      ptsToUninit vdBuf (vdHead * 112) ∗
      ChainEpochOwn m.Block slotPtr .full ep0 ∗
      ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112) ∗
      m.Block vdBuf (4 * 112)) ⊢
      VecDequeChainEpochOwn m.Block sretPtr .full [ep0] := by
    dsimp only [VecDequeChainEpochOwn, ChainEpochSliceOwn]
    have hadj : slotPtr + 112#64 = vdBuf + BitVec.ofNat 64 ((vdHead + 1) * 112) := by
      rw [hslot_def, Nat.add_mul, Nat.one_mul]; exact addr_add_nat_add vdBuf (vdHead * 112) 112
    rw [hadj]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ hd buf,
      ⌜sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ [ep0].length ≤ c ∧ c * 112 < 2 ^ 63 ∧
       (c = 0 → hd = 0) ∧ (0 < c → hd < c) ∧ buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + c * 112 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (sretPtr + 8#64) .full buf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 hd) ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 [ep0].length) ∗ _) 4)
    refine Entails.trans ?_ (sepExists_intro (fun hd => ∃ₛ buf,
      ⌜sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ [ep0].length ≤ 4 ∧ 4 * 112 < 2 ^ 63 ∧
       (4 = 0 → hd = 0) ∧ (0 < 4 → hd < 4) ∧ buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 4 * 112 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full buf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 hd) ∗ ptsToU64 (sretPtr + 24#64) .full 1#64 ∗ _) vdHead)
    refine Entails.trans ?_ (sepExists_intro (fun buf =>
      ⌜sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ [ep0].length ≤ 4 ∧ 4 * 112 < 2 ^ 63 ∧
       (4 = 0 → vdHead = 0) ∧ (0 < 4 → vdHead < 4) ∧ buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 4 * 112 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 4#64 ∗ ptsToU64 (sretPtr + 8#64) .full buf ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 vdHead) ∗ ptsToU64 (sretPtr + 24#64) .full 1#64 ∗ _) vdBuf)
    refine pure_sepConj_intro_left
      ⟨by omega, by simp, by decide, fun h => absurd h (by decide), fun _ => hvdHead_lt4, hvdBuf_ne, hvdBuf_al8, hvdBuf_bnd⟩ ?_
    simp only [List.length_singleton, show ¬(4 = 0) by decide, show vdHead + 1 ≤ 4 by omega, ite_false, ite_true]
    rw [hslot_def]; sep_perm
  have hpack_root : (ptsToU64 (sretPtr + 32#64) .full 32#64 ∗
      ptsToU64 (sretPtr + 40#64) .full pRoot ∗
      ptsToU64 (sretPtr + 48#64) .full 32#64 ∗
      ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32) ⊢
      SpqrByteVecOwn m.Block (sretPtr + 32#64) .full (genr8r.take 32) := by
    dsimp only [SpqrByteVecOwn]
    have hrl : (genr8r.take 32).length = 32 := by simp [hgen_len]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ buf,
      ⌜(sretPtr + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ (genr8r.take 32).length ≤ c ∧ c < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 (sretPtr + 32#64 + 8#64) .full buf ∗
      ptsToU64 (sretPtr + 32#64 + 16#64) .full (BitVec.ofNat 64 (genr8r.take 32).length) ∗ _) 32)
    refine Entails.trans ?_ (sepExists_intro (fun buf =>
      ⌜(sretPtr + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ (genr8r.take 32).length ≤ 32 ∧ 32 < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sretPtr + 32#64) .full 32#64 ∗ ptsToU64 (sretPtr + 32#64 + 8#64) .full buf ∗
      ptsToU64 (sretPtr + 32#64 + 16#64) .full (BitVec.ofNat 64 (genr8r.take 32).length) ∗ _) pRoot)
    refine pure_sepConj_intro_left
      ⟨add_ofNat_bound (n1 := 32) (n2 := 24) (by omega), by omega, by decide, hpRoot_ne, hpRoot_bnd⟩ ?_
    simp only [hrl, show ¬(32 = 0) by decide, Nat.sub_self, ptsToUninit_zero, ite_false, ite_true, BitVec.add_assoc]
    sep_perm
  have hs32 : slotPtr + 32#64 + 8#64 = slotPtr + 40#64 := by bv_solve
  have hs56 : slotPtr + 56#64 + 8#64 = slotPtr + 64#64 := by bv_solve
  have hs88 : slotPtr + 88#64 + 8#64 = slotPtr + 96#64 := by bv_solve
  rw [← hs32, ← hs56, ← hs88]
  sep_rw [Entails.of_eq (join_u64_pair slotPtr 32#64 pNextS)]
  sep_rw [Entails.of_eq (join_u64_pair (slotPtr + 32#64) pPrevS 0#64)]
  sep_rw [Entails.of_eq (join_u64_pair (slotPtr + 56#64) 32#64 pNextR)]
  sep_rw [Entails.of_eq (join_u64_pair (slotPtr + 88#64) pPrevR 0#64)]
  dsimp only [ChainResultOwn, Chain.new, ChainOwn]
  sep_rw [Entails.of_eq h_sr0]; sep_rw [hep0]; sep_rw [hpack_vd]; sep_rw [hpack_root]
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (Entails.trans (pure_sepConj_intro_left ⟨hsret_bnd, hpadChain⟩ Entails.rfl)
    (sepExists_intro (fun pad => ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ _) padChain)))
  sep_cancel

section ChainNewProof
attribute [local irreducible] spqrHkdfWith

set_option maxHeartbeats 1200000 in
public theorem chain_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr chainNewAtom.id) ctx
      (chainNewSpec F m.Heap m.Block dqIkm sretPtr ikmPtr initialKey dir params
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainNewAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_start : ctx ⊢ RODataAtomLoaded chainStartInfoAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  let mcs := 144 + hkdfStackNeed + allocStackNeed + reallocStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl spqrChainNewMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ hdrPtr pa sa, s = abiCallSpec 1 0
      (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr 0 [] pa sa allocStackNeed reallocStackNeed),
    fun s => ∃ pa sa outPtr, s = abiCallSpec 8 1
      (hkdfToSliceCallSpec F (m.Heap pa sa) .discarded dqIkm .discarded
        (pl.atomAddr cst32Off0Atom.id) ikmPtr (pl.atomAddr chainStartInfoAtom.id) outPtr
        (List.replicate 32 0#8) initialKey chainStartInfo 96 hkdfStackNeed),
    fun _ => False,
    fun _ => False,
    fun _ => False
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit chainNewAtom pl ctx mcs spqrChainNewMachCFG.symSigs callees :=
    calleeAbiEnv_ofList fun i P hget => by
      match i with
      | 0 =>
        cases hget
        exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) rfl
          (fun r hr hk ht => by
            dsimp only [chainNewAtom, rustAllocSym] at hr ht; rw [spqrChainNew_relocs_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try (simp at hk ht)) <;>
              first | exact hpl.ven_new_alloc1 | exact hpl.ven_new_alloc2 | exact hpl.ven_new_alloc3 | exact hpl.ven_new_alloc4 | exact hpl.ven_new_alloc5)
          fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, mcs]; omega, halloc pa sa⟩
      | 1 =>
        cases hget
        exact calleeEntryOk_abi (symId := 1) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) rfl
          (fun r hr hk ht => by
            dsimp only [chainNewAtom, rustNoAllocShimSym] at hr ht; rw [spqrChainNew_relocs_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try (simp at hk ht)) <;>
              first | exact hpl.ven_new_shim1 | exact hpl.ven_new_shim2 | exact hpl.ven_new_shim3 | exact hpl.ven_new_shim4 | exact hpl.ven_new_shim5)
          fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, hshim⟩
      | 2 =>
        cases hget
        exact calleeEntryOk_abi (symId := 2) (symName := LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym)
          (argCount := 1) (retCount := 0) rfl
          (fun r hr hk ht => by
            dsimp only [chainNewAtom, LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym] at hr ht
            rw [spqrChainNew_relocs_eq] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact hpl.ven_new_grow | simp at hk ht)
          fun _ ⟨hdrPtr, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [vecDequeChainEpochGrowSpec, mcs]; omega,
            vec_deque_chain_epoch_grow_sym_ok m hdrPtr 0 [] pa sa allocStackNeed reallocStackNeed
              hpl hctx hshim halloc hrealloc hmemcpy hmemmove⟩
      | 3 =>
        cases hget
        exact calleeEntryOk_abi_atom (symId := 3) (calleeId := hkdfToSliceAtom.id) (argCount := 8) (retCount := 1) rfl
          (fun r hr hk ht => by
            dsimp only [chainNewAtom] at hr; rw [spqrChainNew_relocs_eq] at hr
            have hoff : r.offset = 0x68 := by revert r hr hk ht; decide
            rw [hoff]; exact hpl.ven_new_hkdf)
          fun _ ⟨pa, sa, outPtr, hs⟩ => ⟨_, hs, {}, by dsimp only [hkdfToSliceCallSpec, mcs]; omega,
            hhkdf pa sa .discarded dqIkm .discarded (pl.atomAddr cst32Off0Atom.id) ikmPtr
              (pl.atomAddr chainStartInfoAtom.id) outPtr (List.replicate 32 0#8) initialKey chainStartInfo 96⟩
      | 4 => cases hget; exact calleeEntryOk_data (symId := 4)
      | 5 => cases hget; exact calleeEntryOk_data (symId := 5)
      | 6 => cases hget; exact calleeEntryOk_data (symId := 6)
      | _ + 7 => cases hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx chainNewAtom spqrChainNewMachCFG
    spqrChainNewHints spqrChainNewIR callees _ 6 1 mcs
    hcode spqrChainNew_decompiled spqrChainNew_all64 rfl rfl rfl (by dsimp only [chainNewSpec, mcs, spqrChainNewHints]; omega)
    {} hcallees ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  apply irFnOkAllocaCtx_abi6; intro ab x0 x1 x2 x3 x4 x5 hab
  rcases hab 0 128 rfl with ⟨hab_ne, hab_al8, hab_bnd⟩
  dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
  dsimp only [chainNewSpec, spqrChainNewIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsret_bnd, hikm_lt60, hikm_bnd, hpa_in, hsa_in⟩
  subst x0 x1 x2
  have hro := rodata_extract_3 cst32Off0Atom chainStartInfoAtom cst16Offf0Atom hro_cst32 hro_start hro_f0
  rw [cst32Off0Atom_bytes, chainStartInfoAtom_bytes, cst16Offf0Atom_bytes128] at hro
  ir_sep_apply hro; ir_pure_left ⟨hcst32_bnd, hinfo_bnd, hf0_bnd⟩
  -- Address simplifications for ab 0
  have ha112 : ab 0 + BitVec.ofInt 64 128 + 0xfffffffffffffff0#64 = ab 0 + 112#64 := by bv_solve
  have ha96 : ab 0 + BitVec.ofInt 64 128 + 0xffffffffffffffe0#64 = ab 0 + 96#64 := by bv_solve
  have ha120 : ab 0 + BitVec.ofInt 64 128 + 0xfffffffffffffff8#64 = ab 0 + 120#64 := by bv_solve
  have ha96_16 : ab 0 + 96#64 + 16#64 = ab 0 + 112#64 := by bv_solve
  have ha96_bnd : (ab 0 + 96#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 96) (n2 := 32) (by omega)
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  let pa1 := physAvail - mallocPhysCost 72; let sa1 := slotsAvail - mallocSlotsCost 72
  let pa2 := pa1 - mallocPhysCost 32; let sa2 := sa1 - mallocSlotsCost 32
  let pa3 := pa2 - mallocPhysCost 72; let sa3 := sa2 - mallocSlotsCost 72
  let pa4 := pa3 - mallocPhysCost 32; let sa4 := sa3 - mallocSlotsCost 32
  let pa5 := pa4 - vecDequeGrowPhysCost 0; let sa5 := sa4 - vecDequeGrowSlotsCost 0
  have hgr_p : vecDequeGrowPhysCost 0 = mallocPhysCost 448 := by unfold vecDequeGrowPhysCost; rfl
  have hgr_s : vecDequeGrowSlotsCost 0 = mallocSlotsCost 448 := by unfold vecDequeGrowSlotsCost; rfl
  have hpa5_eq : pa5 - mallocPhysCost 32 = physAvail - chainNewPhysCost := by
    dsimp only [pa5, pa4, pa3, pa2, pa1, chainNewPhysCost]; rw [hgr_p]; omega
  have hsa5_eq : sa5 - mallocSlotsCost 32 = slotsAvail - chainNewSlotsCost := by
    dsimp only [sa5, sa4, sa3, sa2, sa1, chainNewSlotsCost]; rw [hgr_s]; omega
  have hreq72 : (BitVec.zeroExtend 64 (0x48#32 : BitVec 32)).toNat = 72 := rfl
  have hreq32 : (BitVec.zeroExtend 64 (0x20#32 : BitVec 32)).toNat = 32 := rfl
  -- B0: zero ab 0 [0..96), call hkdf -> genr8r, init VecDeque0 at ab 0 + 96, shim + alloc(72) -> pPrevS
  ir_alloca_split (ab 0) [32, 32, 32, 32]
  ir_enter; ir_steps
  ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 16, 16]
  ir_call (hkdfToSliceCallSpec F (m.Heap physAvail slotsAvail) .discarded dqIkm .discarded
      (pl.atomAddr cst32Off0Atom.id) ikmPtr (pl.atomAddr chainStartInfoAtom.id) (ab 0)
      (List.replicate 32 0#8) initialKey chainStartInfo 96 hkdfStackNeed) with rvHk
  · ir_steps; rw [ha112, ha96]
    ir_shim
    ir_alloc m, physAvail, slotsAvail, allocStackNeed,
      ⟨by decide, by decide, by decide, by decide, by dsimp only [chainNewPhysCost] at *; omega,
        by dsimp only [chainNewSlotsCost] at *; omega⟩ with pPrevS
    ir_pure_left ⟨hpPrevS_ne, _, _, hpPrevS_bnd⟩; rw [hreq72] at hpPrevS_bnd ⊢
    ir_steps; ir_branch hnz1
    · exfalso; exact hpPrevS_ne (by simpa using hnz1)
    · -- B1: shim + alloc(32) -> pNextS
      ir_enter; ir_shim
      ir_alloc m, pa1, sa1, allocStackNeed,
        ⟨by decide, by decide, by decide, by decide, by dsimp only [pa1, chainNewPhysCost] at *; omega,
          by dsimp only [sa1, chainNewSlotsCost] at *; omega⟩ with pNextS
      ir_pure_left ⟨hpNextS_ne, _, _, hpNextS_bnd⟩; rw [hreq32] at hpNextS_bnd ⊢
      ir_steps; ir_branch hnz2
      · exfalso; exact hpNextS_ne (by simpa using hnz2)
      · -- B2: split genr8r into 6x16B, copy dir slice to pNextS, shim + alloc(72) -> pPrevR
        obtain ⟨hgen_split, hgen_01, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
        have hgen_pts6 : ptsTo (ab 0) .full genr8r =
            (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
             ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
             ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
             ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
             ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))) := by
          conv_lhs =>
            rw [hgen_split]
            simp only [List.append_assoc]
            rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
              ptsTo_append (by simp), ptsTo_append (by simp)]
          simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]; rfl
        rw [hgen_pts6]
        ir_enter
        have hne0 : ConditionHolds CondCode.NE (AtomSep.logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 : BitVec 32)) &&& 1#32)) = false := by decide
        have hne1 : ConditionHolds CondCode.NE (AtomSep.logicalPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 : BitVec 32)) &&& 1#32)) = true := by decide
        cases hdir : dir <;> (
          rw [hdir] at hx3; dsimp only [Direction.toI32] at hx3
          rw [hx3]
          simp (config := { failIfUnchanged := false }) only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
          ir_steps
          ir_shim
          ir_alloc m, pa2, sa2, allocStackNeed,
            ⟨by decide, by decide, by decide, by decide, by dsimp only [pa2, pa1, chainNewPhysCost] at *; omega,
              by dsimp only [sa2, sa1, chainNewSlotsCost] at *; omega⟩ with pPrevR
          ir_pure_left ⟨hpPrevR_ne, _, _, hpPrevR_bnd⟩; rw [hreq72] at hpPrevR_bnd ⊢
          ir_steps; ir_branch hnz3
          · exfalso; exact hpPrevR_ne (by simpa using hnz3)
          · -- B3: shim + alloc(32) -> pNextR
            ir_enter; ir_shim
            ir_alloc m, pa3, sa3, allocStackNeed,
              ⟨by decide, by decide, by decide, by decide, by dsimp only [pa3, pa2, pa1, chainNewPhysCost] at *; omega,
                by dsimp only [sa3, sa2, sa1, chainNewSlotsCost] at *; omega⟩ with pNextR
            ir_pure_left ⟨hpNextR_ne, _, _, hpNextR_bnd⟩; rw [hreq32] at hpNextR_bnd ⊢
            ir_steps; ir_branch hnz4
            · exfalso; exact hpNextR_ne (by simpa using hnz4)
            · -- B4: copy other slice to pNextR, grow VecDeque0, write ChainEpoch, shim + alloc(32) -> pRoot
              ir_enter
              simp (config := { failIfUnchanged := false }) only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
              ir_steps
              rw [show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
                show ab 0 + 112#64 = ab 0 + 96#64 + 16#64 from ha96_16.symm,
                show ab 0 + 96#64 + 16#64 + 8#64 = ab 0 + 96#64 + 24#64 from by bv_solve,
                show ab 0 + BitVec.ofInt 64 96 = ab 0 + 96#64 from rfl]
              ir_sep_apply (pack_vecDeque0 m.Block (ab 0 + 96#64) ha96_bnd)
              apply VDec.IR.wpOps_call0 (spec := abiCallSpec 1 0 (vecDequeChainEpochGrowSpec m.Heap m.Block (ab 0 + 96#64) 0 [] pa4 sa4 allocStackNeed reallocStackNeed))
              · exact ⟨ab 0 + 96#64, pa4, sa4, rfl⟩
              · ir_abi_simp; dsimp only [vecDequeChainEpochGrowSpec]
                exact AtomSep.Entails.trans (by sep_perm)
                  (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left
                    ⟨rfl, by decide, by dsimp only [pa4, pa3, pa2, pa1, chainNewPhysCost] at *; rw [hgr_p]; omega,
                      by dsimp only [sa4, sa3, sa2, sa1, chainNewSlotsCost] at *; rw [hgr_s]; omega⟩ Entails.rfl))
              ir_abi_simp; dsimp only [abiCallPost, vecDequeChainEpochGrowSpec]
              rw [show RawVec.rawVecGrowOneCap 0 = 4 from rfl]
              dsimp only [VecDequeChainEpochWithCapOwn]
              ir_exists vdHead; ir_exists vdBuf
              ir_pure_left ⟨hvd_hdr_bnd, _, _, _, hvdHead_lt, hvdBuf_ne, hvdBuf_al8, hvdBuf_bnd⟩
              have hvdHead_lt4 : vdHead < 4 := hvdHead_lt (by decide)
              simp only [show ¬(4 = 0) by decide, show vdHead ≤ 4 by omega,
                ChainEpochSliceOwn, List.length_nil, Nat.add_zero, ite_false, ite_true]
              let slotPtr := vdBuf + BitVec.ofNat 64 (vdHead * 112)
              have hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := vdHead * 112) (n2 := 112) (by omega)
              have hsym6 : callees.symAddr 6 = pl.atomAddr cst16Offf0Atom.id := by
                simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainNewMachCFG, cst16Offf0Atom]; rfl
              ir_steps; rw [ha112, ha96, ha120, hsym6]
              have hmadd_slot : vdBuf + BitVec.ofNat 64 vdHead * 112#64 = slotPtr := ChainNewPure.madd_112_eq vdBuf (by omega)
              have hcc_vd : ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 vdHead) (BitVec.ofNat 64 4)) = true := by
                simp [ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide,
                  BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
              have hslot_ir : vdBuf + BitVec.ofNat 64 vdHead * BitVec.zeroExtend 64 (0x70#32 : BitVec 32) = slotPtr := by
                rw [show BitVec.zeroExtend 64 (0x70#32 : BitVec 32) = 112#64 from rfl]; exact hmadd_slot
              simp only [BitVec.zero_add, BitVec.sub_zero, hcc_vd, ↓reduceIte]
              rw [hslot_ir]
              have hspl_vd : ptsToUninit slotPtr ((4 - vdHead) * 112) =
                  (ptsToUninit slotPtr 112 ∗ ptsToUninit (slotPtr + 112#64) ((4 - (vdHead + 1)) * 112)) := by
                rw [show (4 - vdHead) * 112 = 112 + (4 - (vdHead + 1)) * 112 by omega,
                  AtomSep.ptsToUninit_add (by omega)]
              ir_sep_rw [hspl_vd]
              ir_alloca_split slotPtr [16, 16, 16, 4, 4, 16, 16, 16, 4, 4]
              ir_steps
              ir_shim
              ir_alloc m, pa5, sa5, allocStackNeed,
                ⟨by decide, by decide, by decide, by decide,
                  by dsimp only [pa5, pa4, pa3, pa2, pa1, chainNewPhysCost] at *; rw [hgr_p]; omega,
                  by dsimp only [sa5, sa4, sa3, sa2, sa1, chainNewSlotsCost] at *; rw [hgr_s]; omega⟩ with pRoot
              ir_pure_left ⟨hpRoot_ne, _, _, hpRoot_bnd⟩; rw [hreq32] at hpRoot_bnd ⊢
              ir_steps; ir_branch hnz5
              · exfalso; exact hpRoot_ne (by simpa using hnz5)
              · -- B5: copy rootKey, write Chain into sretPtr, reclaim ab 0 (128B), pack post!
                ir_alloca_split sretPtr [32, 16, 8, 16, 8, 4, 4]
                refine VDec.IR.IRReaches.materialize_uninit_pre (slotPtr + 0x34#64) 4 (by sep_perm) fun padS hpadS => ?_
                refine VDec.IR.IRReaches.materialize_uninit_pre (slotPtr + 0x6c#64) 4 (by sep_perm) fun padR hpadR => ?_
                refine VDec.IR.IRReaches.materialize_uninit_pre (sretPtr + 0x54#64) 4 (by sep_perm) fun padChain hpadChain => ?_
                rw [show ab 0 + (96 : BitVec 64) + (16 : BitVec 64) = ab 0 + 112#64 from ha96_16,
                    show ab 0 + (96 : BitVec 64) + (24 : BitVec 64) = ab 0 + 112#64 + 8#64 from by bv_solve]
                ir_sep_rw [join_u64_pair (ab 0 + 96#64) (BitVec.ofNat 64 4) vdBuf]
                ir_sep_rw [join_u64_pair (ab 0 + 112#64) (BitVec.ofNat 64 vdHead) (BitVec.ofNat 64 0 + 1#64)]
                ir_enter; repeat ir_step_mem
                ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 16, 16, 16, 16]
                ir_steps
                dsimp only [abiCallPost, chainNewSpec, ChainResultOwn, Chain.new]
                simp only []; rw [hpa5_eq, hsa5_eq]
                ir_sep_rw [join_u128_copy pRoot genr8r 0]
                first | ir_sep_rw [join_u128_copy pNextS genr8r 32] | ir_sep_rw [join_u128_copy pNextS genr8r 64]
                first | ir_sep_rw [join_u128_copy pNextR genr8r 64] | ir_sep_rw [join_u128_copy pNextR genr8r 32]
                rw [hgen_01, hgen_23, hgen_45, hx4, hx5]
                have htr32 (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by bv_solve
                simp only [htr32, AtomSep.Pure.word128OfBytesLE_leBytes128,
                  show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
                  BitVec.add_assoc]
                rw [split_u64_u32_pair (sretPtr + (72 : BitVec 64)) params.maxJump params.maxOooKeys,
                  show (sretPtr + (72 : BitVec 64)) + 4#64 = sretPtr + 0x4c#64 from by bv_solve]
                have hpk := chain_new_pack_post (ctx := ctx) F m dqIkm sretPtr ikmPtr pRoot
                  pNextS pPrevS pNextR pPrevR vdBuf slotPtr initialKey padS padR padChain dir params
                  vdHead physAvail slotsAvail hsret_bnd hpadS hpadR hpadChain hvdHead_lt4
                  hvdBuf_ne hvdBuf_al8 hvdBuf_bnd rfl hslot_bnd hpRoot_ne hpRoot_bnd
                  hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
                  (ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded (leBytes128 0x0000000000000048_0000000000000020#128) ∗
                   ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8) ∗
                   ptsTo (pl.atomAddr chainStartInfoAtom.id) .discarded chainStartInfo ∗
                   ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8) ∗
                   ptsTo (pl.atomAddr chainStartInfoAtom.id) .discarded chainStartInfo)
                rw [hdir] at hpk; dsimp only [Direction.toI32, Direction.switch, Chain.cedForDirection] at hpk
                exact Entails.trans (by sep_perm)
                  (AtomSep.sepConj_mono_left _ hpk))
  · exact ⟨physAvail, slotsAvail, ab 0, rfl⟩
  · exact ⟨by simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainNewMachCFG, cst32Off0Atom]; rfl,
      by decide, rfl, rfl,
      by simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainNewMachCFG, chainStartInfoAtom]; rfl,
      by decide, rfl, rfl, by decide, by decide, hikm_lt60, by decide,
      by simp only [List.length_replicate]; have : cst32Off0Atom.size = 32 := rfl; omega,
      hikm_bnd,
      by have : chainStartInfo.length = 33 := by decide
         have : chainStartInfoAtom.size = 33 := rfl
         omega,
      by omega⟩

end ChainNewProof
end LibsignalBinary.Proofs.Spqr.ChainNewCore
