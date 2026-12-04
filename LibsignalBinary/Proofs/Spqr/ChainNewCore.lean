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
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::new` (`LibsignalBinary.Proofs.Spqr.ChainNewCore`)

Proves the `0-sorry` `AbiCallOk` contract `chain_new_atom_ok` for `Chain::new` (`chainNewAtom`),
establishing `ChainResultOwn m.Block sretPtr .full (Chain.new (spqrHkdfWith F) initialKey dir params)`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainNewCore

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  ptsTo ptsToU32 ptsToUninit regsOwn
  sepExists_intro sepConj_mono_left
  pure_sepConj_intro_left ptsTo_append ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
  SpqrChainPlacement SpqrChainCodeCtx
  chainStartInfoAtom_bytes cst32Off0Atom_bytes cst16Offf0Atom_bytes128
  spqrHkdfWith_length hkdfToSliceCallSpec VecDequeChainEpochWithCapOwn
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit
  reaches_join_ptsTo reaches_split_ptsTo
  vecDequeGrowPhysCost vecDequeGrowSlotsCost
  vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (reaches_with_rodata)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (
  SimdPreserved split_bytes96_as_u128x6 leBytes128_word128_u64x2 pack_new_chainEpochOwn
)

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

theorem chainNewSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) :
    (chainNewSpec F heap block dqIkm sretPtr ikmPtr initialKey dir params
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainNewSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (sretPtr ikmPtr : BitVec 64)
    (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) :
    (chainNewSpec F heap block dqIkm sretPtr ikmPtr initialKey dir params
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section ChainNewProof
attribute [local irreducible] spqrHkdfWith

private theorem simdPreserved_trans {a b c : Carbon.MachineRegs}
    (h1 : SimdPreserved a b) (h2 : SimdPreserved b c) : SimdPreserved a c :=
  { d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

private theorem reaches_forget_32x3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64) {b0 b1 b2 : List (BitVec 8)}
    (hp : P ⊢ (ptsTo p .full b0 ∗ ptsTo (p + 32#64) .full b1 ∗ ptsTo (p + 64#64) .full b2) ∗ R)
    (h0 : b0.length = 32) (h1 : b1.length = 32) (h2 : b2.length = 32)
    (hk : Reaches onExit pc (ptsToUninit p 96 ∗ R) post) :
    Reaches onExit pc P post := by
  have heq : ptsTo p .full (b0 ++ (b1 ++ b2)) =
      (ptsTo p .full b0 ∗ ptsTo (p + 32#64) .full b1 ∗ ptsTo (p + 64#64) .full b2) := by
    rw [ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h1, h2]),
      h0, h1, addr_add_nat_add p 32 32]
  exact reaches_forget_ptsTo p 96 (by rw [heq]; exact hp) (by simp [h0, h1, h2]) hk

private abbrev ChainNewRoCtx (ctx : SepProp) (pl : LinkPlacement) : SepProp :=
  ((ctx ∗ ptsTo (pl.atomAddr chainStartInfoAtom.id) .discarded chainStartInfo) ∗
    ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8)) ∗
    ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded
      (leBytes128 0x0000000000000048_0000000000000020#128)

private abbrev ChainNewStack224 (block : BitVec 64 → Nat → SepProp)
    (rb0 : Carbon.MachineRegs) (genr8r : List (BitVec 8)) : SepProp :=
  ptsTo (rb0.sp - 224#64) .full
    (leBytes128 (word128OfBytesLE genr8r 0) ++ leBytes128 (word128OfBytesLE genr8r 16)) ∗
  ptsTo (rb0.sp - 224#64 + 32#64) .full
    (leBytes128 (word128OfBytesLE genr8r 32) ++ leBytes128 (word128OfBytesLE genr8r 48)) ∗
  ptsTo (rb0.sp - 224#64 + 64#64) .full
    (leBytes128 (word128OfBytesLE genr8r 64) ++ leBytes128 (word128OfBytesLE genr8r 80)) ∗
  VecDequeChainEpochWithCapOwn block (rb0.sp - 224#64 + 96#64) .full 0 [] ∗
  ptsTo (rb0.sp - 224#64 + 128#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 224#64 + 144#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 224#64 + 160#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 224#64 + 176#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 224#64 + 192#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 224#64 + 208#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private abbrev ChainNewPost (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqIkm : Dfrac) (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (rb0 : Carbon.MachineRegs) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
      Carbon.regsOwn rb' ∗
      Carbon.StackBelow rb0.sp (368 + hkdfStackNeed + allocStackNeed + reallocStackNeed) ∗
      (ChainResultOwn block rb0.x0 .full
        (Chain.new (spqrHkdfWith F) initialKey dir params) ∗
        ptsTo rb0.x1 dqIkm initialKey ∗
        heap (physAvail - chainNewPhysCost) (slotsAvail - chainNewSlotsCost))

set_option maxHeartbeats 400000 in
private theorem chainNew_after_108 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (dqIkm : Dfrac) (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (rb0 r_108 : Carbon.MachineRegs) (pPrevS pNextS pPrevR pNextR : BitVec 64)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainNewAtom pl)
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
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 224 ≤ rb0.sp.toNat)
    (hsret_bnd : rb0.x0.toNat + 0x58 ≤ 2 ^ 64)
    (hx4 : rb0.x4.truncate 32 = params.maxJump) (hx5 : rb0.x5.truncate 32 = params.maxOooKeys)
    (hpa_in : chainNewPhysCost ≤ physAvail) (hsa_in : chainNewSlotsCost ≤ slotsAvail)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hsp_108 : r_108.sp = rb0.sp - 224#64)
    (hx0_108 : r_108.x0 = rb0.sp - 224#64 + 96#64)
    (hx29_108 : r_108.x29 = rb0.sp - 224#64 + 128#64)
    (hx19_108 : r_108.x19 = BitVec.zeroExtend 64 (rb0.x5.truncate 32))
    (hx20_108 : r_108.x20 = BitVec.zeroExtend 64 dir.toI32)
    (hx21_108 : r_108.x21 = BitVec.zeroExtend 64 (rb0.x4.truncate 32))
    (hx22_108 : r_108.x22 = rb0.x0) (hx23_108 : r_108.x23 = pPrevS)
    (hx24_108 : r_108.x24 = pNextS) (hx25_108 : r_108.x25 = pPrevR)
    (hx26_108 : r_108.x26 = pNextR) (hsimd_108 : SimdPreserved rb0 r_108) :
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
    let pa4 := physAvail - mallocPhysCost 72 - mallocPhysCost 32 -
      mallocPhysCost 72 - mallocPhysCost 32
    let sa4 := slotsAvail - mallocSlotsCost 72 - mallocSlotsCost 32 -
      mallocSlotsCost 72 - mallocSlotsCost 32
    Reaches onExit (pl.atomAddr chainNewAtom.id + 0x108#64)
      (ChainNewRoCtx ctx pl ∗
        regsOwn r_108 ∗
        Carbon.StackBelow (rb0.sp - 224#64)
          (368 + hkdfStackNeed + allocStackNeed + reallocStackNeed - 224) ∗
        ChainNewStack224 m.Block rb0 genr8r ∗
        ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
        ptsTo pNextS .full (Chain.cedForDirection genr8r dir).next ∗ m.Block pNextS 32 ∗
        ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
        ptsTo pNextR .full (Chain.cedForDirection genr8r dir.switch).next ∗ m.Block pNextR 32 ∗
        ptsToUninit rb0.x0 0x58 ∗ ptsTo rb0.x1 dqIkm initialKey ∗ m.Heap pa4 sa4)
      (fun pc' => ChainNewPost F m.Heap m.Block dqIkm initialKey dir params
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed rb0 pc') := by
  intro genr8r pa4 sa4
  have hven_grow := hpl.ven_new_grow
  have hven_sh5 := hpl.ven_new_shim5
  have hven_al5 := hpl.ven_new_alloc5
  dsimp only [ChainNewRoCtx, ChainNewStack224, ChainNewPost]
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_left _
      (Carbon.sepConj_mono_left _
        (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _)))) ?_
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded
        (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
      CodeAtomLoaded chainNewAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  let spF := rb0.sp - 224#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : (rb0.sp - 224#64).toNat = rb0.sp.toNat - 224 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; omega)]; rfl
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨_, hgen_01, _, _⟩ := split_bytes96_as_u128x6 hgen_len
  have hreq32_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  have hal1_le16 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have hal1_le32 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hreq32_pos : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hreq32_max :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by
    dsimp [MAX_MALLOC_REQ]; decide
  have hvd_hdr_spF_bnd : (rb0.sp - 224#64 + 96#64).toNat + 32 ≤ 2 ^ 64 := by
    have h1 : (rb0.sp - 224#64 + 96#64).toNat = (rb0.sp - 224#64).toNat + 96 := by
      rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hgr_p : vecDequeGrowPhysCost 0 = mallocPhysCost 448 := rfl
  have hgr_s : vecDequeGrowSlotsCost 0 = mallocSlotsCost 448 := rfl
  let pa5 := pa4 - vecDequeGrowPhysCost 0
  let sa5 := sa4 - vecDequeGrowSlotsCost 0
  have hpa4 : vecDequeGrowPhysCost 0 ≤ pa4 := by dsimp only [pa4, chainNewPhysCost] at *; rw [hgr_p]; omega
  have hsa4 : vecDequeGrowSlotsCost 0 ≤ sa4 := by dsimp only [sa4, chainNewSlotsCost] at *; rw [hgr_s]; omega
  have hpa5 : mallocPhysCost 32 ≤ pa5 := by dsimp only [pa5, pa4, chainNewPhysCost] at *; rw [hgr_p]; omega
  have hsa5 : mallocSlotsCost 32 ≤ sa5 := by dsimp only [sa5, sa4, chainNewSlotsCost] at *; rw [hgr_s]; omega
  have hcost_pa5 : pa5 - mallocPhysCost 32 = physAvail - chainNewPhysCost := by
    dsimp only [pa5, pa4, chainNewPhysCost] at *; rw [hgr_p]; omega
  have hcost_sa5 : sa5 - mallocSlotsCost 32 = slotsAvail - chainNewSlotsCost := by
    dsimp only [sa5, sa4, chainNewSlotsCost] at *; rw [hgr_s]; omega
  have hrb_108 : r_108 = { r_108 with
      sp := rb0.sp - 224#64, x0 := rb0.sp - 224#64 + 96#64,
      x29 := rb0.sp - 224#64 + 128#64,
      x19 := BitVec.zeroExtend 64 (rb0.x5.truncate 32), x20 := BitVec.zeroExtend 64 dir.toI32,
      x21 := BitVec.zeroExtend 64 (rb0.x4.truncate 32), x22 := rb0.x0,
      x23 := pPrevS, x24 := pNextS, x25 := pPrevR, x26 := pNextR } := by
    cases r_108; dsimp only at *
    simp only [hsp_108, hx0_108, hx29_108, hx19_108, hx20_108, hx21_108, hx22_108,
      hx23_108, hx24_108, hx25_108, hx26_108]
  conv in regsOwn r_108 => rw [hrb_108]
  sym_call (vec_deque_chain_epoch_grow_sym_ok m (rb0.sp - 224#64 + 96#64) 0 [] pa4 sa4
    allocStackNeed reallocStackNeed hpl hctx hshim halloc hrealloc hmemcpy hmemmove)
  rw [show RawVec.rawVecGrowOneCap 0 = 4 from rfl]
  sym_open_inv [VecDequeChainEpochWithCapOwn] as
    ⟨vdHead, vdBuf, hvd_hdr_bnd, _, _, _, hvdHead_lt, hvdBuf_ne, hvdBuf_al8, hvdBuf_bnd⟩
  have hvdHead_lt4 : vdHead < 4 := hvdHead_lt (by decide)
  have hvd_le4 : vdHead ≤ 4 := by omega
  simp (config := { failIfUnchanged := false }) only [
    show ¬ (4 = 0) by decide, hvd_le4, ChainEpochSliceOwn, List.length_nil,
    Nat.add_zero, ite_false, ite_true]
  let slotPtr := vdBuf + BitVec.ofNat 64 (vdHead * 112)
  have hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := vdHead * 112) (n2 := 112) (by omega)
  refine reaches_split_uninit slotPtr 112 ((4 - (vdHead + 1)) * 112) (by omega)
    (by
      have hlen_eq : (4 - vdHead) * 112 = 112 + (4 - (vdHead + 1)) * 112 := by omega
      dsimp only [slotPtr]; rw [hlen_eq]; sep_frame; exact Entails.rfl) ?_
  have hlo_vd : decide (BitVec.ofNat 64 vdHead < 4#64) = true := by
    rw [decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (4#64 : BitVec 64).toNat = 4 from rfl]
    exact hvdHead_lt4
  sym_steps to 0x13c
  have hmadd_slot : vdBuf + BitVec.ofNat 64 vdHead * 112#64 = slotPtr :=
    ChainNewPure.madd_112_eq vdBuf (by omega)
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [
      BitVec.add_zero, BitVec.sub_zero, hlo_vd, Bool.cond_true,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = 112#64 from rfl, hmadd_slot]
  dsimp only [slotPtr] at hslot_bnd ⊢
  generalize hsl_eq : vdBuf + BitVec.ofNat 64 (vdHead * 112) = slPtr at hslot_bnd ⊢
  sym_steps to 0x160
  subst hsl_eq
  sym_call hshim
  sym_steps to 0x16c
  sym_call (halloc pa5 sa5)
  simp (config := { failIfUnchanged := false }) only [hreq32_eq]
  sym_bind_regs rb_pRoot
  let pRoot := rb_pRoot.x0
  sym_open_inv as ⟨hpRoot_ne, _, _, hpRoot_bnd⟩
  change pRoot.toNat + 32 ≤ 2 ^ 64 at hpRoot_bnd
  have hcbz5 := beq_false_of_ne hpRoot_ne
  refine reaches_join_ptsTo (rb0.sp - 224#64 + 96#64) (leBytes64 4#64) (leBytes64 vdBuf) (by simp)
    (by rw [show BitVec.ofNat 64 (leBytes64 4#64).length = 8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
  refine reaches_join_ptsTo (rb0.sp - 224#64 + 96#64 + 0x10#64)
    (leBytes64 (BitVec.ofNat 64 vdHead)) (leBytes64 1#64) (by simp)
    (by
      rw [show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 vdHead)).length = 8#64 from rfl,
        show rb0.sp - 224#64 + 96#64 + 0x10#64 + 8#64 = rb0.sp - 224#64 + 128#64 - 8#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x19c
  refine reaches_forget_32x3 spF (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (by simp) (by simp) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 96#64) 32
    (by
      dsimp only [spF]
      rw [show ptsTo (rb0.sp - 224#64 + 96#64) .full
            ((leBytes64 4#64 ++ leBytes64 vdBuf) ++ (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) =
          (ptsTo (rb0.sp - 224#64 + 96#64) .full (leBytes64 4#64 ++ leBytes64 vdBuf) ∗
           ptsTo (rb0.sp - 224#64 + 96#64 + 0x10#64) .full
             (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) by
        rw [ptsTo_append (by simp)]; rfl]
      sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit spF 96 32 (by omega)
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]
  have hsimd_cs : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := r_108.simd } := hsimd_108
  sym_steps to 0x1b8
  sym_stack_free
  generalize hsl_assoc : vdBuf + BitVec.ofNat 64 (vdHead * 112) = slPtr
  conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
  subst hsl_assoc
  refine reaches_materialize_uninit (slotPtr + 0x34#64) 4
    (by dsimp only [slotPtr]; sep_frame; exact Entails.rfl) fun padS hpadS => ?_
  refine reaches_materialize_uninit (slotPtr + 0x6c#64) 4
    (by dsimp only [slotPtr]; sep_frame; exact Entails.rfl) fun padR hpadR => ?_
  refine reaches_materialize_uninit (rb0.x0 + 0x54#64) 4
    (by sep_frame; exact Entails.rfl) fun padChain hpadChain => ?_
  have hvd_hi :
      leBytes128
        (word128OfBytesLE
          (leBytes64 4#64 ++
            (leBytes64 vdBuf ++ (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64))) 16) =
      leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp),
      ← List.append_assoc, List.drop_left' (by simp), List.take_of_length_le (by simp)]
  rw [Carbon.Pure.leBytes128_append vdBuf 4#64, hvd_hi, hgen_01, hcost_pa5, hcost_sa5]
  have hsplit_sret :
      (ptsTo rb0.x0 .full
          ((leBytes64 4#64 ++ leBytes64 vdBuf) ++ (leBytes64 (BitVec.ofNat 64 vdHead) ++ leBytes64 1#64)) ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 32#64 ++ leBytes64 pRoot) ∗
        ptsTo (rb0.x0 + 0x38#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
        ptsTo (rb0.x0 + 0x48#64) .full
          (leBytes32 (BitVec.truncate 32 rb0.x4) ++ leBytes32 (BitVec.truncate 32 rb0.x5))) =
      (ptsTo rb0.x0 .full (leBytes64 4#64) ∗
        ptsTo (rb0.x0 + 8#64) .full (leBytes64 vdBuf) ∗
        ptsTo (rb0.x0 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 vdHead)) ∗
        ptsTo (rb0.x0 + 0x18#64) .full (leBytes64 1#64) ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 32#64) ∗
        ptsTo (rb0.x0 + 0x28#64) .full (leBytes64 pRoot) ∗
        ptsTo (rb0.x0 + 0x38#64) .full (leBytes64 0#64) ∗
        ptsTo (rb0.x0 + 0x40#64) .full (leBytes64 0#64) ∗
        ptsTo (rb0.x0 + 0x48#64) .full (leBytes32 params.maxJump) ∗
        ptsTo (rb0.x0 + 0x4c#64) .full (leBytes32 params.maxOooKeys)) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      hx4, hx5]
    simp only [List.length_append, Carbon.Pure.leBytes64_length, Carbon.Pure.leBytes32_length,
      BitVec.add_assoc]
    sep_perm
  refine Reaches.mono_pre (by sep_rw [hsplit_sret]; exact Entails.rfl) ?_
  have hep0 := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
    genr8r padS padR dir hslot_bnd hgen_len hpadS hpadR
    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  sep_rw [hep0]
  have hroot_hdr_bnd : (rb0.x0 + 0x20#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 32) (n2 := 24) (by omega)
  have hroot_len : (genr8r.take 32).length = 32 := by simp [hgen_len]
  have hvd_nw1 : vdHead + 1 ≤ 4 := by omega
  have hadj_slot_end :
      slotPtr + BitVec.ofNat 64 112 = vdBuf + BitVec.ofNat 64 ((vdHead + 1) * 112) := by
    dsimp only [slotPtr]; rw [Nat.add_mul, Nat.one_mul]; exact addr_add_nat_add vdBuf (vdHead * 112) 112
  rw [hadj_slot_end]
  dsimp only [slotPtr, chainNewPhysCost, chainNewSlotsCost, Chain.new, ChainResultOwn]
  sym_pack_post unfold [ChainOwn, VecDequeChainEpochOwn, ChainEpochSliceOwn, SpqrByteVecOwn]
    [padChain, 4, vdHead, vdBuf, 32, pRoot]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  simp only [List.length_singleton, show ¬ (4 = 0) by decide, hvd_nw1,
    show ¬ (32 = 0) by decide, ite_false, ite_true,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
    List.length_take, spqrHkdfWith_length, show min 32 96 = 32 by decide, Nat.sub_self,
    ptsToUninit_zero, BitVec.add_assoc, Carbon.sepConj_emp]
  sep_cancel

set_option maxHeartbeats 400000 in
/-- Verified `AbiCallOk` contract for `Chain::new` (`chainNewAtom`). -/
theorem chain_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  have hcode : ctx ⊢ CodeAtomLoaded chainNewAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_start : ctx ⊢ RODataAtomLoaded chainStartInfoAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_hk := hpl.ven_new_hkdf
  have hven_s1 := hpl.ven_new_shim1; have hven_a1 := hpl.ven_new_alloc1
  have hven_s2 := hpl.ven_new_shim2; have hven_a2 := hpl.ven_new_alloc2
  have hven_s3 := hpl.ven_new_shim3; have hven_a3 := hpl.ven_new_alloc3
  have hven_s4 := hpl.ven_new_shim4; have hven_a4 := hpl.ven_new_alloc4
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainNewSpec]
  sym_open_inv as
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsret_bnd, hikm_lt60, hikm_bnd, hphys, hslots⟩
  subst hx0 hx1
  refine reaches_with_rodata chainStartInfoAtom hro_start fun hstart_bnd => ?_
  refine reaches_with_rodata cst32Off0Atom
    (Entails.trans (Carbon.sepConj_elim_left _ _) hro_cst32) fun hcst32_bnd => ?_
  refine reaches_with_rodata cst16Offf0Atom
    (Entails.trans (Carbon.sepConj_elim_left _ _)
      (Entails.trans (Carbon.sepConj_elim_left _ _) hro_f0)) fun hcstf0_bnd => ?_
  rw [chainStartInfoAtom_bytes, cst32Off0Atom_bytes, cst16Offf0Atom_bytes128]
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr chainStartInfoAtom.id) .discarded chainStartInfo ∗
        ptsTo (pl.atomAddr cst32Off0Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr cst16Offf0Atom.id) .discarded
          (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
        CodeAtomLoaded chainNewAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  sym_stack_alloc 224
  let spF := rb0.sp - 224#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 224 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_bnd96 : spF.toNat + 96 ≤ 2 ^ 64 := by omega
  sym_steps to 0x68
  refine reaches_forget_32x3 spF
    (by
      dsimp only [spF]
      rw [show rb0.sp - 224#64 + 32#64 + 32#64 = rb0.sp - 224#64 + 64#64 by bv_omega]
      sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
  have hsalt_len : (List.replicate 32 0#8).length = 32 := rfl
  have hstart_len : chainStartInfo.length = 33 := by decide
  sym_bind_regs rb68
  have hrb68 : rb68 = { rb68 with
      x1 := BitVec.ofNat 64 (List.replicate 32 0#8).length
      x3 := BitVec.ofNat 64 initialKey.length
      x5 := BitVec.ofNat 64 chainStartInfo.length
      x7 := BitVec.ofNat 64 96 } := by
    rw [hsalt_len, hstart_len, ← hx2]; rfl
  conv in regsOwn _ => rw [hrb68]; dsimp only [rb68]
  have hcall_hk := hhkdf physAvail slotsAvail .discarded dqIkm .discarded
    (pl.atomAddr cst32Off0Atom.id) rb0.x1 (pl.atomAddr chainStartInfoAtom.id) spF
    (List.replicate 32 0#8) initialKey chainStartInfo 96
  dsimp only [spF] at hcall_hk ⊢
  sym_call hcall_hk
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) initialKey chainStartInfo 96
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨hgen_split, hgen_01, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
  have hgen_pts3 :
      ptsTo (rb0.sp - 224#64) .full genr8r =
        (ptsTo (rb0.sp - 224#64) .full
            (leBytes128 (word128OfBytesLE genr8r 0) ++ leBytes128 (word128OfBytesLE genr8r 16)) ∗
          ptsTo (rb0.sp - 224#64 + 32#64) .full
            (leBytes128 (word128OfBytesLE genr8r 32) ++ leBytes128 (word128OfBytesLE genr8r 48)) ∗
          ptsTo (rb0.sp - 224#64 + 64#64) .full
            (leBytes128 (word128OfBytesLE genr8r 64) ++ leBytes128 (word128OfBytesLE genr8r 80))) := by
    conv_lhs =>
      rw [hgen_split, ptsTo_append (by simp)]
      arg 2
      rw [ptsTo_append (by simp)]
    simp only [List.length_append, Carbon.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  conv in ptsTo (rb0.sp - 224#64) _ _ =>
    change ptsTo (rb0.sp - 224#64) .full genr8r; rw [hgen_pts3]
  dsimp only [chainNewPhysCost, chainNewSlotsCost] at hphys hslots
  let pa1 := physAvail - mallocPhysCost 72; let sa1 := slotsAvail - mallocSlotsCost 72
  let pa2 := pa1 - mallocPhysCost 32; let sa2 := sa1 - mallocSlotsCost 32
  let pa3 := pa2 - mallocPhysCost 72; let sa3 := sa2 - mallocSlotsCost 72
  let pa4 := pa3 - mallocPhysCost 32; let sa4 := sa3 - mallocSlotsCost 32
  have hreq72_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat = 72 := rfl
  have hreq32_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  sym_steps to 0x78; sym_call hshim; sym_steps to 0x84
  sym_call (halloc physAvail slotsAvail)
  simp (config := { failIfUnchanged := false }) only [hreq72_eq]
  sym_bind_regs rb_pPrevS; let pPrevS := rb_pPrevS.x0
  sym_open_inv as ⟨hpPrevS_ne, _, _, hpPrevS_bnd⟩
  have hcbz1 := beq_false_of_ne hpPrevS_ne
  sym_steps to 0x90; sym_call hshim; sym_steps to 0x9c
  sym_call (halloc pa1 sa1)
  simp (config := { failIfUnchanged := false }) only [hreq32_eq]
  sym_bind_regs rb_pNextS; let pNextS := rb_pNextS.x0
  sym_open_inv as ⟨hpNextS_ne, _, _, hpNextS_bnd⟩
  have hcbz2 := beq_false_of_ne hpNextS_ne
  have hsimd_pNextS : SimdPreserved rb0 rb_pNextS := by by_cs_preserved
  sym_steps to 0xb8
  conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
  have hvd0_pack :
      (ptsTo (rb0.sp - 224#64 + 96#64) .full
          (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))) ∗
        ptsTo (rb0.sp - 224#64 + 112#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) ⊢
      VecDequeChainEpochWithCapOwn m.Block (rb0.sp - 224#64 + 96#64) .full 0 [] := by
    change (ptsTo (rb0.sp - 224#64 + 96#64) .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
        ptsTo (rb0.sp - 224#64 + 112#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) ⊢ _
    rw [show rb0.sp - 224#64 + 112#64 = rb0.sp - 224#64 + 96#64 + 0x10#64 by bv_omega,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
      ptsTo_append (by simp),
      show rb0.sp - 224#64 + 96#64 + 0x10#64 + BitVec.ofNat 64 (leBytes64 0#64).length =
        rb0.sp - 224#64 + 96#64 + 24#64 by simp]
    have hsp96_bnd : (rb0.sp - 224#64 + 96#64).toNat + 0x20 ≤ 2 ^ 64 := by bv_omega
    unfold VecDequeChainEpochWithCapOwn
    apply Entails.trans _ (sepExists_intro _ 0); apply Entails.trans _ (sepExists_intro _ 8#64)
    refine Entails.trans ?_
      (pure_sepConj_intro_left ⟨hsp96_bnd, by simp, by decide, fun _ => rfl, by omega, by decide,
        by decide, by decide⟩ Entails.rfl)
    simp only [List.length_nil, ite_true, Carbon.sepConj_emp]; sep_perm
  sep_rw [hvd0_pack]
  have horr_tr32 : ∀ w : BitVec 64,
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 w))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 w) := by
    intro w
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]
    apply BitVec.eq_of_getElem_eq; intro i hi
    by_cases hi32 : i < 32 <;> simp [BitVec.zeroExtend, BitVec.truncate, hi32]
  suffices hafter_b8 : ∀ (r_c4 : Carbon.MachineRegs),
      r_c4.sp = rb0.sp - 224#64 → r_c4.x29 = rb0.sp - 224#64 + 128#64 →
      r_c4.x19 = BitVec.zeroExtend 64 (rb0.x5.truncate 32) →
      r_c4.x20 = BitVec.zeroExtend 64 dir.toI32 →
      r_c4.x21 = BitVec.zeroExtend 64 (rb0.x4.truncate 32) →
      r_c4.x22 = rb0.x0 → r_c4.x23 = pPrevS → r_c4.x24 = pNextS →
      r_c4.x27 = rb0.sp - 224#64 + 64#64 → r_c4.x28 = rb0.sp - 224#64 + 32#64 →
      SimdPreserved rb0 r_c4 →
      Reaches onExit (pl.atomAddr chainNewAtom.id + 0xc4#64)
        (ChainNewRoCtx ctx pl ∗ regsOwn r_c4 ∗
          Carbon.StackBelow (rb0.sp - 224#64)
            (368 + hkdfStackNeed + allocStackNeed + reallocStackNeed - 224) ∗
          ChainNewStack224 m.Block rb0 genr8r ∗
          ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
          ptsTo pNextS .full (Chain.cedForDirection genr8r dir).next ∗ m.Block pNextS 32 ∗
          ptsToUninit rb0.x0 0x58 ∗ ptsTo rb0.x1 dqIkm initialKey ∗ m.Heap pa2 sa2)
        (fun pc' => ChainNewPost F m.Heap m.Block dqIkm initialKey dir params
          physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed rb0 pc') by
    cases dir <;> (
      sym_steps to 0xbc
      first
      | (conv in regsOwn _ =>
           rw [hx3,
             show BitVec.zeroExtend 64 (BitVec.truncate 32
               (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                 BitVec.zeroExtend 64 Direction.a2b.toI32)) = 0#64 from rfl,
             show (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                 BitVec.zeroExtend 64 Direction.a2b.toI32)).getLsbD 0 = true then
               rb0.sp - 224#64 + 64#64 else rb0.sp - 224#64 + 32#64) =
               rb0.sp - 224#64 + 32#64 from rfl]
         sym_steps to 0xc4; conv in ptsTo pNextS _ _ => rw [hgen_23])
      | (conv in regsOwn _ =>
           rw [hx3,
             show BitVec.zeroExtend 64 (BitVec.truncate 32
               (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                 BitVec.zeroExtend 64 Direction.b2a.toI32)) = 1#64 from rfl,
             show (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                 BitVec.zeroExtend 64 Direction.b2a.toI32)).getLsbD 0 = true then
               rb0.sp - 224#64 + 64#64 else rb0.sp - 224#64 + 32#64) =
               rb0.sp - 224#64 + 64#64 from rfl]
         sym_steps to 0xc4; conv in ptsTo pNextS _ _ => rw [hgen_45])
      sym_bind_regs r_c4
      refine Reaches.mono_pre ?_
        (hafter_b8 r_c4 rfl rfl (horr_tr32 rb0.x5) rfl (horr_tr32 rb0.x4) rfl rfl rfl rfl rfl
          (simdPreserved_trans hsimd_pNextS (by by_cs_preserved)))
      dsimp only [ChainNewRoCtx, ChainNewStack224]; sep_perm)
  intro r_c4 hsp_c4 hx29_c4 hx19_c4 hx20_c4 hx21_c4 hx22_c4 hx23_c4 hx24_c4 hx27_c4 hx28_c4 hsimd_c4
  dsimp only [ChainNewRoCtx, ChainNewStack224, ChainNewPost]
  let r_c4' : Carbon.MachineRegs := { r_c4 with
      sp := rb0.sp - 224#64, x29 := rb0.sp - 224#64 + 128#64,
      x19 := BitVec.zeroExtend 64 (rb0.x5.truncate 32), x20 := BitVec.zeroExtend 64 dir.toI32,
      x21 := BitVec.zeroExtend 64 (rb0.x4.truncate 32), x22 := rb0.x0,
      x23 := pPrevS, x24 := pNextS, x27 := rb0.sp - 224#64 + 64#64, x28 := rb0.sp - 224#64 + 32#64 }
  have hrb_c4 : r_c4 = r_c4' := by
    cases r_c4; dsimp only [r_c4'] at *
    simp only [hsp_c4, hx29_c4, hx19_c4, hx20_c4, hx21_c4, hx22_c4, hx23_c4, hx24_c4, hx27_c4, hx28_c4]
  conv in regsOwn r_c4 => rw [hrb_c4]
  sym_call hshim; sym_steps to 0xd0
  sym_call (halloc pa2 sa2)
  simp (config := { failIfUnchanged := false }) only [hreq72_eq]
  sym_bind_regs rb_pPrevR; let pPrevR := rb_pPrevR.x0
  sym_open_inv as ⟨hpPrevR_ne, _, _, hpPrevR_bnd⟩
  have hcbz3 := beq_false_of_ne hpPrevR_ne
  have hsimd_pPrevR : SimdPreserved rb0 rb_pPrevR :=
    simdPreserved_trans hsimd_c4 (by by_cs_preserved)
  sym_steps to 0xdc; sym_call hshim; sym_steps to 0xe8
  sym_call (halloc pa3 sa3)
  simp (config := { failIfUnchanged := false }) only [hreq32_eq]
  sym_bind_regs rb_pNextR; let pNextR := rb_pNextR.x0
  sym_open_inv as ⟨hpNextR_ne, _, _, hpNextR_bnd⟩
  have hcbz4 := beq_false_of_ne hpNextR_ne
  have hsimd_pNextR : SimdPreserved rb0 rb_pNextR :=
    simdPreserved_trans hsimd_pPrevR (by by_cs_preserved)
  cases dir <;> (
    first
    | (have hbit0 : (BitVec.truncate 32 0#64).getLsbD 0 = false := rfl
       conv in regsOwn _ => dsimp only [rb_pNextR]; rw [show BitVec.zeroExtend 64 Direction.a2b.toI32 = 0#64 from rfl]
       sym_steps to 0xfc; sym_steps to 0x108; conv in ptsTo pNextR _ _ => rw [hgen_45])
    | (have hbit1' : (BitVec.truncate 32 1#64).getLsbD 0 = true := rfl
       conv in regsOwn _ => dsimp only [rb_pNextR]; rw [show BitVec.zeroExtend 64 Direction.b2a.toI32 = 1#64 from rfl]
       sym_steps to 0xfc; sym_steps to 0x108; conv in ptsTo pNextR _ _ => rw [hgen_23])
    sym_bind_regs r_108
    refine Reaches.mono_pre ?_
      (chainNew_after_108 F m dqIkm initialKey _ params physAvail slotsAvail
        hkdfStackNeed allocStackNeed reallocStackNeed rb0 r_108 pPrevS pNextS pPrevR pNextR
        hpl hctx hcode hshim halloc hrealloc hmemcpy hmemmove
        hsp0 hsp_bound hsret_bnd hx4 hx5
        (by dsimp only [chainNewPhysCost]; omega) (by dsimp only [chainNewSlotsCost]; omega)
        hpPrevS_ne hpPrevS_bnd hpNextS_ne hpNextS_bnd hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd
        rfl (by dsimp only [r_108]; bv_omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdPreserved_trans hsimd_pNextR (by by_cs_preserved)))
    dsimp only [ChainNewRoCtx, ChainNewStack224]; sep_perm)

end ChainNewProof

end LibsignalBinary.Proofs.Spqr.ChainNewCore
