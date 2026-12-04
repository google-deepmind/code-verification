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
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.CarbonHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `Chain::add_epoch` (`LibsignalBinary.Proofs.Spqr.ChainAddEpoch`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_add_epoch_sym_ok` for
`spqrChainAddEpochSym` (`Chain::add_epoch(&mut self @ x0, epochSecret @ x1)`), connected
directly to `CryptoVerification.LibsignalSpqrV1.Chain.addEpoch` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainAddEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn ptsTo_nil ptsTo_append sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym
  rustReallocSym rdlReallocGrowSpec
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction EpochSecret ChainEpochDirection ChainEpoch Chain
  chainAddEpochInfo spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainAddEpochSym SpqrByteVecOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainAddEpochAtom hkdfToSliceAtom chainAddEpochInfoAtom cst16Offf0Atom cst16Off110Atom
  SpqrChainPlacement SpqrChainCodeCtx
  chainAddEpochInfoAtom_bytes cst16Offf0Atom_bytes128 spqrHkdfWith_length
  hkdfToSliceCallSpec EpochSecretOwn VecDequeChainEpochWithCapOwn
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_join_ptsTo reaches_split_ptsTo
  vecDequeGrowPhysCost vecDequeGrowSlotsCost vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (reaches_with_rodata)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (
  SimdPreserved split_bytes96_as_u128x6 pack_new_chainEpochOwn
)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  chainAddEpochPhysCost chainAddEpochSlotsCost chainAddEpochSpec
  cmn1_false_of_ne_max VecTail spqrByteVec_body_eq reaches_forget_es32
  ofNat64_add csel_slotIdx_madd pack_vecDequeWithCap pack_chain_after_addEpoch
  vecDeque_reserve_back_slot
)
open LibsignalBinary.Proofs.Common.CarbonHoareBase (stackBelow_dup_bound)

section ChainAddEpochProof
attribute [local irreducible] spqrHkdfWith

private abbrev exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
      Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

private abbrev AddEpochRoCtx (ctx : SepProp) (pl : LinkPlacement) : SepProp :=
  (ctx ∗ ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo) ∗
    ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
      (leBytes128 0x0000000000000048_0000000000000020#128)

private abbrev AddEpochStack192 (rb0 : Carbon.MachineRegs) (genr8r : List (BitVec 8)) : SepProp :=
  ptsTo (rb0.sp - 192#64) .full (genr8r.take 32) ∗
  ptsTo (rb0.sp - 192#64 + 32#64) .full
    (leBytes128 (word128OfBytesLE genr8r 32) ++ leBytes128 (word128OfBytesLE genr8r 48)) ∗
  ptsTo (rb0.sp - 192#64 + 64#64) .full
    (leBytes128 (word128OfBytesLE genr8r 64) ++ leBytes128 (word128OfBytesLE genr8r 80)) ∗
  ptsTo (rb0.sp - 192#64 + 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 192#64 + 112#64) .full (leBytes64 rb0.x27) ∗
  ptsToUninit (rb0.sp - 192#64 + 120#64) 8 ∗
  ptsTo (rb0.sp - 192#64 + 128#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 192#64 + 144#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 192#64 + 160#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 192#64 + 176#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private abbrev AddEpochCommonTail (block : BitVec 64 → Nat → SepProp) (rb0 : Carbon.MachineRegs)
    (ch : Chain) (es : EpochSecret) (padChain : List (BitVec 8)) (capES : Nat)
    (ptrES pRoot : BitVec 64) (genr8r : List (BitVec 8)) : SepProp :=
  ptsToU64 (rb0.x0 + 0x38#64) .full es.epoch ∗
  ptsToU64 (rb0.x0 + 0x40#64) .full ch.sendEpoch ∗
  ptsToU32 (rb0.x0 + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (rb0.x0 + 0x4c#64) .full ch.params.maxOooKeys ∗
  ptsToU32 (rb0.x0 + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (rb0.x0 + 0x54#64) .full padChain ∗
  ptsTo pRoot .full (genr8r.take 32) ∗ block pRoot 32 ∗
  ptsToU64 rb0.x1 .full (BitVec.ofNat 64 capES) ∗
  ptsTo (rb0.x1 + 8#64) .full (leBytes64 ptrES ++ leBytes64 (BitVec.ofNat 64 es.secret.length)) ∗
  ptsToU64 (rb0.x1 + 0x18#64) .full es.epoch ∗
  ptsTo ptrES .full es.secret ∗ VecTail block capES ptrES es.secret.length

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

private theorem reaches_stackBelow_bound_3rd {onExit : ProcessOutcome → Prop}
    {pc sp : BitVec 64} {cap : Nat} {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : cap ≤ sp.toNat → Reaches onExit pc (A ∗ B ∗ Carbon.StackBelow sp cap ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ Carbon.StackBelow sp cap ∗ rest) post := by
  refine Reaches.mono_pre
    (Carbon.sepConj_mono_right A (Carbon.sepConj_mono_right B
      (Carbon.sepConj_mono_left rest (stackBelow_dup_bound sp cap)))) ?_
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ (⌜cap ≤ sp.toNat⌝ ∗ Carbon.StackBelow sp cap) ∗ rest) ⊢
    ⌜cap ≤ sp.toNat⌝ ∗ (A ∗ B ∗ Carbon.StackBelow sp cap ∗ rest)) (Reaches.pure_left hk)

set_option maxHeartbeats 400000 in
private theorem addEpoch_after_15c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (rb0 : Carbon.MachineRegs) (padChain : List (BitVec 8)) (capES : Nat)
    (ptrES pRoot pPrevS pNextS pPrevR pNextR : BitVec 64)
    (hpl : SpqrChainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded chainAddEpochAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed ≤ rb0.sp.toNat)
    (hself_bnd : rb0.x0.toNat + 0x58 ≤ 2 ^ 64) (hpadChain : padChain.length = 4)
    (hnr_hdr_bnd : (rb0.x0 + 0x20#64).toNat + 24 ≤ 2 ^ 64)
    (_hes_bnd : rb0.x1.toNat + 0x20 ≤ 2 ^ 64)
    (hes_le_cap : es.secret.length ≤ capES) (hcapES_lt63 : capES < 2 ^ 63)
    (_hptrES_ne : ptrES ≠ 0#64) (hptrES_bnd : ptrES.toNat + capES ≤ 2 ^ 64)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
    (hadd_ok : ch.addEpoch (spqrHkdfWith F) es =
      .ok { ch with
            currentEpoch := es.epoch
            nextRoot := (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96).take 32
            links := ch.links ++
              [{ send := Chain.cedForDirection
                   (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir
                 recv := Chain.cedForDirection
                   (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir.switch }] })
    (cap1 : Nat) (r_15c : Carbon.MachineRegs) (hlen_lt_cap1 : ch.links.length < cap1)
    (hsp_15c : r_15c.sp = rb0.sp - 192#64) (hx29_15c : r_15c.x29 = rb0.sp - 192#64 + 96#64)
    (hx0_15c : r_15c.x0 = pNextR) (hx8_15c : r_15c.x8 = BitVec.ofNat 64 ch.links.length)
    (hx9_15c : r_15c.x9 = BitVec.ofNat 64 cap1) (hx19_15c : r_15c.x19 = rb0.x1)
    (hx20_15c : r_15c.x20 = ptrES) (hx21_15c : r_15c.x21 = rb0.x0)
    (hx22_15c : r_15c.x22 = pPrevS) (hx23_15c : r_15c.x23 = pNextS)
    (hx24_15c : r_15c.x24 = pPrevR) (hx28_15c : r_15c.x28 = rb0.x28)
    (hsimd_15c : SimdPreserved rb0 r_15c) :
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let paFinal := physAvail - chainAddEpochPhysCost ch.links.length
    let saFinal := slotsAvail - chainAddEpochSlotsCost ch.links.length
    Reaches onExit (pl.atomAddr chainAddEpochAtom.id + 0x15c#64)
      (AddEpochRoCtx ctx pl ∗ regsOwn r_15c ∗
        Carbon.StackBelow (rb0.sp - 192#64)
          (256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed - 192) ∗
        AddEpochStack192 rb0 genr8r ∗
        VecDequeChainEpochWithCapOwn m.Block rb0.x0 .full cap1 ch.links ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 32#64 ++ leBytes64 pRoot) ∗
        ptsTo (rb0.x0 + 0x30#64) .full (leBytes64 32#64) ∗
        AddEpochCommonTail m.Block rb0 ch es padChain capES ptrES pRoot genr8r ∗
        ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
        ptsTo pNextS .full (Chain.cedForDirection genr8r ch.dir).next ∗ m.Block pNextS 32 ∗
        ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
        ptsTo pNextR .full (Chain.cedForDirection genr8r ch.dir.switch).next ∗ m.Block pNextR 32 ∗
        m.Heap paFinal saFinal)
      (exactAbiPost rb0
        (chainAddEpochSpec F m.Heap m.Block rb0.x0 rb0.x1 ch es
          physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed)) := by
  intro genr8r paFinal saFinal
  have hven_d2 := hpl.ven_add_dealloc2
  dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
  refine Reaches.mono_pre
    (sepConj_mono_left _ (Carbon.sepConj_mono_left _ (Carbon.sepConj_elim_left _ _))) ?_
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
        (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
      CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  have hrb_15c : r_15c = { r_15c with
      sp := rb0.sp - 192#64, x29 := rb0.sp - 192#64 + 96#64,
      x0 := pNextR, x8 := BitVec.ofNat 64 ch.links.length, x9 := BitVec.ofNat 64 cap1,
      x19 := rb0.x1, x20 := ptrES, x21 := rb0.x0,
      x22 := pPrevS, x23 := pNextS, x24 := pPrevR, x28 := rb0.x28 } := by
    cases r_15c; dsimp only at *
    simp only [hsp_15c, hx29_15c, hx0_15c, hx8_15c, hx9_15c, hx19_15c, hx20_15c,
      hx21_15c, hx22_15c, hx23_15c, hx24_15c, hx28_15c]
  conv in regsOwn r_15c => rw [hrb_15c]
  sym_open_inv [VecDequeChainEpochWithCapOwn] as
    ⟨head, bufPtr, hvd_bnd, _, hcap1_lt63, _, hhd_lt_fn, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hhd_lt : head < cap1 := hhd_lt_fn (by omega)
  let newLink : ChainEpoch :=
    { send := Chain.cedForDirection genr8r ch.dir
      recv := Chain.cedForDirection genr8r ch.dir.switch }
  obtain ⟨Rvd, hvd_extract, hvd_repack⟩ := vecDeque_reserve_back_slot m.Block
    rb0.x0 bufPtr cap1 head ch.links newLink
    hvd_bnd hlen_lt_cap1 hcap1_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd
  sep_rw [hvd_extract]
  let slotIdx :=
    if head + ch.links.length < cap1 then head + ch.links.length else head + ch.links.length - cap1
  let slotPtr := bufPtr + BitVec.ofNat 64 (slotIdx * 112)
  obtain ⟨hslotIdx_lt, hcsel_madd⟩ :=
    csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hlen_lt_cap1 hcap1_lt63
  have hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := slotIdx * 112) (n2 := 112) (by omega)
  refine reaches_join_ptsTo (rb0.x0 + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head)) (by simp)
    (by
      rw [show rb0.x0 + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = rb0.x0 + 0x10#64 from
        addr_add_nat_add rb0.x0 8 8]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x18c
  have hlen1_bv : BitVec.ofNat 64 ch.links.length + 1#64 = BitVec.ofNat 64 (ch.links.length + 1) :=
    ofNat64_add (by omega)
  have hcsel_madd_ite :
      bufPtr +
        ((BitVec.ofNat 64 head + BitVec.ofNat 64 ch.links.length) -
          (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 ch.links.length <
              BitVec.ofNat 64 cap1) = true then 0#64 else BitVec.ofNat 64 cap1)) * 112#64 =
        slotPtr := by
    dsimp only [slotPtr, slotIdx]
    cases hdec : decide (BitVec.ofNat 64 head + BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 cap1)
    · have h0 := hcsel_madd; rw [hdec] at h0
      simpa only [Bool.cond_false, Bool.false_eq_true, ite_false] using h0
    · have h1 := hcsel_madd; rw [hdec] at h1
      simpa only [Bool.cond_true, ite_true] using h1
  generalize hsl : slotPtr = slPtr
  have hsl_bnd : slPtr.toNat + 0x70 ≤ 2 ^ 64 := hsl ▸ hslot_bnd
  conv in ptsToUninit (bufPtr + _) 112 => change ptsToUninit slotPtr 112; rw [hsl]
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [
      show BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = 112#64 from rfl, hcsel_madd_ite, hsl]
  conv in ptsToU64 (rb0.x0 + 0x18#64) _ _ => rw [hlen1_bv]
  sym_steps to 0x1b0
  conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
  subst hsl
  refine Reaches.mono_pre
    (show _ ⊢ _ ∗ ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
      (leBytes128 0x0000000000000048_0000000000000020#128) by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (Carbon.sepConj_elim_left _ _) ?_
  have hsplit3 :
      (ptsTo (rb0.x0 + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 head)) ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 32#64 ++ leBytes64 pRoot) ∗
        ptsTo (rb0.x1 + 8#64) .full (leBytes64 ptrES ++ leBytes64 (BitVec.ofNat 64 es.secret.length))) =
      (ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (rb0.x0 + 0x20#64) .full 32#64 ∗
        ptsToU64 (rb0.x0 + 0x28#64) .full pRoot ∗
        ptsToU64 (rb0.x1 + 8#64) .full ptrES ∗
        ptsToU64 (rb0.x1 + 0x10#64) .full (BitVec.ofNat 64 es.secret.length)) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc]; sep_perm
  refine Reaches.mono_pre (by sep_rw [hsplit3]; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (slotPtr + 0x34#64) 4
    (by dsimp only [slotPtr]; sep_frame; exact Entails.rfl) fun padS hpadS => ?_
  refine reaches_materialize_uninit (slotPtr + 0x6c#64) 4
    (by dsimp only [slotPtr]; sep_frame; exact Entails.rfl) fun padR hpadR => ?_
  have hep_new := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
    genr8r padS padR ch.dir hslot_bnd hgen_len hpadS hpadR
    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
  sep_rw [hep_new]; sep_rw [hvd_repack]
  have hroot_len : (genr8r.take 32).length = 32 := by simp [hgen_len]
  have hpack_chain := pack_chain_after_addEpoch m.Block rb0.x0 pRoot ch es.epoch
    (genr8r.take 32) (ch.links ++ [newLink]) padChain
    hself_bnd hpadChain hnr_hdr_bnd hroot_len hpRoot_ne hpRoot_bnd
  sep_rw [hpack_chain]
  refine reaches_forget_32x3 (rb0.sp - 192#64) (by sep_frame; exact Entails.rfl)
    hroot_len (by simp) (by simp) ?_
  refine reaches_forget_es32 rb0.x1 (BitVec.ofNat 64 capES) ptrES
    (BitVec.ofNat 64 es.secret.length) es.epoch (by sep_frame; exact Entails.rfl) ?_
  have hsimd_cs : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := r_15c.simd } := hsimd_15c
  by_cases hcES : capES = 0
  · subst hcES
    have hes_nil : es.secret = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [VecTail, ite_true]
    conv in ptsTo ptrES .full es.secret => rw [hes_nil, ptsTo_nil]
    sym_steps to 0x1f8; sym_stack_free
    unfold exactAbiPost; dsimp only [chainAddEpochSpec]; rw [hadd_ok]; sym_ret
  · have hcbz_es : (BitVec.ofNat 64 capES == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hcES ((ofNat64_eq_zero_iff (by clear h; omega)).mp h)
    simp only [VecTail, hcES, ite_false]
    refine reaches_forget_ptsTo ptrES es.secret.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit ptrES es.secret.length (capES - es.secret.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show es.secret.length + (capES - es.secret.length) = capES by omega]
    sym_steps to 0x1d8; sym_stack_free
    unfold exactAbiPost; dsimp only [chainAddEpochSpec]; rw [hadd_ok]
    sym_call (dealloc_no_refund_ok m ptrES capES paFinal saFinal freeStackNeed hdealloc)

set_option maxHeartbeats 400000 in
private theorem addEpoch_after_110 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState) (m : MallocngIface onExit pl)
    (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (rb0 r_110 : Carbon.MachineRegs) (padChain : List (BitVec 8))
    (capES : Nat) (ptrES pRoot pPrevS pNextS : BitVec 64)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainAddEpochAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed ≤ rb0.sp.toNat)
    (hstk_pad : 80 ≤ hkdfStackNeed + freeStackNeed)
    (hself_bnd : rb0.x0.toNat + 0x58 ≤ 2 ^ 64) (hpadChain : padChain.length = 4)
    (hnr_hdr_bnd : (rb0.x0 + 0x20#64).toNat + 24 ≤ 2 ^ 64) (hes_bnd : rb0.x1.toNat + 0x20 ≤ 2 ^ 64)
    (hes_le_cap : es.secret.length ≤ capES) (hcapES_lt63 : capES < 2 ^ 63)
    (hptrES_ne : ptrES ≠ 0#64) (hptrES_bnd : ptrES.toNat + capES ≤ 2 ^ 64)
    (hpRoot_ne : pRoot ≠ 0#64) (hpRoot_bnd : pRoot.toNat + 32 ≤ 2 ^ 64)
    (hpPrevS_ne : pPrevS ≠ 0#64) (hpPrevS_bnd : pPrevS.toNat + 72 ≤ 2 ^ 64)
    (hpNextS_ne : pNextS ≠ 0#64) (hpNextS_bnd : pNextS.toNat + 32 ≤ 2 ^ 64)
    (hmax_grow : 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ)
    (hphys : chainAddEpochPhysCost ch.links.length ≤ physAvail)
    (hslots : chainAddEpochSlotsCost ch.links.length ≤ slotsAvail)
    (hadd_ok : ch.addEpoch (spqrHkdfWith F) es = .ok
      { ch with
          currentEpoch := es.epoch
          nextRoot := (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96).take 32
          links := ch.links ++
            [{ send := Chain.cedForDirection
                 (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir
               recv := Chain.cedForDirection
                 (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir.switch }] })
    (hsp_110 : r_110.sp = rb0.sp - 192#64) (hx29_110 : r_110.x29 = rb0.sp - 192#64 + 96#64)
    (hx19_110 : r_110.x19 = rb0.x1) (hx20_110 : r_110.x20 = ptrES) (hx21_110 : r_110.x21 = rb0.x0)
    (hx22_110 : r_110.x22 = pPrevS) (hx23_110 : r_110.x23 = pNextS)
    (hx25_110 : r_110.x25 = BitVec.zeroExtend 64 ch.dir.toI32)
    (hx26_110 : r_110.x26 = rb0.sp - 192#64 + 64#64) (hx27_110 : r_110.x27 = rb0.sp - 192#64 + 32#64)
    (hx28_110 : r_110.x28 = rb0.x28) (hsimd_110 : SimdPreserved rb0 r_110) :
    let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
    let pa3 := physAvail - mallocPhysCost 32 - mallocPhysCost 72 - mallocPhysCost 32
    let sa3 := slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 72 - mallocSlotsCost 32
    Reaches onExit (pl.atomAddr chainAddEpochAtom.id + 0x110#64)
      (AddEpochRoCtx ctx pl ∗ regsOwn r_110 ∗
        Carbon.StackBelow (rb0.sp - 192#64)
          (256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed - 192) ∗
        AddEpochStack192 rb0 genr8r ∗
        VecDequeChainEpochOwn m.Block rb0.x0 .full ch.links ∗
        ptsTo (rb0.x0 + 0x20#64) .full (leBytes64 32#64 ++ leBytes64 pRoot) ∗
        ptsTo (rb0.x0 + 0x30#64) .full (leBytes64 32#64) ∗
        AddEpochCommonTail m.Block rb0 ch es padChain capES ptrES pRoot genr8r ∗
        ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
        ptsTo pNextS .full (Chain.cedForDirection genr8r ch.dir).next ∗ m.Block pNextS 32 ∗
        m.Heap pa3 sa3)
      (exactAbiPost rb0
        (chainAddEpochSpec F m.Heap m.Block rb0.x0 rb0.x1 ch es
          physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed)) := by
  intro genr8r pa3 sa3
  dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
  have hcs28_110 :
      Carbon.CalleeSavedPreserved rb0 { rb0 with x28 := r_110.x28, simd := r_110.simd } :=
    { hsimd_110 with x28_eq := hx28_110 }
  have hven_sh4 := hpl.ven_add_shim4; have hven_al4 := hpl.ven_add_alloc4
  have hven_sh5 := hpl.ven_add_shim5; have hven_al5 := hpl.ven_add_alloc5
  have hven_grow := hpl.ven_add_grow
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
        ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
          (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
        CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨_, _, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
  have hreq32_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  have hreq72_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat = 72 := rfl
  have hal1_le16 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have hal1_le32 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hal1_le72 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat := by decide
  have hreq32_pos : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hreq72_pos : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat := by decide
  have hreq32_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by
    dsimp [MAX_MALLOC_REQ]; decide
  have hreq72_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat ≤ MAX_MALLOC_REQ := by
    dsimp [MAX_MALLOC_REQ]; decide
  have hbne10 : (BitVec.truncate 32 1#64 != BitVec.truncate 32 0#64) = true := rfl
  have hbeq10 : (BitVec.truncate 32 1#64 == BitVec.truncate 32 0#64) = false := rfl
  let pa4 := pa3 - mallocPhysCost 72; let sa4 := sa3 - mallocSlotsCost 72
  let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
  have hpa3 : mallocPhysCost 72 ≤ pa3 := by dsimp only [pa3, chainAddEpochPhysCost] at *; omega
  have hsa3 : mallocSlotsCost 72 ≤ sa3 := by dsimp only [sa3, chainAddEpochSlotsCost] at *; omega
  have hpa4 : mallocPhysCost 32 ≤ pa4 := by dsimp only [pa4, pa3, chainAddEpochPhysCost] at *; omega
  have hsa4 : mallocSlotsCost 32 ≤ sa4 := by dsimp only [sa4, sa3, chainAddEpochSlotsCost] at *; omega
  have hpa5 : vecDequeGrowPhysCost ch.links.length ≤ pa5 := by
    dsimp only [pa5, pa4, pa3, chainAddEpochPhysCost] at *; omega
  have hsa5 : vecDequeGrowSlotsCost ch.links.length ≤ sa5 := by
    dsimp only [sa5, sa4, sa3, chainAddEpochSlotsCost] at *; omega
  have hrb_110 : r_110 = { r_110 with
      sp := rb0.sp - 192#64, x29 := rb0.sp - 192#64 + 96#64,
      x19 := rb0.x1, x20 := ptrES, x21 := rb0.x0, x22 := pPrevS, x23 := pNextS,
      x25 := BitVec.zeroExtend 64 ch.dir.toI32,
      x26 := rb0.sp - 192#64 + 64#64, x27 := rb0.sp - 192#64 + 32#64, x28 := rb0.x28 } := by
    cases r_110; dsimp only at *
    simp only [hsp_110, hx29_110, hx19_110, hx20_110, hx21_110, hx22_110, hx23_110,
      hx25_110, hx26_110, hx27_110, hx28_110]
  conv in regsOwn r_110 => rw [hrb_110]
  sym_call hshim; sym_steps to 0x11c; sym_call (halloc pa3 sa3)
  simp (config := { failIfUnchanged := false }) only [hreq72_eq]
  sym_bind_regs rb_pPrevR; let pPrevR := rb_pPrevR.x0
  sym_open_inv as ⟨hpPrevR_ne, _, _, hpPrevR_bnd⟩
  have hcbz_pr := _root_.beq_false_of_ne hpPrevR_ne
  sym_steps to 0x128; sym_call hshim; sym_steps to 0x134; sym_call (halloc pa4 sa4)
  simp (config := { failIfUnchanged := false }) only [hreq32_eq]
  sym_bind_regs rb_pNextR; let pNextR := rb_pNextR.x0
  sym_open_inv as ⟨hpNextR_ne, _, _, hpNextR_bnd⟩
  have hcbz_nr2 := _root_.beq_false_of_ne hpNextR_ne
  rw [vecDequeChainEpochOwn_eq_exists_cap]
  sym_open_inv as ⟨cap0⟩
  let paFinal := physAvail - chainAddEpochPhysCost ch.links.length
  let saFinal := slotsAvail - chainAddEpochSlotsCost ch.links.length
  sym_open_inv [VecDequeChainEpochWithCapOwn] as
    ⟨vdHead0, vdBuf0, hvd0_bnd, hlen_le_cap0, hcap0_lt63, hhd0_z, hhd0_lt,
     hvdBuf0_ne, hvdBuf0_al, hvdBuf0_bnd⟩
  have hpack_vd0 := pack_vecDequeWithCap m.Block rb0.x0 vdBuf0 cap0 vdHead0 ch.links
    hvd0_bnd hlen_le_cap0 hcap0_lt63 hhd0_z hhd0_lt hvdBuf0_ne hvdBuf0_al hvdBuf0_bnd
  have hafter := addEpoch_after_15c F m ch es physAvail slotsAvail hkdfStackNeed allocStackNeed
    reallocStackNeed freeStackNeed rb0 padChain capES ptrES pRoot pPrevS pNextS pPrevR pNextR
    hpl hcode hdealloc hsp0 hsp_bound hself_bnd hpadChain hnr_hdr_bnd hes_bnd hes_le_cap
    hcapES_lt63 hptrES_ne hptrES_bnd hpRoot_ne hpRoot_bnd hpPrevS_ne hpPrevS_bnd hpNextS_ne
    hpNextS_bnd hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd hadd_ok
  by_cases hfull : ch.links.length = cap0
  · subst hfull
    have hgrow_call := vec_deque_chain_epoch_grow_sym_ok m rb0.x0 ch.links.length ch.links
      pa5 sa5 allocStackNeed reallocStackNeed hpl hctx hshim halloc hrealloc hmemcpy hmemmove
    have hpa_eq : pa5 - vecDequeGrowPhysCost ch.links.length = paFinal := by
      dsimp only [pa5, pa4, pa3, paFinal, chainAddEpochPhysCost]; omega
    have hsa_eq : sa5 - vecDequeGrowSlotsCost ch.links.length = saFinal := by
      dsimp only [sa5, sa4, sa3, saFinal, chainAddEpochSlotsCost]; omega
    have hnewCap_gt : ch.links.length < rawVecGrowOneCap ch.links.length := by
      unfold rawVecGrowOneCap; simp only [Nat.max_def]; split <;> omega
    cases hdir : ch.dir <;> (
      conv in regsOwn _ => dsimp only [rb_pNextR]; rw [hdir]; dsimp only [Direction.toI32]
      sym_steps to 0x204
      first | (conv in ptsTo pNextR _ _ => rw [hgen_45]) | (conv in ptsTo pNextR _ _ => rw [hgen_23])
      sep_rw [hpack_vd0]
      sym_call hgrow_call
      sym_open_inv [VecDequeChainEpochWithCapOwn] as
        ⟨vdH1, vdB1, hvd1_b, hle1, hc1_lt63, hhd1_z, hhd1_lt, hvdB1_ne, hvdB1_al, hvdB1_b⟩
      sym_steps to 0x15c
      have hpack_vd1 := pack_vecDequeWithCap m.Block rb0.x0 vdB1
        (rawVecGrowOneCap ch.links.length) vdH1 ch.links
        hvd1_b hle1 hc1_lt63 hhd1_z hhd1_lt hvdB1_ne hvdB1_al hvdB1_b
      sep_rw [hpack_vd1]; rw [hpa_eq, hsa_eq]; sym_bind_regs r_15c
      refine Reaches.mono_pre ?_
        (hafter (rawVecGrowOneCap ch.links.length) r_15c hnewCap_gt
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by have hcs28 : Carbon.CalleeSavedPreserved rb0
                { rb0 with x28 := r_15c.x28, simd := r_15c.simd } := by by_cs_preserved
              exact hcs28.x28_eq.symm)
          (by by_cs_preserved))
      dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
      rw [hdir]; dsimp only [Direction.switch, Chain.cedForDirection, ChainEpochDirection.new]
      sep_perm)
  · have hlt_cap0 : ch.links.length < cap0 := Nat.lt_of_le_of_ne hlen_le_cap0 hfull
    have hbeq_cap0 : (BitVec.ofNat 64 ch.links.length == BitVec.ofNat 64 cap0) = false := by
      rw [Bool.eq_false_iff]; intro heq
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq); clear heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      omega
    have hhp_weak : m.Heap pa5 sa5 ⊢ m.Heap paFinal saFinal :=
      m.Heap_mono
        (by dsimp only [pa5, pa4, pa3, paFinal, chainAddEpochPhysCost]; omega)
        (by dsimp only [sa5, sa4, sa3, saFinal, chainAddEpochSlotsCost]; omega)
    cases hdir : ch.dir <;> (
      conv in regsOwn _ => dsimp only [rb_pNextR]; rw [hdir]; dsimp only [Direction.toI32]
      sym_steps to 0x15c
      first | (conv in ptsTo pNextR _ _ => rw [hgen_45]) | (conv in ptsTo pNextR _ _ => rw [hgen_23])
      sep_rw [hpack_vd0]; sep_rw [hhp_weak]; sym_bind_regs r_15c
      refine Reaches.mono_pre ?_
        (hafter cap0 r_15c hlt_cap0
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by have hcs28 : Carbon.CalleeSavedPreserved rb0
                { rb0 with x28 := r_15c.x28, simd := r_15c.simd } := by by_cs_preserved
              exact hcs28.x28_eq.symm)
          (by by_cs_preserved))
      dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
      rw [hdir]; dsimp only [Direction.switch, Chain.cedForDirection, ChainEpochDirection.new]
      sep_perm)

set_option maxHeartbeats 1200000 in
/-- Verified `AbiCallOk` contract for `spqrChainAddEpochSym` (`Chain::add_epoch`). -/
theorem chain_add_epoch_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (selfPtr esPtr : BitVec 64) (ch : Chain) (es : EpochSecret)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hhkdf : ∀ (pa sa : Nat) (dqSalt dqIkm dqInfo : Dfrac)
      (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
      (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hstk_pad : 80 ≤ hkdfStackNeed + freeStackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed) := by
  rw [hpl.sym_chain_add_epoch]
  have hcode : ctx ⊢ CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_info : ctx ⊢ RODataAtomLoaded chainAddEpochInfoAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_hk := hpl.ven_add_hkdf
  have hven_s1 := hpl.ven_add_shim1; have hven_a1 := hpl.ven_add_alloc1
  have hven_d1 := hpl.ven_add_dealloc1
  have hven_s2 := hpl.ven_add_shim2; have hven_a2 := hpl.ven_add_alloc2
  have hven_s3 := hpl.ven_add_shim3; have hven_a3 := hpl.ven_add_alloc3
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainAddEpochSpec]
  refine reaches_stackBelow_bound_3rd fun hsp_bound_full => ?_
  sym_open_inv as ⟨hx0, hx1, hno_ovf, hes_ep, hnr_lt60, hes_lt60, hmax_grow, hphys, hslots⟩
  sym_open_inv [ChainOwn, EpochSecretOwn, SpqrByteVecOwn] as
    ⟨padChain, capNR, ptrNR, capES, ptrES,
     hself_bnd, hpadChain,
     hnr_hdr_bnd, hnr_le_cap, hcapNR_lt63, hptrNR_ne, hptrNR_bnd,
     hes_bnd, hes_hdr_bnd, hes_le_cap, hcapES_lt63, hptrES_ne, hptrES_bnd⟩
  subst hx0 hx1
  rw [spqrByteVec_body_eq m.Block hnr_le_cap, spqrByteVec_body_eq m.Block hes_le_cap]
  refine reaches_with_rodata chainAddEpochInfoAtom hro_info fun hinfo_bnd => ?_
  refine reaches_with_rodata cst16Offf0Atom
    (Entails.trans (Carbon.sepConj_elim_left _ _) hro_f0) fun hcstf0_bnd => ?_
  rw [chainAddEpochInfoAtom_bytes, cst16Offf0Atom_bytes128, ← hpl.alias_cst16_110_f0]
  have hcode_ra : AddEpochRoCtx ctx pl ⊢ CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) (Entails.trans (Carbon.sepConj_elim_left _ _) hcode)
  have hcode_ra' :
      (ctx ∗ ptsTo (pl.atomAddr chainAddEpochInfoAtom.id) .discarded chainAddEpochInfo ∗
        ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
          (leBytes128 0x0000000000000048_0000000000000020#128)) ⊢
        CodeAtomLoaded chainAddEpochAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  have hcmn_false : (ch.currentEpoch + 1#64 == 0#64) = false := cmn1_false_of_ne_max hno_ovf
  have h1 : (ch.currentEpoch == 0xffffffffffffffff#64) = false := _root_.beq_false_of_ne hno_ovf
  have h2 : (es.epoch != ch.currentEpoch + 1#64) = false := by simp [hes_ep]
  have hadd_ok : ch.addEpoch (spqrHkdfWith F) es =
      .ok { ch with
            currentEpoch := es.epoch
            nextRoot := (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96).take 32
            links := ch.links ++
              [{ send := Chain.cedForDirection
                   (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir
                 recv := Chain.cedForDirection
                   (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir.switch }] } := by
    simp [Chain.addEpoch, h1, h2]
  rw [show rb0.x0 + 0x20#64 + 8#64 = rb0.x0 + 0x28#64 from addr_add_nat_add rb0.x0 32 8,
    show rb0.x0 + 0x20#64 + 16#64 = rb0.x0 + 0x30#64 from addr_add_nat_add rb0.x0 32 16]
  refine reaches_join_ptsTo (rb0.x0 + 0x28#64)
    (leBytes64 ptrNR) (leBytes64 (BitVec.ofNat 64 ch.nextRoot.length)) (by simp)
    (by
      rw [show rb0.x0 + 0x28#64 + BitVec.ofNat 64 (leBytes64 ptrNR).length = rb0.x0 + 0x30#64 from
        addr_add_nat_add rb0.x0 40 8]
      sep_frame; exact Entails.rfl) ?_
  refine reaches_join_ptsTo (rb0.x1 + 8#64)
    (leBytes64 ptrES) (leBytes64 (BitVec.ofNat 64 es.secret.length)) (by simp)
    (by
      rw [show rb0.x1 + 8#64 + BitVec.ofNat 64 (leBytes64 ptrES).length = rb0.x1 + 0x10#64 from
        addr_add_nat_add rb0.x1 8 8]
      sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 192
  let spF := rb0.sp - 192#64
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 192 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 192 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_bnd96 : spF.toNat + 96 ≤ 2 ^ 64 := by omega
  sym_steps to 0x78
  conv in Reaches _ _ _ _ => arg 3; simp only [BitVec.add_assoc]
  refine reaches_forget_32x3 spF (by dsimp only [spF]; sep_frame; exact Entails.rfl)
    (by simp) (by simp) (by simp) ?_
  have hinfo_len : chainAddEpochInfo.length = 36 := by decide
  sym_bind_regs rb78
  have hrb78 : rb78 = { rb78 with
      x5 := BitVec.ofNat 64 chainAddEpochInfo.length, x7 := BitVec.ofNat 64 96 } := by
    rw [hinfo_len]; rfl
  conv in regsOwn _ => rw [hrb78]; dsimp only [rb78]
  have hcall_hk := hhkdf physAvail slotsAvail .full .full .discarded
    ptrNR ptrES (pl.atomAddr chainAddEpochInfoAtom.id) spF
    ch.nextRoot es.secret chainAddEpochInfo 96
  dsimp only [spF] at hcall_hk ⊢
  sym_call hcall_hk
  let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨hgen_split, hgen_01, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
  have hgen_pts3 :
      ptsTo (rb0.sp - 192#64) .full genr8r =
        (ptsTo (rb0.sp - 192#64) .full
            (leBytes128 (word128OfBytesLE genr8r 0) ++ leBytes128 (word128OfBytesLE genr8r 16)) ∗
          ptsTo (rb0.sp - 192#64 + 32#64) .full
            (leBytes128 (word128OfBytesLE genr8r 32) ++ leBytes128 (word128OfBytesLE genr8r 48)) ∗
          ptsTo (rb0.sp - 192#64 + 64#64) .full
            (leBytes128 (word128OfBytesLE genr8r 64) ++ leBytes128 (word128OfBytesLE genr8r 80))) := by
    conv_lhs =>
      rw [hgen_split, ptsTo_append (by simp)]
      arg 2
      rw [ptsTo_append (by simp)]
    simp only [List.length_append, Carbon.Pure.leBytes128_length, BitVec.add_assoc]
    rfl
  conv in ptsTo (rb0.sp - 192#64) _ _ =>
    change ptsTo (rb0.sp - 192#64) .full genr8r; rw [hgen_pts3]
  have hphys_raw := hphys; have hslots_raw := hslots
  dsimp only [chainAddEpochPhysCost, chainAddEpochSlotsCost] at hphys_raw hslots_raw
  let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
  let pa2 := pa1 - mallocPhysCost 72; let sa2 := sa1 - mallocSlotsCost 72
  have hreq32_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  have hreq72_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat = 72 := rfl
  have hal1_le16 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have hal1_le32 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hal1_le72 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
        (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat := by decide
  have hreq32_pos : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have hreq72_pos : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat := by decide
  have hreq32_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by
    dsimp [MAX_MALLOC_REQ]; decide
  have hreq72_max : (BitVec.zeroExtend 64 (BitVec.truncate 32 72#64)).toNat ≤ MAX_MALLOC_REQ := by
    dsimp [MAX_MALLOC_REQ]; decide
  have hpa0 : mallocPhysCost 32 ≤ physAvail := by omega
  have hsa0 : mallocSlotsCost 32 ≤ slotsAvail := by omega
  have hpa1 : mallocPhysCost 72 ≤ pa1 := by dsimp only [pa1]; omega
  have hsa1 : mallocSlotsCost 72 ≤ sa1 := by dsimp only [sa1]; omega
  have hpa2 : mallocPhysCost 32 ≤ pa2 := by dsimp only [pa2, pa1]; omega
  have hsa2 : mallocSlotsCost 32 ≤ sa2 := by dsimp only [sa2, sa1]; omega
  sym_steps to 0x80; rw [← hes_ep]
  sym_call hshim; sym_steps to 0x8c; sym_call (halloc physAvail slotsAvail)
  rw [hreq32_eq]
  sym_bind_regs rb_pRoot; let pRoot := rb_pRoot.x0
  sym_open_inv as ⟨hpRoot_ne, _, _, hpRoot_bnd⟩
  have hcbz_root := _root_.beq_false_of_ne hpRoot_ne
  sym_steps to 0xa4; rw [hgen_01]
  let postGoal := exactAbiPost rb0
    (chainAddEpochSpec F m.Heap m.Block rb0.x0 rb0.x1 ch es
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed)
  suffices hafter_b4 : ∀ (r_b4 : Carbon.MachineRegs),
      r_b4.sp = rb0.sp - 192#64 → r_b4.x29 = rb0.sp - 192#64 + 96#64 →
      r_b4.x19 = rb0.x1 → r_b4.x20 = ptrES → r_b4.x21 = rb0.x0 →
      r_b4.x23 = pRoot → r_b4.x28 = rb0.x28 → SimdPreserved rb0 r_b4 →
      Reaches onExit (pl.atomAddr chainAddEpochAtom.id + 0xb4#64)
        (AddEpochRoCtx ctx pl ∗ regsOwn r_b4 ∗
          Carbon.StackBelow (rb0.sp - 192#64)
            (256 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed - 192) ∗
          AddEpochStack192 rb0 genr8r ∗
          VecDequeChainEpochOwn m.Block rb0.x0 .full ch.links ∗
          ptsToU64 (rb0.x0 + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
          ptsTo (rb0.x0 + 0x28#64) .full
            (leBytes64 ptrNR ++ leBytes64 (BitVec.ofNat 64 ch.nextRoot.length)) ∗
          AddEpochCommonTail m.Block rb0 ch es padChain capES ptrES pRoot genr8r ∗
          m.Heap pa1 sa1)
        postGoal by
    by_cases hcNR : capNR = 0
    · subst hcNR
      have hnr_nil : ch.nextRoot = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [show VecTail m.Block 0 ptrNR ch.nextRoot.length = Carbon.emp from rfl, Carbon.emp_sepConj]
      conv in ptsTo ptrNR .full ch.nextRoot => rw [hnr_nil, ptsTo_nil]
      sym_steps to 0xb4; sym_bind_regs r_b4
      refine Reaches.mono_pre ?_
        (hafter_b4 r_b4 rfl rfl rfl rfl rfl rfl
          (by have hcs28 : Carbon.CalleeSavedPreserved rb0
                { rb0 with x28 := r_b4.x28, simd := r_b4.simd } := by by_cs_preserved
              exact hcs28.x28_eq.symm)
          (by by_cs_preserved))
      dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]; sep_perm
    · have hcbz_nr : (BitVec.ofNat 64 capNR == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hcNR ((ofNat64_eq_zero_iff (by clear h; omega)).mp h)
      have hvt_nr : VecTail m.Block capNR ptrNR ch.nextRoot.length =
          (ptsToUninit (ptrNR + BitVec.ofNat 64 ch.nextRoot.length)
            (capNR - ch.nextRoot.length) ∗ m.Block ptrNR capNR) := by simp [VecTail, hcNR]
      rw [hvt_nr]
      refine reaches_forget_ptsTo ptrNR ch.nextRoot.length (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit ptrNR ch.nextRoot.length (capNR - ch.nextRoot.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show ch.nextRoot.length + (capNR - ch.nextRoot.length) = capNR by omega]
      sym_steps to 0xb0
      sym_call (dealloc_no_refund_ok m ptrNR capNR pa1 sa1 freeStackNeed hdealloc)
      sym_bind_regs r_b4
      refine Reaches.mono_pre ?_
        (hafter_b4 r_b4 rfl rfl rfl rfl rfl rfl
          (by have hcs28 : Carbon.CalleeSavedPreserved rb0
                { rb0 with x28 := r_b4.x28, simd := r_b4.simd } := by by_cs_preserved
              exact hcs28.x28_eq.symm)
          (by by_cs_preserved))
      dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]; sep_perm
  intro r_b4 hsp_b4 hx29_b4 hx19_b4 hx20_b4 hx21_b4 hx23_b4 hx28_b4 hsimd_b4
  dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
  have hrb_b4 : r_b4 = { r_b4 with
      sp := rb0.sp - 192#64, x29 := rb0.sp - 192#64 + 96#64,
      x19 := rb0.x1, x20 := ptrES, x21 := rb0.x0, x23 := pRoot, x28 := rb0.x28 } := by
    cases r_b4; dsimp only at *
    simp only [hsp_b4, hx29_b4, hx19_b4, hx20_b4, hx21_b4, hx23_b4, hx28_b4]
  conv in regsOwn r_b4 => rw [hrb_b4]
  refine reaches_split_ptsTo (rb0.x0 + 0x28#64)
    (leBytes64 ptrNR) (leBytes64 (BitVec.ofNat 64 ch.nextRoot.length))
    (by simp) (by sep_frame; exact Entails.rfl) ?_
  rw [show rb0.x0 + 0x28#64 + BitVec.ofNat 64 (leBytes64 ptrNR).length = rb0.x0 + 0x30#64 from
    addr_add_nat_add rb0.x0 40 8]
  refine reaches_join_ptsTo (rb0.x0 + 0x20#64) (leBytes64 (BitVec.ofNat 64 capNR)) (leBytes64 ptrNR)
    (by simp)
    (by
      rw [show rb0.x0 + 0x20#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 capNR)).length =
          rb0.x0 + 0x28#64 from addr_add_nat_add rb0.x0 32 8]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xc4
  have h32_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
  simp (config := { failIfUnchanged := false }) only [h32_bv]
  sym_call hshim; sym_steps to 0xd0; sym_call (halloc pa1 sa1)
  simp (config := { failIfUnchanged := false }) only [hreq72_eq]
  sym_bind_regs rb_pPrevS; let pPrevS := rb_pPrevS.x0
  sym_open_inv as ⟨hpPrevS_ne, _, _, hpPrevS_bnd⟩
  have hcbz_ps := _root_.beq_false_of_ne hpPrevS_ne
  sym_steps to 0xdc; sym_call hshim; sym_steps to 0xe8; sym_call (halloc pa2 sa2)
  simp (config := { failIfUnchanged := false }) only [hreq32_eq]
  sym_bind_regs rb_pNextS; let pNextS := rb_pNextS.x0
  sym_open_inv as ⟨hpNextS_ne, _, _, hpNextS_bnd⟩
  have hcbz_ns := _root_.beq_false_of_ne hpNextS_ne
  have hbne10 : (BitVec.truncate 32 1#64 != BitVec.truncate 32 0#64) = true := rfl
  have hbeq10 : (BitVec.truncate 32 1#64 == BitVec.truncate 32 0#64) = false := rfl
  cases hdir : ch.dir <;> (
    conv in regsOwn _ => dsimp only [rb_pNextS]; rw [hdir]; dsimp only [Direction.toI32]
    sym_steps to 0x110
    first | (conv in ptsTo pNextS _ _ => rw [hgen_23]) | (conv in ptsTo pNextS _ _ => rw [hgen_45])
    sym_bind_regs r_110
    refine Reaches.mono_pre ?_
      (addEpoch_after_110 F m ch es physAvail slotsAvail hkdfStackNeed allocStackNeed
        reallocStackNeed freeStackNeed rb0 r_110 padChain capES ptrES pRoot pPrevS pNextS
        hpl hctx hcode hshim halloc hrealloc hdealloc hmemcpy hmemmove
        hsp0 hsp_bound_full hstk_pad hself_bnd hpadChain hnr_hdr_bnd hes_bnd hes_le_cap
        hcapES_lt63 hptrES_ne hptrES_bnd hpRoot_ne hpRoot_bnd hpPrevS_ne hpPrevS_bnd
        hpNextS_ne hpNextS_bnd hmax_grow hphys hslots hadd_ok
        rfl rfl rfl rfl rfl rfl rfl (by dsimp only [r_110]; rw [hdir]; rfl) rfl rfl
        (by have hcs28 : Carbon.CalleeSavedPreserved rb0
              { rb0 with x28 := r_110.x28, simd := r_110.simd } := by by_cs_preserved
            exact hcs28.x28_eq.symm)
        (by by_cs_preserved))
    dsimp only [AddEpochRoCtx, AddEpochStack192, AddEpochCommonTail]
    rw [hdir]; dsimp only [Chain.cedForDirection, ChainEpochDirection.new]; sep_perm)

end ChainAddEpochProof

end LibsignalBinary.Proofs.Spqr.ChainAddEpoch
