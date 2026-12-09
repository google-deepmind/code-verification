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
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainNewPure
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrChainAddEpochDecomp

/-!
# SPQR v1.6.0 `Chain::add_epoch` (`LibsignalBinary.Proofs.Spqr.ChainAddEpoch`)

Proves the `0-sorry` exported `AbiCallOk` contract `chain_add_epoch_sym_ok` for
`spqrChainAddEpochSym` (`Chain::add_epoch(&mut self @ x0, epochSecret @ x1)`) via
`ProofLib.VDec` (`GeneratedLean.VDec.SpqrChainAddEpochDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainAddEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_intro
  pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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
  SpqrChainPlacement SpqrChainCodeCtx roDataAtomLoaded_ptsTo_bounds
  chainAddEpochInfoAtom_bytes cst16Offf0Atom_bytes128 spqrHkdfWith_length
  hkdfToSliceCallSpec EpochSecretOwn VecDequeChainEpochWithCapOwn
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec dealloc_no_refund_ok ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  vecDequeGrowPhysCost vecDequeGrowSlotsCost vecDequeChainEpochGrowSpec
  vec_deque_chain_epoch_grow_sym_ok
)
open LibsignalBinary.Proofs.Spqr.ChainNewPure (split_bytes96_as_u128x6 pack_new_chainEpochOwn)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (
  chainAddEpochPhysCost chainAddEpochSlotsCost chainAddEpochSpec
  cmn1_false_of_ne_max VecTail spqrByteVec_body_eq ofNat64_add csel_slotIdx_madd
  pack_vecDequeWithCap pack_chain_after_addEpoch vecDeque_reserve_back_slot
)
open GeneratedLean.VDec.SpqrChainAddEpochDecomp (
  spqrChainAddEpochMachCFG spqrChainAddEpochHints spqrChainAddEpochIR
  spqrChainAddEpoch_decompiled spqrChainAddEpoch_all64 spqrChainAddEpoch_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallSpec abiCallPost irFnOkAllocaCtx_abi2 liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx
)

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

section ChainAddEpochProof
attribute [local irreducible] spqrHkdfWith

private theorem rodata_extract_2 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (a1 a2 : AtomSep.ObjLink.ObjDataAtom)
    (h1 : ctx ⊢ RODataAtomLoaded a1 pl) (h2 : ctx ⊢ RODataAtomLoaded a2 pl)
    (hr1 : a1.relocs = [] := by rfl) (hl1 : a1.bytes.length = a1.size := by decide)
    (hr2 : a2.relocs = [] := by rfl) (hl2 : a2.bytes.length = a2.size := by decide) :
    ctx ⊢ ctx ∗ ⌜(pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
  have he1 := Entails.trans h1 (roDataAtomLoaded_ptsTo_bounds (atom := a1) (pl := pl) hr1 hl1)
  have he2 := Entails.trans h2 (roDataAtomLoaded_ptsTo_bounds (atom := a2) (pl := pl) hr2 hl2)
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.of_eq (pers_dup ctx)))
  refine Entails.trans hdup (Entails.trans (sepConj_mono_right ctx (AtomSep.sepConj_mono he1 he2)) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr a1.id).toNat % a1.align.max 1 = 0 ∧ (pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48⌝ ∗
    ⌜(pl.atomAddr a2.id).toNat % a2.align.max 1 = 0 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48⌝ ∗
    ctx ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hb1⟩ => AtomSep.pure_sepConj_elim_left fun ⟨_, hb2⟩ =>
    Entails.trans
      (pure_sepConj_intro_left
        (φ := (pl.atomAddr a1.id).toNat + a1.size ≤ 2 ^ 48 ∧ (pl.atomAddr a2.id).toNat + a2.size ≤ 2 ^ 48)
        ⟨hb1, hb2⟩ Entails.rfl)
      (by sep_perm)

private theorem join_u64_pair (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
    ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  rw [ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]; rfl

private theorem join_u128_copy (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs off)) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs (off + 16))) 0))) =
    ptsTo p .full (leBytes128 (word128OfBytesLE bs off) ++ leBytes128 (word128OfBytesLE bs (off + 16))) := by
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128,
    ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]

private theorem uninit_of_vec_full (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) (hne : cap ≠ 0) :
    (ptsTo ptr .full bs ∗ VecTail block cap ptr bs.length) ⊢
      |==> (ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [VecTail]; simp only [hne, ite_false]
  have h1 : ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr bs.length := ptsTo_uninit_of_full ptr bs
  have h2 : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit ptr cap := by
    rw [← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
  refine Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) ?_)
  refine AtomSep.bupd_mono ?_
  rw [← h2]; sep_perm

private theorem uninit_of_u64x4_bupd (p w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ⊢
      |==> ptsToUninit p 0x20 := by
  have heq :
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show p + 0x10#64 + 8#64 = p + 0x18#64 from addr_add_nat_add p 16 8]
    rfl
  rw [heq]
  have hlen : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 0x20 := by simp
  exact hlen ▸ ptsTo_uninit_of_full p _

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
  have hcode : ctx ⊢ CodeAtomLoaded chainAddEpochAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_info : ctx ⊢ RODataAtomLoaded chainAddEpochInfoAtom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hro_f0 : ctx ⊢ RODataAtomLoaded cst16Offf0Atom pl := Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  let mcs := 64 + hkdfStackNeed + allocStackNeed + reallocStackNeed + freeStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl spqrChainAddEpochMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed),
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 1
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ hdrPtr cap0 pa sa, s = abiCallSpec 1 0
      (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr cap0 ch.links pa sa allocStackNeed reallocStackNeed),
    fun s => ∃ pa sa saltPtr ikmPtr outPtr, s = abiCallSpec 8 1
      (hkdfToSliceCallSpec F (m.Heap pa sa) .full .full .discarded
        saltPtr ikmPtr (pl.atomAddr chainAddEpochInfoAtom.id) outPtr
        ch.nextRoot es.secret chainAddEpochInfo 96 hkdfStackNeed),
    fun _ => False,
    fun _ => False
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit chainAddEpochAtom pl ctx mcs
      spqrChainAddEpochMachCFG.symSigs callees := by
    apply calleeAbiEnv_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) rfl
        (fun r hr hk ht => by
          dsimp only [chainAddEpochAtom, rustAllocSym] at hr ht; rw [spqrChainAddEpoch_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht)) <;>
            first | exact hpl.ven_add_alloc1 | exact hpl.ven_add_alloc2 | exact hpl.ven_add_alloc3 | exact hpl.ven_add_alloc4 | exact hpl.ven_add_alloc5)
        fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, mcs]; omega, halloc pa sa⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 1) rfl
        (fun r hr hk ht => by
          dsimp only [chainAddEpochAtom, rustDeallocSym] at hr ht; rw [spqrChainAddEpoch_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht)) <;>
            first | exact hpl.ven_add_dealloc1 | exact hpl.ven_add_dealloc2)
        fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega,
          dealloc_no_refund_ok m ptr req pa sa freeStackNeed hdealloc⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) rfl
        (fun r hr hk ht => by
          dsimp only [chainAddEpochAtom, rustNoAllocShimSym] at hr ht; rw [spqrChainAddEpoch_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht)) <;>
            first | exact hpl.ven_add_shim1 | exact hpl.ven_add_shim2 | exact hpl.ven_add_shim3 | exact hpl.ven_add_shim4 | exact hpl.ven_add_shim5)
        fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, hshim⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi (symId := 3) (symName := LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym)
        (argCount := 1) (retCount := 0) rfl
        (fun r hr hk ht => by
          dsimp only [chainAddEpochAtom, LibsignalBinary.Proofs.Spqr.Defs.spqrVecDequeChainEpochGrowSym] at hr ht
          rw [spqrChainAddEpoch_relocs_eq] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (simp at hk ht))
          exact hpl.ven_add_grow)
        fun _ ⟨hdrPtr, cap0, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp only [vecDequeChainEpochGrowSpec, mcs]; omega,
          vec_deque_chain_epoch_grow_sym_ok m hdrPtr cap0 ch.links pa sa allocStackNeed reallocStackNeed
            hpl hctx hshim halloc hrealloc hmemcpy hmemmove⟩
    | 4 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 4) (calleeId := hkdfToSliceAtom.id) (argCount := 8) (retCount := 1) rfl
        (fun r hr hk ht => by
          dsimp only [chainAddEpochAtom] at hr; rw [spqrChainAddEpoch_relocs_eq] at hr
          have hoff : r.offset = 0x78 := by revert r hr hk ht; decide
          rw [hoff]; exact hpl.ven_add_hkdf)
        fun _ ⟨pa, sa, saltPtr, ikmPtr, outPtr, hs⟩ => ⟨_, hs, {}, by dsimp only [hkdfToSliceCallSpec, mcs]; omega,
          hhkdf pa sa .full .full .discarded saltPtr ikmPtr (pl.atomAddr chainAddEpochInfoAtom.id) outPtr
            ch.nextRoot es.secret chainAddEpochInfo 96⟩
    | 5 => cases hget; exact calleeEntryOk_data (symId := 5)
    | 6 => cases hget; exact calleeEntryOk_data (symId := 6)
    | _ + 7 => cases hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx chainAddEpochAtom spqrChainAddEpochMachCFG
    spqrChainAddEpochHints spqrChainAddEpochIR callees _ 2 1 mcs
    hcode spqrChainAddEpoch_decompiled spqrChainAddEpoch_all64 rfl rfl rfl
    (by dsimp only [chainAddEpochSpec, mcs, spqrChainAddEpochHints]; omega) {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  apply irFnOkAllocaCtx_abi2; intro ab x0 x1 hab
  rcases hab 0 96 rfl with ⟨hab_ne, hab_al8, hab_bnd⟩
  dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
  conv => arg 7; dsimp only [chainAddEpochSpec, spqrChainAddEpochIR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hno_ovf, hes_ep, hnr_lt60, hes_lt60, hmax_grow, hphys, hslots⟩
  subst x0 x1
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    (chainAddEpochSpec F m.Heap m.Block selfPtr esPtr ch es
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed freeStackNeed)
    [.i64 selfPtr, .i64 esPtr] 1
  change IRReaches spqrChainAddEpochIR callees ab
    (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 96 ∗ emp) 0 [.i64 selfPtr, .i64 esPtr] _ tailPost
  have hro := rodata_extract_2 chainAddEpochInfoAtom cst16Offf0Atom hro_info hro_f0
  rw [chainAddEpochInfoAtom_bytes, cst16Offf0Atom_bytes128, ← hpl.alias_cst16_110_f0] at hro
  ir_sep_apply hro; ir_pure_left ⟨hinfo_bnd, hcst_bnd⟩
  conv => arg 7; dsimp only [ChainOwn, EpochSecretOwn, SpqrByteVecOwn]
  ir_exists padChain; ir_pure_left ⟨hself_bnd, hpadChain⟩
  ir_exists capNR; ir_exists ptrNR; ir_pure_left ⟨hnr_hdr_bnd, hnr_le_cap, hcapNR_lt63, hptrNR_ne, hptrNR_bnd⟩
  ir_pure_left hes_bnd
  ir_exists capES; ir_exists ptrES; ir_pure_left ⟨hes_hdr_bnd, hes_le_cap, hcapES_lt63, hptrES_ne, hptrES_bnd⟩
  rw [spqrByteVec_body_eq m.Block hnr_le_cap, spqrByteVec_body_eq m.Block hes_le_cap]
  rw [show selfPtr + 0x20#64 + 8#64 = selfPtr + 0x28#64 from addr_add_nat_add selfPtr 32 8,
      show selfPtr + 0x20#64 + 16#64 = selfPtr + 0x30#64 from addr_add_nat_add selfPtr 32 16]
  have hadd_ok : ch.addEpoch (spqrHkdfWith F) es =
      .ok { ch with currentEpoch := es.epoch
                    nextRoot := (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96).take 32
                    links := ch.links ++
                      [{ send := Chain.cedForDirection (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir
                         recv := Chain.cedForDirection (spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96) ch.dir.switch }] } := by
    simp [Chain.addEpoch, ChainAddEpochPure.beq_false_of_ne hno_ovf, hes_ep]
  let genr8r := spqrHkdfWith F ch.nextRoot es.secret chainAddEpochInfo 96
  have hgen_len : genr8r.length = 96 := spqrHkdfWith_length F _ _ _ 96
  obtain ⟨hgen_split, hgen_01, hgen_23, hgen_45⟩ := split_bytes96_as_u128x6 hgen_len
  have hgen_pts6 : ptsTo (ab 0) .full genr8r =
      (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
       ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
       ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
       ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))) := by
    conv_lhs =>
      rw [hgen_split]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc]; rfl
  let pa1 := physAvail - mallocPhysCost 32; let sa1 := slotsAvail - mallocSlotsCost 32
  let pa2 := pa1 - mallocPhysCost 72; let sa2 := sa1 - mallocSlotsCost 72
  let pa3 := pa2 - mallocPhysCost 32; let sa3 := sa2 - mallocSlotsCost 32
  let pa4 := pa3 - mallocPhysCost 72; let sa4 := sa3 - mallocSlotsCost 72
  let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
  have hreq32 : (BitVec.zeroExtend 64 (0x20#32 : BitVec 32)).toNat = 32 := rfl
  have hreq72 : (BitVec.zeroExtend 64 (0x48#32 : BitVec 32)).toNat = 72 := rfl
  have hcmn_f := cmn1_false_of_ne_max hno_ovf
  -- B0: check currentEpoch + 1 != 0 -> B1
  ir_enter; ir_steps; ir_branch hovf
  · exfalso; simp [AtomSep.addPState, AtomSep.AddWithCarry] at hovf; exact hno_ovf (by bv_omega)
  · -- B1: check es.epoch == currentEpoch + 1 -> B2
    ir_enter; ir_steps; ir_branch hne_ep
    · exfalso; simp [hes_ep] at hne_ep
    · -- B2: zero ab 0 [0..96), call hkdf -> genr8r, write es.epoch, alloc(32) -> pRoot
      ir_alloca_split (ab 0) [32, 32, 32]
      ir_enter; ir_steps
      ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 16, 16]
      ir_call (hkdfToSliceCallSpec F (m.Heap physAvail slotsAvail) .full .full .discarded
          ptrNR ptrES (pl.atomAddr chainAddEpochInfoAtom.id) (ab 0)
          ch.nextRoot es.secret chainAddEpochInfo 96 hkdfStackNeed) with rvHk
      · ir_steps
        ir_shim
        ir_alloc m, physAvail, slotsAvail, allocStackNeed,
          ⟨by decide, by decide, by decide, by decide,
            by dsimp only [chainAddEpochPhysCost] at *; omega,
            by dsimp only [chainAddEpochSlotsCost] at *; omega⟩ with pRoot
        ir_pure_left ⟨hpRoot_ne, _, _, hpRoot_bnd⟩; rw [hreq32] at hpRoot_bnd ⊢
        ir_steps; ir_branch hnzR
        · exfalso; exact hpRoot_ne (by simpa using hnzR)
        · -- B3: copy genr8r[0..32) -> pRoot; branch on capNR == 0 -> B5 or B4 -> B5
          rw [hgen_pts6]
          let genCells : SepProp :=
            ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE genr8r 0)) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE genr8r 16)) ∗
            ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE genr8r 32)) ∗
            ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE genr8r 48)) ∗
            ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE genr8r 64)) ∗
            ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE genr8r 80))
          -- Shared continuation B5
          have hB5 : IRReaches spqrChainAddEpochIR callees ab
              (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 96 ∗ emp) 5
              [.i64 selfPtr, .i64 pRoot, .i64 esPtr, .i64 ptrES]
              (ctx ∗ ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
                  (leBytes128 0x0000000000000048_0000000000000020#128) ∗
                genCells ∗
                ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32 ∗
                VecDequeChainEpochOwn m.Block selfPtr .full ch.links ∗
                ptsToU64 (selfPtr + 0x20#64) .full (BitVec.ofNat 64 capNR) ∗
                ptsToU64 (selfPtr + 0x28#64) .full ptrNR ∗
                ptsToU64 (selfPtr + 0x30#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
                ptsToU64 (selfPtr + 0x38#64) .full es.epoch ∗
                ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
                ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
                ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
                ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
                ptsTo (selfPtr + 0x54#64) .full padChain ∗
                ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
                ptsToU64 (esPtr + 8#64) .full ptrES ∗
                ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
                ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
                ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
                m.Heap pa1 sa1) tailPost := by
            ir_enter; ir_steps
            ir_shim
            ir_alloc m, pa1, sa1, allocStackNeed,
              ⟨by decide, by decide, by decide, by decide,
                by dsimp only [pa1, chainAddEpochPhysCost] at *; omega,
                by dsimp only [sa1, chainAddEpochSlotsCost] at *; omega⟩ with pPrevS
            ir_pure_left ⟨hpPrevS_ne, _, _, hpPrevS_bnd⟩; rw [hreq72] at hpPrevS_bnd ⊢
            ir_steps; ir_branch hnz1
            · exfalso; exact hpPrevS_ne (by simpa using hnz1)
            · -- B6: alloc(32) -> pNextS
              ir_enter; ir_shim
              ir_alloc m, pa2, sa2, allocStackNeed,
                ⟨by decide, by decide, by decide, by decide,
                  by dsimp only [pa2, pa1, chainAddEpochPhysCost] at *; omega,
                  by dsimp only [sa2, sa1, chainAddEpochSlotsCost] at *; omega⟩ with pNextS
              ir_pure_left ⟨hpNextS_ne, _, _, hpNextS_bnd⟩; rw [hreq32] at hpNextS_bnd ⊢
              ir_steps; ir_branch hnz2
              · exfalso; exact hpNextS_ne (by simpa using hnz2)
              · -- B7: copy send slice -> pNextS, alloc(72) -> pPrevR
                let newLink : ChainEpoch :=
                  { send := Chain.cedForDirection genr8r ch.dir
                    recv := Chain.cedForDirection genr8r ch.dir.switch }
                have hB10 : ∀ (pPrevR pNextR : BitVec 64)
                    (hpPrevR_ne : pPrevR ≠ 0#64) (hpPrevR_bnd : pPrevR.toNat + 72 ≤ 2 ^ 64)
                    (hpNextR_ne : pNextR ≠ 0#64) (hpNextR_bnd : pNextR.toNat + 32 ≤ 2 ^ 64)
                    (cap1 : Nat) (hcap1_gt : ch.links.length < cap1),
                    IRReaches spqrChainAddEpochIR callees ab
                      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 96 ∗ emp) 10
                      [.i64 selfPtr, .i64 esPtr, .i64 (BitVec.ofNat 64 ch.links.length),
                       .i64 (BitVec.ofNat 64 cap1), .i64 pNextS, .i64 pPrevS,
                       .i64 pNextR, .i64 pPrevR, .i64 ptrES]
                      (ctx ∗ ptsTo (pl.atomAddr cst16Off110Atom.id) .discarded
                          (leBytes128 0x0000000000000048_0000000000000020#128) ∗
                        genCells ∗
                        ptsTo pRoot .full (genr8r.take 32) ∗ m.Block pRoot 32 ∗
                        ptsTo pNextS .full newLink.send.next ∗ m.Block pNextS 32 ∗
                        ptsToUninit pPrevS 72 ∗ m.Block pPrevS 72 ∗
                        ptsTo pNextR .full newLink.recv.next ∗ m.Block pNextR 32 ∗
                        ptsToUninit pPrevR 72 ∗ m.Block pPrevR 72 ∗
                        VecDequeChainEpochWithCapOwn m.Block selfPtr .full cap1 ch.links ∗
                        ptsToU64 (selfPtr + 0x20#64) .full (BitVec.zeroExtend 64 (0x20#32 : BitVec 32)) ∗
                        ptsToU64 (selfPtr + 0x28#64) .full pRoot ∗
                        ptsToU64 (selfPtr + 0x30#64) .full (BitVec.zeroExtend 64 (0x20#32 : BitVec 32)) ∗
                        ptsToU64 (selfPtr + 0x38#64) .full es.epoch ∗
                        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
                        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
                        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
                        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
                        ptsTo (selfPtr + 0x54#64) .full padChain ∗
                        ptsToU64 esPtr .full (BitVec.ofNat 64 capES) ∗
                        ptsToU64 (esPtr + 8#64) .full ptrES ∗
                        ptsToU64 (esPtr + 0x10#64) .full (BitVec.ofNat 64 es.secret.length) ∗
                        ptsToU64 (esPtr + 0x18#64) .full es.epoch ∗
                        ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length ∗
                        m.Heap (physAvail - chainAddEpochPhysCost ch.links.length)
                               (slotsAvail - chainAddEpochSlotsCost ch.links.length)) tailPost := by
                  intro pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd cap1 hcap1_gt
                  dsimp only [VecDequeChainEpochWithCapOwn]
                  ir_exists head1; ir_exists buf1
                  ir_pure_left ⟨hhdr1_bnd, _, hcap1_63, _, hhd1_lt, hbuf1_ne, hbuf1_al, hbuf1_bnd⟩
                  have hhd1_lt1 : head1 < cap1 := hhd1_lt (by omega)
                  rcases vecDeque_reserve_back_slot m.Block selfPtr buf1 cap1 head1 ch.links newLink
                    hhdr1_bnd hcap1_gt hcap1_63 hhd1_lt1 hbuf1_ne hbuf1_al hbuf1_bnd with ⟨Rvd, hvd_ext, hvd_pack⟩
                  ir_sep_apply hvd_ext
                  rcases csel_slotIdx_madd (bufPtr := buf1) hhd1_lt1 hcap1_gt hcap1_63 with ⟨hslot_lt, hslot_eq⟩
                  let slotIdx := if head1 + ch.links.length < cap1 then head1 + ch.links.length else head1 + ch.links.length - cap1
                  let slotPtr := buf1 + BitVec.ofNat 64 (slotIdx * 112)
                  have hslot_bnd : slotPtr.toNat + 0x70 ≤ 2 ^ 64 := add_ofNat_bound (n1 := slotIdx * 112) (n2 := 112) (by omega)
                  have hsym6 : callees.symAddr 6 = pl.atomAddr cst16Off110Atom.id := by
                    simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainAddEpochMachCFG, cst16Off110Atom]; rfl
                  ir_alloca_split slotPtr [16, 16, 16, 4, 4, 16, 16, 16, 4, 4]
                  refine VDec.IR.IRReaches.materialize_uninit_pre (slotPtr + 0x34#64) 4 (by sep_perm) fun padS hpadS => ?_
                  refine VDec.IR.IRReaches.materialize_uninit_pre (slotPtr + 0x6c#64) 4 (by sep_perm) fun padR hpadR => ?_
                  ir_enter; ir_steps; rw [hsym6]
                  have hcc_eq : (if ConditionHolds CondCode.CC
                      (AtomSep.subPState (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 cap1)) = true
                      then 0#64 else BitVec.ofNat 64 cap1) =
                      cond (decide (BitVec.ofNat 64 head1 + BitVec.ofNat 64 ch.links.length < BitVec.ofNat 64 cap1)) 0#64 (BitVec.ofNat 64 cap1) := by
                    simp only [ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide,
                      BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
                    have h1m : (head1 % 2 ^ 64 + ch.links.length % 2 ^ 64) % 2 ^ 64 = head1 + ch.links.length := by
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    have hcm : cap1 % 2 ^ 64 = cap1 := Nat.mod_eq_of_lt (by omega)
                    rw [h1m, hcm]
                    by_cases hlt : head1 + ch.links.length < cap1 <;> (simp [hlt]; omega)
                  rw [hcc_eq, show BitVec.zeroExtend 64 (0x70#32 : BitVec 32) = 112#64 from rfl, hslot_eq]
                  repeat ir_step_mem
                  dsimp only [genCells]
                  ir_alloca_reclaim (ab 0) [16, 16, 16, 16, 16, 16]
                  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
                    show BitVec.zeroExtend 64 (0x20#32 : BitVec 32) = 32#64 from rfl]
                  ir_sep_rw [join_u64_pair slotPtr 32#64 pNextS]
                  ir_sep_rw [join_u64_pair (slotPtr + 32#64) pPrevS 0#64]
                  ir_sep_rw [join_u64_pair (slotPtr + 56#64) 32#64 pNextR]
                  ir_sep_rw [join_u64_pair (slotPtr + 88#64) pPrevR 0#64]
                  have hep_new := pack_new_chainEpochOwn m.Block slotPtr pNextS pPrevS pNextR pPrevR
                    genr8r padS padR ch.dir hslot_bnd hgen_len hpadS hpadR
                    hpNextS_ne hpNextS_bnd hpPrevS_ne hpPrevS_bnd hpNextR_ne hpNextR_bnd hpPrevR_ne hpPrevR_bnd
                  have hlen1 : BitVec.ofNat 64 ch.links.length + (1 : BitVec 64) = BitVec.ofNat 64 (ch.links.length + 1) :=
                    (BitVec.ofNat_add ch.links.length 1).symm
                  rw [hlen1]
                  ir_sep_apply hep_new
                  ir_sep_apply hvd_pack
                  ir_sep_apply (pack_chain_after_addEpoch m.Block selfPtr pRoot ch es.epoch (genr8r.take 32)
                    (ch.links ++ [newLink]) padChain hself_bnd hpadChain hnr_hdr_bnd (by simp [hgen_len]) hpRoot_ne hpRoot_bnd)
                  ir_sep_apply (uninit_of_u64x4_bupd esPtr (BitVec.ofNat 64 capES) ptrES
                    (BitVec.ofNat 64 es.secret.length) es.epoch)
                  ir_steps
                  ir_branch hcapES0
                  · have hcapES_z : capES = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcapES0)
                    have hes_nil : es.secret = [] := List.eq_nil_of_length_eq_zero (by omega)
                    have hvtES : (ptsTo ptrES .full es.secret ∗ VecTail m.Block capES ptrES es.secret.length) = emp := by
                      rw [hcapES_z, hes_nil]; dsimp only [VecTail]; simp [AtomSep.ptsTo_nil]
                    ir_sep_rw [hvtES]
                    ir_enter; dsimp only [tailPost, abiCallPost, chainAddEpochSpec]
                    simp only [hadd_ok, newLink]
                    exact AtomSep.Entails.trans (by sep_cancel : _ ⊢ (ChainOwn m.Block selfPtr .full _ ∗ ptsToUninit esPtr 32 ∗ m.Heap _ _) ∗ ptsToUninit (ab 0) 96 ∗ emp)
                      (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl))
                  · have hcapES_ne : capES ≠ 0 := fun hz => by subst hz; simp at hcapES0
                    ir_sep_apply (uninit_of_vec_full m.Block ptrES hes_le_cap (by omega) hcapES_ne)
                    ir_enter; dsimp only [spqrChainAddEpochIR]
                    refine VDec.IR.wpTerm_tailCall_alloca_post_rw
                      (spec := abiCallSpec 3 1 (freeBlockNoRefundSpec m.Heap m.Block ptrES capES
                        (physAvail - chainAddEpochPhysCost ch.links.length)
                        (slotsAvail - chainAddEpochSlotsCost ch.links.length) freeStackNeed))
                      (R := ChainOwn m.Block selfPtr .full { ch with currentEpoch := es.epoch, nextRoot := genr8r.take 32, links := ch.links ++ [newLink] } ∗ ptsToUninit esPtr 32)
                      ⟨ptrES, capES, physAvail - chainAddEpochPhysCost ch.links.length,
                        slotsAvail - chainAddEpochSlotsCost ch.links.length, rfl⟩
                      (by ir_abi_simp; dsimp only [freeBlockNoRefundSpec, VDec.IR.allocasUninit]
                          exact AtomSep.Entails.trans (by sep_cancel)
                            (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hptrES_ne⟩ Entails.rfl)))
                      (fun _ => rfl) fun rv => ?_
                    dsimp only [abiCallSpec, VDec.IR.IRCallSpec.post, tailPost, abiCallPost, freeBlockNoRefundSpec, chainAddEpochSpec]
                    rcases rv with _ | ⟨v0, _ | _⟩
                    · exact AtomSep.pure_sepConj_elim_left False.elim
                    · cases v0 with
                      | i64 r0 =>
                        simp only [hadd_ok, newLink]
                        exact pure_sepConj_intro_left trivial (by sep_perm)
                      | i32 _ | v128 _ | flags _ =>
                        exact AtomSep.pure_sepConj_elim_left False.elim
                    · cases v0 <;> exact AtomSep.pure_sepConj_elim_left False.elim
                ir_enter
                have hne0 : ConditionHolds CondCode.NE (AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 : BitVec 32))) 0#32) = false := by decide
                have hne1 : ConditionHolds CondCode.NE (AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) 0#32) = true := by decide
                cases hdir : ch.dir <;> (
                  simp only [Direction.toI32]
                  dsimp only [genCells]
                  ir_steps
                  simp (config := { failIfUnchanged := false }) only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
                  ir_steps
                  ir_shim
                  ir_alloc m, pa3, sa3, allocStackNeed,
                    ⟨by decide, by decide, by decide, by decide,
                      by dsimp only [pa3, pa2, pa1, chainAddEpochPhysCost] at *; omega,
                      by dsimp only [sa3, sa2, sa1, chainAddEpochSlotsCost] at *; omega⟩ with pPrevR
                  ir_pure_left ⟨hpPrevR_ne, _, _, hpPrevR_bnd⟩; rw [hreq72] at hpPrevR_bnd ⊢
                  ir_steps; ir_branch hnz3
                  · exfalso; exact hpPrevR_ne (by simpa using hnz3)
                  · -- B8: alloc(32) -> pNextR
                    ir_enter; ir_shim
                    ir_alloc m, pa4, sa4, allocStackNeed,
                      ⟨by decide, by decide, by decide, by decide,
                        by dsimp only [pa4, pa3, pa2, pa1, chainAddEpochPhysCost] at *; omega,
                        by dsimp only [sa4, sa3, sa2, sa1, chainAddEpochSlotsCost] at *; omega⟩ with pNextR
                    ir_pure_left ⟨hpNextR_ne, _, _, hpNextR_bnd⟩; rw [hreq32] at hpNextR_bnd ⊢
                    ir_steps; ir_branch hnz4
                    · exfalso; exact hpNextR_ne (by simpa using hnz4)
                    · -- B9: copy recv slice -> pNextR, check linksLen == cap0 -> B13 or B10
                                          -- Now run B9: open VecDequeChainEpochOwn -> cap0, copy recv slice -> pNextR, branch on len == cap0
                                          rw [vecDequeChainEpochOwn_eq_exists_cap]
                                          ir_exists cap0
                                          dsimp only [VecDequeChainEpochWithCapOwn]
                                          ir_exists head0; ir_exists buf0
                                          ir_pure_left ⟨hhdr0_bnd, hle0, hcap0_63, hhd0_z, hhd0_lt, hbuf0_ne, hbuf0_al, hbuf0_bnd⟩
                                          have hpack_vd0 := pack_vecDequeWithCap m.Block selfPtr buf0 cap0 head0 ch.links
                                            hhdr0_bnd hle0 hcap0_63 hhd0_z hhd0_lt hbuf0_ne hbuf0_al hbuf0_bnd
                                          simp only [↓reduceIte] at hpack_vd0
                                          ir_enter; ir_steps
                                          simp (config := { failIfUnchanged := false }) only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
                                          repeat ir_step_mem
                                          first | ir_sep_rw [join_u128_copy pNextS genr8r 32] | ir_sep_rw [join_u128_copy pNextS genr8r 64]
                                          first | ir_sep_rw [join_u128_copy pNextR genr8r 64] | ir_sep_rw [join_u128_copy pNextR genr8r 32]
                                          ir_steps
                                          have hpa5_ge : physAvail - chainAddEpochPhysCost ch.links.length ≤ pa5 - vecDequeGrowPhysCost ch.links.length := by
                                            dsimp only [pa5, pa4, pa3, pa2, pa1, chainAddEpochPhysCost]; omega
                                          have hsa5_ge : slotsAvail - chainAddEpochSlotsCost ch.links.length ≤ sa5 - vecDequeGrowSlotsCost ch.links.length := by
                                            dsimp only [sa5, sa4, sa3, sa2, sa1, chainAddEpochSlotsCost]; omega
                                          ir_branch heq_cap
                                          · -- B13: links.length == cap0 -> call grow!
                                            have hlen_eq : ch.links.length = cap0 := by
                                              have hsub : BitVec.ofNat 64 ch.links.length = BitVec.ofNat 64 cap0 := by
                                                simpa using heq_cap
                                              have ht := congrArg BitVec.toNat hsub
                                              simp only [BitVec.toNat_ofNat] at ht; omega
                                            ir_sep_apply hpack_vd0
                                            ir_enter
                                            apply VDec.IR.wpOps_call0 (spec := abiCallSpec 1 0
                                              (vecDequeChainEpochGrowSpec m.Heap m.Block selfPtr cap0 ch.links pa5 sa5 allocStackNeed reallocStackNeed))
                                            · exact ⟨selfPtr, cap0, pa5, sa5, rfl⟩
                                            · ir_abi_simp; dsimp only [vecDequeChainEpochGrowSpec]
                                              exact AtomSep.Entails.trans (by sep_perm)
                                                (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left
                                                  ⟨rfl, by rw [← hlen_eq]; exact hmax_grow,
                                                    by dsimp only [pa5, pa4, pa3, pa2, pa1, chainAddEpochPhysCost] at *; rw [← hlen_eq]; omega,
                                                    by dsimp only [sa5, sa4, sa3, sa2, sa1, chainAddEpochSlotsCost] at *; rw [← hlen_eq]; omega⟩ Entails.rfl))
                                            ir_abi_simp; dsimp only [abiCallPost, vecDequeChainEpochGrowSpec]
                                            dsimp only [VecDequeChainEpochWithCapOwn]
                                            ir_exists headG; ir_exists bufG
                                            ir_pure_left ⟨hhdrG_bnd, hleG, hcapG_63, hhdG_z, hhdG_lt, hbufG_ne, hbufG_al, hbufG_bnd⟩
                                            have hpack_vdG := pack_vecDequeWithCap m.Block selfPtr bufG (rawVecGrowOneCap cap0) headG ch.links
                                              hhdrG_bnd hleG hcapG_63 hhdG_z hhdG_lt hbufG_ne hbufG_al hbufG_bnd
                                            ir_steps
                                            ir_sep_apply hpack_vdG
                                            have hgt_grow : ch.links.length < rawVecGrowOneCap cap0 := by
                                              rw [← hlen_eq]; dsimp only [rawVecGrowOneCap]; simp only [Nat.max_def]; split <;> omega
                                            have hgrow_eq : vecDequeGrowPhysCost cap0 = vecDequeGrowPhysCost ch.links.length ∧
                                                vecDequeGrowSlotsCost cap0 = vecDequeGrowSlotsCost ch.links.length := by
                                              rw [hlen_eq]; exact ⟨rfl, rfl⟩
                                            have hhm := m.Heap_mono (hgrow_eq.1 ▸ hpa5_ge) (hgrow_eq.2 ▸ hsa5_ge)
                                            ir_sep_apply hhm
                                            have hB10' := hB10 pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd (rawVecGrowOneCap cap0) hgt_grow
                                            dsimp only [newLink, Direction.switch, Chain.cedForDirection, ChainEpochDirection.new, genCells] at hB10'
                                            simp only [hdir, Direction.toI32] at hB10'
                                            rw [hgen_23, hgen_45]
                                            exact VDec.IR.IRReaches.conseq (by sep_perm) hB10'
                                          · -- Direct to B10: links.length < cap0
                                            have hlt_cap : ch.links.length < cap0 := by
                                              by_contra hge
                                              have heq : ch.links.length = cap0 := by omega
                                              subst heq; simp at heq_cap
                                            ir_sep_apply hpack_vd0
                                            have hhm := m.Heap_mono (by omega : physAvail - chainAddEpochPhysCost ch.links.length ≤ pa5)
                                              (by omega : slotsAvail - chainAddEpochSlotsCost ch.links.length ≤ sa5)
                                            ir_sep_apply hhm
                                            have hB10' := hB10 pPrevR pNextR hpPrevR_ne hpPrevR_bnd hpNextR_ne hpNextR_bnd cap0 hlt_cap
                                            dsimp only [newLink, Direction.switch, Chain.cedForDirection, ChainEpochDirection.new, genCells] at hB10'
                                            simp only [hdir, Direction.toI32] at hB10'
                                            rw [hgen_23, hgen_45]
                                            exact VDec.IR.IRReaches.conseq (by sep_perm) hB10')
          -- Now run B3 -> B5 or B4 -> B5
          ir_enter; repeat ir_step_mem
          ir_sep_rw [join_u128_copy pRoot genr8r 0]; rw [hgen_01]
          ir_steps
          ir_branch hcapNR0
          · have hcapNR_z : capNR = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcapNR0)
            have hnr_nil : ch.nextRoot = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hvt0 : (ptsTo ptrNR .full ch.nextRoot ∗ VecTail m.Block capNR ptrNR ch.nextRoot.length) = emp := by
              rw [hcapNR_z, hnr_nil]; dsimp only [VecTail]; simp [AtomSep.ptsTo_nil]
            ir_sep_rw [hvt0]
            exact VDec.IR.IRReaches.conseq (by dsimp only [genCells]; rw [show ch.currentEpoch + (1 : BitVec 64) = es.epoch from hes_ep.symm]; sep_cancel) hB5
          · have hcapNR_ne : capNR ≠ 0 := fun hz => by subst hz; simp at hcapNR0
            ir_sep_apply (uninit_of_vec_full m.Block ptrNR hnr_le_cap (by omega) hcapNR_ne)
            ir_enter
            ir_call (freeBlockNoRefundSpec m.Heap m.Block ptrNR capNR pa1 sa1 freeStackNeed) with rvD0
            · ir_steps; exact VDec.IR.IRReaches.conseq (by dsimp only [genCells]; rw [show ch.currentEpoch + (1 : BitVec 64) = es.epoch from hes_ep.symm]; sep_cancel) hB5
            · exact ⟨ptrNR, capNR, pa1, sa1, rfl⟩
      · exact ⟨physAvail, slotsAvail, ptrNR, ptrES, ab 0, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl,
          by simp [callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, spqrChainAddEpochMachCFG, chainAddEpochInfoAtom]; rfl,
          by decide, rfl, rfl, by decide, hnr_lt60, hes_lt60, by decide,
          by omega, by omega,
          by have : chainAddEpochInfo.length = 36 := by decide
             have : chainAddEpochInfoAtom.size = 36 := rfl
             omega,
          by omega⟩

end ChainAddEpochProof

end LibsignalBinary.Proofs.Spqr.ChainAddEpoch
