/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistory -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainSendPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `KeyHistory::add` Reserve & Copy Steps (`LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve`)

Proves the three inlined `KeyHistory::add` steps (`0x1f0 .. 0x208`, `0x208 .. 0x198`, and
`0x198 .. 0x1c0`) inside `Chain::recv_key` (`chainRecvKeyAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails ReachesAt
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn ptsTo_nil
)
open AtomSep.Pure (leBytes64_length leBytes128_length)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec
  rustAllocSym rdlAllocSpec rustReallocSym rdlReallocGrowSpec
  rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_le_of_bounds
)
open CryptoGames.HMAC (toBEBytes)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlReallocSpec
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrFinishGrowAtom spqrDoReserveAtom
  doReserveFreshUnifiedSpec_frameX16 doReserveFreshUnifiedSpec_frameX30
  doReserveGrowUnifiedSpec_frameX16 doReserveGrowUnifiedSpec_frameX30
  spqr_do_reserve_fresh_unified_atom_ok spqr_do_reserve_grow_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainRecvKeyAtom SpqrChainPlacement SpqrChainCodeCtx
  length_toBEBytes add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reachesAt_done reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_join_ptsTo reaches_split_ptsTo reaches_split_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (ofNat64_add)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (split_bytes32_as_u128x2)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyPure (
  mallocPhysCost_le_bound reallocPhysCost_le_bound
  mallocSlotsCost_le_36 reallocSlotsCost_le_36
  leBytes32_rev32U32
)

/-- Preserves `x26, x27, x28` and `d8..d15` across `Chain::recv_key` (whose stack frame saves
`x19..x25, x29, x30` and never touches `x26..x28`). -/
abbrev RecvCsPreserved (rb0 rb : AtomSep.MachineRegs) : Prop :=
  AtomSep.CalleeSavedPreserved rb0
    { rb0 with x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, simd := rb.simd }

macro "by_recv_cs" : tactic => `(tactic| (
  run_tac
    Lean.Elab.Tactic.liftMetaTactic1 fun mvarId => do
      let mut toClear : Array Lean.FVarId := #[]
      for ldecl? in (← Lean.MonadLCtx.getLCtx).decls.toArray.reverse do
        if let some ldecl := ldecl? then
          if !ldecl.isImplementationDetail then
            let ty := (← Lean.Meta.whnf (← Lean.instantiateMVars ldecl.type)).cleanupAnnotations
            if ldecl.hasValue then
              if !ty.isConstOf ``AtomSep.MachineRegs then
                toClear := toClear.push ldecl.fvarId
            else
              if !ty.isAppOfArity ``AtomSep.CalleeSavedPreserved 2 then
                toClear := toClear.push ldecl.fvarId
      mvarId.tryClearMany toClear
  refine {
    x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
    d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
    d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_
  }
  all_goals (
    repeat (cases ‹AtomSep.CalleeSavedPreserved _ _›)
    dsimp +zetaDelta only at *
    simp_all +zetaDelta only [])))

/-! ## 1. Pure Bounds & Arithmetic Helpers -/

theorem ctr_ne_max_of_lt {ctr idx : BitVec 32} (hlt : ctr.toNat < idx.toNat) :
    ctr ≠ 0xffffffff#32 := fun heq => by
  have := idx.isLt; subst heq; simp at hlt; omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  KeyHistoryDrop.ofNat64_sub hle ha

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; decide

theorem growCap_u8_le_maxCap {oldCap reqCap maxBase maxCap : Nat}
    (hmaxCap : Nat.max (2 * maxBase) 8 = maxCap)
    (hreq : reqCap ≤ maxBase) (hold : oldCap ≤ maxBase) :
    rawVecGrowCapGen 1 oldCap reqCap ≤ maxCap := by
  subst hmaxCap
  refine rawVecGrowCapGen_le_of_bounds
    (Nat.le_trans (by omega) (Nat.le_max_left _ _))
    (Nat.le_trans (by omega) (Nat.le_max_left _ _)) ?_
  unfold VerifiedLibraries.RustStd.rawVecMinNonZeroCap; simp

/-! ## 2. Step A: 4-Byte Reserve (`0x1f0 .. 0x208`) -/

attribute [local simp]
  doReserveFreshUnifiedSpec_frameX16 doReserveFreshUnifiedSpec_frameX30
  doReserveGrowUnifiedSpec_frameX16 doReserveGrowUnifiedSpec_frameX30

set_option maxHeartbeats 400000 in
theorem recv_prev_reserve4_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {allocStackNeed reallocStackNeed : Nat}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots reallocPhys reallocSlots freeRefund : Nat → Nat)
    (hHeap_mono : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa → heap pa sa ⊢ heap pa' sa')
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
          oldPtr bs oldReq pa sa reallocStackNeed))
    (spF sretPtr linkPtr prevPtr0 : BitVec 64) (cap0 maxBase maxCap paIn saIn sb : Nat)
    (paOut saOut : Nat → Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_al : 112 + allocStackNeed ≤ sb)
    (hsb_re : 112 + reallocStackNeed ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap0_le : prevBs.length ≤ cap0) (hcap0_lt63 : cap0 < 2 ^ 63)
    (hprev0_ne : prevPtr0 ≠ 0#64) (hprev0_bnd : prevPtr0.toNat + cap0 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hmaxCap_le : maxCap ≤ maxReq)
    (hnoop : paOut cap0 ≤ paIn ∧ saOut cap0 ≤ saIn)
    (hfresh : cap0 = 0 →
      let nc := rawVecGrowCapGen 1 0 4
      allocPhys nc ≤ paIn ∧ allocSlots nc ≤ saIn ∧
      paOut nc ≤ paIn - allocPhys nc ∧ saOut nc ≤ saIn - allocSlots nc)
    (hgrow : cap0 ≠ 0 → cap0 < maxBase →
      let nc := rawVecGrowCapGen 1 cap0 (prevBs.length + 4)
      reallocPhys nc ≤ paIn ∧ reallocSlots nc ≤ saIn ∧
      paOut nc ≤ paIn - reallocPhys nc + freeRefund cap0 ∧ saOut nc ≤ saIn - reallocSlots nc)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x30#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx)
    (hx21 : rb.x21 = linkPtr + 0x68#64) (hx22 : rb.x22 = linkPtr)
    (hx23 : rb.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb.x24 = spF + 8#64)
    (hsimd : RecvCsPreserved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x1f0#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap0) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr0 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        (if cap0 = 0 then emp
         else ptsTo prevPtr0 .full prevBs ∗
           ptsToUninit (prevPtr0 + BitVec.ofNat 64 prevBs.length) (cap0 - prevBs.length) ∗
           block prevPtr0 cap0) ∗
        heap paIn saIn)
      (∃ₛ (cap1 : Nat) (prevPtr1 : BitVec 64) (rb1 : AtomSep.MachineRegs),
        ⌜prevBs.length + 4 ≤ cap1 ∧ cap1 < 2 ^ 63 ∧ prevPtr1 ≠ 0#64 ∧
          prevPtr1.toNat + cap1 ≤ 2 ^ 64 ∧
          rb1.sp = spF ∧ rb1.x29 = spF + 0x30#64 ∧
          rb1.x1 = BitVec.ofNat 64 prevBs.length ∧
          rb1.x10 = BitVec.ofNat 64 cap1 ∧
          rb1.x19 = sretPtr ∧ rb1.x20.truncate 32 = idx ∧
          rb1.x21 = linkPtr + 0x68#64 ∧ rb1.x22 = linkPtr ∧
          rb1.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb1.x24 = spF + 8#64 ∧
          rb1.x25 = BitVec.zeroExtend 64 ctr' ∧
          RecvCsPreserved rb0 rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        block prevPtr1 cap1 ∗
        heap (paOut cap1) (saOut cap1)) := by
  unfold ReachesAt
  have hven_res2 := hpl.ven_recv_reserve2
  have hcode_res : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx
      (by unfold SpqrChainCodeCtx LibsignalBinary.Proofs.Spqr.RawVec.SpqrRawVecCodeCtx; sep_cancel)
  have hhdr_bnd : (linkPtr + 0x50#64).toNat + 16 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 80) (n2 := 16) (by omega)
  have hsp8_bnd : (spF + 8#64).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 4) (by omega)
  let w20Full := rb.x20
  have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb : rb = { rb with
      sp := spF, x29 := spF + 0x30#64, x19 := sretPtr, x20 := w20Full,
      x21 := linkPtr + 0x68#64, x22 := linkPtr,
      x23 := BitVec.zeroExtend 64 maxOoo, x24 := spF + 8#64 } := by
    cases rb; dsimp only [w20Full] at *
    simp only [hsp, hx29, hx19, hx21, hx22, hx23, hx24]
  conv in regsOwn rb => rw [hrb]
  have hsub_bv := ofNat64_sub hcap0_le (by omega)
  by_cases hfit4 : 4 ≤ cap0 - prevBs.length
  · have hc0_ne : cap0 ≠ 0 := by omega
    simp only [hc0_ne, ite_false]
    have hls_false : decide (BitVec.ofNat 64 (cap0 - prevBs.length) ≤ 3#64) = false := by
      rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ¬ (cap0 - prevBs.length ≤ 3); omega
    sym_steps to 0x200; conv in regsOwn _ => rw [hsub_bv]
    sym_steps to 0x208; sep_rw [hHeap_mono hnoop.1 hnoop.2]
    sym_bind_regs rb1; apply reachesAt_done rfl; sym_pack_post [cap0, prevPtr0, rb1]
  · have hcap0_small : cap0 < maxBase := by omega
    have hls_true : decide (BitVec.ofNat 64 (cap0 - prevBs.length) ≤ 3#64) = true := by
      rw [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change cap0 - prevBs.length ≤ 3; omega
    have hlen_toNat : (BitVec.ofNat 64 prevBs.length).toNat = prevBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h4_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat = 4 := rfl
    let newCap := rawVecGrowCapGen 1 cap0 (prevBs.length + 4)
    have hnewCap_ge : prevBs.length + 4 ≤ newCap := rawVecGrowCapGen_ge_req 1 cap0 _
    have hnewCap_le_max : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap_eq (by omega) (by omega)
    have hnewCap_req : 1 * newCap ≤ maxReq := by omega
    have hnewCap_lt63 : newCap < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (by omega : newCap ≤ MAX_MALLOC_REQ) max_malloc_req_lt_pow63
    by_cases hc0 : cap0 = 0
    · subst hc0
      have hnil : prevBs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil
      obtain ⟨hfp, hfs, hfop, hfos⟩ := hfresh rfl
      simp only [List.length_nil, Nat.sub_zero, ite_true] at *
      sym_steps to 0x258
      have hmp : allocPhys (1 * newCap) ≤ paIn := by simpa [newCap] using hfp
      have hms : allocSlots (1 * newCap) ≤ saIn := by simpa [newCap] using hfs
      sym_call (spqr_do_reserve_fresh_unified_atom_ok heap block maxReq hmaxReq_le
        allocPhys allocSlots (linkPtr + 0x50#64) prevPtr0 1 1 paIn saIn allocStackNeed
        hcode_res hcode_fg hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc
        hshim (halloc paIn saIn))
      sym_open_inv as ⟨prevPtr1, hp1_ne, _, _, hp1_bnd⟩
      simp (config := { failIfUnchanged := false }) only [Nat.one_mul] at hp1_bnd ⊢
      sym_steps to 0x208
      sep_rw [hHeap_mono (by simpa [newCap] using hfop) (by simpa [newCap] using hfos)]
      sym_bind_regs rb1; apply reachesAt_done rfl; sym_pack_post [newCap, prevPtr1, rb1]
      all_goals first | by_recv_cs | (simp only [ptsTo_nil]; sep_perm)
    · simp only [hc0, ite_false]
      obtain ⟨hgp, hgs, hgop, hgos⟩ := hgrow hc0 hcap0_small
      sym_steps to 0x200; conv in regsOwn _ => rw [hsub_bv]
      sym_steps to 0x258
      have hpre_req : 1 * rawVecGrowCapGen 1 cap0 ((BitVec.ofNat 64 prevBs.length).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat) ≤ maxReq := by
        rw [hlen_toNat, h4_toNat]; exact hnewCap_req
      have hrp : reallocPhys (1 * rawVecGrowCapGen 1 cap0 ((BitVec.ofNat 64 prevBs.length).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat)) ≤ paIn := by
        rw [hlen_toNat, h4_toNat, Nat.one_mul]; exact hgp
      have hrs : reallocSlots (1 * rawVecGrowCapGen 1 cap0 ((BitVec.ofNat 64 prevBs.length).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat)) ≤ saIn := by
        rw [hlen_toNat, h4_toNat, Nat.one_mul]; exact hgs
      rw [show cap0 - prevBs.length = 1 * cap0 - prevBs.length by omega]
      conv in block prevPtr0 cap0 => rw [show cap0 = 1 * cap0 by omega]
      sym_call (spqr_do_reserve_grow_unified_atom_ok heap block maxReq hmaxReq_le
        reallocPhys reallocSlots freeRefund (linkPtr + 0x50#64) prevPtr0 1 1 cap0 prevBs
        paIn saIn reallocStackNeed hcode_res hcode_fg hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_realloc
        (fun oldReq => hrealloc prevPtr0 prevBs oldReq paIn saIn))
      rw [hlen_toNat, h4_toNat]
      sym_open_inv as ⟨prevPtr1, hp1_ne, _, _, hp1_bnd⟩
      simp (config := { failIfUnchanged := false }) only [Nat.one_mul] at hp1_bnd ⊢
      sym_steps to 0x208; sep_rw [hHeap_mono hgop hgos]
      sym_bind_regs rb1; apply reachesAt_done rfl; sym_pack_post [newCap, prevPtr1, rb1]; by_recv_cs

theorem recv_prev_reserve4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {allocStackNeed reallocStackNeed : Nat}
    (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (spF sretPtr linkPtr prevPtr0 : BitVec 64) (cap0 maxBase maxCap pa sa sb : Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_al : 112 + allocStackNeed ≤ sb)
    (hsb_re : 112 + reallocStackNeed ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap0_le : prevBs.length ≤ cap0) (hcap0_lt63 : cap0 < 2 ^ 63)
    (hprev0_ne : prevPtr0 ≠ 0#64) (hprev0_bnd : prevPtr0.toNat + cap0 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ)
    (hpa : 1081344 + maxCap ≤ pa) (hsa : 36 ≤ sa)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x30#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20.truncate 32 = idx)
    (hx21 : rb.x21 = linkPtr + 0x68#64) (hx22 : rb.x22 = linkPtr)
    (hx23 : rb.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb.x24 = spF + 8#64)
    (hsimd : RecvCsPreserved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x1f0#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap0) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr0 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        (if cap0 = 0 then emp
         else ptsTo prevPtr0 .full prevBs ∗
           ptsToUninit (prevPtr0 + BitVec.ofNat 64 prevBs.length) (cap0 - prevBs.length) ∗
           m.Block prevPtr0 cap0) ∗
        m.Heap pa sa)
      (∃ₛ (cap1 : Nat) (prevPtr1 : BitVec 64) (rb1 : AtomSep.MachineRegs),
        ⌜prevBs.length + 4 ≤ cap1 ∧ cap1 < 2 ^ 63 ∧ prevPtr1 ≠ 0#64 ∧
          prevPtr1.toNat + cap1 ≤ 2 ^ 64 ∧
          rb1.sp = spF ∧ rb1.x29 = spF + 0x30#64 ∧
          rb1.x1 = BitVec.ofNat 64 prevBs.length ∧
          rb1.x10 = BitVec.ofNat 64 cap1 ∧
          rb1.x19 = sretPtr ∧ rb1.x20.truncate 32 = idx ∧
          rb1.x21 = linkPtr + 0x68#64 ∧ rb1.x22 = linkPtr ∧
          rb1.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb1.x24 = spF + 8#64 ∧
          rb1.x25 = BitVec.zeroExtend 64 ctr' ∧
          RecvCsPreserved rb0 rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        m.Block prevPtr1 cap1 ∗
        m.Heap (pa - (1081344 + maxCap)) (sa - 36)) :=
  recv_prev_reserve4_unified m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund m.Heap_mono
    hpl hctx hcode hshim halloc hrealloc spF sretPtr linkPtr prevPtr0 cap0 maxBase maxCap pa sa sb
    (fun _ => pa - (1081344 + maxCap)) (fun _ => sa - 36) prevBs ctr' idx maxOoo rb0 rb
    hsp_al hsp_bnd hsb_al hsb_re hlink_bnd hcap0_le hcap0_lt63 hprev0_ne hprev0_bnd hlen_36
    hmaxCap_eq hmaxCap_le ⟨by omega, by omega⟩
    (fun _ => by
      have hle := growCap_u8_le_maxCap hmaxCap_eq (reqCap := 4) (oldCap := 0) (by omega) (by omega)
      have h1 := mallocPhysCost_le_bound (B := maxCap) hle
      have h2 := mallocSlotsCost_le_36 (rawVecGrowCapGen 1 0 4)
      exact ⟨by omega, by omega, by omega, by omega⟩)
    (fun _ hsm => by
      have hle := growCap_u8_le_maxCap hmaxCap_eq (reqCap := prevBs.length + 4) (oldCap := cap0) (by omega) (by omega)
      have h1 := reallocPhysCost_le_bound (B := maxCap) hle
      have h2 := reallocSlotsCost_le_36 (rawVecGrowCapGen 1 cap0 (prevBs.length + 4))
      exact ⟨by omega, by omega, by omega, by omega⟩)
    hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hsimd

/-! ## 3. Step B: 4-Byte Store & 32-Byte Reserve (`0x208 .. 0x198`) -/

set_option maxHeartbeats 400000 in
theorem recv_prev_write4_reserve32_unified {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {reallocStackNeed : Nat}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (hHeap_mono : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa → heap pa sa ⊢ heap pa' sa')
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
          oldPtr bs oldReq pa sa reallocStackNeed))
    (spF sretPtr linkPtr prevPtr1 : BitVec 64) (cap1 maxBase maxCap paIn saIn sb : Nat)
    (paOut saOut : Nat → Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb1 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsb_re : 112 + reallocStackNeed ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap1_ge4 : prevBs.length + 4 ≤ cap1) (hcap1_lt63 : cap1 < 2 ^ 63)
    (hprev1_ne : prevPtr1 ≠ 0#64) (hprev1_bnd : prevPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hmaxCap_le : maxCap ≤ maxReq)
    (hnoop : paOut cap1 ≤ paIn ∧ saOut cap1 ≤ saIn)
    (hgrow : cap1 < maxBase →
      let nc := rawVecGrowCapGen 1 cap1 ((prevBs.length + 4) + 32)
      reallocPhys nc ≤ paIn ∧ reallocSlots nc ≤ saIn ∧
      paOut nc ≤ paIn - reallocPhys nc + freeRefund cap1 ∧ saOut nc ≤ saIn - reallocSlots nc)
    (hsp : rb1.sp = spF) (hx29 : rb1.x29 = spF + 0x30#64)
    (hx1 : rb1.x1 = BitVec.ofNat 64 prevBs.length)
    (hx10 : rb1.x10 = BitVec.ofNat 64 cap1)
    (hx19 : rb1.x19 = sretPtr) (hx20 : rb1.x20.truncate 32 = idx)
    (hx21 : rb1.x21 = linkPtr + 0x68#64) (hx22 : rb1.x22 = linkPtr)
    (hx23 : rb1.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb1.x24 = spF + 8#64)
    (hx25 : rb1.x25 = BitVec.zeroExtend 64 ctr')
    (hsimd : RecvCsPreserved rb0 rb1) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        block prevPtr1 cap1 ∗
        heap paIn saIn)
      (∃ₛ (cap2 : Nat) (prevPtr2 : BitVec 64) (rb2 : AtomSep.MachineRegs),
        ⌜prevBs.length + 36 ≤ cap2 ∧ cap2 < 2 ^ 63 ∧ prevPtr2 ≠ 0#64 ∧
          prevPtr2.toNat + cap2 ≤ 2 ^ 64 ∧
          rb2.sp = spF ∧ rb2.x29 = spF + 0x30#64 ∧
          rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4) ∧
          rb2.x9 = prevPtr2 ∧
          rb2.x19 = sretPtr ∧ rb2.x20.truncate 32 = idx ∧
          rb2.x21 = linkPtr + 0x68#64 ∧ rb2.x22 = linkPtr ∧
          rb2.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb2.x24 = spF + 8#64 ∧
          RecvCsPreserved rb0 rb2⌝ ∗
        ctx ∗ regsOwn rb2 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
          (cap2 - (prevBs.length + 4)) ∗
        block prevPtr2 cap2 ∗
        heap (paOut cap2) (saOut cap2)) := by
  unfold ReachesAt
  have hven_res1 := hpl.ven_recv_reserve1
  have hcode_res : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx
      (by unfold SpqrChainCodeCtx LibsignalBinary.Proofs.Spqr.RawVec.SpqrRawVecCodeCtx; sep_cancel)
  have hhdr_bnd : (linkPtr + 0x50#64).toNat + 16 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 80) (n2 := 16) (by omega)
  let w20Full := rb1.x20
  have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb1 : rb1 = { rb1 with
      sp := spF, x29 := spF + 0x30#64,
      x1 := BitVec.ofNat 64 prevBs.length, x10 := BitVec.ofNat 64 cap1,
      x19 := sretPtr, x20 := w20Full,
      x21 := linkPtr + 0x68#64, x22 := linkPtr,
      x23 := BitVec.zeroExtend 64 maxOoo, x24 := spF + 8#64,
      x25 := BitVec.zeroExtend 64 ctr' } := by
    cases rb1; dsimp only [w20Full] at *
    simp only [hsp, hx29, hx1, hx10, hx19, hx21, hx22, hx23, hx24, hx25]
  conv in regsOwn rb1 => rw [hrb1]
  have hadd4_bv : BitVec.ofNat 64 prevBs.length + 4#64 = BitVec.ofNat 64 (prevBs.length + 4) :=
    ofNat64_add (by omega)
  have hsub1_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (prevBs.length + 4) =
      BitVec.ofNat 64 (cap1 - (prevBs.length + 4)) :=
    ofNat64_sub hcap1_ge4 (by omega)
  refine reaches_split_uninit (prevPtr1 + BitVec.ofNat 64 prevBs.length)
    4 (cap1 - (prevBs.length + 4)) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show prevPtr1 + BitVec.ofNat 64 prevBs.length + BitVec.ofNat 64 4 =
      prevPtr1 + BitVec.ofNat 64 (prevBs.length + 4) from
    addr_add_nat_add prevPtr1 prevBs.length 4]
  have h4_bnd : (prevPtr1 + BitVec.ofNat 64 prevBs.length).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := prevBs.length) (n2 := 4) (by omega)
  sym_steps to 0x218
  conv in regsOwn _ =>
    rw [hadd4_bv, hsub1_bv]
  sym_steps to 0x224
  have hrev_eq : leBytes32
      (BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 ctr'))) =
      toBEBytes 4 ctr' :=
    leBytes32_rev32U32 ctr'
  conv in ptsTo (prevPtr1 + BitVec.ofNat 64 prevBs.length) .full _ => rw [hrev_eq]
  refine reaches_join_ptsTo prevPtr1 prevBs (toBEBytes 4 ctr')
    (by rw [List.length_append, length_toBEBytes]; omega) (by sep_frame; exact Entails.rfl) ?_
  by_cases hfit32 : 32 ≤ cap1 - (prevBs.length + 4)
  · have hhi_true : decide (31#64 < BitVec.ofNat 64 (cap1 - (prevBs.length + 4))) = true := by
      rw [decide_eq_true_iff, BitVec.lt_def, show (31#64 : BitVec 64).toNat = 31 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    sym_steps to 0x198
    sep_rw [hHeap_mono hnoop.1 hnoop.2]
    sym_bind_regs rb2
    apply reachesAt_done rfl
    sym_pack_post [cap1, prevPtr1, rb2]
  · have hhi_false : decide (31#64 < BitVec.ofNat 64 (cap1 - (prevBs.length + 4))) = false := by
      rw [decide_eq_false_iff_not, BitVec.lt_def, show (31#64 : BitVec 64).toNat = 31 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcap1_pos : 1 ≤ cap1 := by omega
    have hcap1_small : cap1 < maxBase := by omega
    obtain ⟨hgp, hgs, hgop, hgos⟩ := hgrow hcap1_small
    let bs4 := prevBs ++ toBEBytes 4 ctr'
    have hbs4_len : bs4.length = prevBs.length + 4 := by
      dsimp only [bs4]; rw [List.length_append, length_toBEBytes]
    have hlen4_toNat : (BitVec.ofNat 64 (prevBs.length + 4)).toNat = prevBs.length + 4 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h32_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
    let newCap := rawVecGrowCapGen 1 cap1 ((prevBs.length + 4) + 32)
    have hnewCap_ge : prevBs.length + 36 ≤ newCap := by
      have h := rawVecGrowCapGen_ge_req 1 cap1 ((prevBs.length + 4) + 32); omega
    have hnewCap_le_max : newCap ≤ maxCap :=
      growCap_u8_le_maxCap hmaxCap_eq (by omega) (by omega)
    have hnewCap_req : 1 * newCap ≤ maxReq := by omega
    have hnewCap_lt63 : newCap < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (by omega : newCap ≤ MAX_MALLOC_REQ) max_malloc_req_lt_pow63
    sym_steps to 0x23c
    rw [← hbs4_len]
    have hpre_req32 :
        1 * rawVecGrowCapGen 1 cap1
            ((BitVec.ofNat 64 bs4.length).toNat +
              (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat) ≤
          maxReq := by
      rw [hbs4_len, hlen4_toNat, h32_toNat]; exact hnewCap_req
    have hrp :
        reallocPhys
            (1 * rawVecGrowCapGen 1 cap1
              ((BitVec.ofNat 64 bs4.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat)) ≤
          paIn := by
      rw [hbs4_len, hlen4_toNat, h32_toNat, Nat.one_mul]; exact hgp
    have hrs :
        reallocSlots
            (1 * rawVecGrowCapGen 1 cap1
              ((BitVec.ofNat 64 bs4.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat)) ≤
          saIn := by
      rw [hbs4_len, hlen4_toNat, h32_toNat, Nat.one_mul]; exact hgs
    have hcall := spqr_do_reserve_grow_unified_atom_ok heap block maxReq hmaxReq_le
      reallocPhys reallocSlots freeRefund (linkPtr + 0x50#64) prevPtr1 1 1 cap1 bs4
      paIn saIn reallocStackNeed hcode_res hcode_fg
      hpl.rawVec.ven_do_res_fg hpl.rawVec.ven_fg_realloc
      (fun oldReq => hrealloc prevPtr1 bs4 oldReq paIn saIn)
    rw [show (cap1 - bs4.length) = 1 * cap1 - bs4.length by omega]
    conv in block prevPtr1 cap1 => rw [show cap1 = 1 * cap1 by omega]
    sym_call hcall
    rw [hbs4_len, hlen4_toNat, h32_toNat]
    sym_open_inv as ⟨prevPtr2, hp2_ne, _, _, hp2_bnd⟩
    simp (config := { failIfUnchanged := false }) only [Nat.one_mul] at hp2_bnd ⊢
    refine reaches_join_ptsTo (linkPtr + 0x58#64)
      (leBytes64 prevPtr2) (leBytes64 (BitVec.ofNat 64 (prevBs.length + 4)))
      (by simp)
      (by
        simp only [leBytes64_length]
        rw [show linkPtr + 0x58#64 + BitVec.ofNat 64 8 = linkPtr + 0x60#64 from
          addr_add_nat_add linkPtr 88 8]
        sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x198
    refine reaches_split_ptsTo (linkPtr + 0x58#64)
      (leBytes64 prevPtr2) (leBytes64 (BitVec.ofNat 64 (prevBs.length + 4)))
      (by simp) (by sep_frame; exact Entails.rfl) ?_
    simp only [leBytes64_length]
    rw [show linkPtr + 0x58#64 + BitVec.ofNat 64 8 = linkPtr + 0x60#64 from
      addr_add_nat_add linkPtr 88 8]
    sep_rw [hHeap_mono hgop hgos]
    sym_bind_regs rb2
    apply reachesAt_done rfl
    dsimp only [bs4]
    sym_pack_post [newCap, prevPtr2, rb2]
    by_recv_cs

theorem recv_prev_write4_reserve32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {reallocStackNeed : Nat}
    (m : MallocngIface onExit pl)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (spF sretPtr linkPtr prevPtr1 : BitVec 64) (cap1 maxBase maxCap pa sa sb : Nat)
    (prevBs : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb1 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsb_re : 112 + reallocStackNeed ≤ sb)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap1_ge4 : prevBs.length + 4 ≤ cap1) (hcap1_lt63 : cap1 < 2 ^ 63)
    (hprev1_ne : prevPtr1 ≠ 0#64) (hprev1_bnd : prevPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hlen_36 : prevBs.length + 36 ≤ maxBase)
    (hmaxCap_eq : Nat.max (2 * maxBase) 8 = maxCap)
    (hmaxCap_le : maxCap ≤ MAX_MALLOC_REQ)
    (hpa : 1081344 + maxCap ≤ pa) (hsa : 36 ≤ sa)
    (hsp : rb1.sp = spF) (hx29 : rb1.x29 = spF + 0x30#64)
    (hx1 : rb1.x1 = BitVec.ofNat 64 prevBs.length)
    (hx10 : rb1.x10 = BitVec.ofNat 64 cap1)
    (hx19 : rb1.x19 = sretPtr) (hx20 : rb1.x20.truncate 32 = idx)
    (hx21 : rb1.x21 = linkPtr + 0x68#64) (hx22 : rb1.x22 = linkPtr)
    (hx23 : rb1.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb1.x24 = spF + 8#64)
    (hx25 : rb1.x25 = BitVec.zeroExtend 64 ctr')
    (hsimd : RecvCsPreserved rb0 rb1) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x208#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb1 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr1 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 prevBs.length) ∗
        ptsTo prevPtr1 .full prevBs ∗
        ptsToUninit (prevPtr1 + BitVec.ofNat 64 prevBs.length) (cap1 - prevBs.length) ∗
        m.Block prevPtr1 cap1 ∗
        m.Heap pa sa)
      (∃ₛ (cap2 : Nat) (prevPtr2 : BitVec 64) (rb2 : AtomSep.MachineRegs),
        ⌜prevBs.length + 36 ≤ cap2 ∧ cap2 < 2 ^ 63 ∧ prevPtr2 ≠ 0#64 ∧
          prevPtr2.toNat + cap2 ≤ 2 ^ 64 ∧
          rb2.sp = spF ∧ rb2.x29 = spF + 0x30#64 ∧
          rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4) ∧
          rb2.x9 = prevPtr2 ∧
          rb2.x19 = sretPtr ∧ rb2.x20.truncate 32 = idx ∧
          rb2.x21 = linkPtr + 0x68#64 ∧ rb2.x22 = linkPtr ∧
          rb2.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb2.x24 = spF + 8#64 ∧
          RecvCsPreserved rb0 rb2⌝ ∗
        ctx ∗ regsOwn rb2 ∗ AtomSep.StackBelow spF sb ∗
        ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (linkPtr + 0x58#64) .full prevPtr2 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
          (cap2 - (prevBs.length + 4)) ∗
        m.Block prevPtr2 cap2 ∗
        m.Heap (pa - (1081344 + maxCap)) (sa - 36)) :=
  recv_prev_write4_reserve32_unified m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund m.Heap_mono
    hpl hctx hcode hrealloc spF sretPtr linkPtr prevPtr1 cap1 maxBase maxCap pa sa sb
    (fun _ => pa - (1081344 + maxCap)) (fun _ => sa - 36) prevBs ctr' idx maxOoo rb0 rb1
    hsp_al hsb_re hlink_bnd hcap1_ge4 hcap1_lt63 hprev1_ne hprev1_bnd hlen_36
    hmaxCap_eq hmaxCap_le ⟨by omega, by omega⟩
    (fun hsm => by
      have hle := growCap_u8_le_maxCap hmaxCap_eq (reqCap := (prevBs.length + 4) + 32)
        (oldCap := cap1) (by omega) (by omega)
      have h1 := reallocPhysCost_le_bound (B := maxCap) hle
      have h2 := reallocSlotsCost_le_36 (rawVecGrowCapGen 1 cap1 ((prevBs.length + 4) + 32))
      exact ⟨by omega, by omega, by omega, by omega⟩)
    hsp hx29 hx1 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hsimd

/-! ## 4. Step C: 32-Byte Key Copy & Loop Back-Edge (`0x198 .. 0x1c0`) -/

set_option maxHeartbeats 400000 in
theorem recv_prev_write32_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretPtr linkPtr prevPtr2 : BitVec 64) (cap2 : Nat)
    (prevBs outKey : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb2 : AtomSep.MachineRegs)
    (_hsp_al : spF.toNat % 16 = 0)
    (_hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (_hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap2_ge36 : prevBs.length + 36 ≤ cap2) (hcap2_lt63 : cap2 < 2 ^ 63)
    (hprev2_bnd : prevPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hout_len : outKey.length = 32)
    (hctr'_lt : ctr'.toNat < idx.toNat)
    (hsp : rb2.sp = spF) (hx29 : rb2.x29 = spF + 0x30#64)
    (hx8 : rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4))
    (hx9 : rb2.x9 = prevPtr2)
    (hx19 : rb2.x19 = sretPtr) (hx20 : rb2.x20.truncate 32 = idx)
    (hx21 : rb2.x21 = linkPtr + 0x68#64) (hx22 : rb2.x22 = linkPtr)
    (hx23 : rb2.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb2.x24 = spF + 8#64)
    (hsimd : RecvCsPreserved rb0 rb2) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
      (ctx ∗ regsOwn rb2 ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsTo (spF + 12#64) .full outKey ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
        ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
          (cap2 - (prevBs.length + 4)) ∗
        block prevPtr2 cap2)
      (∃ₛ rb3 : AtomSep.MachineRegs,
        ⌜rb3.sp = spF ∧ rb3.x29 = spF + 0x30#64 ∧
          rb3.x8.truncate 32 = ctr' ∧
          rb3.x19 = sretPtr ∧ rb3.x20.truncate 32 = idx ∧
          rb3.x21 = linkPtr + 0x68#64 ∧ rb3.x22 = linkPtr ∧
          rb3.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb3.x24 = spF + 8#64 ∧
          RecvCsPreserved rb0 rb3⌝ ∗
        ctx ∗ regsOwn rb3 ∗
        ptsToUninit (spF + 8#64) 36 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 36)) ∗
        ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr' ++ outKey) ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 36))
          (cap2 - (prevBs.length + 36)) ∗
        block prevPtr2 cap2) := by
  unfold ReachesAt
  let w20Full := rb2.x20
  have hw20_tr : w20Full.truncate 32 = idx := hx20
  have hrb2 : rb2 = { rb2 with
      sp := spF, x29 := spF + 0x30#64,
      x8 := BitVec.ofNat 64 (prevBs.length + 4), x9 := prevPtr2,
      x19 := sretPtr, x20 := w20Full,
      x21 := linkPtr + 0x68#64, x22 := linkPtr,
      x23 := BitVec.zeroExtend 64 maxOoo, x24 := spF + 8#64 } := by
    cases rb2; dsimp only [w20Full] at *
    simp only [hsp, hx29, hx8, hx9, hx19, hx21, hx22, hx23, hx24]
  conv in regsOwn rb2 => rw [hrb2]
  have hout_split := split_bytes32_as_u128x2 hout_len
  conv in ptsTo (spF + 12#64) .full outKey => rw [hout_split]
  refine reaches_split_ptsTo (spF + 12#64)
    (leBytes128 (word128OfBytesLE outKey 0))
    (leBytes128 (word128OfBytesLE outKey 16))
    (by simp) (by sep_frame; exact Entails.rfl) ?_
  simp only [leBytes128_length]
  rw [show spF + 12#64 + BitVec.ofNat 64 16 = spF + 28#64 from addr_add_nat_add spF 12 16]
  let dst4 := prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4)
  have hdst4_bnd : dst4.toNat + 32 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := prevBs.length + 4) (n2 := 32) (by omega)
  refine reaches_split_uninit dst4 32 (cap2 - (prevBs.length + 36))
    (by omega) (by dsimp only [dst4]; sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit dst4 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [dst4]
  rw [addr_add_nat_add prevPtr2 (prevBs.length + 4) 16]
  have hadd32_bv : BitVec.ofNat 64 (prevBs.length + 4) + 32#64 =
      BitVec.ofNat 64 (prevBs.length + 36) :=
    ofNat64_add (by omega)
  have hcmn_false : (ctr' + BitVec.truncate 32 1#64 == 0#32) = false :=
    add_one_32_beq_zero_false (ctr_ne_max_of_lt hctr'_lt)
  sym_steps to 0x1c0
  conv in ptsToU64 (linkPtr + 0x60#64) .full _ => simp only [hadd32_bv]
  refine reaches_join_ptsTo dst4
    (leBytes128 (word128OfBytesLE outKey 0))
    (leBytes128 (word128OfBytesLE outKey 16))
    (by simp)
    (by
      dsimp only [dst4]
      simp only [leBytes128_length]
      rw [addr_add_nat_add prevPtr2 (prevBs.length + 4) 16]
      sep_frame; exact Entails.rfl) ?_
  rw [← hout_split]
  refine reaches_join_ptsTo prevPtr2 (prevBs ++ toBEBytes 4 ctr') outKey
    (by simp only [List.length_append, length_toBEBytes, hout_len]; omega)
    (by
      rw [List.length_append, length_toBEBytes]
      dsimp only [dst4]
      sep_frame; exact Entails.rfl) ?_
  rw [show dst4 + BitVec.ofNat 64 32 = prevPtr2 + BitVec.ofNat 64 (prevBs.length + 36) from
    addr_add_nat_add prevPtr2 (prevBs.length + 4) 32]
  refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 12#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 28#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  have hmg : ptsToUninit (spF + 8#64) 36 =
      (ptsToUninit (spF + 8#64) 4 ∗ ptsToUninit (spF + 12#64) 16 ∗ ptsToUninit (spF + 28#64) 16) := by
    have h := ptsToUninit_eq_segments [4, 16, 16] (spF + 8#64) (by decide)
    dsimp only [listNatSum, UninitSegments] at h
    rw [addr_add_nat_add spF 8 4, addr_add_nat_add spF 12 16] at h
    exact h
  sym_bind_regs rb3; apply reachesAt_done rfl
  conv_rhs => rw [hmg]
  sym_pack_post [rb3]; by_recv_cs

theorem recv_prev_write32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretPtr linkPtr prevPtr2 : BitVec 64) (cap2 : Nat)
    (prevBs outKey : List (BitVec 8)) (ctr' idx maxOoo : BitVec 32)
    (rb0 rb2 : AtomSep.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hcap2_ge36 : prevBs.length + 36 ≤ cap2) (hcap2_lt63 : cap2 < 2 ^ 63)
    (hprev2_bnd : prevPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hout_len : outKey.length = 32)
    (hctr'_lt : ctr'.toNat < idx.toNat)
    (hsp : rb2.sp = spF) (hx29 : rb2.x29 = spF + 0x30#64)
    (hx8 : rb2.x8 = BitVec.ofNat 64 (prevBs.length + 4))
    (hx9 : rb2.x9 = prevPtr2)
    (hx19 : rb2.x19 = sretPtr) (hx20 : rb2.x20.truncate 32 = idx)
    (hx21 : rb2.x21 = linkPtr + 0x68#64) (hx22 : rb2.x22 = linkPtr)
    (hx23 : rb2.x23 = BitVec.zeroExtend 64 maxOoo) (hx24 : rb2.x24 = spF + 8#64)
    (hsimd : RecvCsPreserved rb0 rb2) :
    ReachesAt onExit
      (pl.atomAddr chainRecvKeyAtom.id + 0x198#64)
      (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
      (ctx ∗ regsOwn rb2 ∗
        ptsToU32 (spF + 8#64) .full ctr' ∗
        ptsTo (spF + 12#64) .full outKey ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 4)) ∗
        ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr') ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 4))
          (cap2 - (prevBs.length + 4)) ∗
        m.Block prevPtr2 cap2)
      (∃ₛ rb3 : AtomSep.MachineRegs,
        ⌜rb3.sp = spF ∧ rb3.x29 = spF + 0x30#64 ∧
          rb3.x8.truncate 32 = ctr' ∧
          rb3.x19 = sretPtr ∧ rb3.x20.truncate 32 = idx ∧
          rb3.x21 = linkPtr + 0x68#64 ∧ rb3.x22 = linkPtr ∧
          rb3.x23 = BitVec.zeroExtend 64 maxOoo ∧ rb3.x24 = spF + 8#64 ∧
          RecvCsPreserved rb0 rb3⌝ ∗
        ctx ∗ regsOwn rb3 ∗
        ptsToUninit (spF + 8#64) 36 ∗
        ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 (prevBs.length + 36)) ∗
        ptsToU32 (linkPtr + 0x68#64) .full ctr' ∗
        ptsTo prevPtr2 .full (prevBs ++ toBEBytes 4 ctr' ++ outKey) ∗
        ptsToUninit (prevPtr2 + BitVec.ofNat 64 (prevBs.length + 36))
          (cap2 - (prevBs.length + 36)) ∗
        m.Block prevPtr2 cap2) :=
  recv_prev_write32_gen m.Block hcode spF sretPtr linkPtr prevPtr2 cap2 prevBs outKey
    ctr' idx maxOoo rb0 rb2 hsp_al hsp_bnd hlink_bnd hcap2_ge36 hcap2_lt63 hprev2_bnd
    hout_len hctr'_lt hsp hx29 hx8 hx9 hx19 hx20 hx21 hx22 hx23 hx24 hsimd

end LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve
