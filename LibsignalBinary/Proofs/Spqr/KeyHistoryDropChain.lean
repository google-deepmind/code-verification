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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropChain1Decomp

/-!
# SPQR v1.6.0 `spqr::chain::Chain` Drop Glue (`LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain`)

Proves the `0-sorry` `AbiCallOk` contract `drop_chain_atom_ok` for
`core::ptr::drop_in_place<spqr::chain::Chain>` in `LibsignalBinary` via ProofLib V5.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_mono_left bupd_frame_r bupd_intro bupd_mono bupd_sep_pair
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId BlockId SymId Val wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64CallCfg Arm64EnvCtx)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgTerm_tailCall_ext_gpr0_bupd
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochSliceOwn VecDequeChainEpochOwn ChainOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropChainAtom dropSliceChainEpochAtom SpqrChainPlacement SpqrChainCodeCtx addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec dealloc_no_refund_ok uninit_of_vecHdr24
  lsl7_sub_lsl4 ofNat64_sub madd_112_eq
  dropSliceChainEpochSpec drop_slice_chain_epoch_atom_ok
)
open GeneratedLean.VDec.SpqrV5DropChain1Decomp (
  spqrDropChain1_cc spqrDropChain1_ccTable spqrDropChain1_hints
  spqrDropChain1_l2 spqrDropChain1_lowerSoundWith
)

/-! ## 1. Pure/SL Helpers & Empty-Slice Contract -/

private theorem bv64_ofNat_beq_zero_false {n : Nat} (hlt : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h
  have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.zero_mod] at htn
  exact hne htn

private theorem pure_sep_elim {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q :=
  AtomSep.sepImp_elim (AtomSep.pure_elim fun hp =>
    AtomSep.sepImp_intro (by rw [AtomSep.emp_sepConj]; exact h hp))

private theorem merge_uninit_112 (base : BitVec 64) (a b : Nat) (h : (a + b) * 112 ≤ 2 ^ 64) :
    (ptsToUninit base (a * 112) ∗ ptsToUninit (base + BitVec.ofNat 64 (a * 112)) (b * 112)) =
      ptsToUninit base ((a + b) * 112) := by
  rw [← ptsToUninit_add (by omega), ← Nat.add_mul]

private theorem uninit_of_u64x4 (p w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) ⊢
      |==> ptsToUninit p 32 := by
  have heq :
      (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
        ptsToU64 (p + 0x10#64) .full w2 ∗ ptsToU64 (p + 0x18#64) .full w3) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3) := by
    rw [List.append_assoc, List.append_assoc,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w0).length = 8#64 from rfl,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w1).length = 8#64 from rfl,
      show p + 8#64 + 8#64 = p + 0x10#64 from addr_add_nat_add p 8 8,
      ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 w2).length = 8#64 from rfl,
      show p + 0x10#64 + 8#64 = p + 0x18#64 from addr_add_nat_add p 16 8]; rfl
  rw [heq]
  exact (by simp : (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3).length = 32) ▸
    ptsTo_uninit_of_full p _

private theorem uninit_of_chain_tail32 (ptr ep0 ep1 : BitVec 64)
    (mj mo dir : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    (ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
      ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
      ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 0x38#64) 32 := by
  have heq :
      (ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
        ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
        ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) =
      ptsTo (ptr + 0x38#64) .full
        (leBytes64 ep0 ++ leBytes64 ep1 ++ leBytes32 mj ++ leBytes32 mo ++ leBytes32 dir ++ pad) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes64 ep0).length = 8#64 from rfl,
      show (ptr + 0x38#64) + 8#64 = ptr + 0x40#64 from addr_add_nat_add ptr 56 8,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes64 ep1).length = 8#64 from rfl,
      show (ptr + 0x40#64) + 8#64 = ptr + 0x48#64 from addr_add_nat_add ptr 64 8,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 mj).length = 4#64 from rfl,
      show (ptr + 0x48#64) + 4#64 = ptr + 0x4c#64 from addr_add_nat_add ptr 72 4,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 mo).length = 4#64 from rfl,
      show (ptr + 0x4c#64) + 4#64 = ptr + 0x50#64 from addr_add_nat_add ptr 76 4,
      ptsTo_append (by simp [hpad]), show BitVec.ofNat 64 (leBytes32 dir).length = 4#64 from rfl,
      show (ptr + 0x50#64) + 4#64 = ptr + 0x54#64 from addr_add_nat_add ptr 80 4]; rfl
  rw [heq]
  exact (by simp [hpad] :
    (leBytes64 ep0 ++ leBytes64 ep1 ++ leBytes32 mj ++ leBytes32 mo ++ leBytes32 dir ++ pad).length = 32) ▸
    ptsTo_uninit_of_full (ptr + 0x38#64) _

private theorem uninit_of_vec_buf (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hle]; exact Entails.rfl

private theorem uninit_of_chain_shell88 (ptr w4 w5 w6 ep0 ep1 : BitVec 64)
    (mj mo dir : BitVec 32) {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    ((|==> ptsToUninit ptr 32) ∗
      ptsToU64 (ptr + 0x20#64) .full w4 ∗ ptsToU64 (ptr + 0x20#64 + 8#64) .full w5 ∗
      ptsToU64 (ptr + 0x20#64 + 16#64) .full w6 ∗
      ptsToU64 (ptr + 0x38#64) .full ep0 ∗ ptsToU64 (ptr + 0x40#64) .full ep1 ∗
      ptsToU32 (ptr + 0x48#64) .full mj ∗ ptsToU32 (ptr + 0x4c#64) .full mo ∗
      ptsToU32 (ptr + 0x50#64) .full dir ∗ ptsTo (ptr + 0x54#64) .full pad) ⊢
      |==> ptsToUninit ptr 88 := by
  have h12 := bupd_sep_pair (uninit_of_vecHdr24 (ptr + 0x20#64) w4 w5 w6)
    (uninit_of_chain_tail32 ptr ep0 ep1 mj mo dir hpad)
  refine Entails.trans (by sep_frame)
    (Entails.trans (bupd_sep_pair (Entails.rfl (P := |==> ptsToUninit ptr 32)) h12) (bupd_mono ?_))
  have hm1 : (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 0x20#64) 24) = ptsToUninit ptr 56 :=
    (ptsToUninit_add (addr := ptr) (m := 32) (n := 24) (by decide)).symm
  have hm2 : (ptsToUninit ptr 56 ∗ ptsToUninit (ptr + 0x38#64) 32) = ptsToUninit ptr 88 :=
    (ptsToUninit_add (addr := ptr) (m := 56) (n := 32) (by decide)).symm
  rw [← AtomSep.sepConj_assoc, hm1, hm2]; exact Entails.rfl

@[expose] public def dropSliceChainEpochEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

public theorem drop_slice_chain_epoch_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ChainDefs.dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochEmptySpec m.Heap basePtr physAvail slotsAvail freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := dropSliceChainEpochSpec m.Heap m.Block basePtr [] physAvail slotsAvail freeStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (drop_slice_chain_epoch_atom_ok m basePtr [] physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochSpec, ChainEpochSliceOwn]
    refine pure_sep_elim fun ⟨hx0, hx1⟩ => ?_
    rw [AtomSep.emp_sepConj]
    exact AtomSep.assert_pure_left (AtomSep.pure_intro
      ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩)
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]; exact Entails.rfl

/-! ## 2. Polymorphic External Callee Specs & V5 Environment -/

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem dealloc_any_no_refund_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  intro rb0 stackAvail hsp_al hstack
  refine Reaches.mono_pre ?_
    (dealloc_no_refund_ok m rb0.x0 rb0.x1.toNat physAvail slotsAvail freeStackNeed
      hdealloc rb0 stackAvail hsp_al hstack)
  dsimp only [freeAnyNoRefundSpec, freeBlockNoRefundSpec]; sep_frame

private def dropSliceAnySpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ∃ₛ es : List ChainEpoch,
      ⌜rb.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
        rb.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochSliceOwn block rb.x0 .full es ∗ heap physAvail slotsAvail
  post := fun rb _ => ptsToUninit rb.x0 (rb.x1.toNat * 112) ∗ heap physAvail slotsAvail

private theorem drop_slice_any_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceAnySpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  intro rb0 stackAvail hsp_al hstack
  dsimp only [dropSliceAnySpec]
  have hpull :
      (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackAvail ∗
        (∃ₛ es : List ChainEpoch,
          ⌜rb0.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
            rb0.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
          ChainEpochSliceOwn m.Block rb0.x0 .full es ∗ m.Heap physAvail slotsAvail)) ⊢
      (∃ₛ es : List ChainEpoch,
        ⌜rb0.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
          rb0.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp stackAvail ∗
          ChainEpochSliceOwn m.Block rb0.x0 .full es ∗ m.Heap physAvail slotsAvail)) := by
    simp only [AtomSep.sepExists_sepConj_right]; exact AtomSep.sepExists_mono fun _ => by sep_perm
  refine Reaches.mono_pre hpull (Reaches.exists_left fun es => Reaches.pure_left fun ⟨hx1, hlen, hbnd⟩ => ?_)
  have hx1_nat : rb0.x1.toNat = es.length := by
    rw [hx1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
    (drop_slice_chain_epoch_atom_ok m rb0.x0 es physAvail slotsAvail freeStackNeed
      hpl hctx hdealloc rb0 stackAvail hsp_al hstack))
  · dsimp only [dropSliceChainEpochSpec]
    have hpre :
        (ChainEpochSliceOwn m.Block rb0.x0 .full es ∗ m.Heap physAvail slotsAvail) ⊢
        (⌜rb0.x0 = rb0.x0 ∧ rb0.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
          rb0.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
          ChainEpochSliceOwn m.Block rb0.x0 .full es ∗ m.Heap physAvail slotsAvail) :=
      AtomSep.assert_pure_left (AtomSep.pure_intro ⟨rfl, hx1, hlen, hbnd⟩)
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hpre) (by sep_perm))
  · intro pc; dsimp only [dropSliceChainEpochSpec]; rw [hx1_nat]; exact Entails.rfl

private def dropSliceAnyPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [basePtr, lenBv] =>
      ∃ₛ es : List ChainEpoch,
        ⌜lenBv = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
          basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
        ChainEpochSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail
  | _ => ⌜False⌝

private def dropSliceAnyPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [basePtr, lenBv], _ => ptsToUninit basePtr (lenBv.toNat * 112) ∗ m.Heap physAvail slotsAvail
  | _, _ => ⌜False⌝

private def dropChainDeallocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [ptr, reqBv, _] =>
      ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr reqBv.toNat ∗ m.Block ptr reqBv.toNat ∗ m.Heap physAvail slotsAvail
  | _ => ⌜False⌝

private def dropChainDeallocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => m.Heap physAvail slotsAvail

private def dropChainSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr dropSliceChainEpochAtom.id
  | 1 => pl.symAddr rustDeallocSym
  | _ => pl.atomAddr dropChainAtom.id

private def dropChainStackOf (freeStackNeed : Nat) : SymId → Nat
  | 0 => 32 + freeStackNeed
  | 1 => freeStackNeed
  | _ => 80 + freeStackNeed

private def dropChainExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (Arm64EnvCtx.empty (dropChainSymAddr pl) spqrDropChain1_ccTable)
      0 1 (mkV4GprSpec 1 2 0 (dropSliceAnyPre m physAvail slotsAvail)
        (dropSliceAnyPost m physAvail slotsAvail)))
    1 2 (mkV4GprSpec 2 3 0 (dropChainDeallocPre m physAvail slotsAvail)
      (dropChainDeallocPost m physAvail slotsAvail))

private def dropChainProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := spqrDropChain1_l2, cc := 0, abPred := fun _ => True }

private theorem atomVeneers_drop_chain {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrChainPlacement pl) : ctx ⊢ AtomVeneersLoaded dropChainAtom pl := by
  refine Entails.trans (AtomSep.IPM.IpmLogic.affine_elim (L := AtomSep.IPM.instIpmLogicAtomSep) ctx)
    (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hpl.ven_drop_chain_slice1
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hpl.ven_drop_chain_slice2
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hpl.ven_drop_chain_dealloc1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hpl.ven_drop_chain_dealloc2
        · cases hr

private theorem dropChainLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    Arm64ProgLinked onExit ctx dropChainProg (dropChainExt m physAvail slotsAvail)
      (dropChainStackOf freeStackNeed) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded dropChainAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hExtSound : Arm64ExtSound onExit ctx (dropChainExt m physAvail slotsAvail)
      (dropChainStackOf freeStackNeed) .sysv := by
    unfold dropChainExt
    exact arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 3) (nRets := 0)
      (abiSpec := freeAnyNoRefundSpec m.Heap m.Block physAvail slotsAvail freeStackNeed)
      (arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 0)
        (abiSpec := dropSliceAnySpec m.Heap m.Block physAvail slotsAvail freeStackNeed)
        (arm64ExtSound_empty (dropChainSymAddr pl) spqrDropChain1_ccTable (dropChainStackOf freeStackNeed))
        rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (drop_slice_any_ok m physAvail slotsAvail freeStackNeed hpl hctx hdealloc))
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail freeStackNeed hdealloc)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := spqrDropChain1_cc) rfl ?_
  intro envCtx _ _ _ hCalls
  refine arm64NoTpidr_to_with ?_
  have hLower := spqrDropChain1_lowerSoundWith onExit pl ctx envCtx (32 + freeStackNeed)
    (fun d => if d.sym = 0 then 32 + freeStackNeed else freeStackNeed)
    hcode (atomVeneers_drop_chain hpl)
    (by
      intro d hd
      simp only [spqrDropChain1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Nat.le_refl _
      · exact Nat.le_add_left freeStackNeed 32)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [spqrDropChain1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hrt : pl.resolveTarget (.atom dropSliceChainEpochAtom.id 0) 0 =
            pl.atomAddr dropSliceChainEpochAtom.id := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact hrt.symm ▸ hCalls 0 1 calleeCc sig spec hcc hsig hcall
      · refine ⟨rfl, ?_⟩
        have hrt : pl.resolveTarget (.sym rustDeallocSym false) 0 = pl.symAddr rustDeallocSym := by
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact hrt.symm ▸ hCalls 1 2 calleeCc sig spec hcc hsig hcall)
  have hsn : spqrDropChain1_hints.frameSize + (32 + freeStackNeed) =
      dropChainStackOf freeStackNeed 2 := by
    change 48 + (32 + freeStackNeed) = 80 + freeStackNeed; omega
  have haddr : (dropChainExt m physAvail slotsAvail).symAddr 2 = pl.atomAddr dropChainAtom.id := rfl
  rw [haddr, ← hsn]; exact hLower.forget

/-! ## 3. `drop_in_place<spqr::chain::Chain>` V5 WP Proof -/

/-- `AbiSpec` for `core::ptr::drop_in_place<spqr::chain::Chain>(ptr @ x0)`. -/
@[expose] public def dropChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ ChainOwn block ptr .full ch ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit ptr 88 ∗ heap physAvail slotsAvail

private abbrev chainTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (ch : Chain) (pad : List (BitVec 8)) : SepProp :=
  SpqrByteVecOwn block (ptr + 0x20#64) .full ch.nextRoot ∗
  ptsToU64 (ptr + 0x38#64) .full ch.currentEpoch ∗
  ptsToU64 (ptr + 0x40#64) .full ch.sendEpoch ∗
  ptsToU32 (ptr + 0x48#64) .full ch.params.maxJump ∗
  ptsToU32 (ptr + 0x4c#64) .full ch.params.maxOooKeys ∗
  ptsToU32 (ptr + 0x50#64) .full ch.dir.toI32 ∗
  ptsTo (ptr + 0x54#64) .full pad

private abbrev dropChainPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail : Nat) :
    List Val → SepProp :=
  fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit ptr 88 ∗ m.Heap physAvail slotsAvail)

private abbrev dropChainWpBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropChainProg (dropChainExt m physAvail slotsAvail)
    cfg (fun o _ => onExit o)) .erased (dropChainExt m physAvail slotsAvail) cfg
    spqrDropChain1_l2 ab post post (fun o _ => onExit o) blkId args

private theorem pack_drop_slice_pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (basePtr lenBv : BitVec 64) (es : List ChainEpoch)
    (hlen : lenBv = BitVec.ofNat 64 es.length) (hlt : es.length < 2 ^ 63)
    (hbnd : basePtr.toNat + es.length * 112 ≤ 2 ^ 64) :
    (ChainEpochSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail) ⊢
      dropSliceAnyPre m physAvail slotsAvail [basePtr, lenBv] := by
  dsimp only [dropSliceAnyPre]
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ es)
  exact AtomSep.assert_pure_left (AtomSep.pure_intro ⟨hlen, hlt, hbnd⟩)

private theorem drop_chain_b7_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {pad : List (BitVec 8)} (hpad : pad.length = 4) :
    ((|==> ptsToUninit ptr 32) ∗ chainTail m.Block ptr ch pad ∗ m.Heap physAvail slotsAvail) ⊢
      dropChainWpBlk m physAvail slotsAvail cfg ab (dropChainPost m ptr physAvail slotsAvail)
        7 [.int .w64 ptr] := by
  dsimp only [chainTail, SpqrByteVecOwn]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_comm (|==> ptsToUninit ptr 32)]; simp only [AtomSep.sepConj_assoc]
  refine pure_sep_elim fun ⟨_, hle, hcap63, hbuf_ne, hbuf_bnd⟩ => ?_
  dsimp only [dropChainWpBlk]; prog_enter; prog_steps_block
  by_cases hc0 : cap = 0
  · subst hc0; simp only [ite_true, AtomSep.emp_sepConj]
    prog_branch_true; prog_enter; prog_steps_block
    dsimp only [dropChainPost, matchGprList]
    have hsh := uninit_of_chain_shell88 ptr 0#64 bufPtr (BitVec.ofNat 64 ch.nextRoot.length)
      ch.currentEpoch ch.sendEpoch ch.params.maxJump ch.params.maxOooKeys ch.dir.toI32 hpad
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hsh) (bupd_frame_r _ _))
  · simp only [hc0, ite_false, ite_true]
    simp only [bv64_ofNat_beq_zero_false (by omega) hc0, Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine wpProgTerm_tailCall_ext_gpr0_bupd
      (P := dropChainProg) (ext := dropChainExt m physAvail slotsAvail)
      (sym := 1) (cc := 2) (nArgs := 3)
      (preFn := dropChainDeallocPre m physAvail slotsAvail)
      (postFn := dropChainDeallocPost m physAvail slotsAvail)
      (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64]) (F := ptsToUninit ptr 88)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
    · dsimp only [dropChainDeallocPre]; rw [hcap_toNat]
      have hpair := bupd_sep_pair (uninit_of_vec_buf bufPtr ch.nextRoot cap hle (by omega))
        (uninit_of_chain_shell88 ptr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 ch.nextRoot.length)
          ch.currentEpoch ch.sendEpoch ch.params.maxJump ch.params.maxOooKeys ch.dir.toI32 hpad)
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hpair) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      exact Entails.trans (AtomSep.assert_pure_left (AtomSep.pure_intro hbuf_ne)) (by sep_perm)
    · dsimp only [dropChainDeallocPost, dropChainPost, matchGprList]
      exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem drop_chain_b5_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr bufPtr : BitVec 64) (cap : Nat)
    (endIdx startIdx secondLen : BitVec 64) (es1 es2 : List ChainEpoch) (w2 w3 : BitVec 64)
    (ch : Chain) (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    {pad : List (BitVec 8)} (hpad : pad.length = 4) (Rem : SepProp)
    (hcap63 : cap * 112 < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hes1_eq : endIdx - startIdx = BitVec.ofNat 64 es1.length)
    (hes2_eq : secondLen = BitVec.ofNat 64 es2.length)
    (hes1_lt : es1.length < 2 ^ 63) (hes2_lt : es2.length < 2 ^ 63)
    (hbnd1 : (bufPtr + startIdx * 0x70#64).toNat + es1.length * 112 ≤ 2 ^ 64)
    (hbnd2 : bufPtr.toNat + es2.length * 112 ≤ 2 ^ 64)
    (hmerge : cap ≠ 0 →
      (ptsToUninit (bufPtr + startIdx * 0x70#64) (es1.length * 112) ∗
        ptsToUninit bufPtr (es2.length * 112) ∗ Rem) ⊢
        ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112))
    (hzero : cap = 0 →
      (ptsToUninit (bufPtr + startIdx * 0x70#64) (es1.length * 112) ∗
        ptsToUninit bufPtr (es2.length * 112) ∗ Rem) ⊢ AtomSep.emp) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 0x10#64) .full w2 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
      ChainEpochSliceOwn m.Block (bufPtr + startIdx * 0x70#64) .full es1 ∗
      ChainEpochSliceOwn m.Block bufPtr .full es2 ∗ Rem ∗
      chainTail m.Block ptr ch pad ∗ m.Heap physAvail slotsAvail) ⊢
      dropChainWpBlk m physAvail slotsAvail cfg ab (dropChainPost m ptr physAvail slotsAvail)
        5 [.int .w64 endIdx, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap),
           .int .w64 startIdx, .int .w64 secondLen] := by
  dsimp only [dropChainWpBlk]; prog_enter; prog_steps_block
  have hExt0 : (dropChainExt m physAvail slotsAvail).calls 0 1
      (mkV4GprSpec 1 2 0 (dropSliceAnyPre m physAvail slotsAvail)
        (dropSliceAnyPost m physAvail slotsAvail)) :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
  have hes1_nat : (endIdx - startIdx).toNat = es1.length := by
    rw [hes1_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hes2_nat : secondLen.toNat = es2.length := by
    rw [hes2_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wpProgOps_call_ext_gpr0
    (P := dropChainProg) (ext := dropChainExt m physAvail slotsAvail)
    (sym := 0) (cc := 1) (nArgs := 2)
    (preFn := dropSliceAnyPre m physAvail slotsAvail)
    (postFn := dropSliceAnyPost m physAvail slotsAvail)
    (xs := [bufPtr + startIdx * 0x70#64, endIdx - startIdx])
    (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 0x10#64) .full w2 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
      ChainEpochSliceOwn m.Block bufPtr .full es2 ∗ Rem ∗ chainTail m.Block ptr ch pad)
    rfl hExt0 rfl rfl
    (Entails.trans (by sep_perm) (sepConj_mono_left _
      (pack_drop_slice_pre m physAvail slotsAvail _ _ es1 hes1_eq hes1_lt hbnd1))) ?_
  dsimp only [dropSliceAnyPost]; rw [hes1_nat]; prog_steps_block
  refine wpProgOps_call_ext_gpr0
    (P := dropChainProg) (ext := dropChainExt m physAvail slotsAvail)
    (sym := 0) (cc := 1) (nArgs := 2)
    (preFn := dropSliceAnyPre m physAvail slotsAvail)
    (postFn := dropSliceAnyPost m physAvail slotsAvail)
    (xs := [bufPtr, secondLen])
    (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 0x10#64) .full w2 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
      ptsToUninit (bufPtr + startIdx * 0x70#64) (es1.length * 112) ∗ Rem ∗
      chainTail m.Block ptr ch pad)
    rfl hExt0 rfl rfl
    (Entails.trans (by sep_perm) (sepConj_mono_left _
      (pack_drop_slice_pre m physAvail slotsAvail _ _ es2 hes2_eq hes2_lt hbnd2))) ?_
  dsimp only [dropSliceAnyPost]; rw [hes2_nat]; prog_steps_block
  by_cases hc0 : cap = 0
  · prog_branch_true by subst hc0; rfl
    have hu4 := uninit_of_u64x4 ptr (BitVec.ofNat 64 cap) bufPtr w2 w3
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (AtomSep.sepConj_mono (hzero hc0) hu4)) ?_)
    rw [AtomSep.emp_sepConj]
    exact Entails.trans (by sep_perm) (drop_chain_b7_wp m ptr ch physAvail slotsAvail cfg ab hpad)
  · simp only [bv64_ofNat_beq_zero_false (by omega) hc0, Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    have hsz : ((BitVec.ofNat 64 cap) <<< 7) - ((BitVec.ofNat 64 cap) <<< 4) =
        BitVec.ofNat 64 (cap * 112) := by simpa using lsl7_sub_lsl4 hcap63
    have hsz_nat : (BitVec.ofNat 64 (cap * 112)).toNat = cap * 112 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine wpProgOps_call_ext_gpr0
      (P := dropChainProg) (ext := dropChainExt m physAvail slotsAvail)
      (sym := 1) (cc := 2) (nArgs := 3)
      (preFn := dropChainDeallocPre m physAvail slotsAvail)
      (postFn := dropChainDeallocPost m physAvail slotsAvail)
      (xs := [bufPtr, BitVec.ofNat 64 (cap * 112), 8#64])
      (F := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 0x10#64) .full w2 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
        chainTail m.Block ptr ch pad)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hsz]) rfl ?_ ?_
    · dsimp only [dropChainDeallocPre]; rw [hsz_nat]
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (hmerge hc0)) ?_)
      exact Entails.trans (AtomSep.assert_pure_left (AtomSep.pure_intro hbuf_ne)) (by sep_perm)
    · dsimp only [dropChainDeallocPost]; prog_steps 1
      have hu4 := uninit_of_u64x4 ptr (BitVec.ofNat 64 cap) bufPtr w2 w3
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hu4) ?_)
      exact Entails.trans (by sep_perm) (drop_chain_b7_wp m ptr ch physAvail slotsAvail cfg ab hpad)

private theorem drop_chain_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg) :
    (ChainOwn m.Block ptr .full ch ∗ m.Heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased dropChainProg (dropChainExt m physAvail slotsAvail) cfg
        (fun o _ => onExit o) 2 0 [.int .w64 ptr] (dropChainPost m ptr physAvail slotsAvail) := by
  prog_inline; intro ab _
  dsimp only [ChainOwn, VecDequeChainEpochOwn]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun pad => AtomSep.sepExists_elim fun cap =>
    AtomSep.sepExists_elim fun head => AtomSep.sepExists_elim fun bufPtr => ?_
  simp only [AtomSep.sepConj_assoc]
  refine pure_sep_elim fun ⟨_, hpad⟩ =>
    pure_sep_elim fun ⟨_, hlen_le, hcap63, _, hhd_lt_fn, hbuf_ne, _, hbuf_bnd⟩ => ?_
  prog_enter; prog_steps_block
  by_cases hlen0 : ch.links.length = 0
  · have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero hlen0
    prog_branch_true by rw [hlen0]; rfl
    prog_enter; prog_steps 2; rw [hlen0]
    by_cases hc0 : cap = 0
    · subst hc0; simp only [ite_true]
      refine Entails.trans (by dsimp only [chainTail, ChainEpochSliceOwn]; sep_perm)
        (drop_chain_b5_wp m ptr bufPtr 0 0#64 0#64 0#64 [] [] (BitVec.ofNat 64 head) 0#64 ch
          physAvail slotsAvail cfg ab hpad AtomSep.emp (by omega) hbuf_ne rfl rfl
          (by decide) (by decide)
          (by simpa using Nat.le_of_lt bufPtr.isLt) (by simpa using Nat.le_of_lt bufPtr.isLt)
          (fun h => absurd rfl h) (fun _ => by simp [ptsToUninit_zero]; exact Entails.rfl))
    · have hhd_le : head ≤ cap := Nat.le_of_lt (hhd_lt_fn (by omega))
      simp only [hc0, hnil, Nat.add_zero, hhd_le, ite_false, ite_true, ChainEpochSliceOwn, AtomSep.emp_sepConj]
      refine Entails.trans (by dsimp only [chainTail, ChainEpochSliceOwn]; sep_perm)
        (drop_chain_b5_wp m ptr bufPtr cap 0#64 0#64 0#64 [] [] (BitVec.ofNat 64 head) 0#64 ch
          physAvail slotsAvail cfg ab hpad
          (ptsToUninit bufPtr (head * 112) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) ((cap - head) * 112) ∗
            m.Block bufPtr (cap * 112))
          hcap63 hbuf_ne rfl rfl (by decide) (by decide)
          (by simpa using Nat.le_of_lt bufPtr.isLt) (by simpa using Nat.le_of_lt bufPtr.isLt)
          (fun _ => by
            simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]
            have hm := merge_uninit_112 bufPtr head (cap - head) (by omega)
            rw [Nat.add_sub_of_le hhd_le] at hm; rw [← hm]; sep_perm)
          (fun h => absurd h hc0))
  · have hc_ne : cap ≠ 0 := by omega
    have hhd_lt : head < cap := hhd_lt_fn (by omega)
    simp only [bv64_ofNat_beq_zero_false (by omega) hlen0, Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    have hult : (BitVec.ofNat 64 head).ult (BitVec.ofNat 64 cap) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : head < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), decide_eq_true_iff]; exact hhd_lt
    simp only [hult, ite_true, BitVec.sub_zero]
    rw [ofNat64_sub (Nat.le_of_lt hhd_lt) (by omega)]
    have hmul : bufPtr + BitVec.ofNat 64 head * 0x70#64 =
        bufPtr + BitVec.ofNat 64 (head * 112) := madd_112_eq bufPtr (k := head) (by omega)
    by_cases hno_wrap : head + ch.links.length ≤ cap
    · simp only [hc_ne, hno_wrap, ite_false, ite_true]
      have hule : (BitVec.ofNat 64 ch.links.length).ule (BitVec.ofNat 64 (cap - head)) = true := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ch.links.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cap - head < 2 ^ 64), decide_eq_true_iff]; omega
      simp only [hule, ite_true]; prog_enter; prog_steps 2
      refine Entails.trans (by dsimp only [chainTail, ChainEpochSliceOwn]; rw [hmul]; sep_perm)
        (drop_chain_b5_wp m ptr bufPtr cap
          (BitVec.ofNat 64 head + BitVec.ofNat 64 ch.links.length) (BitVec.ofNat 64 head) 0#64
          ch.links [] (BitVec.ofNat 64 head) (BitVec.ofNat 64 ch.links.length) ch
          physAvail slotsAvail cfg ab hpad
          (ptsToUninit bufPtr (head * 112) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
              ((cap - (head + ch.links.length)) * 112) ∗ m.Block bufPtr (cap * 112))
          hcap63 hbuf_ne (by bv_omega) rfl (by omega) (by decide)
          (by rw [hmul]; exact ChainDefs.add_ofNat_bound (n1 := head * 112) (n2 := ch.links.length * 112) (by omega))
          (by simpa using Nat.le_of_lt bufPtr.isLt)
          (fun _ => by
            rw [hmul]; simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]
            have hm1 := merge_uninit_112 bufPtr head ch.links.length (by omega)
            have hm2 := merge_uninit_112 bufPtr (head + ch.links.length) (cap - (head + ch.links.length)) (by omega)
            rw [Nat.add_sub_of_le hno_wrap] at hm2; rw [← hm2, ← hm1]; sep_perm)
          (fun h => absurd h hc_ne))
    · simp only [hc_ne, hno_wrap, ite_false]
      have hule : (BitVec.ofNat 64 ch.links.length).ule (BitVec.ofNat 64 (cap - head)) = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : ch.links.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cap - head < 2 ^ 64), decide_eq_false_iff_not]; omega
      simp only [hule, Bool.false_eq_true, ite_false]; prog_enter; prog_steps 2
      have htake_len : (ch.links.take (cap - head)).length = cap - head := List.length_take_of_le (by omega)
      have hdrop_len : (ch.links.drop (cap - head)).length = ch.links.length - (cap - head) := List.length_drop
      refine Entails.trans (by dsimp only [chainTail]; rw [hmul]; sep_perm)
        (drop_chain_b5_wp m ptr bufPtr cap (BitVec.ofNat 64 cap) (BitVec.ofNat 64 head)
          (BitVec.ofNat 64 ch.links.length - BitVec.ofNat 64 (cap - head))
          (ch.links.take (cap - head)) (ch.links.drop (cap - head))
          (BitVec.ofNat 64 head) (BitVec.ofNat 64 ch.links.length) ch
          physAvail slotsAvail cfg ab hpad
          (ptsToUninit (bufPtr + BitVec.ofNat 64 ((ch.links.length - (cap - head)) * 112))
              ((head - (ch.links.length - (cap - head))) * 112) ∗ m.Block bufPtr (cap * 112))
          hcap63 hbuf_ne
          (by rw [htake_len, ofNat64_sub (Nat.le_of_lt hhd_lt) (by omega)])
          (by rw [hdrop_len, ofNat64_sub (by omega) (by omega)])
          (by omega) (by omega)
          (by rw [hmul, htake_len]; exact ChainDefs.add_ofNat_bound (n1 := head * 112) (n2 := (cap - head) * 112) (by omega))
          (by rw [hdrop_len]; omega)
          (fun _ => by
            rw [hmul, htake_len, hdrop_len]
            have hm1 := merge_uninit_112 bufPtr (ch.links.length - (cap - head))
              (head - (ch.links.length - (cap - head))) (by omega)
            have hm2 := merge_uninit_112 bufPtr head (cap - head) (by omega)
            rw [Nat.add_sub_of_le (by omega)] at hm1 hm2; rw [← hm2, ← hm1]; sep_perm)
          (fun h => absurd h hc_ne))

/-- Verified `AbiCallOk` contract for `drop_in_place<spqr::chain::Chain>`. -/
public theorem drop_chain_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropChainAtom.id) ctx
      (dropChainSpec m.Heap m.Block ptr ch physAvail slotsAvail freeStackNeed) := by
  have hLinked := dropChainLinked m physAvail slotsAvail freeStackNeed hpl hctx hdealloc
  refine AbiCallOk.elim_post_bupd ?_
  refine abiCallOk_of_wpProgCall_gpr
    (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 0) (tp := 0#64)
    (abiSpec := { dropChainSpec m.Heap m.Block ptr ch physAvail slotsAvail freeStackNeed with
      post := fun _ _ => |==> (ptsToUninit ptr 88 ∗ m.Heap physAvail slotsAvail) })
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [x0] => ⌜x0 = ptr⌝ ∗ ChainOwn m.Block ptr .full ch ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit ptr 88 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  match xs, hlen with
  | [x0], _ =>
    dsimp only [List.map]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (AtomSep.IPM.IpmLogic.affine_elim (L := AtomSep.IPM.instIpmLogicAtomSep) ctx)) ?_
    change (AtomSep.emp ∗ _) ⊢ _; rw [AtomSep.emp_sepConj]
    refine pure_sep_elim fun hx0 => ?_; subst hx0
    exact drop_chain_wp m x0 ch physAvail slotsAvail { tlsBase := 0#64 }

end LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain
