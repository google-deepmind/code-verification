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
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `VecDeque<ChainEpoch>::grow` (`LibsignalBinary.Proofs.Spqr.KeyHistoryGrow`)

Proves the `0-sorry` `AbiCallOk` contract `vec_deque_chain_epoch_grow_sym_ok` for the exported
symbol `spqrVecDequeChainEpochGrowSym` (`VecDeque<spqr::chain::ChainEpoch>::grow`, 38 instructions)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryGrow

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_elim sepExists_mono sepExists_sepConj_left sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left bupd_frame_l bupd_frame_r bupd_sepExists
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch)
open LibsignalBinary.Proofs.Spqr.Defs (spqrVecDequeChainEpochGrowSym ChainEpochSliceOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochAtom rawVecGrowOneCap
  grow_one_chain_epoch_fresh_sym_ok grow_one_chain_epoch_grow_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainDefs (vecDequeChainEpochGrowAtom SpqrChainPlacement
  SpqrChainCodeCtx VecDequeChainEpochWithCapOwn add_ofNat_bound addr_add_nat_add
  chainEpochSliceOwn_append)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_emp relocatable_ptsTo relocatable_ptsToU32 relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_forget_ptsTo reaches_merge_uninit lsl7_sub_lsl4
  ofNat64_sub decide_ofNat64_le_iff decide_ofNat64_lt_iff madd_112_eq)

/-! ## 1. Spatial Materialization, Relocation, & `bupd`-Post Call Combinators -/

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc
      ((ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_join_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (a b : List (BitVec 8)) (hbnd : (a ++ b).length < 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo p .full a ∗ ptsTo (p + BitVec.ofNat 64 a.length) .full b) ∗ R)
    (hk : Reaches onExit pc (ptsTo p .full (a ++ b) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsTo_append (by simp at hbnd; omega)]; exact Entails.rfl)) hk

theorem reaches_split_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (a b : List (BitVec 8)) (hbnd : (a ++ b).length < 2 ^ 64)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsTo p .full (a ++ b) ∗ R)
    (hk : Reaches onExit pc
      ((ptsTo p .full a ∗ ptsTo (p + BitVec.ofNat 64 a.length) .full b) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsTo_append (by simp at hbnd; omega)]; exact Entails.rfl)) hk

private theorem relocatable_chainEpochDirOwn (block : BitVec 64 → Nat → SepProp)
    (ced : CryptoVerification.LibsignalSpqrV1.ChainEpochDirection) :
    Relocatable 56 (fun p => Defs.ChainEpochDirOwn block p .full ced) := by
  unfold Defs.ChainEpochDirOwn
  apply Relocatable.sepExists; intro pad
  have hcore := Relocatable.bound_left <| Relocatable.pure_left (pad.length = 4) fun hpad =>
    (relocatable_spqrByteVecOwn block ced.next).seq <|
      (relocatable_spqrByteVecOwn block ced.prev.data).seq <|
        (relocatable_ptsToU32 ced.ctr).seq (relocatable_ptsTo pad hpad)
  refine Relocatable.congr (fun p _ => ?_) hcore
  simp only [BitVec.add_assoc]; refine ⟨?_, ?_⟩
  · apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; intro hpad
    exact Carbon.pure_sepConj_intro_left ⟨hp, hpad⟩ (by sep_perm)
  · apply pure_sepConj_elim_left; rintro ⟨hp, hpad⟩
    exact Carbon.pure_sepConj_intro_left hp (Carbon.pure_sepConj_intro_left hpad (by sep_perm))

private theorem relocatable_chainEpochSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ es : List ChainEpoch,
      Relocatable (es.length * 112) (fun p => ChainEpochSliceOwn block p .full es)
  | [] => relocatable_emp
  | e :: es => fun ptr hbnd => by
    have hce : Relocatable 112 (fun p => Defs.ChainEpochOwn block p .full e) :=
      Relocatable.bound_left <|
        (relocatable_chainEpochDirOwn block e.send).seq (relocatable_chainEpochDirOwn block e.recv)
    have hsz : 112 + es.length * 112 = (e :: es).length * 112 := by simp [Nat.succ_mul, Nat.add_comm]
    rw [← hsz] at hbnd ⊢
    exact (hce.seq (relocatable_chainEpochSliceOwn block es)) ptr hbnd

theorem reaches_detach_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (es : List ChainEpoch)
    (hbnd : ptr.toNat + es.length * 112 ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ChainEpochSliceOwn block ptr .full es ∗ R)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = es.length * 112 →
      (∀ dst : BitVec 64, dst.toNat + es.length * 112 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H) ⊢ ChainEpochSliceOwn block dst .full es) →
      Reaches onExit pc ((ptsTo ptr .full bs ∗ H) ∗ R) post) : Reaches onExit pc P post := by
  have hrel := relocatable_chainEpochSliceOwn block es ptr hbnd
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hrel)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  let φ := bs.length = es.length * 112 ∧
    ∀ dst : BitVec 64, dst.toNat + es.length * 112 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ H) ⊢ ChainEpochSliceOwn block dst .full es
  refine Reaches.mono_pre (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ ((ptsTo ptr .full bs ∗ H) ∗ R)) ?_
  apply Reaches.pure_left; rintro ⟨hlen, hrec⟩; exact hk bs H hlen hrec

theorem reaches_reattach_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dst : BitVec 64} {es : List ChainEpoch} {bs : List (BitVec 8)} {H : SepProp}
    (hdst : dst.toNat + es.length * 112 ≤ 2 ^ 64)
    (hrec : ∀ d : BitVec 64, d.toNat + es.length * 112 ≤ 2 ^ 64 →
      (ptsTo d .full bs ∗ H) ⊢ ChainEpochSliceOwn block d .full es)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo dst .full bs ∗ H) ∗ R)
    (hk : Reaches onExit pc (ChainEpochSliceOwn block dst .full es ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (hrec dst hdst))) hk

theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec}
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ |==> spec'.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec' := by
  intro rb cap hsp hle
  apply Reaches.bupd_post
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun _ => ?_)
    (hok rb cap hsp (Nat.le_trans hneed hle))
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  exact sepConj_mono_right _ (hpost rb rb')

/-- `memcpy(dst, src, n)` consuming `ptsTo src .full srcBs` into `ptsToUninit src srcBs.length`. -/
@[expose] def memcpyConsumeSrcSpec (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 srcBs.length ∧ srcBs.length < 2 ^ 64 ∧
      rb.x0.toNat + srcBs.length ≤ 2 ^ 64 ∧
      rb.x1.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 srcBs.length ∗
    ptsTo rb.x1 .full srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsToUninit rb.x1 srcBs.length ∗
    ⌜rb'.x0 = rb.x0⌝

theorem memcpyConsumeSrcSpec_frameX16 (srcBs : List (BitVec 8)) :
    (memcpyConsumeSrcSpec srcBs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memcpyConsumeSrcSpec_frameX30 (srcBs : List (BitVec 8)) :
    (memcpyConsumeSrcSpec srcBs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memcpy_consume_src_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (srcBs : List (BitVec 8))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyConsumeSrcSpec srcBs) := by
  refine abiCallOk_bupd_post
    (spec := memcpyUninitSpec .full srcBs)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hmemcpy
  · dsimp only [memcpyUninitSpec, memcpyConsumeSrcSpec]
    apply pure_sepConj_elim_left; rintro ⟨hx2, hlt, hdst, hsrc⟩
    have hlen : rb.x2.toNat = srcBs.length := by
      rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hlen]
    exact Carbon.pure_sepConj_intro_left ⟨rfl, hdst, hsrc⟩ Entails.rfl
  · dsimp only [memcpyUninitSpec, memcpyConsumeSrcSpec]
    refine Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono (ptsTo_uninit_of_full rb.x1 srcBs) Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_r _ _)) ?_
    exact bupd_frame_l _ _

/-! ## 2. Exported `VecDeque<ChainEpoch>::grow` Contract (`spqrVecDequeChainEpochGrowSym`) -/

/-- Physical heap cost of `VecDeque<ChainEpoch>::grow` from capacity `oldCap`. -/
@[expose] def vecDequeGrowPhysCost (oldCap : Nat) : Nat :=
  let newReq := 112 * rawVecGrowOneCap oldCap
  if oldCap = 0 then mallocPhysCost newReq else reallocPhysCost newReq

/-- Slot heap cost of `VecDeque<ChainEpoch>::grow` from capacity `oldCap`. -/
@[expose] def vecDequeGrowSlotsCost (oldCap : Nat) : Nat :=
  let newReq := 112 * rawVecGrowOneCap oldCap
  if oldCap = 0 then mallocSlotsCost newReq else reallocSlotsCost newReq

/-- `AbiSpec` for `VecDeque<spqr::chain::ChainEpoch>::grow(&mut self @ x0)`. -/
@[expose] def vecDequeChainEpochGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (oldCap : Nat) (links : List ChainEpoch)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + allocStackNeed + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowOneCap oldCap
    ⌜rb.x0 = hdrPtr ∧
      112 * newCap ≤ MAX_MALLOC_REQ ∧
      vecDequeGrowPhysCost oldCap ≤ physAvail ∧
      vecDequeGrowSlotsCost oldCap ≤ slotsAvail⌝ ∗
    VecDequeChainEpochWithCapOwn block hdrPtr .full oldCap links ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    VecDequeChainEpochWithCapOwn block hdrPtr .full newCap links ∗
    heap (physAvail - vecDequeGrowPhysCost oldCap) (slotsAvail - vecDequeGrowSlotsCost oldCap)

theorem vecDequeChainEpochGrowSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (oldCap : Nat)
    (links : List ChainEpoch) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (vecDequeChainEpochGrowSpec heap block hdrPtr oldCap links
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem vecDequeChainEpochGrowSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (oldCap : Nat)
    (links : List ChainEpoch) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (vecDequeChainEpochGrowSpec heap block hdrPtr oldCap links
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
      Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

private theorem grow_phys_le {oldCap : Nat} (physAvail : Nat) (hc0 : oldCap ≠ 0) :
    physAvail - vecDequeGrowPhysCost oldCap ≤
      physAvail - reallocPhysCost (rawVecGrowOneCap oldCap * 112) +
        VerifiedLibraries.Mallocng.Pure.freePhysRefund (112 * oldCap) := by
  simp only [vecDequeGrowPhysCost, hc0, ite_false, Nat.mul_comm 112]
  omega

private theorem grow_slots_le {oldCap : Nat} (slotsAvail : Nat) (hc0 : oldCap ≠ 0) :
    slotsAvail - vecDequeGrowSlotsCost oldCap ≤
      slotsAvail - reallocSlotsCost (rawVecGrowOneCap oldCap * 112) := by
  simp only [vecDequeGrowSlotsCost, hc0, ite_false, Nat.mul_comm 112]
  omega

private theorem vec_deque_grow_fresh_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (links : List ChainEpoch)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded vecDequeChainEpochGrowAtom pl)
    (hcode_grow : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr vecDequeChainEpochGrowAtom.id) ctx
      (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr 0 links
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  have hven_go := hpl.ven_vd_grow_one
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [vecDequeChainEpochGrowSpec]
  have hrc0 : rawVecGrowOneCap 0 = 4 := by decide
  simp only [hrc0, vecDequeGrowPhysCost, vecDequeGrowSlotsCost, ite_true]
  sym_open_inv [VecDequeChainEpochWithCapOwn]
  subst ‹rb0.x0 = hdrPtr›
  have hhd0 : head = 0 := ‹0 = 0 → head = 0› rfl
  subst hhd0
  have hnil : links = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  simp only [ite_true, List.length_nil]
  sym_stack_alloc 32
  sym_steps to 0x14
  have hfresh := grow_one_chain_epoch_fresh_sym_ok m rb0.x0 bufPtr physAvail slotsAvail
    allocStackNeed hpl.rawVec.sym_grow_epoch hcode_grow hcode_fg
    hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc
    hshim (halloc physAvail slotsAvail)
  sym_call hfresh
  sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bnd⟩
  sym_steps to 0x94
  sym_stack_free
  sym_pack_post unfold [VecDequeChainEpochWithCapOwn] [0, newPtr]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have h4_ne0 : (4 : Nat) ≠ 0 := by decide
  have h0_le4 : (0 : Nat) ≤ 4 := by decide
  simp only [Defs.ChainEpochSliceOwn, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
    h4_ne0, h0_le4, ite_false, ite_true, ptsToUninit_zero,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show 4 * 112 = 448 from rfl]
  sep_cancel

private theorem vec_deque_grow_nowrap_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64)
    (oldCap head : Nat) (links : List ChainEpoch)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (rb0 : Carbon.MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hc0 : oldCap ≠ 0) (hwrap : head + links.length ≤ oldCap)
    (hhdr : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_le : links.length ≤ oldCap) (hold_lt63 : oldCap * 112 < 2 ^ 63)
    (hhd_lt : head < oldCap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64)
    (hmax : 112 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ)
    (hphys : vecDequeGrowPhysCost oldCap ≤ physAvail)
    (hslots : vecDequeGrowSlotsCost oldCap ≤ slotsAvail)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded vecDequeChainEpochGrowAtom pl)
    (hcode_grow : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hx0 : rb0.x0 = hdrPtr) :
    Reaches onExit (pl.atomAddr vecDequeChainEpochGrowAtom.id)
      (ctx ∗ Carbon.regsOwn rb0 ∗
        Carbon.StackBelow rb0.sp (144 + allocStackNeed + reallocStackNeed) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
          (ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full links ∗
            (ptsToUninit bufPtr (head * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + links.length) * 112))
                ((oldCap - (head + links.length)) * 112) ∗
              m.Block bufPtr (oldCap * 112))) ∗
          m.Heap physAvail slotsAvail))
      (exactAbiPost rb0
        (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr oldCap links
          physAvail slotsAvail allocStackNeed reallocStackNeed)) := by
  subst hx0
  unfold exactAbiPost
  have hven_go := hpl.ven_vd_grow_one
  let newCap := rawVecGrowOneCap oldCap
  have hnew_lt63 : newCap * 112 < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmax; omega
  have hnew_ge_2old : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hnew_ge_4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hphys_g : reallocPhysCost (112 * newCap) ≤ physAvail := by
    simpa [vecDequeGrowPhysCost, hc0] using hphys
  have hslots_g : reallocSlotsCost (112 * newCap) ≤ slotsAvail := by
    simpa [vecDequeGrowSlotsCost, hc0] using hslots
  sym_stack_alloc 32
  sym_steps to 0x14
  refine reaches_materialize_uninit bufPtr (head * 112) (by sep_frame; exact Entails.rfl)
    fun gap0 hgap0 => ?_
  have hslice_bnd :
      (bufPtr + BitVec.ofNat 64 (head * 112)).toNat + links.length * 112 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := head * 112) (n2 := links.length * 112) (by omega)
  refine reaches_detach_slice m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) links hslice_bnd
    (by sep_frame; exact Entails.rfl) fun bsLinks H hbsLinks hrecLinks => ?_
  rw [← hgap0]
  refine reaches_join_ptsTo bufPtr gap0 bsLinks (by simp [hgap0, hbsLinks]; omega)
    (by sep_frame; exact Entails.rfl) ?_
  have hfull_len : (gap0 ++ bsLinks).length = (head + links.length) * 112 := by
    simp [hgap0, hbsLinks, Nat.add_mul]
  have htail_eq :
      (oldCap - (head + links.length)) * 112 = 112 * oldCap - (gap0 ++ bsLinks).length := by
    rw [hfull_len]; omega
  rw [← hfull_len, htail_eq, show oldCap * 112 = 112 * oldCap by omega]
  simp only [List.length_append]
  have hgrow := grow_one_chain_epoch_grow_sym_ok m rb0.x0 bufPtr oldCap (gap0 ++ bsLinks)
    physAvail slotsAvail reallocStackNeed hpl.rawVec.sym_grow_epoch hcode_grow hcode_fg
    hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_realloc
    (fun oldReq => hrealloc bufPtr (gap0 ++ bsLinks) oldReq physAvail slotsAvail)
  sym_call hgrow
  sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bnd⟩
  have hls_true :
      decide (BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - links.length)) = true := by
    rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_true_iff]; omega
  sym_steps to 0x20
  conv in Carbon.regsOwn _ =>
    rw [ofNat64_sub (a := oldCap) (b := links.length) hlen_le (by omega)]
  sym_steps to 0x94
  sym_stack_free
  refine reaches_split_ptsTo newPtr gap0 bsLinks (by simp [hgap0, hbsLinks]; omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [hgap0]
  refine reaches_forget_ptsTo newPtr (head * 112) (by sep_frame; exact Entails.rfl) hgap0 ?_
  have hnew_slice_bnd :
      (newPtr + BitVec.ofNat 64 (head * 112)).toNat + links.length * 112 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := head * 112) (n2 := links.length * 112) (by omega)
  refine reaches_reattach_slice hnew_slice_bnd hrecLinks (by sep_frame; exact Entails.rfl) ?_
  rw [hbsLinks,
    show head * 112 + links.length * 112 = (head + links.length) * 112 from
      (Nat.add_mul _ _ _).symm,
    show 112 * newCap - (head + links.length) * 112 =
      (newCap - (head + links.length)) * 112 by omega,
    show 112 * newCap = newCap * 112 by omega]
  have hnew_no_wrap : head + links.length ≤ rawVecGrowOneCap oldCap := by
    change head + links.length ≤ newCap; omega
  have hnew_ne0 : rawVecGrowOneCap oldCap ≠ 0 := by
    change newCap ≠ 0; omega
  dsimp only [vecDequeChainEpochGrowSpec]
  sym_pack_post unfold [VecDequeChainEpochWithCapOwn] [head, newPtr]
  simp only [hnew_ne0, hnew_no_wrap, ite_false, ite_true]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have hhp := m.Heap_mono (grow_phys_le physAvail hc0) (grow_slots_le slotsAvail hc0)
  refine Entails.trans ?_ (sepConj_mono Entails.rfl hhp)
  sep_cancel

set_option maxHeartbeats 350000 in
private theorem vec_deque_grow_wrap_case {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64)
    (oldCap head : Nat) (links : List ChainEpoch)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (rb0 : Carbon.MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hc0 : oldCap ≠ 0) (hwrap : ¬ head + links.length ≤ oldCap)
    (hhdr : hdrPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hlen_le : links.length ≤ oldCap) (hold_lt63 : oldCap * 112 < 2 ^ 63)
    (hhd_lt : head < oldCap)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64)
    (hmax : 112 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ)
    (hphys : vecDequeGrowPhysCost oldCap ≤ physAvail)
    (hslots : vecDequeGrowSlotsCost oldCap ≤ slotsAvail)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded vecDequeChainEpochGrowAtom pl)
    (hcode_grow : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (hx0 : rb0.x0 = hdrPtr) :
    Reaches onExit (pl.atomAddr vecDequeChainEpochGrowAtom.id)
      (ctx ∗ Carbon.regsOwn rb0 ∗
        Carbon.StackBelow rb0.sp (144 + allocStackNeed + reallocStackNeed) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (hdrPtr + 0x18#64) .full (BitVec.ofNat 64 links.length) ∗
          (ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
              (links.take (oldCap - head)) ∗
            ChainEpochSliceOwn m.Block bufPtr .full (links.drop (oldCap - head)) ∗
            (ptsToUninit (bufPtr + BitVec.ofNat 64 ((links.length - (oldCap - head)) * 112))
                ((head - (links.length - (oldCap - head))) * 112) ∗
              m.Block bufPtr (oldCap * 112))) ∗
          m.Heap physAvail slotsAvail))
      (exactAbiPost rb0
        (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr oldCap links
          physAvail slotsAvail allocStackNeed reallocStackNeed)) := by
  subst hx0
  unfold exactAbiPost
  have hven_go := hpl.ven_vd_grow_one
  have hven_mc := hpl.ven_vd_memcpy
  have hven_mm := hpl.ven_vd_memmove
  let newCap := rawVecGrowOneCap oldCap
  let firstLen := oldCap - head
  let wrapLen := links.length - firstLen
  have hnew_lt63 : newCap * 112 < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmax; omega
  have hnew_ge_2old : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hnew_ge_4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hphys_g : reallocPhysCost (112 * newCap) ≤ physAvail := by
    simpa [vecDequeGrowPhysCost, hc0] using hphys
  have hslots_g : reallocSlotsCost (112 * newCap) ≤ slotsAvail := by
    simpa [vecDequeGrowSlotsCost, hc0] using hslots
  have hfirst_pos : 1 ≤ firstLen := by omega
  have hwrap_pos : 1 ≤ wrapLen := by omega
  have hwrap_le_hd : wrapLen ≤ head := by omega
  have htake_len : (links.take firstLen).length = firstLen := List.length_take_of_le (by omega)
  have hdrop_len : (links.drop firstLen).length = wrapLen := List.length_drop
  sym_stack_alloc 32
  sym_steps to 0x14
  have hbnd_first :
      (bufPtr + BitVec.ofNat 64 (head * 112)).toNat + (links.take firstLen).length * 112 ≤
        2 ^ 64 := by
    rw [htake_len]
    exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega)
  have hbnd_wrap : bufPtr.toNat + (links.drop firstLen).length * 112 ≤ 2 ^ 64 := by
    rw [hdrop_len]; omega
  refine reaches_detach_slice m.Block (bufPtr + BitVec.ofNat 64 (head * 112))
    (links.take firstLen) hbnd_first (by sep_frame; exact Entails.rfl)
    fun bsFirst Hfirst hbsFirst hrecFirst => ?_
  refine reaches_detach_slice m.Block bufPtr (links.drop firstLen) hbnd_wrap
    (by sep_frame; exact Entails.rfl) fun bsWrap Hwrap hbsWrap hrecWrap => ?_
  rw [htake_len] at hbsFirst
  rw [hdrop_len] at hbsWrap
  refine reaches_materialize_uninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112))
    ((head - wrapLen) * 112) (by sep_frame; exact Entails.rfl) fun gapMid hgapMid => ?_
  rw [← hbsWrap]
  refine reaches_join_ptsTo bufPtr bsWrap gapMid (by simp [hbsWrap, hgapMid]; omega)
    (by sep_frame; exact Entails.rfl) ?_
  have hwg_len : (bsWrap ++ gapMid).length = head * 112 := by
    simp [hbsWrap, hgapMid]; omega
  rw [← hwg_len]
  refine reaches_join_ptsTo bufPtr (bsWrap ++ gapMid) bsFirst
    (by simp [hbsWrap, hgapMid, hbsFirst]; omega) (by sep_frame; exact Entails.rfl) ?_
  have hfull_len : (bsWrap ++ gapMid ++ bsFirst).length = 112 * oldCap := by
    simp [hbsWrap, hgapMid, hbsFirst]; omega
  have hu0 : (emp : SepProp) =
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bsWrap ++ gapMid ++ bsFirst).length)
        (112 * oldCap - (bsWrap ++ gapMid ++ bsFirst).length) := by
    rw [hfull_len, Nat.sub_self, ptsToUninit_zero]
  refine Reaches.mono_pre
    (Entails.trans (by rw [← Carbon.emp_sepConj (P := ctx ∗ _)]; exact Entails.rfl)
      (by rw [hu0]; exact Entails.rfl)) ?_
  rw [show oldCap * 112 = 112 * oldCap by omega]
  simp only [List.length_append]
  have hgrow := grow_one_chain_epoch_grow_sym_ok m rb0.x0 bufPtr oldCap
    (bsWrap ++ gapMid ++ bsFirst) physAvail slotsAvail reallocStackNeed
    hpl.rawVec.sym_grow_epoch hcode_grow hcode_fg
    hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_realloc
    (fun oldReq => hrealloc bufPtr (bsWrap ++ gapMid ++ bsFirst) oldReq physAvail slotsAvail)
  sym_call hgrow
  sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bnd⟩
  have hls1_false :
      decide (BitVec.ofNat 64 head ≤ BitVec.ofNat 64 (oldCap - links.length)) = false := by
    rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not]; omega
  sym_steps to 0x20
  conv in Carbon.regsOwn _ =>
    rw [ofNat64_sub (a := oldCap) (b := links.length) hlen_le (by omega)]
  sym_steps to 0x34
  conv in Carbon.regsOwn _ =>
    rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
      ofNat64_sub (a := links.length) (b := firstLen) (by omega) (by omega)]
  refine reaches_split_ptsTo newPtr (bsWrap ++ gapMid) bsFirst
    (by simp [hbsWrap, hgapMid, hbsFirst]; omega) (by sep_frame; exact Entails.rfl) ?_
  rw [hwg_len]
  refine reaches_split_ptsTo newPtr bsWrap gapMid
    (by simp [hbsWrap, hgapMid]; omega) (by sep_frame; exact Entails.rfl) ?_
  rw [hbsWrap, hgapMid, hbsFirst,
    show wrapLen * 112 + (head - wrapLen) * 112 + firstLen * 112 = oldCap * 112 by omega,
    show 112 * newCap - oldCap * 112 = (newCap - oldCap) * 112 by omega]
  by_cases hcmp : firstLen ≤ wrapLen
  · -- Sub-subcase 2b-ii: `firstLen ≤ wrapLen` (`0x38: b.ls 0x68` -> `memmove`)
    have hls2_true :
        decide (BitVec.ofNat 64 (oldCap - head) ≤
          BitVec.ofNat 64 (links.length - firstLen)) = true := by
      rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_true_iff]; exact hcmp
    let newHead := newCap - firstLen
    have hnh_ge_old : oldCap ≤ newHead := by omega
    sym_steps to 0x84
    conv in Carbon.regsOwn _ =>
      rw [ofNat64_sub (a := newCap) (b := firstLen) (by omega) (by omega),
        madd_112_eq newPtr (k := head) (by omega),
        madd_112_eq newPtr (k := newHead) (by omega),
        lsl7_sub_lsl4 (cap := firstLen) (by omega)]
    have hsplit_tail :
        (newCap - oldCap) * 112 = (newHead - oldCap) * 112 + firstLen * 112 := by omega
    rw [hsplit_tail]
    refine reaches_split_uninit (newPtr + BitVec.ofNat 64 (oldCap * 112))
      ((newHead - oldCap) * 112) (firstLen * 112) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [addr_add_nat_add newPtr (oldCap * 112) ((newHead - oldCap) * 112),
      show oldCap * 112 + (newHead - oldCap) * 112 = newHead * 112 by omega]
    refine reaches_materialize_uninit (newPtr + BitVec.ofNat 64 (newHead * 112))
      (firstLen * 112) (by sep_frame; exact Entails.rfl) fun dstBs hdstBs => ?_
    have hsrc_mm :
        (newPtr + BitVec.ofNat 64 (head * 112)).toNat +
          (BitVec.ofNat 64 (firstLen * 112)).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega)
    sym_call (hmemmove dstBs bsFirst)
    sym_steps to 0x94
    sym_stack_free
    refine reaches_forget_ptsTo (newPtr + BitVec.ofNat 64 (wrapLen * 112))
      ((head - wrapLen) * 112) (by sep_frame; exact Entails.rfl) hgapMid ?_
    refine reaches_forget_ptsTo (newPtr + BitVec.ofNat 64 (head * 112))
      (firstLen * 112) (by sep_frame; exact Entails.rfl) hbsFirst ?_
    refine reaches_merge_uninit (newPtr + BitVec.ofNat 64 (wrapLen * 112))
      ((head - wrapLen) * 112) (firstLen * 112) (by omega)
      (by rw [addr_add_nat_add, show wrapLen * 112 + (head - wrapLen) * 112 = head * 112 by
            rw [← Nat.add_mul, Nat.add_sub_of_le hwrap_le_hd]]; sep_frame; exact Entails.rfl) ?_
    rw [show (head - wrapLen) * 112 + firstLen * 112 = (oldCap - wrapLen) * 112 by omega]
    refine reaches_merge_uninit (newPtr + BitVec.ofNat 64 (wrapLen * 112))
      ((oldCap - wrapLen) * 112) ((newHead - oldCap) * 112) (by omega)
      (by rw [addr_add_nat_add, show wrapLen * 112 + (oldCap - wrapLen) * 112 = oldCap * 112 by
            rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]]; sep_frame; exact Entails.rfl) ?_
    rw [show (oldCap - wrapLen) * 112 + (newHead - oldCap) * 112 =
      (newHead - wrapLen) * 112 by omega]
    have hdst_first :
        (newPtr + BitVec.ofNat 64 (newHead * 112)).toNat +
          (links.take firstLen).length * 112 ≤ 2 ^ 64 := by
      rw [htake_len]
      exact add_ofNat_bound (n1 := newHead * 112) (n2 := firstLen * 112) (by omega)
    have hdst_wrap :
        newPtr.toNat + (links.drop firstLen).length * 112 ≤ 2 ^ 64 := by
      rw [hdrop_len]; omega
    refine reaches_reattach_slice hdst_first hrecFirst (by sep_frame; exact Entails.rfl) ?_
    refine reaches_reattach_slice hdst_wrap hrecWrap (by sep_frame; exact Entails.rfl) ?_
    rw [show 112 * newCap = newCap * 112 by omega]
    have hnew_ne0 : rawVecGrowOneCap oldCap ≠ 0 := by change newCap ≠ 0; omega
    have hnew_wrap : ¬ newHead + links.length ≤ rawVecGrowOneCap oldCap := by
      change ¬ newHead + links.length ≤ newCap; omega
    have hnew_first_eq : rawVecGrowOneCap oldCap - newHead = oldCap - head := by
      change newCap - newHead = firstLen; omega
    dsimp only [vecDequeChainEpochGrowSpec]
    sym_pack_post unfold [VecDequeChainEpochWithCapOwn] [newHead, newPtr]
    simp only [hnew_ne0, hnew_wrap, hnew_first_eq, ite_false, ite_true]
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    have hhp := m.Heap_mono (grow_phys_le physAvail hc0) (grow_slots_le slotsAvail hc0)
    refine Entails.trans ?_ (sepConj_mono Entails.rfl hhp)
    sep_cancel
  · -- Sub-subcase 2b-i: `wrapLen < firstLen` (`0x64: b memcpy` tail-call)
    have hls2_false :
        decide (BitVec.ofNat 64 (oldCap - head) ≤
          BitVec.ofNat 64 (links.length - firstLen)) = false := by
      rw [decide_ofNat64_le_iff (by omega) (by omega), decide_eq_false_iff_not]; exact hcmp
    have hlo3_false :
        decide (BitVec.ofNat 64 (rawVecGrowOneCap oldCap - oldCap) <
          BitVec.ofNat 64 (links.length - firstLen)) = false := by
      rw [decide_ofNat64_lt_iff (by change newCap - oldCap < 2 ^ 64; omega) (by omega),
        decide_eq_false_iff_not]; change ¬ newCap - oldCap < wrapLen; omega
    sym_steps to 0x40
    conv in Carbon.regsOwn _ =>
      rw [ofNat64_sub (a := rawVecGrowOneCap oldCap) (b := oldCap)
        (by change oldCap ≤ newCap; omega) (by change newCap < 2 ^ 64; omega)]
    sym_steps to 0x64
    sym_stack_free
    conv in Carbon.regsOwn _ =>
      rw [madd_112_eq newPtr (k := oldCap) (by omega),
        lsl7_sub_lsl4 (cap := links.length - firstLen) (by omega)]
    refine reaches_forget_ptsTo (newPtr + BitVec.ofNat 64 (wrapLen * 112))
      ((head - wrapLen) * 112) (by sep_frame; exact Entails.rfl) hgapMid ?_
    have hsplit_tail :
        (newCap - oldCap) * 112 =
          wrapLen * 112 + (newCap - (oldCap + wrapLen)) * 112 := by omega
    rw [hsplit_tail]
    refine reaches_split_uninit (newPtr + BitVec.ofNat 64 (oldCap * 112))
      (wrapLen * 112) ((newCap - (oldCap + wrapLen)) * 112) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [addr_add_nat_add newPtr (oldCap * 112) (wrapLen * 112),
      show oldCap * 112 + wrapLen * 112 = (head + links.length) * 112 by omega,
      show newCap - (oldCap + wrapLen) = newCap - (head + links.length) by omega,
      show 112 * newCap = newCap * 112 by omega]
    dsimp only [vecDequeChainEpochGrowSpec]
    have hdst_mc :
        (newPtr + BitVec.ofNat 64 (oldCap * 112)).toNat + bsWrap.length ≤ 2 ^ 64 := by
      rw [hbsWrap]
      exact add_ofNat_bound (n1 := oldCap * 112) (n2 := wrapLen * 112) (by omega)
    have hsrc_mc : newPtr.toNat + bsWrap.length ≤ 2 ^ 64 := by rw [hbsWrap]; omega
    have hx2_mc : BitVec.ofNat 64 ((links.length - firstLen) * 112) =
        BitVec.ofNat 64 bsWrap.length := by rw [hbsWrap]
    conv in Carbon.regsOwn _ => rw [hx2_mc]
    rw [← hbsWrap]
    sym_call (memcpy_consume_src_ok bsWrap (hmemcpy bsWrap))
    rw [hbsWrap]
    have hu_hd :
        (ptsToUninit newPtr (wrapLen * 112) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112)) =
        ptsToUninit newPtr (head * 112) := by
      rw [← ptsToUninit_add (by omega)]
      congr 1; omega
    have hdst_first :
        (newPtr + BitVec.ofNat 64 (head * 112)).toNat +
          (links.take firstLen).length * 112 ≤ 2 ^ 64 := by
      rw [htake_len]
      exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega)
    have hdst_wrap :
        (newPtr + BitVec.ofNat 64 (oldCap * 112)).toNat +
          (links.drop firstLen).length * 112 ≤ 2 ^ 64 := by
      rw [hdrop_len]
      exact add_ofNat_bound (n1 := oldCap * 112) (n2 := wrapLen * 112) (by omega)
    have hnew_ne0 : rawVecGrowOneCap oldCap ≠ 0 := by change newCap ≠ 0; omega
    have hnew_no_wrap : head + links.length ≤ rawVecGrowOneCap oldCap := by
      change head + links.length ≤ newCap; omega
    have hoff : newPtr + BitVec.ofNat 64 (head * 112) +
          BitVec.ofNat 64 ((links.take firstLen).length * 112) =
        newPtr + BitVec.ofNat 64 (oldCap * 112) := by
      rw [htake_len, addr_add_nat_add, show head * 112 + firstLen * 112 = oldCap * 112 by omega]
    have hjoin_slices :
        (ChainEpochSliceOwn m.Block (newPtr + BitVec.ofNat 64 (head * 112)) .full
          (links.take firstLen) ∗
          ChainEpochSliceOwn m.Block (newPtr + BitVec.ofNat 64 (oldCap * 112)) .full
            (links.drop firstLen)) =
        ChainEpochSliceOwn m.Block (newPtr + BitVec.ofNat 64 (head * 112)) .full links := by
      rw [← hoff, ← chainEpochSliceOwn_append, List.take_append_drop]
    sym_pack_post unfold [VecDequeChainEpochWithCapOwn] [head, newPtr]
    simp only [hnew_ne0, hnew_no_wrap, ite_false, ite_true]
    rw [← hjoin_slices, ← hu_hd]
    have hf1 := hrecFirst (newPtr + BitVec.ofNat 64 (head * 112)) hdst_first
    have hf2 := hrecWrap (newPtr + BitVec.ofNat 64 (oldCap * 112)) hdst_wrap
    have hhp := m.Heap_mono (grow_phys_le physAvail hc0) (grow_slots_le slotsAvail hc0)
    refine Entails.trans ?_
      (sepConj_mono (sepConj_mono (sepConj_mono hf1 hf2) Entails.rfl) hhp)
    sep_cancel

/-- Verified `AbiCallOk` contract for `spqrVecDequeChainEpochGrowSym`. -/
theorem vec_deque_chain_epoch_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (oldCap : Nat) (links : List ChainEpoch)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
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
    AbiCallOk onExit (pl.symAddr spqrVecDequeChainEpochGrowSym) ctx
      (vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr oldCap links
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_vec_deque_grow]
  have hcode : ctx ⊢ CodeAtomLoaded vecDequeChainEpochGrowAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_grow : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx RawVec.SpqrRawVecCodeCtx; sep_cancel)
  by_cases hc0 : oldCap = 0
  · subst hc0
    exact vec_deque_grow_fresh_case m hdrPtr links physAvail slotsAvail
      allocStackNeed reallocStackNeed hpl hcode hcode_grow hcode_fg hshim halloc
  · apply AbiCallOk.of_exact_stack
    intro rb0 hsp0
    dsimp only [vecDequeChainEpochGrowSpec]
    sym_open_inv [VecDequeChainEpochWithCapOwn]
    have hold_pos : 1 ≤ oldCap := by omega
    have hhd_lt : head < oldCap := ‹0 < oldCap → head < oldCap› hold_pos
    by_cases hwrap : head + links.length ≤ oldCap
    · simp only [hc0, hwrap, ite_false, ite_true]
      refine Reaches.mono_pre ?_ (vec_deque_grow_nowrap_case m hdrPtr bufPtr oldCap head links
        physAvail slotsAvail allocStackNeed reallocStackNeed rb0 hsp0 hc0 hwrap
        ‹hdrPtr.toNat + 0x20 ≤ 2 ^ 64› ‹links.length ≤ oldCap› ‹oldCap * 112 < 2 ^ 63›
        hhd_lt ‹bufPtr ≠ 0#64› ‹bufPtr.toNat % 8 = 0› ‹bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64›
        ‹112 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ›
        ‹vecDequeGrowPhysCost oldCap ≤ physAvail› ‹vecDequeGrowSlotsCost oldCap ≤ slotsAvail›
        hpl hcode hcode_grow hcode_fg hrealloc ‹rb0.x0 = hdrPtr›)
      sep_perm
    · simp only [hc0, hwrap, ite_false, ite_true]
      refine Reaches.mono_pre ?_ (vec_deque_grow_wrap_case m hdrPtr bufPtr oldCap head links
        physAvail slotsAvail allocStackNeed reallocStackNeed rb0 hsp0 hc0 hwrap
        ‹hdrPtr.toNat + 0x20 ≤ 2 ^ 64› ‹links.length ≤ oldCap› ‹oldCap * 112 < 2 ^ 63›
        hhd_lt ‹bufPtr ≠ 0#64› ‹bufPtr.toNat % 8 = 0› ‹bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64›
        ‹112 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ›
        ‹vecDequeGrowPhysCost oldCap ≤ physAvail› ‹vecDequeGrowSlotsCost oldCap ≤ slotsAvail›
        hpl hcode hcode_grow hcode_fg hrealloc hmemcpy hmemmove ‹rb0.x0 = hdrPtr›)
      sep_perm

end LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
