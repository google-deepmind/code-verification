/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5VecDequeGrowEpoch1Decomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `VecDeque<ChainEpoch>::grow` (`LibsignalBinary.Proofs.Spqr.KeyHistoryGrow`)

Proves the `0-sorry` `AbiCallOk` contract `vec_deque_chain_epoch_grow_sym_ok` for the exported
symbol `spqrVecDequeChainEpochGrowSym` (`VecDeque<spqr::chain::ChainEpoch>::grow`, 38 instructions)
in `LibsignalBinary` using ProofLib V5 (`ProofLib.Arm64.V5`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_elim sepExists_mono sepExists_sepConj_left sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left bupd_frame_l bupd_frame_r bupd_sepExists
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch)
open LibsignalBinary.Proofs.Spqr.Defs (spqrVecDequeChainEpochGrowSym ChainEpochSliceOwn)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrFinishGrowAtom)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochSym growOneChainEpochAtom
  rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_epoch_fresh_sym_ok grow_one_chain_epoch_grow_sym_ok)
open LibsignalBinary.Proofs.Spqr.ChainDefs (vecDequeChainEpochGrowAtom SpqrChainPlacement
  SpqrChainCodeCtx VecDequeChainEpochWithCapOwn add_ofNat_bound addr_add_nat_add
  chainEpochSliceOwn_append)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_emp relocatable_ptsTo relocatable_ptsToU32 relocatable_spqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  lsl7_sub_lsl4 ofNat64_sub decide_ofNat64_le_iff decide_ofNat64_lt_iff madd_112_eq)
open ProofLib.V4 (SymId CallConvId)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V4 (Arm64EnvCtx aapcs64CallConv FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ProgLinked_empty arm64ProgLinked_add fnSpecAt_of_abiCallOk_gpr
  abiCallOk_of_wpProgCall_gpr wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
  wpProgTerm_tailCall_ext_gpr0_bupd)
open GeneratedLean.VDec.SpqrV5VecDequeGrowEpoch1Decomp (
  spqrVecDequeGrowEpoch1_ccTable spqrVecDequeGrowEpoch1_hints spqrVecDequeGrowEpoch1_l2
  spqrVecDequeGrowEpoch1_lowerSoundWith)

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
    exact AtomSep.pure_sepConj_intro_left ⟨hp, hpad⟩ (by sep_perm)
  · apply pure_sepConj_elim_left; rintro ⟨hp, hpad⟩
    exact AtomSep.pure_sepConj_intro_left hp (AtomSep.pure_sepConj_intro_left hpad (by sep_perm))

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
    exact AtomSep.pure_sepConj_intro_left ⟨rfl, hdst, hsrc⟩ Entails.rfl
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

/-! ## 3. ProofLib V5 Linking & Verification -/

private theorem grow_phys_le {oldCap : Nat} (physAvail : Nat) (hc0 : oldCap ≠ 0) :
    physAvail - vecDequeGrowPhysCost oldCap ≤
      physAvail - reallocPhysCost (112 * rawVecGrowOneCap oldCap) + freePhysRefund (112 * oldCap) := by
  simp only [vecDequeGrowPhysCost, hc0, ite_false]; omega

private theorem grow_slots_le {oldCap : Nat} (slotsAvail : Nat) (hc0 : oldCap ≠ 0) :
    slotsAvail - vecDequeGrowSlotsCost oldCap ≤
      slotsAvail - reallocSlotsCost (112 * rawVecGrowOneCap oldCap) := by
  simp only [vecDequeGrowSlotsCost, hc0, ite_false]; omega

private def mkRegs1 (x0 : BitVec 64) : AtomSep.MachineRegs :=
  { AtomSep.Process.initMachineRegs 0#64 with x0 := x0 }

private def mkRegs3 (x0 x1 x2 : BitVec 64) : AtomSep.MachineRegs :=
  { AtomSep.Process.initMachineRegs 0#64 with x0 := x0, x1 := x1, x2 := x2 }

private def vdGrowSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr growOneChainEpochSym
  | 1 => pl.symAddr "memcpy"
  | 2 => pl.symAddr "memmove"
  | _ => pl.atomAddr vecDequeChainEpochGrowAtom.id

private def vdGrowStackOf (allocStackNeed reallocStackNeed : Nat) : SymId → Nat
  | 0 => 112 + allocStackNeed + reallocStackNeed
  | 1 => 0
  | 2 => 0
  | _ => 144 + allocStackNeed + reallocStackNeed

private def vdGrowProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := spqrVecDequeGrowEpoch1_l2, cc := 0
      abPred := FrameChunksAbLayout spqrVecDequeGrowEpoch1_hints.frameSize
        spqrVecDequeGrowEpoch1_hints.chunks }

private theorem atomVeneers_vd_grow {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrChainPlacement pl) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded vecDequeChainEpochGrowAtom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hkind
  have hchk : vecDequeChainEpochGrowAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
        r.offset == 20 || r.offset == 100 || r.offset == 132) = true := by decide
  have hr' := List.all_eq_true.mp hchk r hr
  rcases hkind with hk | hk <;> simp [hk] at hr' <;> rcases hr' with (h | h) | h <;> rw [h]
  all_goals first | exact hpl.ven_vd_grow_one | exact hpl.ven_vd_memcpy | exact hpl.ven_vd_memmove

private theorem vdGrow_cc0 :
    spqrVecDequeGrowEpoch1_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem vdGrow_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocStackNeed reallocStackNeed : Nat) (ext : Arm64EnvCtx)
    (hpl : SpqrChainPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded vecDequeChainEpochGrowAtom pl)
    (hSym : ext.symAddr = vdGrowSymAddr pl) (hCc : ext.callConvs = spqrVecDequeGrowEpoch1_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (vdGrowStackOf allocStackNeed reallocStackNeed) .sysv) :
    Arm64ProgLinked onExit ctx vdGrowProg ext
      (vdGrowStackOf allocStackNeed reallocStackNeed) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCc]; exact vdGrow_cc0) ?_
  intro envCtx _ _ _ hEnvCalls
  have hStackEq : spqrVecDequeGrowEpoch1_hints.frameSize + (112 + allocStackNeed + reallocStackNeed) =
      vdGrowStackOf allocStackNeed reallocStackNeed 3 := by
    change 32 + (112 + allocStackNeed + reallocStackNeed) = 144 + allocStackNeed + reallocStackNeed; omega
  rw [hSym, ← hStackEq]
  refine spqrVecDequeGrowEpoch1_lowerSoundWith onExit pl ctx envCtx
    (112 + allocStackNeed + reallocStackNeed)
    (fun d => vdGrowStackOf allocStackNeed reallocStackNeed d.sym)
    hcode (atomVeneers_vd_grow hpl) ?_ ?_
  · intro d hd
    simp only [spqrVecDequeGrowEpoch1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [vdGrowStackOf] <;> omega
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [spqrVecDequeGrowEpoch1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> dsimp only
    · have hT : pl.resolveTarget (.sym growOneChainEpochSym false) 0 = ext.symAddr 0 := by
        rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, vdGrowSymAddr]
      dsimp only [growOneChainEpochSym] at hT; rw [hT]
      exact hEnvCalls 0 1 calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall
    · rw [show pl.resolveTarget (.sym "memcpy" false) 0 = ext.symAddr 1 by
        rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, vdGrowSymAddr]]
      exact hEnvCalls 1 2 calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall
    · rw [show pl.resolveTarget (.sym "memmove" false) 0 = ext.symAddr 2 by
        rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, vdGrowSymAddr]]
      exact hEnvCalls 2 3 calleeCc sig spec (by rw [hCc]; exact hLk) hSig hCall

private def abiGpr1Pre (abi : AbiSpec) : List (BitVec 64) → SepProp
  | [x0] => abi.pre (mkRegs1 x0)
  | _ => ⌜False⌝

private def abiGpr1Post0 (abi : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], _ => abi.post (mkRegs1 x0) (mkRegs1 0#64)
  | _, _ => ⌜False⌝

private def abiGpr3Pre (abi : AbiSpec) : List (BitVec 64) → SepProp
  | [x0, x1, x2] => abi.pre (mkRegs3 x0 x1 x2)
  | _ => ⌜False⌝

private def abiGpr3Post1 (abi : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, x2], [r0] => abi.post (mkRegs3 x0 x1 x2) (mkRegs1 r0)
  | _, _ => ⌜False⌝

private def memcpyConsumePost (srcBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _], _ => ptsTo x0 .full srcBs ∗ ptsToUninit x1 srcBs.length
  | _, _ => ⌜False⌝

private def vdGrowExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (oldCap : Nat)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : Arm64EnvCtx where
  symAddr := vdGrowSymAddr pl
  callConvs := spqrVecDequeGrowEpoch1_ccTable
  calls := fun s c sp =>
    (s = 0 ∧ c = 1 ∧ ∃ oldPtr : BitVec 64,
      let abi := rawVecGrowOneFreshSpec m.Heap m.Block hdrPtr oldPtr 112 physAvail slotsAvail allocStackNeed
      sp = mkV4GprSpec 1 1 0 (abiGpr1Pre abi) (abiGpr1Post0 abi)) ∨
    (s = 0 ∧ c = 1 ∧ ∃ (oldPtr : BitVec 64) (bs : List (BitVec 8)),
      let abi := rawVecGrowOneGrowSpec m.Heap m.Block hdrPtr oldPtr 112 oldCap bs physAvail slotsAvail reallocStackNeed
      sp = mkV4GprSpec 1 1 0 (abiGpr1Pre abi) (abiGpr1Post0 abi)) ∨
    (s = 1 ∧ c = 2 ∧ ∃ srcBs : List (BitVec 8),
      sp = mkV4GprSpec 2 3 0 (abiGpr3Pre (memcpyConsumeSrcSpec srcBs)) (memcpyConsumePost srcBs)) ∨
    (s = 2 ∧ c = 3 ∧ ∃ (dstBs srcBs : List (BitVec 8)),
      sp = mkV4GprSpec 3 3 1 (abiGpr3Pre (memmoveSpec .full dstBs srcBs))
        (abiGpr3Post1 (memmoveSpec .full dstBs srcBs)))
  callsInd := fun _ _ _ => False

private theorem vdGrowExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (oldCap : Nat)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode_grow : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    Arm64ExtSound onExit ctx
      (vdGrowExt m hdrPtr oldCap physAvail slotsAvail allocStackNeed reallocStackNeed)
      (vdGrowStackOf allocStackNeed reallocStackNeed) .sysv := by
  intro s cId c sig sp hCall hLk hSig
  dsimp only [vdGrowExt] at hCall hLk ⊢
  rcases hCall with ⟨rfl, rfl, oldPtr, rfl⟩ | ⟨rfl, rfl, oldPtr, bs, rfl⟩ |
    ⟨rfl, rfl, srcBs, rfl⟩ | ⟨rfl, rfl, dstBs, srcBs, rfl⟩
  · rw [show spqrVecDequeGrowEpoch1_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) by decide] at hLk
    cases hLk; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr
      (by dsimp only [rawVecGrowOneFreshSpec, RawVec.rawVecGrowOneFreshUnifiedSpec]; simp only [vdGrowStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (grow_one_chain_epoch_fresh_sym_ok m hdrPtr oldPtr physAvail slotsAvail allocStackNeed
        hpl.rawVec.sym_grow_epoch hcode_grow hcode_fg
        hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_shim hpl.rawVec.ven_fg_alloc
        hshim (halloc physAvail slotsAvail))
  · rw [show spqrVecDequeGrowEpoch1_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) by decide] at hLk
    cases hLk; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr
      (by dsimp only [rawVecGrowOneGrowSpec, RawVec.rawVecGrowOneGrowUnifiedSpec]; simp only [vdGrowStackOf]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (grow_one_chain_epoch_grow_sym_ok m hdrPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed
        hpl.rawVec.sym_grow_epoch hcode_grow hcode_fg
        hpl.rawVec.ven_grow_epoch_fg hpl.rawVec.ven_fg_realloc
        (fun oldReq => hrealloc oldPtr bs oldReq physAvail slotsAvail))
  · rw [show spqrVecDequeGrowEpoch1_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) by decide] at hLk
    cases hLk; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl)
      (fun _ _ => by simp only [memcpyConsumeSrcSpec, memcpyConsumePost, aapcs64GprVals]; sep_cancel)
      (memcpy_consume_src_ok srcBs (hmemcpy srcBs))
  · rw [show spqrVecDequeGrowEpoch1_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) by decide] at hLk
    cases hLk; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (hmemmove dstBs srcBs)

private theorem entails_detach_slice {P R Q : SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (es : List ChainEpoch)
    (hbnd : ptr.toNat + es.length * 112 ≤ 2 ^ 64)
    (hperm : P ⊢ ChainEpochSliceOwn block ptr .full es ∗ R)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = es.length * 112 →
      (∀ dst : BitVec 64, dst.toNat + es.length * 112 ≤ 2 ^ 64 →
        (ptsTo dst .full bs ∗ H) ⊢ ChainEpochSliceOwn block dst .full es) →
      ((ptsTo ptr .full bs ∗ H) ∗ R) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans (Entails.trans hperm (sepConj_mono_left R (relocatable_chainEpochSliceOwn block es ptr hbnd))) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bs.length = es.length * 112 ∧
    ∀ dst : BitVec 64, dst.toNat + es.length * 112 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ H) ⊢ ChainEpochSliceOwn block dst .full es
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ ((ptsTo ptr .full bs ∗ H) ∗ R)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩; exact hk bs H hlen hrec

private theorem entails_materialize_uninit {P R Q : SepProp} [AtomSep.IPM.ElimUninit Q]
    (addr : BitVec 64) (len : Nat) (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans hperm ((AtomSep.IPM.instElimModalPtsToUninit addr len Q).elim_modal ?_)
  change ((∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗ R) ⊢ Q
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  refine Entails.trans (by sep_perm : ((⌜bs.length = len⌝ ∗ ptsTo addr .full bs) ∗ R) ⊢
    ⌜bs.length = len⌝ ∗ (ptsTo addr .full bs ∗ R)) ?_
  exact pure_sepConj_elim_left (hk bs)

private theorem entails_bupd_forget {P R Q : SepProp} (addr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : (ptsToUninit addr bs.length ∗ R) ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans hperm (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl)
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono hk)))

private theorem entails_bupd_forget2 {P R Q : SepProp}
    (p1 : BitVec 64) (bs1 : List (BitVec 8)) (p2 : BitVec 64) (bs2 : List (BitVec 8))
    (hperm : P ⊢ (ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2) ∗ R)
    (hk : ((ptsToUninit p1 bs1.length ∗ ptsToUninit p2 bs2.length) ∗ R) ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans hperm (Entails.trans
    (sepConj_mono (AtomSep.bupd_sep_pair (ptsTo_uninit_of_full p1 bs1) (ptsTo_uninit_of_full p2 bs2)) Entails.rfl)
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono hk)))

private theorem entails_reattach_slice {P R Q : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dst : BitVec 64} {es : List ChainEpoch} {bs : List (BitVec 8)} {H : SepProp}
    (hdst : dst.toNat + es.length * 112 ≤ 2 ^ 64)
    (hrec : ∀ d : BitVec 64, d.toNat + es.length * 112 ≤ 2 ^ 64 →
      (ptsTo d .full bs ∗ H) ⊢ ChainEpochSliceOwn block d .full es)
    (hperm : P ⊢ (ptsTo dst .full bs ∗ H) ∗ R)
    (hk : (ChainEpochSliceOwn block dst .full es ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R (hrec dst hdst)) hk)

private theorem sepExists2_intro {α β : Type} (Φ : α → β → SepProp) (a : α) (b : β) :
    Φ a b ⊢ (∃ₛ x, ∃ₛ y, Φ x y) :=
  Entails.trans (AtomSep.sepExists_intro (Φ a) b) (AtomSep.sepExists_intro (fun x => ∃ₛ y, Φ x y) a)

private theorem ule_ofNat64_sub {a b c : Nat} (hbc : c ≤ b) (hb : b < 2 ^ 64) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b - BitVec.ofNat 64 c) = decide (a ≤ b - c) := by
  rw [ofNat64_sub hbc hb]
  simpa [BitVec.ule] using decide_ofNat64_le_iff (a := a) (b := b - c) ha (by omega)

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
  let baseSpec := vecDequeChainEpochGrowSpec m.Heap m.Block hdrPtr oldCap links
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let bupdSpec : AbiSpec :=
    { stackNeed := baseSpec.stackNeed, pre := baseSpec.pre, post := fun rb rb' => |==> baseSpec.post rb rb' }
  refine abiCallOk_bupd_post (spec := bupdSpec) (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  let ext := vdGrowExt m hdrPtr oldCap physAvail slotsAvail allocStackNeed reallocStackNeed
  have hLinked := vdGrow_progLinked allocStackNeed reallocStackNeed ext hpl hcode rfl rfl
    (vdGrowExt_sound m hdrPtr oldCap physAvail slotsAvail allocStackNeed reallocStackNeed
      hpl hcode_grow hcode_fg hshim halloc hrealloc hmemcpy hmemmove)
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 0)
    (tp := 0#64) (abiSpec := bupdSpec) hLinked vdGrow_cc0
    (by simp only [bupdSpec, baseSpec, vecDequeChainEpochGrowSpec, vdGrowStackOf]; omega)
    (abiGpr1Pre baseSpec) (fun | [_], _ => |==> baseSpec.post (mkRegs1 hdrPtr) (mkRegs1 0#64) | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hxs
  dsimp only [abiGpr1Pre, baseSpec, vecDequeChainEpochGrowSpec, mkRegs1]
  refine Entails.trans (sepConj_mono (by sep_cancel : ctx ⊢ emp) Entails.rfl) ?_
  rw [AtomSep.emp_sepConj]; apply pure_sepConj_elim_left; rintro ⟨rfl, hmax, hphys, hslots⟩
  unfold VecDequeChainEpochWithCapOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨hhdr, hlen_le, hold_lt63, hhd_zero, hhd_pos, hbuf_ne, hbuf_al, hbuf_bnd⟩
  prog_inline; intro ab _; dsimp only [List.map]
  prog_enter
  prog_steps
  by_cases hc0 : oldCap = 0
  · -- Case 1: Fresh allocation (`oldCap = 0`)
    subst hc0; have hhd0 : head = 0 := hhd_zero rfl; subst hhd0
    have hnil : links = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil
    have hrc0 : rawVecGrowOneCap 0 = 4 := by decide
    simp only [hrc0, vecDequeGrowPhysCost, vecDequeGrowSlotsCost, ite_true, List.length_nil] at hmax hphys hslots ⊢
    refine wpProgOps_call_ext_gpr0 (xs := [x0])
      (F := ptsToU64 (x0 + 16#64) .full 0#64 ∗ ptsToU64 (x0 + 24#64) .full 0#64)
      rfl (Or.inl ⟨rfl, rfl, bufPtr, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [abiGpr1Pre, rawVecGrowOneFreshSpec, RawVec.rawVecGrowOneFreshUnifiedSpec, mkRegs1]
      refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
        (AtomSep.pure_sepConj_intro_left ⟨rfl, by omega, hmax, hphys, hslots⟩ Entails.rfl))
      sep_cancel
    · dsimp only [abiGpr1Post0, rawVecGrowOneFreshSpec, RawVec.rawVecGrowOneFreshUnifiedSpec, mkRegs1]
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro newPtr
      rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hnp_ne, hnp_al16, _, hnp_bnd⟩
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have h4_ne0 : (4 : Nat) ≠ 0 := by decide
      have h0_le4 : (0 : Nat) ≤ 4 := by decide
      refine Entails.trans ?_ (sepConj_mono (sepExists2_intro _ 0 newPtr) Entails.rfl)
      refine Entails.trans ?_ (sepConj_mono (AtomSep.pure_sepConj_intro_left
        ⟨hhdr, by omega, by omega, fun h => by omega, fun _ => by omega,
          hnp_ne, by omega, by omega⟩ Entails.rfl) Entails.rfl)
      simp only [Defs.ChainEpochSliceOwn, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
        h4_ne0, h0_le4, ite_false, ite_true, ptsToUninit_zero,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show 4 * 112 = 448 from rfl]
      sep_cancel
  · -- Case 2: Reallocation (`oldCap ≠ 0`)
    let newCap := rawVecGrowOneCap oldCap
    have hold_pos : 1 ≤ oldCap := by omega
    have hhd_lt : head < oldCap := hhd_pos hold_pos
    have hnew_lt63 : newCap * 112 < 2 ^ 63 := by dsimp only [MAX_MALLOC_REQ] at hmax; omega
    have hnew_ge_2old : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
    have hnew_ge_4 : 4 ≤ newCap := Nat.le_max_right _ _
    have hphys_g : reallocPhysCost (112 * newCap) ≤ physAvail := by
      simpa [vecDequeGrowPhysCost, hc0] using hphys
    have hslots_g : reallocSlotsCost (112 * newCap) ≤ slotsAvail := by
      simpa [vecDequeGrowSlotsCost, hc0] using hslots
    have hhp := m.Heap_mono (grow_phys_le physAvail hc0) (grow_slots_le slotsAvail hc0)
    have hnew_ne0 : rawVecGrowOneCap oldCap ≠ 0 := by change newCap ≠ 0; omega
    by_cases hwrap : head + links.length ≤ oldCap
    · -- Case 2a: Contiguous (no wrap)
      simp only [hc0, hwrap, ite_false, ite_true]
      refine entails_materialize_uninit bufPtr (head * 112) (by sep_frame; exact Entails.rfl)
        fun gap0 hgap0 => ?_
      have hslice_bnd :
          (bufPtr + BitVec.ofNat 64 (head * 112)).toNat + links.length * 112 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := head * 112) (n2 := links.length * 112) (by omega)
      refine entails_detach_slice m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) links hslice_bnd
        (by sep_frame; exact Entails.rfl) fun bsLinks H hbsLinks hrecLinks => ?_
      have hjoin_eq :
          (ptsTo bufPtr .full gap0 ∗ ptsTo (bufPtr + BitVec.ofNat 64 (head * 112)) .full bsLinks) =
          ptsTo bufPtr .full (gap0 ++ bsLinks) := by
        rw [← hgap0, ← ptsTo_append (by simp [hgap0, hbsLinks]; omega)]
      have hfull_len : (gap0 ++ bsLinks).length = (head + links.length) * 112 := by
        simp [hgap0, hbsLinks, Nat.add_mul]
      have htail_eq :
          (oldCap - (head + links.length)) * 112 = 112 * oldCap - (gap0 ++ bsLinks).length := by
        rw [hfull_len]; omega
      refine wpProgOps_call_ext_gpr0 (xs := [x0])
        (F := ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 links.length) ∗ H)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, bufPtr, gap0 ++ bsLinks, rfl⟩)) rfl rfl ?_ ?_
      · dsimp only [abiGpr1Pre, rawVecGrowOneGrowSpec, RawVec.rawVecGrowOneGrowUnifiedSpec, mkRegs1]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
          (AtomSep.pure_sepConj_intro_left
            ⟨rfl, by omega, hold_pos, hbuf_ne, by rw [hfull_len]; omega, hmax, hphys_g, hslots_g⟩
            Entails.rfl))
        rw [← hjoin_eq, ← htail_eq, hfull_len, show 112 * oldCap = oldCap * 112 by omega]
        sep_cancel
      · dsimp only [abiGpr1Post0, rawVecGrowOneGrowSpec, RawVec.rawVecGrowOneGrowUnifiedSpec, mkRegs1]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro newPtr
        rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hnp_ne, hnp_al16, _, hnp_bnd⟩
        prog_steps
        have _ : (BitVec.ofNat 64 head).ule (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 links.length) = true := by
          rw [ule_ofNat64_sub hlen_le (by omega) (by omega)]; exact decide_eq_true (by omega)
        prog_branch_true; prog_steps
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        have hsplit_new :
            ptsTo newPtr .full (gap0 ++ bsLinks) =
            (ptsTo newPtr .full gap0 ∗ ptsTo (newPtr + BitVec.ofNat 64 (head * 112)) .full bsLinks) := by
          rw [ptsTo_append (by simp [hgap0, hbsLinks]; omega), hgap0]
        have hnew_slice_bnd :
            (newPtr + BitVec.ofNat 64 (head * 112)).toNat + links.length * 112 ≤ 2 ^ 64 :=
          add_ofNat_bound (n1 := head * 112) (n2 := links.length * 112) (by omega)
        have hnew_no_wrap : head + links.length ≤ rawVecGrowOneCap oldCap := by
          change head + links.length ≤ newCap; omega
        rw [hsplit_new, hfull_len,
          show 112 * rawVecGrowOneCap oldCap - (head + links.length) * 112 =
            (rawVecGrowOneCap oldCap - (head + links.length)) * 112 by
            change 112 * newCap - _ = (newCap - _) * 112; omega]
        refine entails_bupd_forget newPtr gap0 (by sep_frame; exact Entails.rfl) ?_
        rw [hgap0]
        refine entails_reattach_slice hnew_slice_bnd hrecLinks (by sep_frame; exact Entails.rfl) ?_
        refine Entails.trans ?_ (sepConj_mono (sepExists2_intro _ head newPtr) hhp)
        refine Entails.trans ?_ (sepConj_mono (AtomSep.pure_sepConj_intro_left
          ⟨hhdr, by omega, hnew_lt63, fun h => by omega, fun _ => by omega,
            hnp_ne, by omega, by omega⟩ Entails.rfl) Entails.rfl)
        simp only [hnew_ne0, hnew_no_wrap, ite_false, ite_true]
        rw [show rawVecGrowOneCap oldCap * 112 = 112 * rawVecGrowOneCap oldCap by omega]
        sep_cancel
    · -- Case 2b: Wrapped (`head + links.length > oldCap`)
      simp only [hc0, hwrap, ite_false, ite_true]
      let firstLen := oldCap - head
      let wrapLen := links.length - firstLen
      have htake_len : (links.take firstLen).length = firstLen := List.length_take_of_le (by omega)
      have hdrop_len : (links.drop firstLen).length = wrapLen := List.length_drop
      have hbnd_first :
          (bufPtr + BitVec.ofNat 64 (head * 112)).toNat + (links.take firstLen).length * 112 ≤ 2 ^ 64 := by
        rw [htake_len]; exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega)
      refine entails_detach_slice m.Block (bufPtr + BitVec.ofNat 64 (head * 112))
        (links.take firstLen) hbnd_first (by sep_frame; exact Entails.rfl)
        fun bsFirst Hfirst hbsFirst hrecFirst => ?_
      refine entails_detach_slice m.Block bufPtr (links.drop firstLen) (by rw [hdrop_len]; omega)
        (by sep_frame; exact Entails.rfl) fun bsWrap Hwrap hbsWrap hrecWrap => ?_
      rw [htake_len] at hbsFirst; rw [hdrop_len] at hbsWrap
      refine entails_materialize_uninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112))
        ((head - wrapLen) * 112) (by sep_frame; exact Entails.rfl) fun gapMid hgapMid => ?_
      have hwg_len : (bsWrap ++ gapMid).length = head * 112 := by simp [hbsWrap, hgapMid]; omega
      have hfull_len : (bsWrap ++ gapMid ++ bsFirst).length = 112 * oldCap := by
        simp [hbsWrap, hgapMid, hbsFirst]; omega
      have hjoin_all :
          (ptsTo bufPtr .full bsWrap ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) .full gapMid ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (head * 112)) .full bsFirst) =
          ptsTo bufPtr .full (bsWrap ++ gapMid ++ bsFirst) := by
        have h1 : (ptsTo bufPtr .full bsWrap ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) .full gapMid) =
            ptsTo bufPtr .full (bsWrap ++ gapMid) := by
          rw [← hbsWrap, ← ptsTo_append (by simp [hbsWrap, hgapMid]; omega)]
        rw [← AtomSep.sepConj_assoc, h1, ← hwg_len,
          ← ptsTo_append (by simp [hbsWrap, hgapMid, hbsFirst]; omega)]
      refine wpProgOps_call_ext_gpr0 (xs := [x0])
        (F := ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 links.length) ∗ Hfirst ∗ Hwrap)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, bufPtr, bsWrap ++ gapMid ++ bsFirst, rfl⟩)) rfl rfl ?_ ?_
      · dsimp only [abiGpr1Pre, rawVecGrowOneGrowSpec, RawVec.rawVecGrowOneGrowUnifiedSpec, mkRegs1]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
          (AtomSep.pure_sepConj_intro_left
            ⟨rfl, by omega, hold_pos, hbuf_ne, by rw [hfull_len], hmax, hphys_g, hslots_g⟩
            Entails.rfl))
        rw [← hjoin_all, hfull_len, Nat.sub_self, ptsToUninit_zero,
          show 112 * oldCap = oldCap * 112 by omega]
        sep_cancel
      · dsimp only [abiGpr1Post0, rawVecGrowOneGrowSpec, RawVec.rawVecGrowOneGrowUnifiedSpec, mkRegs1]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro newPtr
        rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hnp_ne, hnp_al16, _, hnp_bnd⟩
        have hsplit_all :
            ptsTo newPtr .full (bsWrap ++ gapMid ++ bsFirst) =
            (ptsTo newPtr .full bsWrap ∗
              ptsTo (newPtr + BitVec.ofNat 64 (wrapLen * 112)) .full gapMid ∗
              ptsTo (newPtr + BitVec.ofNat 64 (head * 112)) .full bsFirst) := by
          rw [ptsTo_append (by simp [hbsWrap, hgapMid, hbsFirst]; omega), hwg_len,
            ptsTo_append (by simp [hbsWrap, hgapMid]; omega), hbsWrap, AtomSep.sepConj_assoc]
        rw [hsplit_all, hfull_len,
          show 112 * rawVecGrowOneCap oldCap - 112 * oldCap = (newCap - oldCap) * 112 by
            change 112 * newCap - _ = _; omega,
          show newPtr + BitVec.ofNat 64 (112 * oldCap) = newPtr + BitVec.ofNat 64 (oldCap * 112) by
            rw [Nat.mul_comm]]
        prog_steps
        have _ : (BitVec.ofNat 64 head).ule (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 links.length) = false := by
          rw [ule_ofNat64_sub hlen_le (by omega) (by omega)]; exact decide_eq_false (by omega)
        prog_branch_false; prog_steps
        let growHeap :=
          m.Heap (physAvail - reallocPhysCost (112 * rawVecGrowOneCap oldCap) + freePhysRefund (112 * oldCap))
            (slotsAvail - reallocSlotsCost (112 * rawVecGrowOneCap oldCap))
        let hdrOwn :=
          ptsToU64 x0 .full (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)) ∗ ptsToU64 (x0 + 8#64) .full newPtr ∗
          ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (x0 + 24#64) .full (BitVec.ofNat 64 links.length)
        by_cases hcmp : firstLen ≤ wrapLen
        · -- Subcase 2b-ii: `firstLen ≤ wrapLen` -> Block 4 (`memmove`)
          have _ : (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head).ule
              (BitVec.ofNat 64 links.length - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) = true := by
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ule_ofNat64_sub (by omega) (by omega) (by omega)]
            exact decide_eq_true hcmp
          prog_branch_true; prog_steps
          let newHead := newCap - firstLen
          rw [show (newCap - oldCap) * 112 = (newHead - oldCap) * 112 + firstLen * 112 by omega,
            ptsToUninit_add (by omega), addr_add_nat_add newPtr (oldCap * 112) ((newHead - oldCap) * 112),
            show oldCap * 112 + (newHead - oldCap) * 112 = newHead * 112 by omega]
          refine entails_materialize_uninit (newPtr + BitVec.ofNat 64 (newHead * 112))
            (firstLen * 112) (by sep_frame; exact Entails.rfl) fun dstBs hdstBs => ?_
          have hdst_addr :
              newPtr + (BitVec.ofNat 64 (rawVecGrowOneCap oldCap) - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) * 112#64 =
              newPtr + BitVec.ofNat 64 (newHead * 112) := by
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ofNat64_sub (a := newCap) (b := firstLen) (by omega) (by omega)]
            simpa [BitVec.mul_comm] using madd_112_eq newPtr (k := newHead) (by omega)
          have hsrc_addr :
              newPtr + BitVec.ofNat 64 head * 112#64 = newPtr + BitVec.ofNat 64 (head * 112) := by
            simpa [BitVec.mul_comm] using madd_112_eq newPtr (k := head) (by omega)
          have hlen_bv :
              ((BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head) <<< 7) -
                ((BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head) <<< 4) =
              BitVec.ofNat 64 (firstLen * 112) := by
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega)]
            simpa using lsl7_sub_lsl4 (cap := firstLen) (by omega)
          refine wpProgOps_call_ext_gpr1
            (xs := [newPtr + BitVec.ofNat 64 (newHead * 112),
              newPtr + BitVec.ofNat 64 (head * 112), BitVec.ofNat 64 (firstLen * 112)])
            (F := hdrOwn ∗ ptsTo newPtr .full bsWrap ∗
              ptsTo (newPtr + BitVec.ofNat 64 (wrapLen * 112)) .full gapMid ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((newHead - oldCap) * 112) ∗
              m.Block newPtr (112 * newCap) ∗ growHeap ∗ Hfirst ∗ Hwrap)
            rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dstBs, bsFirst, rfl⟩)))
            (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hdst_addr, hsrc_addr, hlen_bv])
            rfl ?_ ?_
          · dsimp only [abiGpr3Pre, memmoveSpec, mkRegs3, hdrOwn, growHeap]
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
              (AtomSep.pure_sepConj_intro_left
                ⟨by rw [hdstBs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
                  by rw [hbsFirst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
                  by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                     exact add_ofNat_bound (n1 := newHead * 112) (n2 := firstLen * 112) (by omega),
                  by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                     exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega)⟩
                Entails.rfl))
            sep_cancel
          · intro r0
            dsimp only [abiGpr3Post1, memmoveSpec, VerifiedLibraries.MuslRust.memcpySpec,
              mkRegs3, mkRegs1, hdrOwn, growHeap]
            prog_steps
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ofNat64_sub (a := newCap) (b := firstLen) (by omega) (by omega)]
            have hnew_wrap : ¬ newHead + links.length ≤ rawVecGrowOneCap oldCap := by
              change ¬ newHead + links.length ≤ newCap; omega
            have hnew_first_eq : rawVecGrowOneCap oldCap - newHead = oldCap - head := by
              change newCap - newHead = firstLen; omega
            have hmerge_uninit :
                (ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
                  ptsToUninit (newPtr + BitVec.ofNat 64 (head * 112)) (firstLen * 112) ∗
                  ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((newHead - oldCap) * 112)) =
                ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((newHead - wrapLen) * 112) := by
              have h1 :
                  (ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
                    ptsToUninit (newPtr + BitVec.ofNat 64 (head * 112)) (firstLen * 112)) =
                  ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((oldCap - wrapLen) * 112) := by
                rw [show head * 112 = wrapLen * 112 + (head - wrapLen) * 112 by omega,
                  ← addr_add_nat_add, ← ptsToUninit_add (by omega)]; congr 1; omega
              rw [← AtomSep.sepConj_assoc, h1,
                show oldCap * 112 = wrapLen * 112 + (oldCap - wrapLen) * 112 by omega,
                ← addr_add_nat_add, ← ptsToUninit_add (by omega)]; congr 1; omega
            refine entails_bupd_forget2
              (newPtr + BitVec.ofNat 64 (wrapLen * 112)) gapMid
              (newPtr + BitVec.ofNat 64 (head * 112)) bsFirst (by sep_frame; exact Entails.rfl) ?_
            rw [hgapMid, hbsFirst]
            refine entails_reattach_slice (dst := newPtr + BitVec.ofNat 64 (newHead * 112))
              (by rw [htake_len]; exact add_ofNat_bound (n1 := newHead * 112) (n2 := firstLen * 112) (by omega))
              hrecFirst (by sep_frame; exact Entails.rfl) ?_
            refine entails_reattach_slice (dst := newPtr) (by rw [hdrop_len]; omega)
              hrecWrap (by sep_frame; exact Entails.rfl) ?_
            refine Entails.trans ?_ (sepConj_mono (sepExists2_intro _ newHead newPtr) hhp)
            refine Entails.trans ?_ (sepConj_mono (AtomSep.pure_sepConj_intro_left
              ⟨hhdr, by omega, hnew_lt63, fun h => by omega, fun _ => by omega,
                hnp_ne, by omega, by omega⟩ Entails.rfl) Entails.rfl)
            simp only [hnew_ne0, hnew_wrap, hnew_first_eq, ite_false]
            rw [show rawVecGrowOneCap oldCap * 112 = 112 * newCap by change newCap * 112 = _; omega,
              ← hmerge_uninit]
            sep_cancel
        · -- Subcase 2b-i: `wrapLen < firstLen` -> Block 2 -> Block 3 (`tailCall memcpy`)
          have _ : (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head).ule
              (BitVec.ofNat 64 links.length - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) = false := by
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ule_ofNat64_sub (by omega) (by omega) (by omega)]
            exact decide_eq_false hcmp
          prog_branch_false; prog_steps
          have _ : (BitVec.ofNat 64 newCap - BitVec.ofNat 64 oldCap).ult
              (BitVec.ofNat 64 links.length - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) = false := by
            rw [ofNat64_sub (a := newCap) (b := oldCap) (by omega) (by omega),
              ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ofNat64_sub (a := links.length) (b := firstLen) (by omega) (by omega)]
            have h := decide_ofNat64_lt_iff (a := newCap - oldCap) (b := wrapLen) (by omega) (by omega)
            simpa [BitVec.ult] using h.trans (decide_eq_false (by omega))
          prog_branch_false; prog_steps
          rw [show (newCap - oldCap) * 112 = wrapLen * 112 + (newCap - (head + links.length)) * 112 by omega,
            ptsToUninit_add (by omega), addr_add_nat_add newPtr (oldCap * 112) (wrapLen * 112),
            show oldCap * 112 + wrapLen * 112 = (head + links.length) * 112 by omega]
          have hdst_addr :
              newPtr + BitVec.ofNat 64 oldCap * 112#64 = newPtr + BitVec.ofNat 64 (oldCap * 112) := by
            simpa [BitVec.mul_comm] using madd_112_eq newPtr (k := oldCap) (by omega)
          have hlen_bv :
              ((BitVec.ofNat 64 links.length - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) <<< 7) -
                ((BitVec.ofNat 64 links.length - (BitVec.ofNat 64 oldCap - BitVec.ofNat 64 head)) <<< 4) =
              BitVec.ofNat 64 bsWrap.length := by
            rw [ofNat64_sub (a := oldCap) (b := head) (by omega) (by omega),
              ofNat64_sub (a := links.length) (b := firstLen) (by omega) (by omega), hbsWrap]
            simpa using lsl7_sub_lsl4 (cap := wrapLen) (by omega)
          refine wpProgTerm_tailCall_ext_gpr0_bupd
            (xs := [newPtr + BitVec.ofNat 64 (oldCap * 112), newPtr, BitVec.ofNat 64 bsWrap.length])
            (F := hdrOwn ∗ ptsTo (newPtr + BitVec.ofNat 64 (head * 112)) .full bsFirst ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 ((head + links.length) * 112))
                ((newCap - (head + links.length)) * 112) ∗
              m.Block newPtr (112 * newCap) ∗ growHeap ∗ Hfirst ∗ Hwrap)
            rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bsWrap, rfl⟩)))
            (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hdst_addr, hlen_bv])
            rfl ?_ ?_
          · dsimp only [abiGpr3Pre, memcpyConsumeSrcSpec, mkRegs3, hdrOwn, growHeap]
            have hdst_mc : (newPtr + BitVec.ofNat 64 (oldCap * 112)).toNat + bsWrap.length ≤ 2 ^ 64 := by
              rw [hbsWrap]; exact add_ofNat_bound (n1 := oldCap * 112) (n2 := wrapLen * 112) (by omega)
            refine entails_bupd_forget (newPtr + BitVec.ofNat 64 (wrapLen * 112)) gapMid
              (by sep_frame; exact Entails.rfl) ?_
            rw [hgapMid]
            refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
              (AtomSep.pure_sepConj_intro_left ⟨rfl, by rw [hbsWrap]; omega, hdst_mc, by rw [hbsWrap]; omega⟩
                Entails.rfl))
            rw [hbsWrap]; sep_cancel
          · dsimp only [memcpyConsumePost, ProofLib.Arm64.V4.Bridges.matchGprList, hdrOwn, growHeap]
            rw [hbsWrap]
            have hu_hd :
                (ptsToUninit newPtr (wrapLen * 112) ∗
                  ptsToUninit (newPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112)) =
                ptsToUninit newPtr (head * 112) := by
              rw [← ptsToUninit_add (by omega)]; congr 1; omega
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
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            refine entails_reattach_slice (dst := newPtr + BitVec.ofNat 64 (head * 112))
              (by rw [htake_len]; exact add_ofNat_bound (n1 := head * 112) (n2 := firstLen * 112) (by omega))
              hrecFirst (by sep_frame; exact Entails.rfl) ?_
            refine entails_reattach_slice (dst := newPtr + BitVec.ofNat 64 (oldCap * 112))
              (by rw [hdrop_len]; exact add_ofNat_bound (n1 := oldCap * 112) (n2 := wrapLen * 112) (by omega))
              hrecWrap (by sep_frame; exact Entails.rfl) ?_
            refine Entails.trans ?_ (sepConj_mono (sepExists2_intro _ head newPtr) hhp)
            refine Entails.trans ?_ (sepConj_mono (AtomSep.pure_sepConj_intro_left
              ⟨hhdr, by omega, hnew_lt63, fun h => by omega, fun _ => by omega,
                hnp_ne, by omega, by omega⟩ Entails.rfl) Entails.rfl)
            simp only [hnew_ne0, hnew_no_wrap, ite_false, ite_true]
            rw [show rawVecGrowOneCap oldCap * 112 = 112 * newCap by change newCap * 112 = _; omega,
              ← hjoin_slices, ← hu_hd]
            sep_cancel

end LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
