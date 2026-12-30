/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveGen
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveV4
import LibsignalBinary.Proofs.Runtime.AllocShims
import GeneratedLean.VDec.RuntimeV5GrowOneVecU8StdDecomp
import GeneratedLean.VDec.ProtoV5GrowOneChainDecomp

/-!
# Generic `RawVec` Growth & Allocation Contracts (`Protocol.RawVecGenBase`)

ProofLib V5 contracts for `RawVecInner::finish_grow`, `do_reserve_and_handle`, and
`RawVec::grow_one` across `libsignal_protocol` and `std` instantiations, parameterized
over arbitrary `(block, heapIn, heapOut)`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.RawVecGenBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded
  ptsTo ptsToU64 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rawVecGrowCapGen rustAllocPoolSpec rustReallocPoolSpec
  finishGrowFreshPoolSpec finishGrowReallocPoolSpec
  finish_grow_fresh_pool_atom_ok finish_grow_realloc_pool_atom_ok
  rustStdCallConvTable ccId_gpr cc5_0 cc6_1 callConvToCallSig?_cc6_1)
open VerifiedLibraries.RustStd.AllocV4 (doReserve3stdAtom doReserve3std_l2 doReserve3std_lower_l2)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (protoFinishGrowAtom protoDoReserveAtom
  growOneChainAtom rawVecGrowOneCap)

open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open GeneratedLean.VDec.RuntimeV5GrowOneVecU8StdDecomp (runtimeGrowOneVecU8Std_cc
  runtimeGrowOneVecU8Std_ccTable runtimeGrowOneVecU8Std_hints runtimeGrowOneVecU8Std_l1
  runtimeGrowOneVecU8Std_l2 runtimeGrowOneVecU8Std_atom_ok)
open GeneratedLean.VDec.ProtoV5GrowOneChainDecomp (protoGrowOneChain_cc protoGrowOneChain_ccTable
  protoGrowOneChain_hints protoGrowOneChain_l2 protoGrowOneChain_lowerSoundWith)

public section

abbrev stdFinishGrowAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

abbrev stdGrowOneVecU8Atom :=
  LibsignalBinary.Generated.Runtime.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom

theorem abiCallOk_pure_guard {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec} {φ : Prop}
    (hstk : s2.stackNeed ≤ s1.stackNeed)
    (hpre : ∀ rb, s1.pre rb ⊢ ⌜φ⌝ ∗ s2.pre rb)
    (hpost : ∀ rb rb', φ → s2.post rb rb' ⊢ s1.post rb rb')
    (hok : φ → AbiCallOk onExit entry ctx s2) :
    AbiCallOk onExit entry ctx s1 := by
  intro rb sp0 hsp hstk1
  have h1 : ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp sp0 ∗ s1.pre rb ⊢
      ⌜φ⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp sp0 ∗ s2.pre rb) := by
    ipm enter as [hctx, hreg, hsb, hs1]
    ipm have [hφ, hs2] consuming hs1 by hpre rb
    ipm frame!
  refine AtomSep.Reaches.conseq h1 (fun _ => AtomSep.Entails.rfl) ?_
  refine AtomSep.Reaches.pure_left fun hφ => ?_
  exact AtomSep.AbiCallOk.conseq (spec' := { stackNeed := s1.stackNeed, pre := s2.pre, post := s1.post })
    hstk (fun _ => AtomSep.Entails.rfl) (fun r r' => hpost r r' hφ) (hok hφ) rb sp0 hsp hstk1

theorem sp64_sret_props {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (h64 : 64 ≤ sp.toNat) :
    (sp - 64#64) + 8#64 ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hadd : ((sp - 64#64) + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub]; simp; omega
  refine ⟨?_, by omega, by omega⟩
  intro h0
  have : ((sp - 64#64) + 8#64).toNat = 0 := by rw [h0]; rfl
  omega

theorem bv_max_if {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 b < BitVec.ofNat 64 a then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (Nat.max a b) := by
  split_ifs with h
  · have hlt : b < a := by simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h; omega
    congr 1; simp only [Nat.max_def]; split_ifs
    · omega
    · rfl
  · have hle : a ≤ b := by simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h; omega
    congr 1; simp only [Nat.max_def]; split_ifs
    · omega

@[expose] def rvAllocStepSpec (block : BitVec 64 → Nat → SepProp)
    (stackNeed req : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧
      rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req⌝ ∗ heapIn
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗ heapOut

@[expose] def rvReallocStepSpec (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
      rb.x3.toNat = newReq ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + newReq ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block rb'.x0 newReq ∗ heapOut

@[expose] def rvFinishGrowFreshSpec (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (newReq stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 48 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      rb.x5.toNat * rb.x3.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
    ptsToUninit outPtr 24 ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut

@[expose] def rvFinishGrowReallocSpec (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 48 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧ rb.x5.toNat * rb.x1.toNat = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧
      bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut

@[expose] def rvDoReserveFreshU8Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (newCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapOut

@[expose] def rvDoReserveGrowU8Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧ 2 * oldCap ≤ 2 ^ 30 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗ heapOut

@[expose] def rvGrowOneFreshSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 8 ≤ newReq ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heapIn
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut

@[expose] def rvGrowOneGrowSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemSize oldCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ 8 ≤ elemSize ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut

end

/-! ## Private Arithmetic, Separation, and V5 Lifting Helpers -/

private theorem abiCallOk_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec)
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' :=
  hok.conseq hneed hpre hpost

private theorem abiCallOk_extract_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {φ : Prop}
    {P : AtomSep.MachineRegs → Prop} {R : AtomSep.MachineRegs → SepProp}
    {stackNeed : Nat} {post : AtomSep.MachineRegs → AtomSep.MachineRegs → SepProp}
    (himp : ∀ rb, P rb → φ)
    (hcall : φ → AbiCallOk onExit entry ctx
      { stackNeed := stackNeed, pre := fun rb => ⌜P rb⌝ ∗ R rb, post := post }) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed, pre := fun rb => ⌜P rb⌝ ∗ R rb, post := post } :=
  abiCallOk_pure_guard (Nat.le_refl _)
    (fun rb => AtomSep.pure_sepConj_elim_left fun hP => by
      have _ := himp rb hP; ipm enter as [hR]; ipm frame!)
    (fun _ _ _ => AtomSep.Entails.rfl) hcall

private theorem l2_raise_lower {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {sn : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn1 fn2 : V4Fn}
    (hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc sn .sysv abPred fn1)
    (hEq : L2.raiseFn .erased fn1 {} = fn2) (hAlloc : fn2.allocas = fn1.allocas) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc sn .sysv fn2 := by
  have hRef : FnRefinesTerm arm64V4Arch .erased AtomSep.emp (pers_emp_persistent arm64V4Arch.logic)
      (L2.raiseFn .erased fn1 {}) fn1 :=
    L2.raiseFn_refines_term arm64V4Arch .erased AtomSep.emp _ fn1 {}
      (fun _ _ h => nomatch h) (L2.rawTableConsistent_empty arm64V4Arch)
  rw [hEq] at hRef
  have hEmp : ctx ⊢ AtomSep.emp := by ipm enter as [_]; ipm frame!
  exact (hL1.of_refines (fnHi := fn2) (fnLo := fn1)
    (hPers := pers_emp_persistent arm64V4Arch.logic) hAlloc hEmp hRef).forget

private theorem bv_shl1_ofNat {n : Nat} (h : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm n 2]

private theorem bv_ult_max {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 b).ult (BitVec.ofNat 64 a) = true
      then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (Nat.max a b) := by
  simpa only [BitVec.ult_iff_lt] using bv_max_if ha hb

private theorem bv_do_reserve_cap_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hcap : 2 * oldCap ≤ 2 ^ 30) (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) :
    let m1 := if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true
      then x2 + x1 else BitVec.ofNat 64 oldCap <<< 1
    (if (8#64).ult m1 = true then m1 else 8#64) =
      BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat]
  dsimp only
  rw [hadd, bv_shl1_ofNat (by omega), bv_ult_max (by omega) (by omega)]
  change (if (BitVec.ofNat 64 8).ult _ = true then _ else BitVec.ofNat 64 8) = _
  rw [bv_ult_max (Nat.max_lt.mpr ⟨by omega, by omega⟩) (by omega)]; rfl

private theorem bv_grow_one_cap {oldCap : Nat} (hcap : 2 * oldCap < 2 ^ 64) :
    (if (4#64).ult (BitVec.ofNat 64 oldCap <<< 1) = true
      then BitVec.ofNat 64 oldCap <<< 1 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  rw [bv_shl1_ofNat hcap, bv_ult_max hcap (by omega)]; rfl

private theorem alloca32_split_elim {R : SepProp} {a : BitVec 64} :
    (R ∗ AtomSep.IPM.IpmLogic.pure (a.toNat + { size := 32, align := 16 : AllocaSlot }.size ≤ 2 ^ 64) ∗
      AtomSep.IPM.IpmLogic.sepConj
        (AtomSep.IPM.IpmLogic.sepConj (AtomSep.IPM.IpmLogic.ptsToUninit a 8)
          (AtomSep.IPM.IpmLogic.ptsToUninit (a + 8#64) 24))
        AtomSep.emp) ⊢
      ⌜a.toNat + 32 ≤ 2 ^ 64⌝ ∗ (R ∗ ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 24) := by
  ipm enter as [hR, hpb, [[ha0, ha1], _hemp]]; ipm frame!

private theorem pure_sep_ctx_elim {P : Prop} {R F Q : SepProp} (h : P → R ∗ F ⊢ Q) :
    ((⌜P⌝ ∗ R) ∗ F) ⊢ Q := by
  refine AtomSep.Entails.trans (Q := ⌜P⌝ ∗ (R ∗ F)) (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem pure_sep_right_elim {P : Prop} {R F Q : SepProp} (h : P → R ∗ F ⊢ Q) :
    (F ∗ (⌜P⌝ ∗ R)) ⊢ Q := by
  refine AtomSep.Entails.trans (Q := ⌜P⌝ ∗ (R ∗ F)) (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private abbrev FgSretSpec (oldCap newCap newReq stackSub : Nat)
    (outPtr oldPtr alignBv elemBv : BitVec 64) (extraIn : SepProp)
    (extraOut : BitVec 64 → SepProp) : AbiSpec :=
  { stackNeed := 48 + stackSub
    pre := fun rb =>
      ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧
        rb.x2 = oldPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧ rb.x4 = alignBv ∧ rb.x5 = elemBv⌝ ∗
      ptsToUninit outPtr 24 ∗ extraIn
    post := fun _ _ =>
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗ extraOut newPtr }

private def fgSretPre (oldCap : Nat) (oldPtr : BitVec 64) (newCap : Nat)
    (alignBv elemBv : BitVec 64) (extraIn : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5] =>
    ⌜x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 = BitVec.ofNat 64 oldCap ∧ x2 = oldPtr ∧
      x3 = BitVec.ofNat 64 newCap ∧ x4 = alignBv ∧ x5 = elemBv⌝ ∗
    ptsToUninit x0 24 ∗ extraIn
  | _ => ⌜False⌝

private def fgSretPost (newReq : Nat) (extraOut : BitVec 64 → SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | x0 :: _, _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full newPtr ∗
      ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 newReq) ∗ extraOut newPtr
  | _, _ => ⌜False⌝

private theorem fg_sret_gpr_ok {onExit : ProcessOutcome → Prop} {fgEntry : BitVec 64}
    {ctx : SepProp} {oldCap newCap newReq stackSub : Nat}
    {oldPtr alignBv elemBv : BitVec 64} {extraIn : SepProp} {extraOut : BitVec 64 → SepProp}
    (hfg : ∀ outPtr, AbiCallOk onExit fgEntry ctx
      (FgSretSpec oldCap newCap newReq stackSub outPtr oldPtr alignBv elemBv extraIn extraOut)) :
    AbiCallOk onExit fgEntry ctx
      { stackNeed := 48 + stackSub
        pre := fun rb => fgSretPre oldCap oldPtr newCap alignBv elemBv extraIn (aapcs64GprVals 6 rb)
        post := fun rb rb' => fgSretPost newReq extraOut (aapcs64GprVals 6 rb) (aapcs64GprVals 0 rb') } := by
  intro rb sp0 hsp hstk
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (hfg rb.x0 rb sp0 hsp hstk)
  simp only [fgSretPre, aapcs64GprVals]; ipm enter as [hctx, hreg, hsb, hP, hu, hex]; ipm frame!

private theorem fg_sret_post_elim {a : BitVec 64} {newReq : Nat}
    {extraOut : BitVec 64 → SepProp} {F Q : SepProp}
    (hk : ∀ newPtr,
      newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64 →
      ptsToU64 (a + 8#64) .full 0#64 ∗ ptsToU64 (a + 16#64) .full newPtr ∗
      ptsToU64 (a + 24#64) .full (BitVec.ofNat 64 newReq) ∗ extraOut newPtr ∗ F ⊢ Q) :
    ((∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 (a + 8#64) .full 0#64 ∗ ptsToU64 (a + 8#64 + 8#64) .full newPtr ∗
      ptsToU64 (a + 8#64 + 16#64) .full (BitVec.ofNat 64 newReq) ∗ extraOut newPtr) ∗ F) ⊢ Q := by
  have ha16 : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
  have ha24 : a + 8#64 + 16#64 = a + 24#64 := by bv_omega
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun newPtr => ?_
  rw [ha16, ha24]
  exact pure_sep_ctx_elim fun h => AtomSep.Entails.trans (by sep_perm) (hk newPtr h)

private theorem fg_fresh_sret_adapt {onExit : ProcessOutcome → Prop} {fgEntry : BitVec 64}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp} {outPtr oldPtr alignBv : BitVec 64}
    {elemSize newCap stackSub : Nat} {heapIn heapOut : SepProp}
    (hal_val : alignBv = 1#64 ∨ alignBv = 8#64) (hal_le : alignBv.toNat ≤ elemSize * newCap)
    (hpos : 1 ≤ elemSize * newCap) (hle30 : elemSize * newCap ≤ 2 ^ 30)
    (helem_lt : elemSize < 2 ^ 64) (hnew_lt : newCap < 2 ^ 64)
    (hfg : AbiCallOk onExit fgEntry ctx
      (rvFinishGrowFreshSpec block outPtr (elemSize * newCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit fgEntry ctx
      (FgSretSpec 0 newCap (elemSize * newCap) stackSub outPtr oldPtr alignBv
        (BitVec.ofNat 64 elemSize) heapIn
        (fun newPtr => ptsToUninit newPtr (elemSize * newCap) ∗ block newPtr (elemSize * newCap) ∗ heapOut)) :=
  abiCallOk_conseq hfg (Nat.le_refl _)
    (fun rb => by
      dsimp only [rvFinishGrowFreshSpec, FgSretSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd, hx1, _, hx3, hx4, hx5⟩ => ?_
      have hmul : rb.x5.toNat * rb.x3.toNat = elemSize * newCap := by
        simp only [hx5, hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helem_lt, Nat.mod_eq_of_lt hnew_lt]
      ipm enter as [hu, hh]; ipm frame!
      exact ⟨hx0, by omega, hx1, hmul, hpos, by omega, by rw [hx4]; exact hal_val, by rw [hx4]; exact hal_le⟩)
    (fun _ _ => by dsimp only [rvFinishGrowFreshSpec]; exact AtomSep.sepExists_mono fun _ => by sep_perm)

private theorem fg_realloc_sret_adapt {onExit : ProcessOutcome → Prop} {fgEntry : BitVec 64}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp} {outPtr oldPtr alignBv : BitVec 64}
    {bs : List (BitVec 8)} {elemSize oldCap newCap stackSub : Nat} {heapIn heapOut : SepProp}
    (hal_val : alignBv = 1#64 ∨ alignBv = 8#64) (hal_le : alignBv.toNat ≤ elemSize * newCap)
    (hold_pos : 1 ≤ oldCap) (hold_ne0 : oldPtr ≠ 0#64) (hbs_le : bs.length ≤ elemSize * oldCap)
    (hold_le : elemSize * oldCap ≤ elemSize * newCap) (hpos : 1 ≤ elemSize * newCap)
    (hle30 : elemSize * newCap ≤ 2 ^ 30) (helem_lt : elemSize < 2 ^ 64)
    (hold_lt : oldCap < 2 ^ 64) (hnew_lt : newCap < 2 ^ 64)
    (hfg : AbiCallOk onExit fgEntry ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs (elemSize * oldCap) (elemSize * newCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit fgEntry ctx
      (FgSretSpec oldCap newCap (elemSize * newCap) stackSub outPtr oldPtr alignBv
        (BitVec.ofNat 64 elemSize)
        (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
          block oldPtr (elemSize * oldCap) ∗ heapIn)
        (fun newPtr => ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * newCap - bs.length) ∗
          block newPtr (elemSize * newCap) ∗ heapOut)) :=
  abiCallOk_conseq hfg (Nat.le_refl _)
    (fun rb => by
      dsimp only [rvFinishGrowReallocSpec, FgSretSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd, hx1, hx2, hx3, hx4, hx5⟩ => ?_
      have hx1_ne0 : rb.x1 ≠ 0#64 := fun h0 => by
        have : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [← hx1, h0]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt] at this; omega
      have hm1 : rb.x5.toNat * rb.x1.toNat = elemSize * oldCap := by
        simp only [hx5, hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helem_lt, Nat.mod_eq_of_lt hold_lt]
      have hm3 : rb.x5.toNat * rb.x3.toNat = elemSize * newCap := by
        simp only [hx5, hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helem_lt, Nat.mod_eq_of_lt hnew_lt]
      ipm enter as [hu, [hbs, huo, hblk, hh]]; ipm frame!
      exact ⟨hx0, by omega, hx1_ne0, hx2, hold_ne0, hm1, hm3, hbs_le, hold_le, hpos, by omega,
        by rw [hx4]; exact hal_val, by rw [hx4]; exact hal_le⟩)
    (fun _ _ => by dsimp only [rvFinishGrowReallocSpec]; exact AtomSep.sepExists_mono fun _ => by sep_perm)

/-! ## COMDAT-Twin Reduction & `finish_grow` (`proto` and `std`) -/

private def protoTwinIdMap (id : AtomSep.ObjLink.AtomId) : AtomSep.ObjLink.AtomId :=
  if id == stdFinishGrowAtom.id then protoFinishGrowAtom.id
  else if id == doReserve3stdAtom.id then protoDoReserveAtom.id
  else id

private abbrev protoTwinPl (pl : LinkPlacement) : LinkPlacement :=
  AtomSep.ObjLink.pullPlacement0 pl protoTwinIdMap id

private theorem protoTwinPl_addr_fg (pl : LinkPlacement) :
    (protoTwinPl pl).atomAddr stdFinishGrowAtom.id = pl.atomAddr protoFinishGrowAtom.id := by
  simp [protoTwinPl, protoTwinIdMap]

private theorem protoTwinPl_addr_dr (pl : LinkPlacement) :
    (protoTwinPl pl).atomAddr doReserve3stdAtom.id = pl.atomAddr protoDoReserveAtom.id := by
  have hne : (doReserve3stdAtom.id == stdFinishGrowAtom.id) = false := by decide +kernel
  simp [protoTwinPl, protoTwinIdMap, hne]

private theorem protoTwinPl_ven_fg (pl : LinkPlacement) (off : Nat) :
    (protoTwinPl pl).veneerAt stdFinishGrowAtom.id off = pl.veneerAt protoFinishGrowAtom.id off := by
  simp [protoTwinPl, protoTwinIdMap]

private theorem protoTwinPl_ven_dr (pl : LinkPlacement) (off : Nat) :
    (protoTwinPl pl).veneerAt doReserve3stdAtom.id off = pl.veneerAt protoDoReserveAtom.id off := by
  have hne : (doReserve3stdAtom.id == stdFinishGrowAtom.id) = false := by decide +kernel
  simp [protoTwinPl, protoTwinIdMap, hne]

private theorem proto_fg_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded protoFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (protoTwinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := stdFinishGrowAtom)
    (idMap := protoTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact AtomSep.Entails.rfl

private theorem proto_dr_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded protoDoReserveAtom pl ⊢ CodeAtomLoaded doReserve3stdAtom (protoTwinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := doReserve3stdAtom)
    (idMap := protoTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact AtomSep.Entails.rfl

private theorem rvAllocStep_to_pool {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {stackSub newReq : Nat} {heapIn heapOut : SepProp}
    (halloc : AbiCallOk onExit entry ctx (rvAllocStepSpec block stackSub newReq heapIn heapOut)) :
    AbiCallOk onExit entry ctx
      (rustAllocPoolSpec heapIn (fun _ => heapOut) block
        (fun req _ => req = newReq ∧ req ≤ 2 ^ 30) stackSub) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rustAllocPoolSpec]
  refine AtomSep.Reaches.mono_pre
    (P' := ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ rb.x0.toNat = newReq ∧ rb.x0.toNat ≤ 2 ^ 30⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp stackSub ∗ heapIn))
    (by sep_perm) ?_
  refine AtomSep.Reaches.pure_left fun ⟨h1, _, ha16, har, hreq, hle30⟩ => ?_
  have hcall := halloc rb stackSub hsp (Nat.le_refl _)
  refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) hcall
  · dsimp only [rvAllocStepSpec]
    have hφ : rb.x0.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
        rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ newReq := ⟨hreq, by omega, by omega, ha16, by omega⟩
    ipm enter as [hc, hr, hs, hh]; ipm frame!
  · dsimp only [rvAllocStepSpec]
    rw [hreq]; exact AtomSep.Entails.rfl

private theorem rvReallocStep_to_pool {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {oldPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq newReq stackSub : Nat} {heapIn heapOut : SepProp}
    (hrealloc : AbiCallOk onExit entry ctx
      (rvReallocStepSpec block stackSub oldPtr bs oldReq newReq heapIn heapOut)) :
    ∀ oldReq' : Nat, AbiCallOk onExit entry ctx
      (rustReallocPoolSpec heapIn (fun _ => heapOut) block oldPtr bs oldReq'
        (fun newReq' _ => oldReq' = oldReq ∧ newReq' = newReq ∧ newReq' ≤ 2 ^ 30) stackSub) := by
  intro oldReq'
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rustReallocPoolSpec]
  refine AtomSep.Reaches.mono_pre
    (P' := ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq' ∧ oldPtr ≠ 0#64 ∧
        rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
        bs.length ≤ oldReq' ∧ 1 ≤ oldReq' ∧ oldReq' ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
        oldReq' = oldReq ∧ rb.x3.toNat = newReq ∧ rb.x3.toNat ≤ 2 ^ 30⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp stackSub ∗
        ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq' - bs.length) ∗
        block oldPtr oldReq' ∗ heapIn))
    (by sep_perm) ?_
  refine AtomSep.Reaches.pure_left fun ⟨hx0, hx1, hnz, ha16, han, hbs, h1old, hole, _, holdEq, hnewEq, hle30⟩ => ?_
  subst holdEq
  have hcall := hrealloc rb stackSub hsp (Nat.le_refl _)
  refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) hcall
  · dsimp only [rvReallocStepSpec]
    have hφ : rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq' ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
        rb.x3.toNat = newReq ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq' ∧ oldReq' ≤ newReq ∧
        1 ≤ newReq ∧ newReq ≤ 2 ^ 30 :=
      ⟨hx0, hx1, ha16, by omega, hnewEq, hnz, hbs, by omega, by omega, by omega⟩
    ipm enter as [hc, hr, hs, hp, hu, hb, hh]; ipm frame!
  · dsimp only [rvReallocStepSpec]
    rw [hnewEq]; exact AtomSep.Entails.rfl

private theorem finishGrowFreshPool_to_rv {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {outPtr : BitVec 64}
    {newReq stackSub : Nat} {heapIn heapOut : SepProp}
    (hbase : AbiCallOk onExit entry ctx
      (finishGrowFreshPoolSpec heapIn (fun _ => heapOut) block
        (fun req _ => req = newReq ∧ req ≤ 2 ^ 30) outPtr stackSub)) :
    AbiCallOk onExit entry ctx
      (rvFinishGrowFreshSpec block outPtr newReq stackSub heapIn heapOut) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rvFinishGrowFreshSpec]
  refine AtomSep.Reaches.mono_pre
    (P' := ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
        rb.x5.toNat * rb.x3.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
        (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp (48 + stackSub) ∗
        ptsToUninit outPtr 24 ∗ heapIn))
    (by sep_perm) ?_
  refine AtomSep.Reaches.pure_left fun ⟨hx0, hbnd, hx1, hmul, h1, hle30, hal, hal_le⟩ => ?_
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal with h | h <;> (rw [h]; decide)
  have hcall := hbase rb (48 + stackSub) hsp (Nat.le_refl _)
  refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) hcall
  · dsimp only [finishGrowFreshPoolSpec]
    have hφ : rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
        1 ≤ rb.x5.toNat * rb.x3.toNat ∧ rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 62 ∧
        rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
        rb.x5.toNat * rb.x3.toNat = newReq ∧ rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 30 :=
      ⟨hx0, hbnd, hx1, by omega, by omega, hal16, by omega, hmul, by omega⟩
    ipm enter as [hc, hr, hs, hu, hh]; ipm frame!
  · dsimp only [finishGrowFreshPoolSpec]
    rw [hmul]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    exact AtomSep.sepExists_intro (fun newPtr : BitVec 64 =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut) rb'.x0

private theorem finishGrowReallocPool_to_rv {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {outPtr oldPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq newReq stackSub : Nat} {heapIn heapOut : SepProp}
    (hbase : AbiCallOk onExit entry ctx
      (finishGrowReallocPoolSpec heapIn (fun _ _ => heapOut) block
        (fun oldReq' newReq' _ => oldReq' = oldReq ∧ newReq' = newReq ∧ newReq' ≤ 2 ^ 30)
        outPtr oldPtr bs stackSub)) :
    AbiCallOk onExit entry ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldReq newReq stackSub heapIn heapOut) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rvFinishGrowReallocSpec]
  refine AtomSep.Reaches.mono_pre
    (P' := ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
        oldPtr ≠ 0#64 ∧ rb.x5.toNat * rb.x1.toNat = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧
        bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
        (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp (48 + stackSub) ∗
        ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        block oldPtr oldReq ∗ heapIn))
    (by sep_perm) ?_
  refine AtomSep.Reaches.pure_left
    fun ⟨hx0, hbnd, hx1, hx2, hnz, hm1, hm3, hbs, hole, h1, hle30, hal, hal_le⟩ => ?_
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal with h | h <;> (rw [h]; decide)
  have hx5_pos : 1 ≤ rb.x5.toNat := by
    by_contra h0; have : rb.x5.toNat = 0 := by omega
    rw [this, Nat.zero_mul] at hm3; omega
  have hx1_pos : 1 ≤ rb.x1.toNat := by
    by_contra h0; apply hx1; apply BitVec.eq_of_toNat_eq; change rb.x1.toNat = 0; omega
  have hold_pos : 1 ≤ rb.x5.toNat * rb.x1.toNat := Nat.mul_pos hx5_pos hx1_pos
  have hcall := hbase rb (48 + stackSub) hsp (Nat.le_refl _)
  refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) hcall
  · dsimp only [finishGrowReallocPoolSpec]
    rw [hm1]
    have hφ : rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
        oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧
        oldReq ≤ rb.x5.toNat * rb.x3.toNat ∧ rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 62 ∧
        rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
        oldReq = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧ rb.x5.toNat * rb.x3.toNat ≤ 2 ^ 30 :=
      ⟨hx0, hbnd, hx1, hx2, hnz, hbs, by omega, by omega, by omega, hal16, by omega, rfl, hm3, by omega⟩
    ipm enter as [hc, hr, hs, hu, hp, huo, hb, hh]; ipm frame!
  · dsimp only [finishGrowReallocPoolSpec]
    rw [hm3]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    exact AtomSep.sepExists_intro (fun newPtr : BitVec 64 =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut) rb'.x0

private theorem proto_fg_code {pl : LinkPlacement} {ctx : SepProp}
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl) :
    ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl := by
  refine AtomSep.Entails.trans halloc_ctx ?_
  unfold ProtocolAllocDropCtx
  ipm enter as [_c0, _c1, _c2, _c3, _c4, _c5, _c6, _c7, hfg, _c9, _c10, _r0]; ipm frame!

private theorem std_fg_code {pl : LinkPlacement} {ctx : SepProp}
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded stdFinishGrowAtom pl := by
  refine AtomSep.Entails.trans hrt ?_
  unfold RuntimeLoadedCtx
  ipm enter as [_a0, _a1, _a2, _a3, _a4, _a5, _a6, _a7, _a8, _a9, _a10, _a11, hfg, _a13, _rest]
  ipm frame!

public section

theorem proto_fg_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hstk : 64 ≤ stackSub)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rvAllocStepSpec block stackSub newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newReq stackSub heapIn heapOut) := by
  let _ := hstk
  rw [← protoTwinPl_addr_fg pl]
  exact finishGrowFreshPool_to_rv <|
    finish_grow_fresh_pool_atom_ok heapIn (fun _ => heapOut) block
      (fun req _ => req = newReq ∧ req ≤ 2 ^ 30) outPtr stackSub
      (AtomSep.Entails.trans (proto_fg_code halloc_ctx) (proto_fg_twin_loaded pl))
      (by rw [protoTwinPl_ven_fg]; exact hpl.no_veneers protoFinishGrowAtom.id 0x68)
      (by rw [protoTwinPl_ven_fg]; exact hpl.no_veneers protoFinishGrowAtom.id 0x74)
      (rust_no_alloc_shim_in_runtime_ctx (pl := pl) hpl.runtime hrt)
      (rvAllocStep_to_pool halloc)

theorem std_fg_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hstk : 64 ≤ stackSub)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rvAllocStepSpec block stackSub newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newReq stackSub heapIn heapOut) := by
  let _ := hstk
  exact finishGrowFreshPool_to_rv <|
    finish_grow_fresh_pool_atom_ok heapIn (fun _ => heapOut) block
      (fun req _ => req = newReq ∧ req ≤ 2 ^ 30) outPtr stackSub
      (std_fg_code hrt) hplR.ven_finish_grow_std_shim hplR.ven_finish_grow_std_alloc
      (rust_no_alloc_shim_in_runtime_ctx hplR hrt)
      (rvAllocStep_to_pool halloc)

theorem proto_fg_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rvReallocStepSpec block stackSub oldPtr bs oldReq newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldReq newReq stackSub heapIn heapOut) := by
  rw [← protoTwinPl_addr_fg pl]
  exact finishGrowReallocPool_to_rv <|
    finish_grow_realloc_pool_atom_ok heapIn (fun _ _ => heapOut) block
      (fun oldReq' newReq' _ => oldReq' = oldReq ∧ newReq' = newReq ∧ newReq' ≤ 2 ^ 30)
      outPtr oldPtr bs stackSub
      (AtomSep.Entails.trans (proto_fg_code halloc_ctx) (proto_fg_twin_loaded pl))
      (by rw [protoTwinPl_ven_fg]; exact hpl.no_veneers protoFinishGrowAtom.id 0x58)
      (rvReallocStep_to_pool hrealloc)

theorem std_fg_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rvReallocStepSpec block stackSub oldPtr bs oldReq newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldReq newReq stackSub heapIn heapOut) :=
  finishGrowReallocPool_to_rv <|
    finish_grow_realloc_pool_atom_ok heapIn (fun _ _ => heapOut) block
      (fun oldReq' newReq' _ => oldReq' = oldReq ∧ newReq' = newReq ∧ newReq' ≤ 2 ^ 30)
      outPtr oldPtr bs stackSub
      (std_fg_code hrt) hplR.ven_finish_grow_std_realloc
      (rvReallocStep_to_pool hrealloc)

end

/-! ## `proto_do_reserve_and_handle` Shared V5 Proofs (`fresh` & `grow`) -/

private theorem fg_sret_gpr1_ok {onExit : ProcessOutcome → Prop} {fgEntry : BitVec 64}
    {ctx : SepProp} {oldCap newCap newReq stackSub : Nat}
    {oldPtr alignBv elemBv : BitVec 64} {extraIn : SepProp} {extraOut : BitVec 64 → SepProp}
    (hfg : ∀ outPtr, AbiCallOk onExit fgEntry ctx
      (FgSretSpec oldCap newCap newReq stackSub outPtr oldPtr alignBv elemBv extraIn extraOut)) :
    AbiCallOk onExit fgEntry ctx
      { stackNeed := 48 + stackSub
        pre := fun rb => fgSretPre oldCap oldPtr newCap alignBv elemBv extraIn (aapcs64GprVals 6 rb)
        post := fun rb rb' => fgSretPost newReq extraOut (aapcs64GprVals 6 rb) (aapcs64GprVals 1 rb') } := by
  intro rb sp0 hsp hstk
  refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (hfg rb.x0 rb sp0 hsp hstk)
  simp only [fgSretPre, aapcs64GprVals]; ipm enter as [hctx, hreg, hsb, hP, hu, hex]; ipm frame!

private def drSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr protoFinishGrowAtom.id
  | _ => pl.atomAddr protoDoReserveAtom.id

private def drStackOf (stackSub : Nat) : SymId → Nat
  | 2 => 112 + stackSub
  | _ => 48 + stackSub

private theorem proto_do_reserve_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr oldPtr : BitVec 64) (oldCap newCap stackSub : Nat)
    (extraIn : SepProp) (extraOut : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcap_le : 2 * oldCap ≤ 2 ^ 30)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (FgSretSpec oldCap newCap newCap stackSub outPtr oldPtr 1#64 1#64 extraIn extraOut)) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      { stackNeed := 112 + stackSub
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
            rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
            rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraIn
        post := fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraOut newPtr } := by
  let ext := (Arm64EnvCtx.empty (drSymAddr pl) rustStdCallConvTable).withCall 0 (ccId_gpr 6 1)
    (mkV4GprSpec (ccId_gpr 6 1) 6 1 (fgSretPre oldCap oldPtr newCap 1#64 1#64 extraIn) (fgSretPost newCap extraOut))
  have hExt : Arm64ExtSound onExit ctx ext (drStackOf stackSub) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _)
      (by show rustStdCallConvTable.lookup (ccId_gpr 6 1) = some cc6_1; rfl)
      (by simp [drStackOf]) (fun _ => AtomSep.Entails.rfl) (fun _ _ => AtomSep.Entails.rfl)
      (fg_sret_gpr1_ok hfg)
  let P := MidProg.add MidProg.empty 2 { fn := doReserve3std_l2, cc := ccId_gpr 5 0 }
  have hCode : ctx ⊢ CodeAtomLoaded doReserve3stdAtom (protoTwinPl pl) := by
    refine AtomSep.Entails.trans ?_ (proto_dr_twin_loaded pl)
    refine AtomSep.Entails.trans halloc_ctx ?_
    unfold ProtocolAllocDropCtx
    ipm enter as [_c0, _c1, _c2, _c3, _c4, hdr, _c6, _c7, _c8, _c9, _c10, _r0]; ipm frame!
  have hLinked : Arm64ProgLinked onExit ctx P ext (drStackOf stackSub) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt)
      (by show rustStdCallConvTable.lookup (ccId_gpr 5 0) = some cc5_0; rfl)
      fun envCtx _ _ _ hCalls => by
        have hL := doReserve3std_lower_l2 (pl := protoTwinPl pl) (envCtx := envCtx) (48 + stackSub)
          hCode (by rw [protoTwinPl_ven_dr]; exact hpl.no_veneers protoDoReserveAtom.id 0x54)
          (fun spec hcall => by
            rw [protoTwinPl_addr_fg]
            exact hCalls 0 (ccId_gpr 6 1) cc6_1 (AtomSep.ABI.V2.CallSig.c 6 1 (48 + stackSub) .sysv) spec
              rfl (callConvToCallSig?_cc6_1 (48 + stackSub) .sysv) hcall)
        rw [protoTwinPl_addr_dr] at hL
        have hsn : 64 + (48 + stackSub) = 112 + stackSub := by omega
        rw [hsn] at hL; exact arm64NoTpidr_to_with hL
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3, x4] =>
      ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ x3 = 1#64 ∧ x4 = 1#64 ∧
        x1.toNat + x2.toNat ≤ 2 ^ 30 ∧
        rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraIn
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraOut newPtr
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (tp := 0#64) hLinked
    (by show rustStdCallConvTable.lookup (ccId_gpr 5 0) = some cc5_0; rfl)
    (by simp [drStackOf]) preFn postFn
    (fun _ => by simp [preFn, aapcs64GprVals]; exact AtomSep.Entails.rfl)
    (fun _ _ => by simp [postFn, aapcs64GprVals]; exact AtomSep.Entails.rfl)
    fun xs hlen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [preFn]
  refine pure_sep_right_elim fun ⟨hx0, hbnd, hx3, hx4, hsum, hcap, hnew_le⟩ => ?_
  subst hx0; subst hx3; subst hx4; dsimp only [List.map]; prog_inline; intro ab _
  dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux, doReserve3std_l2]
  refine AtomSep.Entails.trans
    (by ipm enter as [hR, [hab, [ha0, _hemp]]]; ipm frame! :
      _ ⊢ ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        (((ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (x0 + 8#64) .full oldPtr ∗ extraIn) ∗ ctx) ∗ ptsToUninit (ab 0) 24))
    (AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_)
  have hno_add_ovf : evalOvfPred OvfPred.addU W.w64 x2 x1 = false := by
    simp only [evalOvfPred, W.bits, decide_eq_false_iff_not]; omega
  prog_steps; rw [ite_eq_right (by simp [hno_add_ovf])]; prog_steps
  have hnewCapBv :
      (let m1 := if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true
        then x2 + x1 else BitVec.ofNat 64 oldCap <<< 1
       if (8#64).ult m1 = true then m1 else 8#64) = BitVec.ofNat 64 newCap := by
    rw [bv_do_reserve_cap_u8 hcap_le hsum, hcap]
  dsimp only at hnewCapBv; rw [hnewCapBv]
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap, 1#64, 1#64])
    rfl (Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
    (F := ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ctx)
    (by dsimp only [fgSretPre]; ipm enter as [[[hs0, hs1, hex], hctx], ha0]; ipm frame!) fun _ => ?_
  dsimp only [fgSretPost]
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun newPtr => ?_
  refine pure_sep_ctx_elim fun ⟨hnp_ne0, hnp_al, hnp_va, hnp_64⟩ => ?_
  prog_steps; prog_reclaim; dsimp only [Bridges.matchGprList, postFn]
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (fun newPtr : BitVec 64 =>
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
    ptsToU64 x0 .full (BitVec.ofNat 64 newCap) ∗
    ptsToU64 (x0 + 8#64) .full newPtr ∗ extraOut newPtr) newPtr)
  ipm enter as [h0, h1, hex, _hctx]; ipm frame!

public section

theorem proto_do_reserve_fresh_u8_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (newCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newCap stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (rvDoReserveFreshU8Spec block selfPtr oldPtr newCap stackSub heapIn heapOut) := by
  dsimp only [rvDoReserveFreshU8Spec]
  refine abiCallOk_extract_pure (φ := 1 ≤ newCap ∧ newCap ≤ 2 ^ 30)
    (fun _ h => ⟨by rw [← h.2.2.2.2.2.1]; exact VerifiedLibraries.RustStd.rawVecGrowCapGen_pos _ _ _,
      h.2.2.2.2.2.2⟩) fun ⟨hpos, hle30⟩ => ?_
  refine abiCallOk_conseq (proto_do_reserve_core_ok selfPtr oldPtr 0 newCap stackSub heapIn
    (fun newPtr => ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapOut)
    hpl halloc_ctx (by omega) fun outPtr => by
      simpa only [Nat.one_mul] using fg_fresh_sret_adapt (alignBv := 1#64) (elemSize := 1)
        (Or.inl rfl) (by change 1 ≤ 1 * newCap; omega) (by omega) (by omega) (by decide) (by omega)
        (by simpa only [Nat.one_mul] using hfg outPtr))
    (Nat.le_refl _) (fun _ => by sep_perm) (fun _ _ => AtomSep.sepExists_mono fun _ => by sep_perm)

theorem proto_do_reserve_grow_u8_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap newCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldCap newCap stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (rvDoReserveGrowU8Spec block selfPtr oldPtr bs oldCap newCap stackSub heapIn heapOut) := by
  dsimp only [rvDoReserveGrowU8Spec]
  refine abiCallOk_extract_pure
    (φ := 1 ≤ oldCap ∧ 2 * oldCap ≤ 2 ^ 30 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      oldCap ≤ newCap ∧ 1 ≤ newCap ∧ newCap ≤ 2 ^ 30)
    (fun _ h => by
      have hlt : oldCap < newCap := by
        rw [← h.2.2.2.2.2.2.2.2.2.1]; exact VerifiedLibraries.RustStd.rawVecGrowCapGen_gt_old _ _ _
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        by omega, by omega, h.2.2.2.2.2.2.2.2.2.2⟩)
    fun ⟨hold_pos, hcap_le, hold_ne0, hbs_le, hold_le, hpos, hle30⟩ => ?_
  refine abiCallOk_conseq (proto_do_reserve_core_ok selfPtr oldPtr oldCap newCap stackSub
    (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
      block oldPtr oldCap ∗ heapIn)
    (fun newPtr => ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗ heapOut)
    hpl halloc_ctx hcap_le fun outPtr => by
      simpa only [Nat.one_mul] using fg_realloc_sret_adapt (alignBv := 1#64) (elemSize := 1)
        (Or.inl rfl) (by change 1 ≤ 1 * newCap; omega) hold_pos hold_ne0 (by omega) (by omega)
        (by omega) (by omega) (by decide) (by omega) (by omega)
        (by simpa only [Nat.one_mul] using hfg outPtr))
    (Nat.le_refl _)
    (fun rb => by
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd, hx3, hx4, _, _, _, _, hsum, hcap, hnew⟩ => ?_
      ipm enter as [h0, h1, hbs, hu, hb, hh]; ipm frame!
      exact ⟨hx0, by omega, hx3, hx4, by omega, hcap, by omega⟩)
    (fun _ _ => AtomSep.sepExists_mono fun _ => by sep_perm)

end

/-! ## `RawVec::grow_one` Shared V5 Proofs (`104`-byte `Chain` & `24`-byte `Vec<u8>`) -/

private def goSymAddr (entry fgEntry : BitVec 64) : SymId → BitVec 64
  | 0 => fgEntry
  | _ => entry

private def goStackOf (stackSub : Nat) : SymId → Nat
  | 1 => 112 + stackSub
  | _ => 48 + stackSub

private def goExt (entry fgEntry : BitVec 64) (ccTable : CallConvTable Arm64Loc)
    (elemSize oldCap : Nat) (oldPtr : BitVec 64)
    (extraIn : SepProp) (extraOut : BitVec 64 → SepProp) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (goSymAddr entry fgEntry) ccTable).withCall 0 1
    (mkV4GprSpec 1 6 0
      (fgSretPre oldCap oldPtr (rawVecGrowOneCap oldCap) 8#64 (BitVec.ofNat 64 elemSize) extraIn)
      (fgSretPost (elemSize * rawVecGrowOneCap oldCap) extraOut))

private abbrev GrowOneCoreSpec (elemSize : Nat) (selfPtr oldPtr : BitVec 64)
    (oldCap stackSub : Nat) (extraIn : SepProp) (extraOut : BitVec 64 → SepProp) : AbiSpec :=
  let newCap := rawVecGrowOneCap oldCap
  let newReq := elemSize * newCap
  { stackNeed := 112 + stackSub
    pre := fun rb =>
      ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraIn
    post := fun _ _ =>
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraOut newPtr }

private theorem grow_one_core_of_wp {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] (elemSize : Nat) (entry fgEntry : BitVec 64)
    (ccTable : CallConvTable Arm64Loc) (fn : V4Fn)
    (selfPtr oldPtr : BitVec 64) (oldCap stackSub : Nat)
    (extraIn : SepProp) (extraOut : BitVec 64 → SepProp)
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hfg : ∀ outPtr, AbiCallOk onExit fgEntry ctx
      (FgSretSpec oldCap (rawVecGrowOneCap oldCap) (elemSize * rawVecGrowOneCap oldCap) stackSub
        outPtr oldPtr 8#64 (BitVec.ofNat 64 elemSize) extraIn extraOut))
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = goSymAddr entry fgEntry →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
          (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (goStackOf stackSub s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (goSymAddr entry fgEntry s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx (aapcs64CallConv 1 0 0 0 false)
        (112 + stackSub) .sysv fn)
    (hWp : selfPtr.toNat + 16 ≤ 2 ^ 64 →
      ((ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraIn) ∗ ctx) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 1 { fn := fn, cc := 0 })
        (goExt entry fgEntry ccTable elemSize oldCap oldPtr extraIn extraOut)
        { } (fun o _ => onExit o) 1 0 [Val.int W.w64 selfPtr]
        (fun rets => Bridges.matchGprList 0 rets fun _ =>
          (GrowOneCoreSpec elemSize selfPtr oldPtr oldCap stackSub extraIn extraOut).post default default)) :
    AbiCallOk onExit entry ctx
      (GrowOneCoreSpec elemSize selfPtr oldPtr oldCap stackSub extraIn extraOut) := by
  let ext := goExt entry fgEntry ccTable elemSize oldCap oldPtr extraIn extraOut
  have hExt : Arm64ExtSound onExit ctx ext (goStackOf stackSub) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _) hCc1
      (by simp [goStackOf]) (fun _ => AtomSep.Entails.rfl) (fun _ _ => AtomSep.Entails.rfl)
      (fg_sret_gpr_ok hfg)
  let P := MidProg.add MidProg.empty 1 { fn := fn, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext (goStackOf stackSub) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) hCc0
      fun envCtx hSym hInd hCc hCalls => arm64NoTpidr_to_with (hLower envCtx hSym hInd hCc hCalls)
  let preFn : List (BitVec 64) → SepProp
    | [x0] => ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraIn
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    (GrowOneCoreSpec elemSize selfPtr oldPtr oldCap stackSub extraIn extraOut).post default default
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (tp := 0#64) hLinked hCc0
    (by simp [goStackOf]) preFn postFn
    (fun _ => by simp [preFn, aapcs64GprVals]; exact AtomSep.Entails.rfl)
    (fun _ _ => by simp [postFn, aapcs64GprVals]; exact AtomSep.Entails.rfl)
    fun xs hlen => ?_
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only [preFn]
  refine pure_sep_right_elim fun ⟨hx0, hbnd⟩ => ?_
  subst hx0; exact hWp hbnd

private theorem grow_one_104_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr oldPtr : BitVec 64) (oldCap stackSub : Nat)
    (extraIn : SepProp) (extraOut : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcap_le : 2 * oldCap < 2 ^ 64)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (FgSretSpec oldCap (rawVecGrowOneCap oldCap) (104 * rawVecGrowOneCap oldCap) stackSub
        outPtr oldPtr 8#64 104#64 extraIn extraOut)) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (GrowOneCoreSpec 104 selfPtr oldPtr oldCap stackSub extraIn extraOut) := by
  refine grow_one_core_of_wp 104 (pl.atomAddr growOneChainAtom.id)
    (pl.atomAddr protoFinishGrowAtom.id) protoGrowOneChain_ccTable protoGrowOneChain_l2
    selfPtr oldPtr oldCap stackSub extraIn extraOut (by decide) (by decide) hfg ?_ ?_
  · intro envCtx _ _ _ hCalls
    have hCode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl := by
      refine AtomSep.Entails.trans halloc_ctx ?_
      unfold ProtocolAllocDropCtx
      ipm enter as [_c0, _c1, _c2, _c3, _c4, _c5, _c6, hgo, _c8, _c9, _c10, _r0]; ipm frame!
    have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded growOneChainAtom pl :=
      AtomSep.Entails.trans (Q := AtomSep.emp) (by ipm enter as [_]; ipm frame!)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
    have hL := (protoGrowOneChain_lowerSoundWith onExit pl ctx envCtx (48 + stackSub)
      (fun _ => 48 + stackSub) hCode hVen (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLk hSig hCall => by
        rw [protoGrowOneChain_hints] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl; refine ⟨rfl, ?_⟩
        have hc : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr protoFinishGrowAtom.id)
            (V4CallSpec.toCallSpec sig spec) := hCalls 0 1 calleeCc sig spec hLk hSig hCall
        rw [LinkPlacement.resolveTarget_zero]; simp only [LinkPlacement.targetBase, BitVec.add_zero]
        exact hc).forget
    have hsn : protoGrowOneChain_hints.frameSize + (48 + stackSub) = 112 + stackSub := by
      show 64 + (48 + stackSub) = 112 + stackSub; omega
    rw [hsn] at hL; exact hL
  · intro hbnd
    dsimp only [goExt]; prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 24]
    refine AtomSep.Entails.trans alloca32_split_elim (AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_)
    have hab8_bnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp; omega
    prog_steps; rw [bv_grow_one_cap hcap_le]
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 (rawVecGrowOneCap oldCap), 8#64, 104#64])
      rfl (Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
      (F := ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        ptsToUninit (ab 0) 8 ∗ ctx)
      (by dsimp only [fgSretPre]; ipm enter as [[[hs0, hs1, hex], hctx], ha0, ha1]; ipm frame!) ?_
    dsimp only [fgSretPost]
    refine fg_sret_post_elim fun newPtr ⟨hnp_ne0, hnp_al, hnp_va, hnp_64⟩ => ?_
    prog_steps; prog_reclaim; dsimp only [Bridges.matchGprList]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
    ipm enter as [h0, h1, hex, _hctx]; ipm frame!

private theorem grow_one_24_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr oldPtr : BitVec 64) (oldCap stackSub : Nat)
    (extraIn : SepProp) (extraOut : BitVec 64 → SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hcap_le : 2 * oldCap < 2 ^ 64)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (FgSretSpec oldCap (rawVecGrowOneCap oldCap) (24 * rawVecGrowOneCap oldCap) stackSub
        outPtr oldPtr 8#64 24#64 extraIn extraOut)) :
    AbiCallOk onExit (pl.atomAddr stdGrowOneVecU8Atom.id) ctx
      (GrowOneCoreSpec 24 selfPtr oldPtr oldCap stackSub extraIn extraOut) := by
  refine grow_one_core_of_wp 24 (pl.atomAddr stdGrowOneVecU8Atom.id)
    (pl.atomAddr stdFinishGrowAtom.id) runtimeGrowOneVecU8Std_ccTable runtimeGrowOneVecU8Std_l2
    selfPtr oldPtr oldCap stackSub extraIn extraOut (by decide) (by decide) hfg ?_ ?_
  · intro envCtx _ _ _ hCalls
    have hCode : ctx ⊢ CodeAtomLoaded stdGrowOneVecU8Atom pl := by
      refine AtomSep.Entails.trans hrt ?_
      unfold RuntimeLoadedCtx
      ipm enter as [_a0, _a1, _a2, _a3, _a4, _a5, _a6, _a7, _a8, _a9, _a10, _a11, _a12, hgo, _rest]
      ipm frame!
    have hVen : ctx ⊢ AtomLiveVeneersLoaded stdGrowOneVecU8Atom runtimeGrowOneVecU8Std_hints pl := by
      refine AtomSep.Entails.trans (Q := AtomSep.emp) (by ipm enter as [_]; ipm frame!)
        (atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => ?_)
      have hv := hplR.ven_grow_one_std_fg
      simp only [stdGrowOneVecU8Atom,
        LibsignalBinary.Generated.Runtime.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hv
      · exfalso; simp [isLiveAtomOffset, runtimeGrowOneVecU8Std_hints] at hlive
    have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      stdGrowOneVecU8Atom pl ctx runtimeGrowOneVecU8Std_ccTable runtimeGrowOneVecU8Std_cc
      runtimeGrowOneVecU8Std_hints runtimeGrowOneVecU8Std_l1 envCtx (48 + stackSub)
      (fun _ => 48 + stackSub) (by decide) (fun _ h => h) (by decide) hCode hVen
      runtimeGrowOneVecU8Std_atom_ok (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLk hSig hCall => by
        rw [runtimeGrowOneVecU8Std_hints] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl; refine ⟨rfl, ?_⟩
        have hc : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr stdFinishGrowAtom.id)
            (V4CallSpec.toCallSpec sig spec) := hCalls 0 1 calleeCc sig spec hLk hSig hCall
        rw [LinkPlacement.resolveTarget_zero]; simp only [LinkPlacement.targetBase, BitVec.add_zero]
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
          (pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id) _
        rw [hplR.alias_finish_grow_std]; exact hc
    have hL := l2_raise_lower hL1 rfl rfl
    have hsn : runtimeGrowOneVecU8Std_hints.frameSize + (48 + stackSub) = 112 + stackSub := by
      show 64 + (48 + stackSub) = 112 + stackSub; omega
    rw [hsn] at hL; exact hL
  · intro hbnd
    dsimp only [goExt]; prog_inline; intro ab _; prog_alloca_split (ab 0) into [8, 24]
    refine AtomSep.Entails.trans alloca32_split_elim (AtomSep.pure_sepConj_elim_left fun hab_bnd => ?_)
    have hab8_bnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; simp; omega
    prog_steps; rw [bv_grow_one_cap hcap_le]
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 (rawVecGrowOneCap oldCap), 8#64, 24#64])
      rfl (Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
      (F := ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        ptsToUninit (ab 0) 8 ∗ ctx)
      (by dsimp only [fgSretPre]; ipm enter as [[[hs0, hs1, hex], hctx], ha0, ha1]; ipm frame!) ?_
    dsimp only [fgSretPost]
    refine fg_sret_post_elim fun newPtr ⟨hnp_ne0, hnp_al, hnp_va, hnp_64⟩ => ?_
    prog_steps; prog_reclaim; dsimp only [Bridges.matchGprList]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ newPtr)
    ipm enter as [h0, h1, hex, _hctx]; ipm frame!

private theorem grow_one_fresh_of_core {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {entry fgEntry : BitVec 64}
    (elemSize : Nat) (hElem8 : 8 ≤ elemSize) (hElemLe : elemSize * 4 ≤ 2 ^ 30)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (stackSub : Nat) (heapIn heapOut : SepProp)
    (hCore : (∀ outPtr, AbiCallOk onExit fgEntry ctx
      (FgSretSpec 0 4 (elemSize * 4) stackSub outPtr oldPtr 8#64 (BitVec.ofNat 64 elemSize) heapIn
        (fun newPtr => ptsToUninit newPtr (elemSize * 4) ∗ block newPtr (elemSize * 4) ∗ heapOut))) →
      AbiCallOk onExit entry ctx
        (GrowOneCoreSpec elemSize selfPtr oldPtr 0 stackSub heapIn
          (fun newPtr => ptsToUninit newPtr (elemSize * 4) ∗ block newPtr (elemSize * 4) ∗ heapOut)))
    (hfg : ∀ outPtr, AbiCallOk onExit fgEntry ctx
      (rvFinishGrowFreshSpec block outPtr (elemSize * 4) stackSub heapIn heapOut)) :
    AbiCallOk onExit entry ctx
      (rvGrowOneFreshSpec block selfPtr oldPtr elemSize stackSub heapIn heapOut) :=
  abiCallOk_conseq (hCore fun outPtr =>
    fg_fresh_sret_adapt (alignBv := 8#64) (Or.inr rfl) (by change 8 ≤ elemSize * 4; omega)
      (by omega) hElemLe (by omega) (by decide) (hfg outPtr))
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [rvGrowOneFreshSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd, _, _⟩ => ?_
      ipm enter as [h0, h1, hh]; ipm frame!)
    (fun _ _ => by dsimp only [rvGrowOneFreshSpec]; exact AtomSep.sepExists_mono fun _ => by sep_perm)

private theorem grow_one_grow_of_core {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {entry fgEntry : BitVec 64}
    (elemSize : Nat) (hElem8 : 8 ≤ elemSize)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hCore : 2 * oldCap < 2 ^ 64 →
      (∀ outPtr, AbiCallOk onExit fgEntry ctx
        (FgSretSpec oldCap (rawVecGrowOneCap oldCap) (elemSize * rawVecGrowOneCap oldCap) stackSub
          outPtr oldPtr 8#64 (BitVec.ofNat 64 elemSize)
          (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            block oldPtr (elemSize * oldCap) ∗ heapIn)
          (fun newPtr => ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * rawVecGrowOneCap oldCap - bs.length) ∗
            block newPtr (elemSize * rawVecGrowOneCap oldCap) ∗ heapOut))) →
      AbiCallOk onExit entry ctx
        (GrowOneCoreSpec elemSize selfPtr oldPtr oldCap stackSub
          (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
            block oldPtr (elemSize * oldCap) ∗ heapIn)
          (fun newPtr => ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (elemSize * rawVecGrowOneCap oldCap - bs.length) ∗
            block newPtr (elemSize * rawVecGrowOneCap oldCap) ∗ heapOut)))
    (hfg : ∀ outPtr, AbiCallOk onExit fgEntry ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs
        (elemSize * oldCap) (elemSize * rawVecGrowOneCap oldCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit entry ctx
      (rvGrowOneGrowSpec block selfPtr oldPtr bs elemSize oldCap stackSub heapIn heapOut) := by
  dsimp only [rvGrowOneGrowSpec]
  let newCap := rawVecGrowOneCap oldCap
  refine abiCallOk_extract_pure
    (φ := 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ elemSize * oldCap ∧ elemSize * newCap ≤ 2 ^ 30)
    (fun _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    fun ⟨hold_pos, hold_ne0, hbs_le, hnew_le⟩ => ?_
  have hcap_ge : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hcap_ge4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hmul_le1 : elemSize * (2 * oldCap) ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize hcap_ge
  have hmul_le2 : 8 * newCap ≤ elemSize * newCap := Nat.mul_le_mul_right newCap hElem8
  have hmul_le3 : elemSize * 4 ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize hcap_ge4
  have hmul_old : elemSize * oldCap ≤ elemSize * newCap := Nat.mul_le_mul_left elemSize (by omega)
  have h2cap_lt : 2 * oldCap < 2 ^ 64 := by
    have : 8 * (2 * oldCap) ≤ elemSize * (2 * oldCap) := Nat.mul_le_mul_right _ hElem8
    omega
  refine abiCallOk_conseq (hCore h2cap_lt fun outPtr =>
    fg_realloc_sret_adapt (alignBv := 8#64) (Or.inr rfl)
      (by change 8 ≤ elemSize * newCap; omega) hold_pos hold_ne0 hbs_le hmul_old
      (by change 1 ≤ elemSize * newCap; omega) hnew_le (by omega) (by omega)
      (by change newCap < 2 ^ 64; omega) (hfg outPtr))
    (Nat.le_refl _)
    (fun rb => by
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hbnd, _, _, _, _, _⟩ => ?_
      ipm enter as [h0, h1, hbs, hu, hblk, hh]; ipm frame!)
    (fun _ _ => AtomSep.sepExists_mono fun _ => by dsimp only; sep_perm)

public section

theorem grow_one_104_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr 416 stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (rvGrowOneFreshSpec block selfPtr oldPtr 104 stackSub heapIn heapOut) :=
  grow_one_fresh_of_core 104 (by decide) (by decide) block selfPtr oldPtr stackSub heapIn heapOut
    (grow_one_104_core_ok selfPtr oldPtr 0 stackSub heapIn _ hpl halloc_ctx (by omega)) hfg

theorem grow_one_104_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs
        (104 * oldCap) (104 * rawVecGrowOneCap oldCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (rvGrowOneGrowSpec block selfPtr oldPtr bs 104 oldCap stackSub heapIn heapOut) :=
  grow_one_grow_of_core 104 (by decide) block selfPtr oldPtr bs oldCap stackSub heapIn heapOut
    (grow_one_104_core_ok selfPtr oldPtr oldCap stackSub _ _ hpl halloc_ctx) hfg

theorem grow_one_24_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr 96 stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdGrowOneVecU8Atom.id) ctx
      (rvGrowOneFreshSpec block selfPtr oldPtr 24 stackSub heapIn heapOut) :=
  grow_one_fresh_of_core 24 (by decide) (by decide) block selfPtr oldPtr stackSub heapIn heapOut
    (grow_one_24_core_ok selfPtr oldPtr 0 stackSub heapIn _ hplR hrt (by omega)) hfg

theorem grow_one_24_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs
        (24 * oldCap) (24 * rawVecGrowOneCap oldCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdGrowOneVecU8Atom.id) ctx
      (rvGrowOneGrowSpec block selfPtr oldPtr bs 24 oldCap stackSub heapIn heapOut) :=
  grow_one_grow_of_core 24 (by decide) block selfPtr oldPtr bs oldCap stackSub heapIn heapOut
    (grow_one_24_core_ok selfPtr oldPtr oldCap stackSub _ _ hplR hrt) hfg

end

end LibsignalBinary.Proofs.Protocol.RawVecGenBase
