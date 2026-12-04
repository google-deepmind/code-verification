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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistory
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# Pooled `Chain::recv_key` Leaf Contracts: Doubling Potential & `next_key_internal` (`Spqr.PoolAlloc2a`)

Part of [LibsignalBinary](../../../README.md).

Proves `0-sorry` `.gib2` `DeserHeap0` leaf contracts for `Chain::recv_key`:
1. `Nat.log2`-based capacity-doubling potential (`capRank`, `prevPotPhys`, `prevPotSlots6400`)
   bounding all `KeyHistory::add` `Vec<u8>` growths up to `maxCap ≤ 1,048,576` B.
2. `slice_concat2_ne_pool_ok` and `next_key_internal_pool_atom_ok` (`384` B, `375` slot-units per
   skipped message key).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp
  bupd_intro ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn ptsTo_append ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_elim_left sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngBlock MallocngIface freeBudgetSpec mallocNonOomSpec reallocGrowSpec reallocNullNonOomSpec
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_double
)
open CryptoGames.HMAC (ShaState toBEBytes)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochDirection spqrHkdfWith chainNextInfo)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30 rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym SpqrByteVecOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.KdfConcat (
  spqrExactByteVecOwn_to_vec bit63_false_of_lt_pow63 ofNat64_ne_zero ofNat64_sub
  ldp_pair_fst ldp_pair_snd name_alloc_ptr pack_exact_sret
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  nextKeyInternalAtom sliceConcatAtom hkdfToSliceAtom
  chainNextInfoAtom cst32Off0Atom SpqrChainPlacement SpqrChainCodeCtx
  length_toBEBytes hkdfToSliceCallSpec
)
open LibsignalBinary.Proofs.Spqr.KeyHistory (
  sliceConcat2BudgetSpec next_key_internal_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (ofNat64_add)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (growCap_u8_le_maxCap)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (SpqrPoolEnv rust_dealloc_deserHeap0_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 0. Generic `mallocngWithFrame` & `mSharedSha` -/

/-- Frames `R` onto `hok` and applies `AbiCallOk.conseq` without unifying `s1` and `s2`. -/
theorem abiCallOk_frame_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {s1 s2 : AbiSpec} (R : SepProp)
    (hok : AbiCallOk onExit entry ctx s1)
    (hst : s1.stackNeed ≤ s2.stackNeed)
    (hpre : ∀ rb, s2.pre rb ⊢ s1.pre rb ∗ R)
    (hpost : ∀ rb rb', s1.post rb rb' ∗ R ⊢ s2.post rb rb') :
    AbiCallOk onExit entry ctx s2 :=
  AbiCallOk.conseq (spec := s1.frame R) hst hpre hpost (AbiCallOk.frame R hok)

/-- Extends any `MallocngIface` by framing an invariant spatial resource `R` into `Heap` and
`HeapCore`, lifting every `malloc`/`realloc`/`free` contract via `AbiCallOk.frame R`. -/
@[expose] def mallocngWithFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (R : SepProp) : MallocngIface onExit pl where
  Ctx := m.Ctx
  isPers := m.isPers
  Heap pa sa := m.Heap pa sa ∗ R
  HeapCore pa sa := m.HeapCore pa sa ∗ R
  Block := m.Block
  heap_eq_errno_sep pa sa := by rw [m.heap_eq_errno_sep pa sa, sepConj_assoc]
  Heap_mono hp hs := sepConj_mono_left R (m.Heap_mono hp hs)
  HeapCore_mono hp hs := sepConj_mono_left R (m.HeapCore_mono hp hs)
  mallocStackNeed := m.mallocStackNeed
  reallocStackNeed := m.reallocStackNeed
  freeStackNeed := m.freeStackNeed
  mallocStackNeed_le := m.mallocStackNeed_le
  reallocStackNeed_le := m.reallocStackNeed_le
  freeStackNeed_le := m.freeStackNeed_le
  malloc_ok pa sa :=
    abiCallOk_frame_conseq R (m.malloc_ok pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [mallocNonOomSpec]; sep_perm)
      (fun _ _ => by dsimp only [mallocNonOomSpec]; sep_perm)
  libc_malloc_impl_ok pa sa :=
    abiCallOk_frame_conseq R (m.libc_malloc_impl_ok pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [mallocNonOomSpec]; sep_perm)
      (fun _ _ => by dsimp only [mallocNonOomSpec]; sep_perm)
  realloc_null_ok pa sa :=
    abiCallOk_frame_conseq R (m.realloc_null_ok pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [reallocNullNonOomSpec]; sep_perm)
      (fun _ _ => by dsimp only [reallocNullNonOomSpec]; sep_perm)
  libc_realloc_null_ok pa sa :=
    abiCallOk_frame_conseq R (m.libc_realloc_null_ok pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [reallocNullNonOomSpec]; sep_perm)
      (fun _ _ => by dsimp only [reallocNullNonOomSpec]; sep_perm)
  realloc_ok ptr bs oldReq pa sa :=
    abiCallOk_frame_conseq R (m.realloc_ok ptr bs oldReq pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [reallocGrowSpec]; sep_perm)
      (fun _ _ => by dsimp only [reallocGrowSpec]; sep_perm)
  libc_realloc_ok ptr bs oldReq pa sa :=
    abiCallOk_frame_conseq R (m.libc_realloc_ok ptr bs oldReq pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [reallocGrowSpec]; sep_perm)
      (fun _ _ => by dsimp only [reallocGrowSpec]; sep_perm)
  free_ok rf pa sa :=
    abiCallOk_frame_conseq R (m.free_ok rf pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [freeBudgetSpec]; sep_perm)
      (fun _ _ => Entails.rfl)
  libc_free_ok rf pa sa :=
    abiCallOk_frame_conseq R (m.libc_free_ok rf pa sa) (Nat.le_refl _)
      (fun _ => by dsimp only [freeBudgetSpec]; sep_perm)
      (fun _ _ => Entails.rfl)

/-- Shared `.gib2` pooled `MallocngIface` carrying `shaInv` inside `Heap`. -/
@[expose] def mSharedSha {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp)
    (gid0 ma0 m0 paFloor saFloor : Nat) : MallocngIface onExit pl :=
  mallocngWithFrame (env.mShared gid0 ma0 m0 paFloor saFloor) shaInv

@[simp] theorem mSharedSha_block {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Block = MallocngBlock γ := rfl

@[simp] theorem mSharedSha_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor pa sa : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).Heap pa sa =
      ((env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa ∗ shaInv) := rfl

@[simp] theorem mSharedSha_mallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).mallocStackNeed = 4880 := rfl

@[simp] theorem mSharedSha_reallocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).reallocStackNeed = 4960 := rfl

@[simp] theorem mSharedSha_freeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (shaInv : SepProp) (gid0 ma0 m0 paFloor saFloor : Nat) :
    (mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor).freeStackNeed = 1680 := rfl

/-! ## 1. Amortized Doubling Potential (`capRank`, `prevPotPhys`, `prevPotSlots6400`) -/

/-- Dyadic rank (`0` at `c = 0`, `c.log2 + 1` at `c > 0`, clamped at `21`). -/
@[expose] def capRank (c : Nat) : Nat :=
  if c = 0 then 0 else Nat.min (c.log2 + 1) 21

theorem capRank_le (c : Nat) : capRank c ≤ 21 := by
  unfold capRank; split_ifs
  · omega
  · exact Nat.min_le_right _ _

private theorem log2_mono {a b : Nat} (ha : a ≠ 0) (hle : a ≤ b) : a.log2 ≤ b.log2 := by
  by_contra hlt
  have hb : b ≠ 0 := by omega
  have h1 : b < 2 ^ (b.log2 + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
  have h2 : 2 ^ (b.log2 + 1) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ a.log2 ≤ a := Nat.log2_self_le ha
  omega

theorem capRank_step {oldCap newCap : Nat} (hold : oldCap < 2 ^ 19)
    (hnew8 : 8 ≤ newCap) (hdbl : 2 * oldCap ≤ newCap) :
    capRank oldCap + 1 ≤ capRank newCap := by
  unfold capRank
  by_cases hz : oldCap = 0
  · subst hz
    have hnz : newCap ≠ 0 := by omega
    simp only [↓reduceIte, hnz, Nat.zero_add]
    exact Nat.le_min.mpr ⟨by omega, by decide⟩
  · have hnz : newCap ≠ 0 := by omega
    simp only [hz, hnz, ↓reduceIte]
    have hold_lt : oldCap.log2 < 19 := (Nat.log2_lt hz).mpr hold
    have hold_min : Nat.min (oldCap.log2 + 1) 21 = oldCap.log2 + 1 := Nat.min_eq_left (by omega)
    rw [hold_min]
    have h2nz : 2 * oldCap ≠ 0 := by omega
    have hlog_dbl : (2 * oldCap).log2 = oldCap.log2 + 1 := Nat.log2_two_mul hz
    have hlog_le : oldCap.log2 + 1 ≤ newCap.log2 := hlog_dbl ▸ log2_mono h2nz hdbl
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- Amortized `DeserHeap0` physical-byte potential for `Vec<u8>` growth up to `maxCap`. -/
@[expose] def prevPotPhys (maxCap cap : Nat) : Nat :=
  4 * (maxCap - Nat.min cap maxCap) + 24576 * (21 - capRank cap)

/-- Amortized `DeserHeap0` `1/6400`-slot potential for `Vec<u8>` growth up to `2^20`. -/
@[expose] def prevPotSlots6400 (cap : Nat) : Nat :=
  25600 * (21 - capRank cap)

theorem prevPotPhys_le (maxCap cap : Nat) :
    prevPotPhys maxCap cap ≤ 4 * maxCap + 516096 := by
  unfold prevPotPhys; omega

theorem prevPotSlots6400_le (cap : Nat) :
    prevPotSlots6400 cap ≤ 537600 := by
  unfold prevPotSlots6400; omega

theorem prevPot_grow_step {oldCap reqCap maxBase maxCap : Nat}
    (hold : oldCap < maxBase) (hreq : reqCap ≤ maxBase)
    (hbase : maxBase ≤ 524288) (hmaxCap : Nat.max (2 * maxBase) 8 = maxCap) :
    let newCap := rawVecGrowCapGen 1 oldCap reqCap
    newCap ≤ maxCap ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap + prevPotPhys maxCap newCap ≤ prevPotPhys maxCap oldCap ∧
      poolAllocSlots6400 newCap + prevPotSlots6400 newCap ≤ prevPotSlots6400 oldCap := by
  intro newCap
  have hle_max : newCap ≤ maxCap := growCap_u8_le_maxCap hmaxCap hreq (Nat.le_of_lt hold)
  have hmax_le : maxCap ≤ 1048576 := by
    rw [← hmaxCap]; change max (2 * maxBase) 8 ≤ 1048576; omega
  have hdbl : 2 * oldCap ≤ newCap := rawVecGrowCapGen_ge_double 1 oldCap reqCap
  have hge8 : 8 ≤ newCap := by
    have h8 : rawVecMinNonZeroCap 1 = 8 := rfl
    unfold newCap rawVecGrowCapGen
    rw [h8]; exact Nat.le_max_right _ 8
  have hrk : capRank oldCap + 1 ≤ capRank newCap :=
    capRank_step (by show oldCap < 524288; omega) hge8 hdbl
  have hrk_le : capRank newCap ≤ 21 := capRank_le newCap
  have hp_bound : poolAllocPhys newCap ≤ 2 * newCap + 24576 := by
    unfold poolAllocPhys; split_ifs <;> omega
  have hs_bound : poolAllocSlots6400 newCap ≤ 25600 := by
    unfold poolAllocSlots6400; split_ifs <;> omega
  have hmin_old : Nat.min oldCap maxCap = oldCap := Nat.min_eq_left (by omega)
  have hmin_new : Nat.min newCap maxCap = newCap := Nat.min_eq_left hle_max
  refine ⟨hle_max, by omega, ?_, ?_⟩
  · unfold prevPotPhys; rw [hmin_old, hmin_new]; omega
  · unfold prevPotSlots6400; omega

/-! ## 2. Pooled `sliceConcat2` (`bs0.length ≠ 0`) & `next_key_internal` (`35` Bytes) -/

/-- Pooled 2-slice `concat` contract on `DeserHeap0` for `bs0.length ≠ 0` and `tot ≤ 2 ^ 30`. -/
@[expose] def sliceConcat2PoolSpec (γ : GName) (pl : LinkPlacement)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) : AbiSpec where
  stackNeed := 96 + 4880
  pre := fun rb =>
    let tot := bs0.length + bs1.length
    ⌜rb.x0 = outVecPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      bs0.length ≠ 0 ∧ bs1.length ≠ 0 ∧ tot ≤ 2 ^ 30 ∧
      outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + bs0.length ≤ 2 ^ 64 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧
      poolAllocPhys tot ≤ remP ∧ poolAllocSlots6400 tot ≤ remS⌝ ∗
    ptsToUninit outVecPtr 24 ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗ ptsTo p1 dq1 bs1 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS
  post := fun _ _ =>
    let tot := bs0.length + bs1.length
    SpqrByteVecOwn (MallocngBlock γ) outVecPtr .full (bs0 ++ bs1) ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 bs1.length) ∗
    ptsTo p0 dq0 bs0 ∗ ptsTo p1 dq1 bs1 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remP - poolAllocPhys tot) (remS - poolAllocSlots6400 tot)

@[simp] theorem sliceConcat2PoolSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (gid0 ma0 m0 pf sf rp rs : Nat) :
    (sliceConcat2PoolSpec γ pl dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1
      gid0 ma0 m0 pf sf rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sliceConcat2PoolSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (gid0 ma0 m0 pf sf rp rs : Nat) :
    (sliceConcat2PoolSpec γ pl dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1
      gid0 ma0 m0 pf sf rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

theorem slice_concat2_ne_pool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (dq0 dq1 : Dfrac) (outVecPtr slicesPtr p0 p1 : BitVec 64)
    (bs0 bs1 : List (BitVec 8)) (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)) :
    AbiCallOk onExit (pl.atomAddr sliceConcatAtom.id) ctx
      (sliceConcat2PoolSpec γ pl dq0 dq1 outVecPtr slicesPtr p0 p1 bs0 bs1
        gid0 ma0 m0 paFloor saFloor remP remS) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) env.hplR env.hrt
  have hmc_eq : extMemcpySym = "memcpy" := rfl
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sliceConcat2PoolSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hz0, hz1, htot1g, hsret24, _hsl32, hp0_bnd, hp1_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1
  have htot0 : bs0.length + bs1.length ≠ 0 := by omega
  have htot63 : bs0.length + bs1.length < 2 ^ 63 := by omega
  have htot64 : bs0.length + bs1.length < 2 ^ 64 := by omega
  sym_stack_alloc 96; sym_steps
  sym_branch hbr_ovf
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf
    omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 bs1.length + BitVec.ofNat 64 bs0.length =
        BitVec.ofNat 64 (bs0.length + bs1.length) := by
      rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]
    sym_branch hbr_tbz
    · sym_steps
      have htot_ne : BitVec.ofNat 64 (bs0.length + bs1.length) ≠ 0#64 :=
        ofNat64_ne_zero htot0 htot64
      sym_branch hbr_z
      · exfalso; simp at hbr_z; exact htot_ne hbr_z
      · sym_call hshim; sym_steps
        have htot_toNat : (BitVec.ofNat 64 (bs0.length + bs1.length)).toNat =
            bs0.length + bs1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
        have hpure_alloc :
            (BitVec.ofNat 64 (bs0.length + bs1.length)).toNat = bs0.length + bs1.length ∧
              1 ≤ bs0.length + bs1.length ∧ bs0.length + bs1.length ≤ 2 ^ 30 ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ bs0.length + bs1.length ∧
              poolAllocPhys (bs0.length + bs1.length) ≤ remP ∧
              poolAllocSlots6400 (bs0.length + bs1.length) ≤ remS :=
          ⟨htot_toNat, by omega, htot1g, by decide, by change 1 ≤ _; omega, hpa, hsa⟩
        sym_call (rust_alloc_deserHeap0_sym_ok env.hplM env.muslDeps env.auxvPtr env.pairs
          env.randPtr env.rand16 env.secureByte γ env.hplR env.hrt env.hm
          gid0 ma0 m0 paFloor saFloor (bs0.length + bs1.length) remP remS)
        refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
        rw [hbuf] at hnew_ne hnew_bnd ⊢
        sym_steps
        sym_branch hbr_oom
        · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
        · sym_steps
          sym_branch hbr_hi0
          · exfalso
            simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
              Nat.mod_eq_of_lt (by omega : bs0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0
            omega
          · sym_steps
            rw [ptsToUninit_add (addr := buf) (m := bs0.length) (n := bs1.length) (by omega)]
            have hne0 : BitVec.ofNat 64 bs0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
            sym_branch hbr_z0
            · exfalso; simp at hbr_z0; exact hne0 hbr_z0
            · sym_steps
              have hs0_nat : (BitVec.ofNat 64 bs0.length).toNat = bs0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmc0_pure :
                  bs0.length = (BitVec.ofNat 64 bs0.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 bs0.length).toNat ≤ 2 ^ 64 ∧
                    p0.toNat + (BitVec.ofNat 64 bs0.length).toNat ≤ 2 ^ 64 :=
                ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
              rw [show ptsToUninit buf bs0.length =
                ptsToUninit buf (BitVec.ofNat 64 bs0.length).toNat by rw [hs0_nat]]
              have hmc0 := hmemcpy dq0 bs0; rw [hmc_eq] at hmc0
              sym_call hmc0
              sym_steps
              have hsub1 : BitVec.ofNat 64 (bs0.length + bs1.length) - BitVec.ofNat 64 bs0.length =
                  BitVec.ofNat 64 bs1.length := by
                rw [ofNat64_sub (by omega) htot64, Nat.add_sub_cancel_left]
              rw [hsub1]
              sym_branch hbr_hi1
              · exfalso
                simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi1; omega
              · have hne1 : BitVec.ofNat 64 bs1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                sym_branch hbr_z1
                · exfalso; simp at hbr_z1; exact hne1 hbr_z1
                · sym_steps
                  have hs1_nat : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hdst1_bnd : (buf + BitVec.ofNat 64 bs0.length).toNat + bs1.length ≤ 2 ^ 64 := by
                    rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (by omega)]; omega
                  have hmc1_pure :
                      bs1.length = (BitVec.ofNat 64 bs1.length).toNat ∧
                        (buf + BitVec.ofNat 64 bs0.length).toNat +
                          (BitVec.ofNat 64 bs1.length).toNat ≤ 2 ^ 64 ∧
                        p1.toNat + (BitVec.ofNat 64 bs1.length).toNat ≤ 2 ^ 64 :=
                    ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd,
                      by rw [hs1_nat]; exact hp1_bnd⟩
                  rw [show ptsToUninit (buf + BitVec.ofNat 64 bs0.length) bs1.length =
                    ptsToUninit (buf + BitVec.ofNat 64 bs0.length) (BitVec.ofNat 64 bs1.length).toNat
                    by rw [hs1_nat]]
                  have hmc1 := hmemcpy dq1 bs1; rw [hmc_eq] at hmc1
                  sym_call hmc1
                  sym_steps; rw [ofNat64_add htot64]; sym_stack_free
                  simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                  have hmerge : (ptsTo buf .full bs0 ∗
                      ptsTo (buf + BitVec.ofNat 64 bs0.length) .full bs1) ⊢
                      ptsTo buf .full (bs0 ++ bs1) := by
                    rw [(ptsTo_append (by omega)).symm]; exact Entails.rfl
                  have hlen_app : (bs0 ++ bs1).length = bs0.length + bs1.length := List.length_append
                  have hpack := Entails.trans
                    (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                      (bufPtr := buf) (bs := bs0 ++ bs1) hsret24
                      (by rw [hlen_app]; exact htot63) hnew_ne
                      (by rw [hlen_app]; exact hnew_bnd))
                    spqrExactByteVecOwn_to_vec
                  simp only [hlen_app, htot0, ↓reduceIte] at hpack
                  refine Entails.trans ?_ (bupd_intro _)
                  sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
    · exfalso
      rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

/-- Pooled `ChainEpochDirection::next_key_internal` (`nextKeyInternalAtom`) on `DeserHeap0`,
charging `poolAllocPhys 35 = 384` B and `poolAllocSlots6400 35 = 375` slot-units. -/
@[expose] def nextKeyInternalPoolSpec (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (γ : GName) (pl : LinkPlacement)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remP remS hkdfStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + (96 + 4880) + hkdfStackNeed + 1680
  pre := fun rb =>
    ⌜rb.x0 = outPairPtr ∧ rb.x1 = nextBufPtr ∧ rb.x2 = 32#64 ∧ rb.x3 = ctrPtr ∧
      next.length = 32 ∧ ctr ≠ 0xffffffff#32 ∧
      outPairPtr.toNat + 36 ≤ 2 ^ 64 ∧
      nextBufPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctrPtr.toNat + 4 ≤ 2 ^ 64 ∧
      384 ≤ remP ∧ 375 ≤ remS⌝ ∗
    ptsToUninit outPairPtr 36 ∗
    ptsTo nextBufPtr .full next ∗
    ptsToU32 ctrPtr .full ctr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS ∗
    shaInv
  post := fun _ _ =>
    let ctr' := ctr + 1#32
    let genr8r := spqrHkdfWith F (List.replicate 32 0#8) next
      (toBEBytes 4 ctr' ++ chainNextInfo) 64
    let next' := genr8r.take 32
    let outKey := (genr8r.drop 32).take 32
    ⌜ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next ctr =
        .ok (next', ctr', (ctr', outKey)) ∧
      next'.length = 32 ∧ outKey.length = 32⌝ ∗
    ptsTo nextBufPtr .full next' ∗
    ptsToU32 ctrPtr .full ctr' ∗
    ptsToU32 outPairPtr .full ctr' ∗
    ptsTo (outPairPtr + 4#64) .full outKey ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remP - 384) (remS - 375) ∗
    shaInv

@[simp] theorem nextKeyInternalPoolSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (γ : GName) (pl : LinkPlacement) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32) (gid0 ma0 m0 pf sf rp rs hsn : Nat) :
    (nextKeyInternalPoolSpec F shaInv γ pl outPairPtr nextBufPtr ctrPtr next ctr
      gid0 ma0 m0 pf sf rp rs hsn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem nextKeyInternalPoolSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (shaInv : SepProp) (γ : GName) (pl : LinkPlacement) (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32) (gid0 ma0 m0 pf sf rp rs hsn : Nat) :
    (nextKeyInternalPoolSpec F shaInv γ pl outPairPtr nextBufPtr ctrPtr next ctr
      gid0 ma0 m0 pf sf rp rs hsn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem next_key_internal_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (F : ShaState → List (BitVec 8) → ShaState) (shaInv : SepProp)
    (env : SpqrPoolEnv onExit pl ctx γ)
    (outPairPtr nextBufPtr ctrPtr : BitVec 64)
    (next : List (BitVec 8)) (ctr : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remP remS hkdfStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
    (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
    (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
    (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
    (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
    (hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src))
    (hhkdf : ∀ (dqSalt dqIkm dqInfo : Dfrac) (saltPtr ikmPtr infoPtr outPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F shaInv dqSalt dqIkm dqInfo saltPtr ikmPtr infoPtr outPtr
          salt ikm info okmLen hkdfStackNeed)) :
    AbiCallOk onExit (pl.atomAddr nextKeyInternalAtom.id) ctx
      (nextKeyInternalPoolSpec F shaInv γ pl outPairPtr nextBufPtr ctrPtr next ctr
        gid0 ma0 m0 paFloor saFloor remP remS hkdfStackNeed) := by
  refine next_key_internal_unified_atom_ok F
    (fun p s => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p s ∗ shaInv)
    (MallocngBlock γ) 384 375 outPairPtr nextBufPtr ctrPtr next ctr
    remP remS (96 + 4880) hkdfStackNeed 1680 hpl hctx hro_cst32 ?_ ?_ ?_
  · intro outVecPtr slicesPtr p0
    have hlen4 : (toBEBytes 4 (ctr + 1#32)).length = 4 := length_toBEBytes 4 _
    have hlen31 : chainNextInfo.length = 31 := by decide
    have hp35 : poolAllocPhys ((toBEBytes 4 (ctr + 1#32)).length + chainNextInfo.length) = 384 := by
      rw [hlen4, hlen31]; rfl
    have hs35 : poolAllocSlots6400 ((toBEBytes 4 (ctr + 1#32)).length + chainNextInfo.length) = 375 := by
      rw [hlen4, hlen31]; rfl
    refine abiCallOk_frame_conseq shaInv
      (slice_concat2_ne_pool_ok env .full .discarded outVecPtr slicesPtr p0
        (pl.atomAddr chainNextInfoAtom.id) (toBEBytes 4 (ctr + 1#32)) chainNextInfo
        gid0 ma0 m0 paFloor saFloor remP remS
        hcode_cat hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hmemcpy)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [sliceConcat2BudgetSpec, sliceConcat2PoolSpec]
      rw [hp35, hs35]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _, _, h6, _, _, h9, h10, h11, h12, h13⟩ =>
        Entails.trans (by sep_perm)
          (Carbon.sepConj_mono
            (pure_sepConj_intro_left
              ⟨h1, h2, h3, by rw [hlen4]; decide, by rw [hlen31]; decide,
               by rw [hlen4, hlen31]; decide, h6, h9, h10, h11, h12, h13⟩ Entails.rfl)
            Entails.rfl)
    · dsimp only [sliceConcat2BudgetSpec, sliceConcat2PoolSpec]
      rw [hp35, hs35]; sep_perm
  · intro infoPtr outPtr
    refine abiCallOk_frame_conseq
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remP - 384) (remS - 375))
      (hhkdf .discarded .full .full (pl.atomAddr cst32Off0Atom.id) nextBufPtr infoPtr outPtr
        (List.replicate 32 0#8) next (toBEBytes 4 (ctr + 1#32) ++ chainNextInfo) 64)
      (Nat.le_refl _)
      (fun _ => by dsimp only [hkdfToSliceCallSpec]; sep_perm)
      (fun _ _ => by dsimp only [hkdfToSliceCallSpec]; sep_perm)
  · intro ptr req
    have hde := rust_dealloc_deserHeap0_ok env ptr req gid0 ma0 m0 paFloor saFloor (remP - 384) (remS - 375)
    have hsym_de : LibsignalBinary.Proofs.Spqr.Defs.extRustDeallocSym =
        VerifiedLibraries.RustStd.rustDeallocSym := rfl
    rw [hsym_de] at hde
    refine abiCallOk_frame_conseq shaInv hde (Nat.le_refl _)
      (fun _ => by
        dsimp only [KeyHistoryDrop.freeBlockNoRefundSpec,
          LibsignalBinary.Proofs.Spqr.ProtoMergeStep.freeBlockNoRefundSpec]
        sep_perm)
      (fun _ _ => by
        dsimp only [KeyHistoryDrop.freeBlockNoRefundSpec,
          LibsignalBinary.Proofs.Spqr.ProtoMergeStep.freeBlockNoRefundSpec]
        sep_perm)

end LibsignalBinary.Proofs.Spqr.PoolAlloc2a
