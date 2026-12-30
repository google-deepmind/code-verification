/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableRehashPure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableResizePure
public import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthDefs
public import VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash16FxDecomp

/-!
# Shared ProofLib V5 Base for `RawTable::reserve_rehash` (`16` B, FxHash)

Provides shared V5 `MidProg` / `Arm64EnvCtx` linking, `Arm64ExtSound`, `Arm64ProgLinked`,
SIMD/bit-op pure bridges, and bucket-layout helpers imported **privately** by
`RawTableReserveRehash16FxInPlace`, `RawTableReserveRehash16FxResize`, and
`RawTableReserveRehash16Fx`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash16FxDecomp

/-! ## 1. 16-Byte `(u64, u64)` Entry Representation Bridges -/

/-- Canonical 16-byte `(u64, u64)` bucket representation matching `SwissTableAt.kvEntryRep`. -/
abbrev rrEntryRep : BitVec 64 → BitVec 64 → BitVec 64 → SepProp :=
  kvEntryRep 0 8 (fun p k => ptsToU64 p .full k) (fun p v => ptsToU64 p .full v)

theorem rrEntryRep_eq_u64_pair (p k v : BitVec 64) :
    rrEntryRep p k v = (ptsToU64 p .full k ∗ ptsToU64 (p + 8#64) .full v) := by
  simp only [rrEntryRep, kvEntryRep, BitVec.add_zero, sepConj_emp]

theorem rrEntryRep_eq_ptsTo16 (p k v : BitVec 64) :
    rrEntryRep p k v = ptsTo p .full (leBytes64 k ++ leBytes64 v) := by
  rw [rrEntryRep_eq_u64_pair, ptsToU64_pair_eq]

theorem rrEntryRep_eq_ptsTo128 (p k v : BitVec 64) :
    rrEntryRep p k v = ptsTo p .full (AsmCore.leBytes128 (v ++ k)) := by
  rw [rrEntryRep_eq_ptsTo16, ProofLib.Core.V5.leBytes128_append64]

theorem rrEntryRep_reclaim_uninit (p k v : BitVec 64) :
    rrEntryRep p k v ⊢ |==> ptsToUninit p 16 := by
  rw [rrEntryRep_eq_ptsTo16]
  have hlen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
  rw [← hlen]
  exact ptsTo_uninit_of_full p (leBytes64 k ++ leBytes64 v)

theorem rrEntryRep_of_ptsToU64_pair (p k v : BitVec 64) :
    (ptsToU64 p .full k ∗ ptsToU64 (p + 8#64) .full v) ⊢ rrEntryRep p k v := by
  rw [rrEntryRep_eq_u64_pair]; exact Entails.rfl

theorem rrEntryRep_to_ptsToU64_pair (p k v : BitVec 64) :
    rrEntryRep p k v ⊢ (ptsToU64 p .full k ∗ ptsToU64 (p + 8#64) .full v) := by
  rw [rrEntryRep_eq_u64_pair]; exact Entails.rfl

theorem rrEntryRep_to_ptsToV128 (p k v : BitVec 64) :
    rrEntryRep p k v ⊢ ptsTo p .full (AsmCore.leBytes128 (v ++ k)) := by
  rw [rrEntryRep_eq_ptsTo128]; exact Entails.rfl

theorem rrEntryRep_of_ptsToV128 (p k v : BitVec 64) :
    ptsTo p .full (AsmCore.leBytes128 (v ++ k)) ⊢ rrEntryRep p k v := by
  rw [rrEntryRep_eq_ptsTo128]; exact Entails.rfl

/-! ## 2. V5 `MidProg` & `Arm64EnvCtx` Setup -/

/-- `CallSpec.fn3_void 0` adapter for `memsetUninitSpec` (discarding return `x0`). -/
@[expose] def rrMemsetUninitCallSpec : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun dst _ n => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat)
    (post := fun dst c n => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)))

theorem rrMemsetUninit_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx]
    (hok : AbiCallOk onExit addr ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit addr rrMemsetUninitCallSpec := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq (spec := memsetUninitSpec) (Nat.le_refl _)
    (fun _ => Entails.rfl) ?_ hok)
  intro rb rb'
  simp only [memsetUninitSpec, rrMemsetUninitCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void,
    CallSpec.a64, AbiVal.as64]
  exact Entails.trans (by sep_perm : _ ⊢
      ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)))
    (pure_sepConj_elim_left fun _ => Entails.rfl)

/-- `CallSpec.fn3_void 0` adapter for `memmoveSpec .full dstBs srcBs` (discarding return `x0`). -/
@[expose] def rrMemmoveCallSpec (dstBs srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun dst src n =>
      ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src .full srcBs)
    (post := fun dst src _ => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs)

theorem rrMemmove_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {dstBs srcBs : List (BitVec 8)}
    (hok : AbiCallOk onExit addr ctx (memmoveSpec .full dstBs srcBs)) :
    ctx ⊢ FnSpecAt onExit addr (rrMemmoveCallSpec dstBs srcBs) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq (spec := memmoveSpec .full dstBs srcBs)
    (Nat.le_refl _) (fun _ => Entails.rfl) ?_ hok)
  intro rb rb'
  simp only [memmoveSpec, memcpySpec, rrMemmoveCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void,
    CallSpec.a64, AbiVal.as64]
  exact Entails.trans (by sep_perm : _ ⊢
      ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs))
    (pure_sepConj_elim_left fun _ => Entails.rfl)

/-- Internal symbol ID for `rawTableReserveRehash16Fx_l2` inside `rrProg`. -/
@[expose] def rrSelfSym : SymId := 5

/-- Symbol-address table for `rawTableReserveRehash16FxCanonAtom` over a placement `pl`. -/
@[expose] def rrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rtSymNoAllocShim
  | 1 => pl.symAddr rtSymAlloc
  | 2 => pl.symAddr rtSymMemset
  | 3 => pl.symAddr rtSymDealloc
  | 4 => pl.symAddr rtSymMemmove
  | _ => pl.atomAddr rawTableReserveRehash16FxCanonId

/-- Per-symbol stack requirements for `rawTableReserveRehash16FxCanonAtom`. -/
@[expose] def rrStackOf (mallocStackNeed freeStackNeed : Nat) : SymId → Nat
  | 0 => 0
  | 1 => mallocStackNeed
  | 2 => 0
  | 3 => freeStackNeed
  | 4 => 0
  | _ => 96 + Nat.max mallocStackNeed freeStackNeed

/-- Single-function `MidProg` holding `rawTableReserveRehash16Fx_l2` at `rrSelfSym`. -/
@[expose] def rrProg : MidProg :=
  MidProg.empty.add rrSelfSym
    { cc := 0
      fn := rawTableReserveRehash16Fx_l2
      abPred := FrameChunksAbLayout rawTableReserveRehash16Fx_hints.frameSize
        rawTableReserveRehash16Fx_hints.chunks }

/-- External callee environment for `rawTableReserveRehash16FxCanonAtom`, polymorphic over any
    `RawTableAllocOps B onExit pl`. -/
@[expose] def rrExt {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (plCanon : LinkPlacement) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (rrSymAddr plCanon) rawTableReserveRehash16Fx_ccTable)
    |>.withCall 0 1 (V4CallSpec.ofCallSpecExact 1 0 0 rawTableNoAllocShimCallSpec))
    |>.withCallFam 1 2 (fun p : { p : B × Nat // allocOps.CanAlloc p.1 p.2 } =>
        V4CallSpec.ofCallSpecExact 2 2 1
          (rawTableAllocCallSpec allocOps.Pool allocOps.Block allocOps.ValidAlloc
            allocOps.afterAlloc p.1.1 p.1.2 allocOps.mallocStackNeed)))
    |>.withCall 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 rrMemsetUninitCallSpec))
    |>.withCallFam 3 3 (fun p : { p : B × BitVec 64 × Nat //
        allocOps.ValidAlloc p.2.1 p.2.2 ∧ allocOps.CanDealloc p.1 p.2.2 } =>
        V4CallSpec.ofCallSpecExact 3 3 0
          (rawTableDeallocCallSpec allocOps.Pool allocOps.Block allocOps.afterDealloc
            p.1.1 p.1.2.1 p.1.2.2 allocOps.freeStackNeed)))
    |>.withCallFam 4 3 (fun p : List (BitVec 8) × List (BitVec 8) =>
        V4CallSpec.ofCallSpecExact 3 3 0 (rrMemmoveCallSpec p.1 p.2))

theorem rrExt_noAllocShim {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) :
    (rrExt allocOps plCanon).calls 0 1
      (V4CallSpec.ofCallSpecExact 1 0 0 rawTableNoAllocShimCallSpec) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCall_self _ 0 1 _))))

theorem rrExt_alloc {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (b : B) (req : Nat) (hcan : allocOps.CanAlloc b req) :
    (rrExt allocOps plCanon).calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (rawTableAllocCallSpec allocOps.Pool allocOps.Block allocOps.ValidAlloc
          allocOps.afterAlloc b req allocOps.mallocStackNeed)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_prev
      (Arm64EnvCtx.withCallFam_self _ 1 2 _
        (⟨(b, req), hcan⟩ : { p : B × Nat // allocOps.CanAlloc p.1 p.2 }))))

theorem rrExt_memset {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) :
    (rrExt allocOps plCanon).calls 2 3
      (V4CallSpec.ofCallSpecExact 3 3 0 rrMemsetUninitCallSpec) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_self _ 2 3 _))

theorem rrExt_dealloc {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (b : B) (ptr : BitVec 64) (req : Nat)
    (hv : allocOps.ValidAlloc ptr req) (hcan : allocOps.CanDealloc b req) :
    (rrExt allocOps plCanon).calls 3 3
      (V4CallSpec.ofCallSpecExact 3 3 0
        (rawTableDeallocCallSpec allocOps.Pool allocOps.Block allocOps.afterDealloc
          b ptr req allocOps.freeStackNeed)) :=
  Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 3 _ (⟨(b, ptr, req), ⟨hv, hcan⟩⟩ :
      { p : B × BitVec 64 × Nat // allocOps.ValidAlloc p.2.1 p.2.2 ∧ allocOps.CanDealloc p.1 p.2.2 }))

theorem rrExt_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (dstBs srcBs : List (BitVec 8)) :
    (rrExt allocOps plCanon).calls 4 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (rrMemmoveCallSpec dstBs srcBs)) :=
  Arm64EnvCtx.withCallFam_self _ 4 3 _ (dstBs, srcBs)

theorem rrExtSound {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (hallocCtx : ctx ⊢ allocOps.Ctx)
    (hNoAllocAddr : plCanon.symAddr rtSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAllocAddr : plCanon.symAddr rtSymAlloc = pl.symAddr allocOps.allocSym)
    (hDeallocAddr : plCanon.symAddr rtSymDealloc = pl.symAddr allocOps.deallocSym)
    (hmemset : AbiCallOk onExit (plCanon.symAddr rtSymMemset) ctx memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (plCanon.symAddr rtSymMemmove) ctx (memmoveSpec .full dstBs srcBs)) :
    Arm64ExtSound onExit ctx (rrExt allocOps plCanon)
      (rrStackOf allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv := by
  have h0 := arm64ExtSound_withCall_callSpec (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (arm64ExtSound_empty (rrSymAddr plCanon) rawTableReserveRehash16Fx_ccTable
      (rrStackOf allocOps.mallocStackNeed allocOps.freeStackNeed))
    rfl rfl (Nat.le_refl _)
    (by simp only [Arm64EnvCtx.empty, rrSymAddr, hNoAllocAddr]
        exact Entails.trans hallocCtx allocOps.no_alloc_shim_fnSpecAt)
  have h1 := arm64ExtSound_withCallFam_callSpec (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    h0 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : { p : B × Nat // allocOps.CanAlloc p.1 p.2 }) => by
      simp only [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, rrSymAddr, hAllocAddr]
      exact Entails.trans hallocCtx (allocOps.rust_alloc_fnSpecAt p.1.1 p.1.2 p.2))
  have h2 := arm64ExtSound_withCall_callSpec (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
    h1 rfl rfl (Nat.le_refl _)
    (by simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
          Arm64EnvCtx.empty, rrSymAddr]
        exact rrMemsetUninit_fnSpecAt hmemset)
  have h3 := arm64ExtSound_withCallFam_callSpec (sym := 3) (ccId := 3) (nArgs := 3) (nRets := 0)
    h2 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : { p : B × BitVec 64 × Nat //
        allocOps.ValidAlloc p.2.1 p.2.2 ∧ allocOps.CanDealloc p.1 p.2.2 }) => by
      simp only [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, rrSymAddr, hDeallocAddr]
      exact Entails.trans hallocCtx (allocOps.rust_dealloc_fnSpecAt p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2))
  exact arm64ExtSound_withCallFam_callSpec (sym := 4) (ccId := 3) (nArgs := 3) (nRets := 0)
    h3 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : List (BitVec 8) × List (BitVec 8)) => by
      simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
        Arm64EnvCtx.empty, rrSymAddr]
      exact rrMemmove_fnSpecAt (hmemmove p.1 p.2))

theorem rrProgLinked {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : RawTableAllocOps B onExit pl)
    (hExt : Arm64ExtSound onExit ctx (rrExt allocOps plCanon)
      (rrStackOf allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded rawTableReserveRehash16FxCanonAtom plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded rawTableReserveRehash16FxCanonAtom plCanon)
    (hNoAllocNw : plCanon.isUndefWeakTarget (.sym rtSymNoAllocShim false) = false)
    (hAllocNw : plCanon.isUndefWeakTarget (.sym rtSymAlloc false) = false)
    (hMemsetNw : plCanon.isUndefWeakTarget (.sym rtSymMemset false) = false)
    (hDeallocNw : plCanon.isUndefWeakTarget (.sym rtSymDealloc false) = false)
    (hMemmoveNw : plCanon.isUndefWeakTarget (.sym rtSymMemmove false) = false) :
    Arm64ProgLinked onExit ctx rrProg (rrExt allocOps plCanon)
      (rrStackOf allocOps.mallocStackNeed allocOps.freeStackNeed) .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := rrSelfSym)
    (mf := { cc := 0
             fn := rawTableReserveRehash16Fx_l2
             abPred := FrameChunksAbLayout rawTableReserveRehash16Fx_hints.frameSize
               rawTableReserveRehash16Fx_hints.chunks })
    (cc := rawTableReserveRehash16Fx_cc) rfl ?_
  intro envCtx hSym _ _ hEnvCalls
  refine rawTableReserveRehash16Fx_lowerSoundWith onExit plCanon ctx envCtx
    (Nat.max allocOps.mallocStackNeed allocOps.freeStackNeed)
    (fun d => rrStackOf allocOps.mallocStackNeed allocOps.freeStackNeed d.sym)
    hCode hVen
    (by
      intro d hd
      simp only [rawTableReserveRehash16Fx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · simp [rrStackOf]
      · simp [rrStackOf, Nat.le_max_left]
      · simp [rrStackOf]
      · simp [rrStackOf, Nat.le_max_right]
      · simp [rrStackOf])
    (by
      intro d calleeCc sig spec hd hCc hSig hCall
      simp only [rawTableReserveRehash16Fx_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hNoAllocNw, by
          simpa [hSym, rrExt, Arm64EnvCtx.empty, rrSymAddr, rtSymNoAllocShim] using
            hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hAllocNw, by
          simpa [hSym, rrExt, Arm64EnvCtx.empty, rrSymAddr, rtSymAlloc] using
            hEnvCalls 1 2 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hMemsetNw, by
          simpa [hSym, rrExt, Arm64EnvCtx.empty, rrSymAddr, rtSymMemset] using
            hEnvCalls 2 3 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hDeallocNw, by
          simpa [hSym, rrExt, Arm64EnvCtx.empty, rrSymAddr, rtSymDealloc] using
            hEnvCalls 3 3 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hMemmoveNw, by
          simpa [hSym, rrExt, Arm64EnvCtx.empty, rrSymAddr, rtSymMemmove] using
            hEnvCalls 4 3 calleeCc sig spec hCc hSig hCall⟩)

/-- Lightweight `MidBlockCtx` for `rawTableReserveRehash16Fx_l2` with empty allocas. -/
abbrev rrCtx {B : Type} (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := rrProg
  ext := rrExt allocOps plCanon
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := rawTableReserveRehash16Fx_l2
  ab := ab
  post := post
  tailPost := post

/-- Shared exit transition: Block 26 → Block 49 → `ret [0xffffffffffffffff#64]`. -/
theorem rr_block26_exit {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : RawTableAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (P : SepProp)
    (hpost : P ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    P ⊢ (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 26 [] := by
  prog_steps
  exact hpost

/-! ## 3. Pure SIMD, Bit-Op, & Arithmetic Bridges -/

theorem mapSimdLanes_cmltZero8b_eq_pure (vn : BitVec 128) :
    mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmltZero8b vn := rfl

theorem mapSimdLanes_cmgeZero8b_eq_pure (vn : BitVec 128) :
    mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128) =
      pureCmgeZero8b vn := rfl

theorem bvRbit64_eq_rbit64 (x : BitVec 64) : bvRbit x = rbit64 x := by
  have h1 : rbit64 x = AsmCore.reverseBits x := rfl
  rw [h1, AtomSep.BV.reverseBits_eq_reverse]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvRbit_getLsbD x hi, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [hi]

theorem bvClz64_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x := by
  unfold bvClz clz64
  suffices ∀ (k : Nat), k ≤ 64 → bvClz.go x k = clz64.loop x k by
    exact this 64 (Nat.le_refl 64)
  intro k hk
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold bvClz.go clz64.loop
    simp only [BitVec.getLsbD]
    by_cases hb : x.toNat.testBit k' = true
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

theorem rr_pow2_bounds {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    4 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 ^ 30 :=
  ⟨by calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2,
   Nat.pow_le_pow_right (by omega) hk30⟩

theorem rr_pow2_ge4_cases {k : Nat} (hk2 : 2 ≤ k) :
    2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; subst h2; rfl
  · right
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)

theorem rr_dvd8_16_mul (n : Nat) : 8 ∣ 16 * n := ⟨2 * n, by omega⟩

theorem rr_tableAllocBytes_16 (n : Nat) :
    tableAllocBytes 16 8 n = 17 * n + 8 := by
  unfold tableAllocBytes GROUP_WIDTH
  rw [tableCtrlOffset_of_dvd (by change 8 ∣ 16 * n; exact rr_dvd8_16_mul n)]
  omega

theorem rr_fullCapacity_le (n : Nat) : fullCapacity n ≤ n := by
  unfold fullCapacity bucketToGrowthLeft
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h8 : n ≤ 8
    · simp [h0, h8]
    · simp [h0, h8]; omega

theorem rr_fullCapacity_hw {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    (if BitVec.ult (BitVec.ofNat 64 (2 ^ k - 1)) 8#64 then
        BitVec.ofNat 64 (2 ^ k - 1)
     else
        ((BitVec.ofNat 64 (2 ^ k) >>> 3) <<< 3) - (BitVec.ofNat 64 (2 ^ k) >>> 3)) =
      BitVec.ofNat 64 (fullCapacity (2 ^ k)) := by
  have h := hwFullCapacityOfMask_eq hk2 hk30
  have h2 := h.2.1
  unfold hwFullCapacityOfMask at h2
  rw [h.1] at h2
  exact h2

theorem rr_slot_addr_sub (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl - (BitVec.ofNat 64 idx <<< 4) - 16#64 = swissBucketAddr 16 ctrl idx := by
  unfold swissBucketAddr
  have hshl : BitVec.ofNat 64 idx <<< 4 = BitVec.ofNat 64 (16 * idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hshl, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  bv_omega

theorem rr_slot_addr_not (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl + (~~~BitVec.ofNat 64 idx <<< 4) = swissBucketAddr 16 ctrl idx := by
  have hnot : ~~~BitVec.ofNat 64 idx = -BitVec.ofNat 64 idx - 1#64 := by bv_omega
  rw [hnot]
  have hshl : (-BitVec.ofNat 64 idx - 1#64) <<< 4 = -(BitVec.ofNat 64 idx <<< 4) - 16#64 := by
    bv_omega
  rw [hshl, ← rr_slot_addr_sub ctrl hidx]
  bv_omega

theorem rr_leWord64_slice8 {bs : List (BitVec 8)} {off : Nat} :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  unfold leWord64 AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have hget : ∀ j : Nat, j < 8 → ((bs.drop off).take 8).getD j 0#8 = bs.getD (off + j) 0#8 := by
    intro j hj
    simp only [List.getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]
  simp only [Nat.zero_add, Nat.add_assoc]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  simp only [Nat.add_zero]

theorem rr_list_take1_drop_headD (xs : List (BitVec 8)) {i : Nat} (hi : i < xs.length) :
    ((xs.drop i).take 1).headD 0#8 = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

theorem rr_list_take_cons_drop_eq_set {α : Type _} (xs : List α) {i : Nat} (a : α)
    (hi : i < xs.length) :
    xs.take i ++ [a] ++ xs.drop (i + 1) = xs.set i a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      congr 1
      exact ih (by simp at hi; omega)

theorem rr_probeGroupPos_succ_bv (h : BitVec 64) {k step : Nat} (hk30 : k ≤ 30)
    (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) step) + BitVec.ofNat 64 (8 * (step + 1))) &&&
        BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (probeGroupPos h (2 ^ k) (step + 1)) := by
  have h2k : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : probeGroupPos h (2 ^ k) step < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hpos'_lt : probeGroupPos h (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat _ (by omega : k ≤ 63), BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show probeGroupPos h (2 ^ k) step < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * (step + 1) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show probeGroupPos h (2 ^ k) step + 8 * (step + 1) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show probeGroupPos h (2 ^ k) (step + 1) < 2 ^ 64 by omega)]
  unfold probeGroupPos
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  have hmul : 4 * (step + 1) * (step + 1 + 1) = 4 * step * (step + 1) + 8 * (step + 1) := by
    have h1 : 4 * (step + 1) = 4 * step + 4 := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  omega

/-! ## 4. Exact-Width Slice Focus Lemmas (`ptsTo_slice_u64`, `ptsTo_slice_u8`) -/

theorem ptsTo_slice_u64 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hbnd : off + 8 ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) ∗
      (∀ₛ w' : BitVec 64,
        ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w') -∗
          ptsTo base .full (bs.take off ++ leBytes64 w' ++ bs.drop (off + 8))) := by
  have h1 : bs = bs.take off ++ leBytes64 (leWord64 bs off) ++ bs.drop (off + 8) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd]
    have hsp := (List.take_append_drop off bs).symm
    have hsp2 := (List.take_append_drop 8 (bs.drop off)).symm
    rw [List.drop_drop] at hsp2
    conv => lhs; rw [hsp, hsp2]
    rw [List.append_assoc]
  have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen8 : (leBytes64 (leWord64 bs off)).length = 8 := by simp
  refine Entails.trans (assert_pure_left (ptsTo_va_bound (by intro h; simp [h] at hbnd)))
    (pure_sepConj_elim_left fun hva => ?_)
  have hlt64 : bs.length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hbase_le : base.toNat + bs.length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hsp_eq :
      ptsTo base .full bs =
        (ptsTo base .full (bs.take off) ∗
         ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) ∗
         ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (bs.drop (off + 8))) := by
    conv => lhs; rw [h1, List.append_assoc]
    rw [ptsTo_append (by rw [htk, List.length_append, hlen8, List.length_drop]; omega), htk]
    rw [ptsTo_append (by rw [hlen8, List.length_drop]; omega), hlen8,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hsp_eq]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) ∗
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (bs.drop (off + 8)))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun w' => sepImp_intro ?_)
  have hlen8' : (leBytes64 w').length = 8 := by simp
  have hjoin :
      ptsTo base .full (bs.take off ++ leBytes64 w' ++ bs.drop (off + 8)) =
        (ptsTo base .full (bs.take off) ∗
         ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w') ∗
         ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (bs.drop (off + 8))) := by
    rw [List.append_assoc,
        ptsTo_append (by rw [htk, List.length_append, hlen8', List.length_drop]; omega), htk,
        ptsTo_append (by rw [hlen8', List.length_drop]; omega), hlen8',
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hjoin]
  sep_perm

theorem ptsTo_slice_u64_ro (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hbnd : off + 8 ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) ∗
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 (leWord64 bs off)) -∗
        ptsTo base .full bs) := by
  have h1 : bs.take off ++ leBytes64 (leWord64 bs off) ++ bs.drop (off + 8) = bs := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd]
    have hsp := List.take_append_drop off bs
    have hsp2 := List.take_append_drop 8 (bs.drop off)
    rw [List.drop_drop] at hsp2
    rw [List.append_assoc, hsp2, hsp]
  refine Entails.trans (ptsTo_slice_u64 base bs off hbnd) ?_
  refine sepConj_mono_right _ (Entails.trans (sepForall_elim _ (leWord64 bs off)) ?_)
  rw [h1]; exact Entails.rfl

theorem ptsTo_slice_u8 (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]'hoff] ∗
      (∀ₛ b' : BitVec 8,
        ptsTo (base + BitVec.ofNat 64 off) .full [b'] -∗
          ptsTo base .full (bs.set off b')) := by
  have h1 : bs = bs.take off ++ [bs[off]'hoff] ++ bs.drop (off + 1) := by
    have := rr_list_take_cons_drop_eq_set bs (bs[off]'hoff) hoff
    rw [List.set_getElem_self] at this
    exact this.symm
  have htk : (bs.take off).length = off := List.length_take_of_le (by omega)
  refine Entails.trans (assert_pure_left (ptsTo_va_bound (by intro h; simp [h] at hoff)))
    (pure_sepConj_elim_left fun hva => ?_)
  have hlt64 : bs.length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hsp_eq :
      ptsTo base .full bs =
        (ptsTo base .full (bs.take off) ∗
         ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]'hoff] ∗
         ptsTo (base + BitVec.ofNat 64 (off + 1)) .full (bs.drop (off + 1))) := by
    conv => lhs; rw [h1, List.append_assoc]
    rw [ptsTo_append (by rw [htk, List.length_append, List.length_singleton, List.length_drop]; omega), htk]
    rw [ptsTo_append (by rw [List.length_singleton, List.length_drop]; omega), List.length_singleton,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hsp_eq]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]'hoff] ∗
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 1)) .full (bs.drop (off + 1)))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun b' => sepImp_intro ?_)
  rw [← rr_list_take_cons_drop_eq_set bs b' hoff]
  have hjoin :
      ptsTo base .full (bs.take off ++ [b'] ++ bs.drop (off + 1)) =
        (ptsTo base .full (bs.take off) ∗
         ptsTo (base + BitVec.ofNat 64 off) .full [b'] ∗
         ptsTo (base + BitVec.ofNat 64 (off + 1)) .full (bs.drop (off + 1))) := by
    rw [List.append_assoc,
        ptsTo_append (by rw [htk, List.length_append, List.length_singleton, List.length_drop]; omega), htk,
        ptsTo_append (by rw [List.length_singleton, List.length_drop]; omega), List.length_singleton,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hjoin]
  sep_perm

theorem ptsTo_slice_u8_ro (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]'hoff] ∗
      (ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]'hoff] -∗
        ptsTo base .full bs) := by
  refine Entails.trans (ptsTo_slice_u8 base bs off hoff) ?_
  refine sepConj_mono_right _ (Entails.trans (sepForall_elim _ (bs[off]'hoff)) ?_)
  rw [List.set_getElem_self]; exact Entails.rfl

end VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

end
