/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableGrowthAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.RawTableWithCapacity16Decomp

/-!
# Verified `hashbrown::raw::RawTableInner::with_capacity` (`elemSize = 16`, `ctrlAlign = 8`)

Proves functional correctness and memory safety for the canonical 80-instruction (`320` B)
AArch64 `RawTable::with_capacity` monomorphization (`elemSize = 16`, `ctrlAlign = 8`,
`sret` in `x8`, `cap` in `x0`, static `empty_ctrl` rodata at `+0x44/+0x48`) using
ProofLib V5 Tier-0 `MidProg` over arbitrary key/value representations `(K, V, entryRep, hash)`,
allocator pool `RawTableAllocOnlyOps`, and concrete relocation targets.

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `raw_table_with_capacity_16_atom_ok`: `AbiCallOk` against `rawTableWithCapacitySpec`
  (accepting arbitrary `AtomVeneersLoaded atom pl`).
- `raw_table_with_capacity_16_atom_ok_no_veneers`: convenience wrapper for veneer-free static
  links using `atomVeneersLoaded_of_rawTableWithCapacity16_no_veneers`.
- `raw_table_with_capacity_16_fnSpecAt`: V2 `FnSpecAt` against `rawTableWithCapacityCallSpec`.
- `raw_table_with_capacity_16_swiss_ok`: high-level `SwissTableAt` lift for `0 < cap.toNat`
  (requiring no `EmptyCtrlAt` in the precondition).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Generated.Collections.RawTableWithCapacity16Decomp

/-! ## 1. Decompiler ABI & Arithmetic Helpers -/

private theorem rtWithCap16_cc_eq : rawTableWithCapacity16_cc = aapcs64Sret 1 := by decide
private theorem rtWithCap16_cc0_eq :
    rawTableWithCapacity16_ccTable.lookup 0 = some (aapcs64Sret 1) := by decide
private theorem rtWithCap16_cc1_eq :
    rawTableWithCapacity16_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem rtWithCap16_cc2_eq :
    rawTableWithCapacity16_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem rtWithCap16_cc3_eq :
    rawTableWithCapacity16_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem rtWithCap16_canonId_eq :
    rawTableWithCapacity16CanonAtom.id = rawTableWithCapacity16CanonId := rfl
private theorem rtWithCap16_frameSize_eq :
    rawTableWithCapacity16_hints.frameSize = 64 := rfl

private theorem bvClz_eq_clz64 (x : BitVec 64) : bvClz x = clz64 x := by
  unfold bvClz clz64
  suffices h : ∀ n : Nat, bvClz.go x n = clz64.loop x n from h 64
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [bvClz.go, clz64.loop]
    split
    · rfl
    · exact ih

private theorem evalBinOp_mulhU_w64_eq (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 := by
  rw [umulh64_eq]; rfl

private theorem smallCapBuckets_fin15 :
    ∀ n : Fin 15, 1 ≤ n.val →
      let c := BitVec.ofNat 64 n.val
      (if BitVec.ult c 4#64 then 4#64 else (c &&& 8#64) + 8#64) =
        BitVec.ofNat 64 (capacityToBuckets n.val) := by
  decide

private theorem smallCapBuckets_eq {cap : BitVec 64} (hlo : 1 ≤ cap.toNat) (hhi : cap.toNat < 15) :
    (if BitVec.ult cap 4#64 then 4#64 else (cap &&& 8#64) + 8#64) =
      BitVec.ofNat 64 (capacityToBuckets cap.toNat) := by
  have h := smallCapBuckets_fin15 ⟨cap.toNat, hhi⟩ hlo
  have hbv : BitVec.ofNat 64 cap.toNat = cap := by apply BitVec.eq_of_toNat_eq; simp
  simpa only [hbv] using h

private theorem pow2_withCap16_arith_fin31 :
    ∀ k : Fin 31, 2 ≤ k.val →
      let b := BitVec.ofNat 64 (2 ^ k.val)
      let req := tableAllocBytes 16 8 (2 ^ k.val)
      b <<< 4 = BitVec.ofNat 64 (16 * 2 ^ k.val) ∧
      b + 8#64 = BitVec.ofNat 64 (2 ^ k.val + 8) ∧
      (b + 8#64) + (b <<< 4) = BitVec.ofNat 64 req ∧
      evalOvfPred .addU .w64 (b + 8#64) (b <<< 4) = false ∧
      BitVec.ult 0x7ffffffffffffff8#64 (BitVec.ofNat 64 req) = false ∧
      b - 1#64 = BitVec.ofNat 64 (2 ^ k.val - 1) ∧
      (if BitVec.ult b 9#64 then b - 1#64 else ((b >>> 3) <<< 3) - (b >>> 3)) =
        BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k.val)) ∧
      BitVec.ult 0x0ffffffffffffffe#64 (BitVec.ofNat 64 (2 ^ k.val - 1)) = false ∧
      BitVec.ofNat 64 (2 ^ k.val - 1) + 1#64 = b := by
  decide

private theorem pow2_withCap16_arith {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    let req := tableAllocBytes 16 8 (2 ^ k)
    b <<< 4 = BitVec.ofNat 64 (16 * 2 ^ k) ∧
    b + 8#64 = BitVec.ofNat 64 (2 ^ k + 8) ∧
    (b + 8#64) + (b <<< 4) = BitVec.ofNat 64 req ∧
    evalOvfPred .addU .w64 (b + 8#64) (b <<< 4) = false ∧
    BitVec.ult 0x7ffffffffffffff8#64 (BitVec.ofNat 64 req) = false ∧
    b - 1#64 = BitVec.ofNat 64 (2 ^ k - 1) ∧
    (if BitVec.ult b 9#64 then b - 1#64 else ((b >>> 3) <<< 3) - (b >>> 3)) =
      BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k)) ∧
    BitVec.ult 0x0ffffffffffffffe#64 (BitVec.ofNat 64 (2 ^ k - 1)) = false ∧
    BitVec.ofNat 64 (2 ^ k - 1) + 1#64 = b :=
  pow2_withCap16_arith_fin31 ⟨k, by omega⟩ hk2

private theorem ptsToUninit_split4_u64 (p : BitVec 64) (hva : p.toNat + 32 ≤ 2 ^ 64) :
    ptsToUninit p 32 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 := by
  have _ := hva
  have h1 : ptsToUninit p 32 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 24) :=
    ptsToUninit_split p 8 24 (by omega)
  have h2 : ptsToUninit (p + 8#64) 24 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16) := by
    have ha : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
    rw [← ha]; exact ptsToUninit_split (p + 8#64) 8 16 (by omega)
  have h3 : ptsToUninit (p + 16#64) 16 = (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8) := by
    have ha : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
    rw [← ha]; exact ptsToUninit_split (p + 16#64) 8 8 (by omega)
  rw [h1, h2, h3]; sep_perm

/-! ## 2. Core Tier-0 `MidProg` Verification -/

private theorem rawTableWithCapacity16_core_ok
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (targets : RawTableWithCapacity16Targets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded rawTableWithCapacity16CanonAtom
      (pullPlacementTarget pl rawTableWithCapacity16CanonId atom.id targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded rawTableWithCapacity16CanonAtom
      (pullPlacementTarget pl rawTableWithCapacity16CanonId atom.id targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (tablePtr cap : BitVec 64) (b : B) (maxCap : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 128 + allocOps.mallocStackNeed
        pre := fun rb =>
          let buckets := capacityToBuckets cap.toNat
          ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
            tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
            (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes 16 8 buckets))⌝ ∗
          (if cap = 0#64 then EmptyCtrlAt (pl.resolveTarget targets.emptyCtrl 0) else emp) ∗
          ptsToUninit tablePtr 32 ∗ allocOps.Pool b
        post := (rawTableWithCapacitySpec 16 entryRep hash allocOps
          (pl.resolveTarget targets.emptyCtrl 0) tablePtr cap b maxCap).post } := by
  let pl' := pullPlacementTarget pl rawTableWithCapacity16CanonId atom.id targets.symMap
  let emptyCtrlAddr := pl.resolveTarget targets.emptyCtrl 0
  let noAllocAddr := pl.resolveTarget targets.noAllocShim 0
  let allocAddr := pl.resolveTarget targets.alloc 0
  let memsetAddr := pl.resolveTarget targets.memset 0
  let buckets := capacityToBuckets cap.toNat
  let extraSym : SymId → BitVec 64 := fun s =>
    if s == 0 then emptyCtrlAddr
    else if s == 1 then noAllocAddr
    else if s == 2 then allocAddr
    else if s == 3 then memsetAddr
    else 0#64
  by_cases hvalid :
      cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
      tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
      (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes 16 8 buckets))
  · rcases hvalid with ⟨hmaxCap, hmax27, htNe, htMod, htVa, hcanOr⟩
    by_cases hcap0 : cap = 0#64
    · -- Branch 1: `cap = 0#64` (zero allocations, static `empty_ctrl` rodata).
      subst hcap0
      let callees : List (Arm64ExtCallee onExit ctx rawTableWithCapacity16_ccTable .sysv) := []
      have hLinked : Arm64ProgLinked onExit ctx
          (Arm64ExtCallee.progOf 4 0 rawTableWithCapacity16_l2
            (FrameChunksAbLayout rawTableWithCapacity16_hints.frameSize
              rawTableWithCapacity16_hints.chunks))
          (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym)
          (Arm64ExtCallee.stackOf 4 64 callees) .sysv := by
        refine arm64ProgLinked_midFn_ext rtWithCap16_cc0_eq (by simp [callees]) (by simp [callees]) ?_
        intro envCtx hSym _ _ hEnvCalls
        have hLower := rawTableWithCapacity16_lowerSoundWith onExit pl' ctx envCtx 0
          (fun d => Arm64ExtCallee.stackOf 4 64 callees d.sym)
          hcode hven
          (by intro d hd
              simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
                or_false] at hd
              rcases hd with rfl | rfl | rfl <;> simp [Arm64ExtCallee.stackOf, callees])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
              or_false] at hd
            rcases hd with rfl | rfl | rfl <;>
              exact ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], by
                simp [Arm64ExtCallee.symAddrOf, callees, extraSym, pl',
                  noAllocAddr, allocAddr, memsetAddr,
                  RawTableWithCapacity16Targets.symMap,
                  rtSymEmptyCtrl, rtSymNoAllocShim, rtSymAlloc, rtSymMemset]⟩))
          (by
            intro d hd
            simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
              or_false] at hd
            rcases hd with rfl
            rw [hSym]; simp [Arm64ExtCallee.symAddrOf, callees, extraSym, pl', emptyCtrlAddr,
              RawTableWithCapacity16Targets.symMap, rtSymEmptyCtrl])
        rw [rtWithCap16_canonId_eq, pullPlacementTarget_atomAddr_self, rtWithCap16_cc_eq,
          rtWithCap16_frameSize_eq] at hLower
        exact hLower
      have hRes := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 1)
        (abiSpec :=
          { stackNeed := 128 + allocOps.mallocStackNeed
            pre := fun rb =>
              ⌜rb.x8 = tablePtr ∧ rb.x0 = 0#64 ∧ (0#64 : BitVec 64).toNat ≤ maxCap ∧
                (0#64 : BitVec 64).toNat ≤ 7 * 2 ^ 27 ∧
                tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
                ((0#64 : BitVec 64) = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes 16 8 (capacityToBuckets 0)))⌝ ∗
              (if (0#64 : BitVec 64) = 0#64 then EmptyCtrlAt emptyCtrlAddr else emp) ∗
              ptsToUninit tablePtr 32 ∗ allocOps.Pool b
            post := (rawTableWithCapacitySpec 16 entryRep hash allocOps
              emptyCtrlAddr tablePtr 0#64 b maxCap).post })
        hLinked
        (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact rtWithCap16_cc0_eq)
        (by simp [Arm64ExtCallee.stackOf, callees]; omega)
        (fun sretPtr xs =>
          ⌜sretPtr = tablePtr ∧ xs = [0#64]⌝ ∗
          EmptyCtrlAt emptyCtrlAddr ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)
        (fun _ _ =>
          (rawTableWithCapacitySpec 16 entryRep hash allocOps
            emptyCtrlAddr tablePtr 0#64 b maxCap).post default default)
        (fun rb => by
          dsimp only [aapcs64GprVals]
          simp only [↓reduceIte]
          refine pure_sepConj_elim_left fun h => ?_
          exact pure_sepConj_intro_left ⟨h.1, by simp [h.2.1]⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (fun sretPtr xs _ => by
          match xs with
          | [c0] =>
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜sretPtr = tablePtr ∧ [c0] = [0#64]⌝ ∗
                (ctx ∗ EmptyCtrlAt emptyCtrlAddr ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)) ?_
            refine pure_sepConj_elim_left fun ⟨hsret, hc0⟩ => ?_
            injection hc0 with hc0; subst sretPtr; subst hc0
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_left _ (ptsToUninit_split4_u64 tablePtr htVa)))) ?_
            prog_inline; intro ab _
            prog_steps
            have hSym0 :
                (progArch arm64V4Arch .erased
                  (Arm64ExtCallee.progOf 4 0 rawTableWithCapacity16_l2
                    (FrameChunksAbLayout rawTableWithCapacity16_hints.frameSize
                      rawTableWithCapacity16_hints.chunks))
                  (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym)
                  { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
                  (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym) 0 =
                emptyCtrlAddr := by
              change (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym).symAddr 0 =
                emptyCtrlAddr
              simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees, extraSym]
            rw [hSym0]
            dsimp only [matchGprList, rawTableWithCapacitySpec, rawTableWithCapacityAfterPool,
              EmptyCtrlAt]
            simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, capacityToBuckets_zero]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜emptyCtrlAddr ≠ 0#64 ∧ emptyCtrlAddr.toNat % 8 = 0 ∧
                emptyCtrlAddr.toNat + 8 ≤ 2 ^ 64⌝ ∗
              (ptsTo tablePtr .full (Val.encodeLE .w64 (.int .w64 emptyCtrlAddr)) ∗
               ptsTo (tablePtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
               ptsTo (tablePtr + 16#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
               ptsTo (tablePtr + 24#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
               ptsTo emptyCtrlAddr .discarded (List.replicate 8 TAG_EMPTY) ∗
               allocOps.Pool b ∗ ctx)) ?_
            refine pure_sepConj_elim_left fun ⟨heNe, heMod, heVa⟩ => ?_
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _
              { ctrl := emptyCtrlAddr, bucketMask := 0#64, growthLeft := 0#64, items := 0#64 }))
            dsimp only [RawTableAt, RawTableBackingAt, rawTableHdrOwn,
              SwissTableState.replicateEmpty, List.replicate_zero, List.isEmpty_nil, ↓reduceIte,
              bucketToGrowthLeft, ptsToU64, Val.encodeLE]
            refine Entails.trans (by sep_perm : _ ⊢
              ctx ∗
              ((ptsTo tablePtr .full (leBytes64 emptyCtrlAddr) ∗
                ptsTo (tablePtr + 8#64) .full (leBytes64 0#64) ∗
                ptsTo (tablePtr + 16#64) .full (leBytes64 0#64) ∗
                ptsTo (tablePtr + 24#64) .full (leBytes64 0#64)) ∗
               ptsTo emptyCtrlAddr .discarded (List.replicate 8 TAG_EMPTY)) ∗
              allocOps.Pool b) ?_
            refine Entails.trans (sepConj_elim_right _ _) ?_
            refine sepConj_mono_left _ ?_
            refine pure_sepConj_intro_left
              ⟨htNe, htMod, htVa, rfl, rfl, SwissTableState.Inv_empty hash⟩ ?_
            refine sepConj_mono_right _ ?_
            exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, heNe, heMod, heVa⟩ Entails.rfl)
      have hSym4 : (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym).symAddr 4 =
          pl.atomAddr atom.id := by
        simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees]
      rw [hSym4] at hRes; exact hRes
    · -- Branch 2: `cap ≠ 0#64` (allocate & fill control bytes with `TAG_EMPTY = 0xff`).
      have hcapPos : 1 ≤ cap.toNat := by
        have hne : cap.toNat ≠ 0 := fun hz => hcap0 (BitVec.eq_of_toNat_eq hz)
        omega
      have hcan : allocOps.CanAlloc b (tableAllocBytes 16 8 buckets) :=
        hcanOr.resolve_left hcap0
      obtain ⟨k, hk2, hk30, hcapEq, hge4, _, _, _⟩ := hwCapacityToBuckets_spec hcapPos hmax27
      let req := tableAllocBytes 16 8 (2 ^ k)
      have hreqEq : tableAllocBytes 16 8 buckets = req := by simp [buckets, hcapEq, req]
      have hcan' : allocOps.CanAlloc b req := hreqEq ▸ hcan
      have hNoAllocOk : AbiCallOk onExit noAllocAddr ctx rustNoAllocShimSpec .sysv := by
        rw [show noAllocAddr = pl.symAddr allocOps.noAllocSym from hno_alloc_tgt]
        exact AbiCallOk.mono_ctx halloc_ctx allocOps.no_alloc_shim_ok
      have hAllocOk : AbiCallOk onExit allocAddr ctx
          (rawTableAllocSpec allocOps.Pool allocOps.Block allocOps.ValidAlloc
            allocOps.afterAlloc b req allocOps.mallocStackNeed) .sysv := by
        rw [show allocAddr = pl.symAddr allocOps.allocSym from halloc_tgt]
        exact AbiCallOk.mono_ctx halloc_ctx (allocOps.rust_alloc_ok b req hcan')
      let cNoAlloc : Arm64ExtCallee onExit ctx rawTableWithCapacity16_ccTable .sysv :=
        Arm64ExtCallee.ofAbiCallOk 1 1 0 0 noAllocAddr
          (fun _ => emp) (fun _ _ => emp)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          hNoAllocOk rtWithCap16_cc1_eq
      let cAlloc : Arm64ExtCallee onExit ctx rawTableWithCapacity16_ccTable .sysv :=
        Arm64ExtCallee.ofAbiCallOk 2 2 2 1 allocAddr
          (fun args => match args with
            | [sz, al] => ⌜sz = BitVec.ofNat 64 req ∧ al = 8#64⌝ ∗ allocOps.Pool b
            | _ => ⌜False⌝)
          (fun _ rets => match rets with
            | [p] =>
              ⌜allocOps.ValidAlloc p req⌝ ∗ allocOps.Block p req ∗
              ptsToUninit p req ∗ allocOps.Pool (allocOps.afterAlloc b req)
            | _ => ⌜False⌝)
          (fun rb => by dsimp only [aapcs64GprVals, rawTableAllocSpec]; exact Entails.rfl)
          (fun _ rb' => by
            dsimp only [aapcs64GprVals, rawTableAllocSpec]
            refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hp, hv⟩ => ?_
            subst hp; exact pure_sepConj_intro_left hv Entails.rfl)
          hAllocOk rtWithCap16_cc2_eq
      let cMemset : Arm64ExtCallee onExit ctx rawTableWithCapacity16_ccTable .sysv :=
        Arm64ExtCallee.ofAbiCallOk 3 3 3 0 memsetAddr
          (fun args => match args with
            | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
            | _ => ⌜False⌝)
          (fun args _ => match args with
            | [dst, c, n] => ptsTo dst .full (List.replicate n.toNat (c.truncate 8))
            | _ => ⌜False⌝)
          (fun rb => by dsimp only [aapcs64GprVals, memsetUninitSpec]; exact Entails.rfl)
          (fun rb _ => by
            dsimp only [aapcs64GprVals, memsetUninitSpec]
            exact sepConj_elim_left _ _)
          hmemset rtWithCap16_cc3_eq
      let callees : List (Arm64ExtCallee onExit ctx rawTableWithCapacity16_ccTable .sysv) :=
        [cNoAlloc, cAlloc, cMemset]
      have hLinked : Arm64ProgLinked onExit ctx
          (Arm64ExtCallee.progOf 4 0 rawTableWithCapacity16_l2
            (FrameChunksAbLayout rawTableWithCapacity16_hints.frameSize
              rawTableWithCapacity16_hints.chunks))
          (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym)
          (Arm64ExtCallee.stackOf 4 (64 + allocOps.mallocStackNeed) callees) .sysv := by
        refine arm64ProgLinked_midFn_ext rtWithCap16_cc0_eq
          (by simp [callees, cNoAlloc, cAlloc, cMemset, Arm64ExtCallee.ofAbiCallOk])
          (by simp [callees, cNoAlloc, cAlloc, cMemset, Arm64ExtCallee.ofAbiCallOk]) ?_
        intro envCtx hSym _ _ hEnvCalls
        have hLower := rawTableWithCapacity16_lowerSoundWith onExit pl' ctx envCtx
          allocOps.mallocStackNeed
          (fun d => Arm64ExtCallee.stackOf 4 (64 + allocOps.mallocStackNeed) callees d.sym)
          hcode hven
          (by intro d hd
              simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
                or_false] at hd
              rcases hd with rfl | rfl | rfl <;>
                simp [Arm64ExtCallee.stackOf, callees, cNoAlloc, cAlloc, cMemset,
                  Arm64ExtCallee.ofAbiCallOk, rustNoAllocShimSpec, rawTableAllocSpec,
                  memsetUninitSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
              or_false] at hd
            rcases hd with rfl | rfl | rfl <;>
              exact ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], by
                simp [Arm64ExtCallee.symAddrOf, callees, cNoAlloc, cAlloc, cMemset,
                  Arm64ExtCallee.ofAbiCallOk, extraSym, pl',
                  noAllocAddr, allocAddr, memsetAddr,
                  RawTableWithCapacity16Targets.symMap,
                  rtSymEmptyCtrl, rtSymNoAllocShim, rtSymAlloc, rtSymMemset]⟩))
          (by
            intro d hd
            simp only [rawTableWithCapacity16_hints, List.mem_cons, List.not_mem_nil,
              or_false] at hd
            rcases hd with rfl
            rw [hSym]
            simp [Arm64ExtCallee.symAddrOf, callees, cNoAlloc, cAlloc, cMemset,
              Arm64ExtCallee.ofAbiCallOk, extraSym, pl', emptyCtrlAddr,
              RawTableWithCapacity16Targets.symMap, rtSymEmptyCtrl])
        rw [rtWithCap16_canonId_eq, pullPlacementTarget_atomAddr_self, rtWithCap16_cc_eq,
          rtWithCap16_frameSize_eq] at hLower
        exact hLower
      have hRes := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 1)
        (abiSpec :=
          { stackNeed := 128 + allocOps.mallocStackNeed
            pre := fun rb =>
              ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
                tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
                (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes 16 8 buckets))⌝ ∗
              (if cap = 0#64 then EmptyCtrlAt emptyCtrlAddr else emp) ∗
              ptsToUninit tablePtr 32 ∗ allocOps.Pool b
            post := (rawTableWithCapacitySpec 16 entryRep hash allocOps
              emptyCtrlAddr tablePtr cap b maxCap).post })
        hLinked
        (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact rtWithCap16_cc0_eq)
        (by simp [Arm64ExtCallee.stackOf, callees, cNoAlloc, cAlloc, cMemset,
              Arm64ExtCallee.ofAbiCallOk])
        (fun sretPtr xs =>
          ⌜sretPtr = tablePtr ∧ xs = [cap]⌝ ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)
        (fun _ _ =>
          (rawTableWithCapacitySpec 16 entryRep hash allocOps
            emptyCtrlAddr tablePtr cap b maxCap).post default default)
        (fun rb => by
          dsimp only [aapcs64GprVals]
          simp only [hcap0, ↓reduceIte, emp_sepConj]
          refine pure_sepConj_elim_left fun h => ?_
          exact pure_sepConj_intro_left ⟨h.1, by simp [h.2.1]⟩ Entails.rfl)
        (fun _ _ => Entails.rfl)
        (fun sretPtr xs _ => by
          match xs with
          | [c0] =>
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜sretPtr = tablePtr ∧ [c0] = [cap]⌝ ∗
                (ctx ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)) ?_
            refine pure_sepConj_elim_left fun ⟨hsret, hc0⟩ => ?_
            injection hc0 with hc0; subst sretPtr; subst hc0
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
              (ptsToUninit_split4_u64 tablePtr htVa))) ?_
            prog_inline; intro ab _
            prog_steps
            have hcbz : (c0 == 0#64) = false := beq_false_of_ne hcap0
            rw [hcbz]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps
            have hPow := pow2_withCap16_arith hk2 hk30
            dsimp only [] at hPow
            obtain ⟨hShl4, hAdd8, hReqBv, hNoOvf, hNotGtMax, hSub1, hGrowthBv, hMaskNotGt, hMaskAdd1⟩ := hPow
            have h2kLe30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
            -- Shared join block 7 (`+009c`): `[tablePtr, BitVec.ofNat 64 (2^k)]`.
            have hBlk7 :
                (ctx ∗
                  (ptsToUninit tablePtr 8 ∗ ptsToUninit (tablePtr + 8#64) 8 ∗
                   ptsToUninit (tablePtr + 16#64) 8 ∗ ptsToUninit (tablePtr + 24#64) 8) ∗
                  allocOps.Pool b) ⊢
                wpBlockTerm
                  (progArch arm64V4Arch .erased
                    (Arm64ExtCallee.progOf 4 0 rawTableWithCapacity16_l2
                      (FrameChunksAbLayout rawTableWithCapacity16_hints.frameSize
                        rawTableWithCapacity16_hints.chunks))
                    (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym)
                    { tlsBase := 0#64 } (fun o _ => onExit o))
                  .erased
                  (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym)
                  { tlsBase := 0#64 } rawTableWithCapacity16_l2 ab
                  (fun rets => matchGprList 0 rets fun _ =>
                    (rawTableWithCapacitySpec 16 entryRep hash allocOps
                      emptyCtrlAddr tablePtr c0 b maxCap).post default default)
                  (fun rets => matchGprList 0 rets fun _ =>
                    (rawTableWithCapacitySpec 16 entryRep hash allocOps
                      emptyCtrlAddr tablePtr c0 b maxCap).post default default)
                  (fun o _ => onExit o) 7
                  [.int .w64 tablePtr, .int .w64 (BitVec.ofNat 64 (2 ^ k))] := by
              prog_steps
              rw [hNoOvf]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hReqBv, hShl4, hAdd8]
              prog_steps
              rw [hNotGtMax]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps
              prog_ext_call! => _
              prog_steps
              prog_ext_call! => allocBase
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun hValid => ?_
              obtain ⟨hBaseNe, _, hBaseLt63⟩ := allocOps.validAlloc_basic allocBase req hValid
              prog_steps
              have hBaseCbz : (allocBase == 0#64) = false := beq_false_of_ne hBaseNe
              rw [hBaseCbz]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps
              have hdvd8 : 8 ∣ 16 * 2 ^ k := ⟨2 * 2 ^ k, by omega⟩
              have hSplit := ptsToUninit_split_tableBacking 16 entryRep allocBase (2 ^ k) hdvd8
              dsimp only [] at hSplit
              let ctrl := allocBase + BitVec.ofNat 64 (16 * 2 ^ k)
              have hreqNat : req = 16 * 2 ^ k + (2 ^ k + 8) := by
                dsimp only [req]; unfold tableAllocBytes GROUP_WIDTH
                rw [tableCtrlOffset_of_dvd (show tableCtrlAlign 8 ∣ 16 * 2 ^ k from hdvd8)]; omega
              have hCtrlToNat : ctrl.toNat = allocBase.toNat + 16 * 2 ^ k := by
                dsimp only [ctrl]
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 16 * 2 ^ k < 2 ^ 64)]
                exact Nat.mod_eq_of_lt (by change allocBase.toNat + 16 * 2 ^ k < 2 ^ 64; omega)
              have hMemsetLen : (BitVec.ofNat 64 (2 ^ k + 8)).toNat = 2 ^ k + 8 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have _hCtrlVa : ctrl.toNat + (BitVec.ofNat 64 (2 ^ k + 8)).toNat ≤ 2 ^ 64 := by
                omega
              rw [← hMemsetLen] at hSplit
              refine Entails.trans (by
                sep_perm : _ ⊢
                  ptsToUninit allocBase req ∗
                  (allocOps.Block allocBase req ∗
                   allocOps.Pool (allocOps.afterAlloc b req) ∗
                   ctx ∗
                   ptsToUninit tablePtr 8 ∗ ptsToUninit (tablePtr + 8#64) 8 ∗
                   ptsToUninit (tablePtr + 16#64) 8 ∗ ptsToUninit (tablePtr + 24#64) 8)) ?_
              refine Entails.trans (sepConj_mono_left _ hSplit) ?_
              prog_ext_call! => _
              prog_steps
              rw [hGrowthBv, hSub1, hMemsetLen]
              dsimp only [matchGprList, rawTableWithCapacitySpec, rawTableWithCapacityAfterPool]
              simp only [hcap0, ↓reduceIte, hcapEq]
              have hCtrlBytes := ptsTo_ctrl_from_memset (K := K) (V := V) hash ctrl hk2
              have hBaseSub : ctrl - BitVec.ofNat 64 (16 * 2 ^ k) = allocBase :=
                BitVec.add_sub_cancel allocBase (BitVec.ofNat 64 (16 * 2 ^ k))
              have hGrowthNat : (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k))).toNat =
                  bucketToGrowthLeft (2 ^ k) := by
                have hlt := bucketToGrowthLeft_lt_pow2 hk2
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _
                { ctrl := ctrl
                  bucketMask := BitVec.ofNat 64 (2 ^ k - 1)
                  growthLeft := BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k))
                  items := 0#64 }))
              have hNonEmpty : (List.replicate (2 ^ k) (BucketEntry.empty : BucketEntry K V)).isEmpty = false := by
                cases hlen : 2 ^ k with
                | zero => omega
                | succ m => rfl
              dsimp only [RawTableAt, RawTableBackingAt, rawTableHdrOwn,
                SwissTableState.replicateEmpty, ptsToU64, Val.encodeLE]
              simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, List.length_replicate,
                hBaseSub]
              refine Entails.trans (by
                sep_perm : _ ⊢
                  ctx ∗
                  ((ptsTo tablePtr .full (leBytes64 ctrl) ∗
                    ptsTo (tablePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
                    ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k)))) ∗
                    ptsTo (tablePtr + 24#64) .full (leBytes64 0#64)) ∗
                   (allocOps.Block allocBase req ∗
                    SwissBucketsBelowAt 16 entryRep ctrl (List.replicate (2 ^ k) .empty) ∗
                    ptsTo ctrl .full (List.replicate (2 ^ k + 8) TAG_EMPTY))) ∗
                  allocOps.Pool (allocOps.afterAlloc b req)) ?_
              refine Entails.trans (sepConj_elim_right _ _) ?_
              refine sepConj_mono_left _ ?_
              refine pure_sepConj_intro_left
                ⟨htNe, htMod, htVa, hGrowthNat, rfl, SwissTableState.Inv_replicateEmpty hash hk2 hk30⟩ ?_
              refine sepConj_mono_right _ ?_
              refine pure_sepConj_intro_left ⟨trivial, hValid, rfl⟩ ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ hCtrlBytes)
            by_cases hlt15 : c0.toNat < 15
            · have hule15 : (15#64).ule c0 = false := by
                simp [BitVec.ule, Nat.not_le.mpr hlt15]
              rw [hule15]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              rw [smallCapBuckets_eq hcapPos hlt15, hcapEq]
              exact hBlk7
            · have hge15 : 15 ≤ c0.toNat := by omega
              have hule15 : (15#64).ule c0 = true := by
                simp [BitVec.ule, hge15]
              rw [hule15]; simp only [↓reduceIte]
              prog_steps
              have hshr61 : c0 >>> 61 = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
                omega
              rw [hshr61]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              prog_steps
              have hMaskEq :
                  (18446744073709551615#64 >>>
                    ((BitVec.ofNat 64
                      (bvClz
                        ((evalBinOp .mulhU .w64 (c0 <<< 3) 2635249153387078803#64 +
                          (c0 <<< 3 - evalBinOp .mulhU .w64 (c0 <<< 3) 2635249153387078803#64) >>> 1) >>> 2 -
                          1#64))).toNat % 64)) =
                  BitVec.ofNat 64 (2 ^ k - 1) := by
                rw [bvClz_eq_clz64, evalBinOp_mulhU_w64_eq]
                have hbv : BitVec.ofNat 64 c0.toNat = c0 := by apply BitVec.eq_of_toNat_eq; simp
                have h := (hwCapacityToBucketsLarge_mask_eq hge15 hmax27).2
                rw [hbv, hcapEq] at h
                exact h
              rw [hMaskEq, hMaskNotGt]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              rw [hMaskAdd1]
              exact hBlk7)
      have hSym4 : (Arm64ExtCallee.envCtxOf 4 (pl.atomAddr atom.id) callees extraSym).symAddr 4 =
          pl.atomAddr atom.id := by
        simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
          cNoAlloc, cAlloc, cMemset, Arm64ExtCallee.ofAbiCallOk]
      rw [hSym4] at hRes; exact hRes
  · -- Precondition pure guard is false: vacuously true.
    refine AbiCallOk.def_iff.mpr fun rb spCap _ _ => ?_
    dsimp only []
    refine Reaches.mono_pre (by
      sep_perm : _ ⊢
        ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
          tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
          (cap = 0#64 ∨ allocOps.CanAlloc b (tableAllocBytes 16 8 buckets))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗
          (if cap = 0#64 then EmptyCtrlAt emptyCtrlAddr else emp) ∗
          ptsToUninit tablePtr 32 ∗ allocOps.Pool b)) ?_
    refine Reaches.pure_left fun h => False.elim (hvalid h.2.2)

/-! ## 3. Public Exports -/

public section

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `rawTableWithCapacity16CanonAtom`
    (`elemSize = 16`, `ctrlAlign = 8`, `sret` in `x8`, `cap` in `x0`), accepting general
    `AtomVeneersLoaded atom pl` and polymorphic over `(K, V, entryRep, hash, allocOps)`. -/
theorem raw_table_with_capacity_16_atom_ok
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (targets : RawTableWithCapacity16Targets) (atom : CodeAtom)
    (hmatch : isRawTableWithCapacity16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableWithCapacitySpec 16 entryRep hash allocOps
        (pl.resolveTarget targets.emptyCtrl 0) tablePtr cap b maxCap) := by
  have hcore := rawTableWithCapacity16_core_ok entryRep hash allocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableWithCapacity16Atom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isRawTableWithCapacity16Atom hmatch))
    halloc_ctx hno_alloc_tgt halloc_tgt hmemset tablePtr cap b maxCap
  refine hcore.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [rawTableWithCapacitySpec]
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    by_cases h0 : cap = 0#64
    · simp only [h0, ↓reduceIte]; exact Entails.rfl
    · simp only [h0, ↓reduceIte]; exact affine_elim _
  · exact Entails.rfl

/-- Veneer-free convenience variant of `raw_table_with_capacity_16_atom_ok` taking per-callsite
    `pl.veneerAt atom.id off = none` hypotheses. -/
theorem raw_table_with_capacity_16_atom_ok_no_veneers
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (targets : RawTableWithCapacity16Targets) (atom : CodeAtom)
    (hmatch : isRawTableWithCapacity16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hB8 : pl.veneerAt atom.id 0x0b8 = none)
    (hC4 : pl.veneerAt atom.id 0x0c4 = none)
    (hF4 : pl.veneerAt atom.id 0x0f4 = none)
    (h100 : pl.veneerAt atom.id 0x100 = none)
    (h114 : pl.veneerAt atom.id 0x114 = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawTableWithCapacitySpec 16 entryRep hash allocOps
        (pl.resolveTarget targets.emptyCtrl 0) tablePtr cap b maxCap) := by
  have hcore := rawTableWithCapacity16_core_ok entryRep hash allocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isRawTableWithCapacity16Atom hmatch))
    (atomVeneersLoaded_of_rawTableWithCapacity16_no_veneers ctx hB8 hC4 hF4 h100 h114)
    halloc_ctx hno_alloc_tgt halloc_tgt hmemset tablePtr cap b maxCap
  refine hcore.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [rawTableWithCapacitySpec]
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    by_cases h0 : cap = 0#64
    · simp only [h0, ↓reduceIte]; exact Entails.rfl
    · simp only [h0, ↓reduceIte]; exact affine_elim _
  · exact Entails.rfl

/-- V2 `FnSpecAt` counterpart of `raw_table_with_capacity_16_atom_ok` against
    `rawTableWithCapacityCallSpec`. -/
theorem raw_table_with_capacity_16_fnSpecAt
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (targets : RawTableWithCapacity16Targets) (atom : CodeAtom)
    (hmatch : isRawTableWithCapacity16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rawTableWithCapacityCallSpec 16 entryRep hash allocOps
        (pl.resolveTarget targets.emptyCtrl 0) tablePtr cap b maxCap) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (raw_table_with_capacity_16_atom_ok entryRep hash allocOps targets atom hmatch hcode hven
      halloc_ctx hno_alloc_tgt halloc_tgt hmemset tablePtr cap b maxCap)

/-- High-level `SwissTableAt` lift for positive capacities (`0 < cap.toNat`): returns a live
    `rawTableHdrOwn` paired with `SwissTableAt` (via `rawTableBackingAt_to_swissTableAt`) and
    requires no `EmptyCtrlAt` in the precondition. -/
theorem raw_table_with_capacity_16_swiss_ok
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (entryRep : BitVec 64 → K → V → SepProp) (hash : K → BitVec 64)
    (allocOps : RawTableAllocOnlyOps B onExit pl)
    (targets : RawTableWithCapacity16Targets) (atom : CodeAtom)
    (hmatch : isRawTableWithCapacity16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemset : AbiCallOk onExit (pl.resolveTarget targets.memset 0) ctx memsetUninitSpec)
    (tablePtr cap : BitVec 64) (b : B) (maxCap : Nat := 7 * 2 ^ 27)
    (hcap_pos : 0 < cap.toNat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 128 + allocOps.mallocStackNeed
        pre := fun rb =>
          let buckets := capacityToBuckets cap.toNat
          ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
            tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
            allocOps.CanAlloc b (tableAllocBytes 16 8 buckets)⌝ ∗
          ptsToUninit tablePtr 32 ∗ allocOps.Pool b
        post := fun _ _ =>
          let buckets := capacityToBuckets cap.toNat
          let st : SwissTableState K V := SwissTableState.replicateEmpty buckets
          (∃ₛ h : RawTableHdr,
            ⌜tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
              h.growthLeft.toNat = st.growthLeft ∧ h.items.toNat = 0 ∧ st.Inv hash⌝ ∗
            rawTableHdrOwn tablePtr .full h ∗
            SwissTableAt allocOps.Block 16 8 hash entryRep h.ctrl st) ∗
          allocOps.Pool (allocOps.afterAlloc b (tableAllocBytes 16 8 buckets)) } := by
  have hcapNe : cap ≠ 0#64 := fun h0 => by rw [h0] at hcap_pos; simp at hcap_pos
  by_cases hcap27 : cap.toNat ≤ 7 * 2 ^ 27
  · obtain ⟨k, hk2, hk30, hcapEq, _, _⟩ := capacityToBuckets_spec hcap_pos hcap27
    have hcore := rawTableWithCapacity16_core_ok entryRep hash allocOps targets atom
      (Entails.trans hcode (codeAtomLoaded_of_isRawTableWithCapacity16Atom hmatch))
      (Entails.trans hven (atomVeneersLoaded_of_isRawTableWithCapacity16Atom hmatch))
      halloc_ctx hno_alloc_tgt halloc_tgt hmemset tablePtr cap b maxCap
    refine hcore.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only []
      simp only [hcapNe, ↓reduceIte, emp_sepConj]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, Or.inr h8⟩ Entails.rfl
    · dsimp only [rawTableWithCapacitySpec, rawTableWithCapacityAfterPool]
      simp only [hcapNe, ↓reduceIte]
      refine sepConj_mono_left _ ?_
      unfold RawTableAt
      refine sepExists_elim fun h => ?_
      refine Entails.trans ?_ (sepExists_intro _ h)
      refine pure_sepConj_elim_left fun ⟨ht1, ht2, ht3, hgl, hit, hinv⟩ => ?_
      have hne : (SwissTableState.replicateEmpty (capacityToBuckets cap.toNat) :
          SwissTableState K V).entries ≠ [] := by
        rw [hcapEq]; simp [SwissTableState.replicateEmpty]
      have hdvd : 8 ∣ 16 * (SwissTableState.replicateEmpty (capacityToBuckets cap.toNat) :
          SwissTableState K V).buckets :=
        ⟨2 * (SwissTableState.replicateEmpty (capacityToBuckets cap.toNat) :
          SwissTableState K V).buckets, by omega⟩
      have hit0 : h.items.toNat = 0 := by simpa [SwissTableState.replicateEmpty] using hit
      refine pure_sepConj_intro_left ⟨ht1, ht2, ht3, hgl, hit0, hinv⟩ ?_
      exact sepConj_mono_right _
        (rawTableBackingAt_to_swissTableAt 16 entryRep hash allocOps.ValidAlloc allocOps.Block h
          (SwissTableState.replicateEmpty (capacityToBuckets cap.toNat))
          allocOps.validAlloc_basic hinv hne (by omega) hdvd)
  · refine AbiCallOk.def_iff.mpr fun rb spCap _ _ => ?_
    dsimp only []
    refine Reaches.mono_pre (by
      sep_perm : _ ⊢
        ⌜rb.x8 = tablePtr ∧ rb.x0 = cap ∧ cap.toNat ≤ maxCap ∧ cap.toNat ≤ 7 * 2 ^ 27 ∧
          tablePtr ≠ 0#64 ∧ tablePtr.toNat % 8 = 0 ∧ tablePtr.toNat + 32 ≤ 2 ^ 64 ∧
          allocOps.CanAlloc b (tableAllocBytes 16 8 (capacityToBuckets cap.toNat))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spCap ∗ ptsToUninit tablePtr 32 ∗ allocOps.Pool b)) ?_
    exact Reaches.pure_left fun h => False.elim (hcap27 h.2.2.2.1)

end

end VerifiedLibraries.RustStd.Collections
