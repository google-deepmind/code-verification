/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotMmap
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotCertEnv

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive
import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

/-!
# Root-`mmap` V5 WP Proofs for x86-64 `alloc_slot` (`AllocSlotRootMmapWp`)

Proves the root-`mmap` group-allocation path (`B45..B49`, `B53..B82` -> `as_b45_wp`, `as_b46_wp`)
of `alloc_slot` in parallel with `AllocSlotTryAvailWp` and `AllocSlotNestedWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSlow
open VerifiedLibraries.MallocngX86.NontrivialFree
open VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert
open scoped X86.SepNotation

/-- Root-`mmap` physical-memory cap for size class `sc` and request `req`, matching
    `Pure.allocSlotPhysNeed sc req` with `16 KiB` reserved for `__malloc_alloc_meta`. -/
public abbrev allocSlotRootMmapCap := allocSlotRootMmapCapPub

public theorem allocSlotRootMmapCap_add_16384_le (sc req : Nat) :
    16384 + allocSlotRootMmapCap sc req ≤ Pure.allocSlotPhysNeed sc req := by
  unfold allocSlotRootMmapCap allocSlotRootMmapCapPub Pure.allocSlotPhysNeed
  have hAlignEq : ∀ n, AsmCore.pageAlignUp n = AsmCore.Process.pageAlignUp n := fun n => by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE AsmCore.Process.pageAlignUp AsmCore.Obj.pageSize
    rfl
  split
  · omega
  · rw [hAlignEq]; simp only [Nat.min_def]; split <;> split <;> omega

public theorem rootMmap_pgLen_le_cap {sc req cnt0 pgLen : Nat}
    (hsc : sc < 48) (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt32 : cnt0 ≤ 32) (hPg1M : pgLen ≤ 1048576)
    (hPgChoice : pgLen = AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) ∨
                 pgLen = AsmCore.pageAlignUp (req + 20)) :
    pgLen ≤ allocSlotRootMmapCap sc req := by
  have hMono : ∀ a b, a ≤ b → AsmCore.pageAlignUp a ≤ AsmCore.pageAlignUp b := fun a b hab => by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  unfold allocSlotRootMmapCap allocSlotRootMmapCapPub
  split
  · rename_i h24
    rcases hPgChoice with rfl | rfl
    · have hfin : ∀ s : Fin 25, 32 * Pure.sizeClassStride s.val + 16 ≤ 77824 := by decide
      have hMul : cnt0 * Pure.sizeClassStride sc ≤ 32 * Pure.sizeClassStride sc :=
        Nat.mul_le_mul_right _ hCnt32
      have hScBnd : 32 * Pure.sizeClassStride sc + 16 ≤ 77824 := hfin ⟨sc, by omega⟩
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    · have hfin : ∀ s : Fin 25, Pure.sizeClassStride s.val ≤ 2432 := by decide
      have hScBnd : Pure.sizeClassStride sc ≤ 2432 := hfin ⟨sc, by omega⟩
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  · refine Nat.le_min.mpr ⟨hPg1M, ?_⟩
    rcases hPgChoice with rfl | rfl
    · exact hMono _ _ (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCnt32) 16) (Nat.le_max_right _ _))
    · exact hMono _ _ (Nat.le_max_left _ _)


/-! ## 4. Root-`mmap` Path (`B45..B49`, `B53..B82`) -/

/-- `B81 -> B82 -> B83 -> B85 -> B87 -> B116 -> B36`: allocate a fresh root-`mmap` group of
    `pgLen = mapPages * 4096` bytes via `__mmap`, initialize `m` & `g`, and return slot 0. -/
private theorem as_b81_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cntF pgLen : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags : BitVec 64} {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (_hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hFinal :
      1 ≤ cntF ∧ cntF ≤ 32 ∧
      pgLen % 4096 = 0 ∧ 4096 ≤ pgLen ∧ pgLen ≤ 1048576 ∧
      (16 + cntF * Pure.sizeClassStride sc ≤ pgLen ∧ cntF * Pure.sizeClassStride sc ≤ 0xfffff ∨
       cntF = 1 ∧ 28 ≤ sc ∧ pgLen - 16 < Pure.sizeClassStride sc ∧ req + 4 ≤ pgLen - 16) ∧
      (cntF = 1 → 28 ≤ sc ∨ sc = 27 ∧ pgLen = 4096))
    (hPhysAvail1 : pgLen ≤ phys1) (hSlotsAvail1 : 2 ≤ slots1)
    (hBudPost : ∀ (st1u : Pure.MallocngState) (groupAddr : BitVec 64) (activeIdx : Nat),
      st1u.groups = st1.groups →
      st1u.metaAreas = st1.metaAreas →
      st1u.freeMetaRing = st1.freeMetaRing →
      st1u.availMetaCount = st1.availMetaCount →
      st1u.activeRings = st1.activeRings →
      st1u.nextGroupId = st1.nextGroupId →
      st1u.usageByClass = st1.usageByClass.set sc
        (st1.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cntF) →
      activeIdx ≤ cntF - 1 →
      let newG := Pure.mkRootMmapGroup st1u m groupAddr sc (cntF - 1) activeIdx (pgLen / 4096) none
      AllocSlotModePost mode sc req physAvail slotsAvail (phys1 - pgLen) (slots1 - 2)
        st1u.groups.length st0 (Pure.insertRootMmapGroupState st1u sc newG))
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 81
        [.int .w64 (BitVec.ofNat 64 cntF), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 pgLen),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  obtain ⟨hCnt1, hCnt32, hPgMod, hPgLo, hPgHi, hGeom, hLast0Sc⟩ := hFinal
  let mapPages := pgLen / 4096
  have hPgEq : pgLen = mapPages * 4096 := by omega
  have hMpPos : 0 < mapPages := by omega
  have hMp20 : mapPages < 2 ^ 20 := by omega
  have hLast : cntF - 1 < 32 := by omega
  have hCntSub1 : (cntF - 1) + 1 = cntF := by omega
  have hPgAlign : AsmCore.pageAlignUp pgLen = pgLen := by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  have hSlabSplit : SlabPool x86VmResources vg phys1 slots1 =
      (x86VmResources.physMem pgLen ∗ x86VmResources.vaSlotsAt vg 2 ∗
       SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2)) := by
    unfold SlabPool VaSlots
    have hP : phys1 = pgLen + (phys1 - pgLen) := by omega
    have hS : slots1 = 2 + (slots1 - 2) := by omega
    conv => lhs; rw [hP, hS]
    have hStep : ∀ physExtra slotsExtra,
        (x86VmResources.physMem (pgLen + (phys1 - pgLen) + physExtra) ∗
         x86VmResources.vaSlotsAt vg (2 + (slots1 - 2) + slotsExtra)) =
        (x86VmResources.physMem pgLen ∗ x86VmResources.vaSlotsAt vg 2 ∗
         (x86VmResources.physMem (phys1 - pgLen + physExtra) ∗
          x86VmResources.vaSlotsAt vg (slots1 - 2 + slotsExtra))) := fun pe se => by
      rw [Nat.add_assoc pgLen, Nat.add_assoc 2, x86VmResources.physMem_add, x86VmResources.vaSlotsAt_add]
      sep_perm
    simp only [hStep, ← X86.sepExists_sepConj_right]
  -- `B81`: store `pgLen` to `ab 0`, call `__mmap`, load `pgLen` back -> `B82`
  alloc_slot_enter
  repeat wp_erased_pure
  refine as_wpOps_bupd_store (X86.bupd_frame_r _ _ |> X86.Entails.trans (X86.sepConj_mono_left _ hA0)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (hMmap pgLen (by omega) (by omega))
    (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗ A1 ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
          FreeMetaRingSep st1.freeMetaRing ∗
          sepList MetaSlot st1.groups ∗
          sepList (GroupAt x86VmResources vg) st1.groups ∗
          X86.brkOwn st1.brkStart st1.brkCur ∗
          SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
          AllocatorExtraInv phys1 st1 ∗
          X86.ptsToU64 m .full 0#64 ∗
          X86.ptsToU64 (m + 8#64) .full 0#64 ∗
          X86.ptsToUninit (m + 16#64) 16 ∗
          X86.ptsToU64 (m + 32#64) .full oldFlags)
    (by
      have hPgToNat : (BitVec.ofNat 64 pgLen).toNat = pgLen := by
        simp [Nat.mod_eq_of_lt (by omega : pgLen < 2 ^ 64)]
      simp only [mmapAnonRwZeroVmaFnSpecAt, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hPure :
          (BitVec.ofNat 64 pgLen).toNat = pgLen ∧ 0 < pgLen ∧
          pgLen ≤ vg.maxVmaBytes ∧
          BitVec.truncate 32 3#64 = BitVec.truncate 32 AsmCore.MMAP_PROT_RW ∧
          (BitVec.truncate 32 34#64 = BitVec.truncate 32 AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
           BitVec.truncate 32 34#64 = BitVec.truncate 32 AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) ∧
          True := ⟨hPgToNat, by omega, by omega, rfl, Or.inl rfl, trivial⟩
      change (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗ _) ⊢ (X86.sepConj _ _)
      rw [hSlabSplit, hPgAlign]
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hPure X86.Entails.rfl) ?_
      dsimp only [x86VmResources]
      sep_perm)
    fun rets => ?_
  dsimp only [mmapAnonRwZeroVmaFnSpecAt]
  rw [hPgAlign]
  change ((∃ₛ grpAddr : BitVec 64, _) ∗ _) ⊢ _
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun grpAddr => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜rets = [.int .w64 grpAddr] ∧
          AsmCore.MMAP_MIN_ADDR ≤ grpAddr.toNat ∧ grpAddr.toNat % AsmCore.PAGE_SIZE = 0 ∧
          grpAddr.toNat + pgLen ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hRets, hGrpMin', hGrpPg', hGrpVa⟩ => ?_
  have hGrpMin : 4096 ≤ grpAddr.toNat := by unfold AsmCore.MMAP_MIN_ADDR at hGrpMin'; omega
  have hGrpPg : grpAddr.toNat % 4096 = 0 := hGrpPg'
  subst hRets
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0) (dq := .full) (bs := AsmCore.leBytes64 (BitVec.ofNat 64 pgLen))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  wp_erased_term
  have hGrpNeNeg1 : (grpAddr == 0xffffffffffffffff#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq
    have h1 := congrArg BitVec.toNat hEq
    have hLim : X86_USER_VA_LIMIT.toNat < (0xffffffffffffffff#64 : BitVec 64).toNat := by decide
    omega
  simp only [hGrpNeNeg1, Bool.false_eq_true, ↓reduceIte]
  -- `B82`: load `oldFlags`, assert `stride ≠ 0`, `undef` quotient `q`, store flags upper bits,
  -- atomic add `ctx.mmap_counter`, clamp `activeIdx`, enter `B83`!
  have hStridePos : 0 < Pure.sizeClassStride sc := by
    have hfin : ∀ s : Fin 48, 0 < Pure.sizeClassStride s.val := by decide
    exact hfin ⟨sc, hsc⟩
  have hStrideLt64 : Pure.sizeClassStride sc < 2 ^ 64 := by
    have hfin : ∀ s : Fin 48, Pure.sizeClassStride s.val < 2 ^ 64 := by decide
    exact hfin ⟨sc, hsc⟩
  alloc_slot_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := m + 32#64) (dq := .full) (bs := AsmCore.leBytes64 oldFlags)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  have hStrideNe0 : (BitVec.ofNat 64 (Pure.sizeClassStride sc) != 0#64) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h0; have := congrArg BitVec.toNat h0
    simp [Nat.mod_eq_of_lt hStrideLt64] at this; omega
  have hZeroUltStride : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (Pure.sizeClassStride sc)) = true := by
    rw [BitVec.ult_eq_decide]; simp [Nat.mod_eq_of_lt hStrideLt64]; omega
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp [envGet, List.getD, Option.getD_some, hStrideNe0]) ?_
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp [envGet, List.getD, Option.getD_some, hZeroUltStride]) ?_
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun qVal hTy => ?_
  cases qVal with
  | int wq q =>
    cases wq with
    | w64 =>
      repeat wp_erased_pure
      -- Build `newG` and absorb `mmap_zero_to_rootGroup_parts` `|==>` right at `.store .w64` `[m + 32]`!
      let q32 : BitVec 32 := q.truncate 32 - 1#32
      let actBv : BitVec 32 :=
        let c1 := if (BitVec.ofNat 32 cntF).sle q32 then BitVec.ofNat 32 (cntF - 1) else q32
        if c1.slt 0#32 then 0#32 else c1
      let activeIdx : Nat := actBv.toNat
      have hActLe : activeIdx ≤ cntF - 1 := by
        dsimp only [activeIdx, actBv]
        by_cases h1 : (BitVec.ofNat 32 cntF).sle q32 = true
        · simp only [h1, ↓reduceIte]
          have hGe0 : (BitVec.ofNat 32 (cntF - 1)).slt 0#32 = false := by
            have hfin : ∀ c : Fin 32, (BitVec.ofNat 32 c.val).slt 0#32 = false := by decide
            exact hfin ⟨cntF - 1, by omega⟩
          simp only [hGe0, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
          omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : q32.slt 0#32 = true
          · simp only [h2, ↓reduceIte]; simp
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            have hLt : q32.toInt < (BitVec.ofNat 32 cntF).toInt := by
              rw [BitVec.sle_eq_decide] at h1; simp at h1; omega
            have hNonneg : 0 ≤ q32.toInt := by
              rw [BitVec.slt_eq_decide] at h2; simp at h2; omega
            have hCntInt : (BitVec.ofNat 32 cntF).toInt = (cntF : Int) :=
              bv32_toInt_ofNat (by omega)
            have hQInt : q32.toInt = (q32.toNat : Int) := by
              have hQLt := q32.isLt
              rw [BitVec.toInt_eq_toNat_cond] at hNonneg ⊢
              split at hNonneg <;> simp_all <;> omega
            omega
      let newG := Pure.mkRootMmapGroup st1 m grpAddr sc (cntF - 1) activeIdx mapPages none
      have hNewStridePos : 4 ≤ newG.stride := by
        dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]
        unfold Pure.groupStride
        by_cases h0 : cntF - 1 = 0
        · simp only [h0, beq_self_eq_true, hMpPos, decide_true, Bool.and_self, ↓reduceIte, hsc]
          omega
        · simp only [beq_false_of_ne h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsc]
          have hfin : ∀ s : Fin 48, 4 ≤ Pure.sizeClassStride s.val := by decide
          exact hfin ⟨sc, hsc⟩
      have hNewFit : 16 + ((cntF - 1) + 1) * newG.stride ≤ mapPages * 4096 := by
        dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]
        rw [hCntSub1, ← hPgEq]
        rcases hGeom with ⟨hF, _⟩ | ⟨hC1, _, hTr, _⟩
        · by_cases h0 : cntF - 1 = 0
          · have hc1 : cntF = 1 := by omega
            unfold Pure.groupStride
            simp only [hsc, hMpPos, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte, hc1, Nat.one_mul]
            omega
          · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact hF
        · have h0 : cntF - 1 = 0 := by omega
          unfold Pure.groupStride
          simp only [hsc, hMpPos, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte, hC1, Nat.one_mul]
          omega
      have hMmapSplit := mmap_zero_to_rootGroup_parts (vg := vg) newG hMpPos hLast hNewStridePos
        hNewFit (by dsimp only [newG, Pure.mkRootMmapGroup]; rw [← hPgEq]; omega) rfl
      have hUninitGrp0 : X86.ptsToU64 grpAddr .full 0#64 ⊢ |==> X86.ptsToUninit grpAddr 8 := by
        simpa [X86.ptsToU64, AsmCore.leBytes64] using X86.ptsTo_to_uninit grpAddr (AsmCore.leBytes64 0#64)
      have hMmapBupd :
          (X86.ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗
           X86.anonRange grpAddr pgLen ∗
           X86.mappedPageRange (grpAddr.toNat / AsmCore.PAGE_SIZE) (pgLen / AsmCore.PAGE_SIZE) ∗
           X86.vmaTokenAt vg grpAddr pgLen) ⊢
          |==> (X86.ptsToUninit grpAddr 8 ∗
                X86.ptsToU8 (newG.groupAddr + 8#64) .full 0#8 ∗
                (X86.ptsToUninit (newG.groupAddr + 9#64) 3 ∗
                 sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt newG p.2 p.1) newG.slots.zipIdx ∗
                 (if 0 < newG.mapPages then
                   X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                   X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                     (newG.physBytes - (13 + (newG.lastIdx + 1) * newG.stride)) ∗
                   x86VmResources.anonRange newG.groupAddr newG.physBytes ∗
                   x86VmResources.vmaTokenAt vg newG.groupAddr newG.physBytes
                  else if 12 + (newG.lastIdx + 1) * newG.stride < newG.nestedBytes then
                   X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                   X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                     (newG.nestedBytes - (13 + (newG.lastIdx + 1) * newG.stride))
                  else X86.emp))) := by
        rw [hPgEq]
        refine X86.Entails.trans hMmapSplit (X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _))
        simp only [show 0 < newG.mapPages from hMpPos, ↓reduceIte]
        change (X86.ptsToU64 grpAddr .full 0#64 ∗ _) ⊢ |==> (X86.ptsToUninit grpAddr 8 ∗ _)
        exact X86.Entails.trans (X86.sepConj_mono_left _ hUninitGrp0) (X86.bupd_frame_r _ _)
      have hUpdB82 :
          (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗
           X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗
           A1 ∗
           X86.ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗
           X86.anonRange grpAddr pgLen ∗
           X86.mappedPageRange (grpAddr.toNat / AsmCore.PAGE_SIZE) (pgLen / AsmCore.PAGE_SIZE) ∗
           X86.vmaTokenAt vg grpAddr pgLen ∗
           AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
           sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
           FreeMetaRingSep st1.freeMetaRing ∗
           sepList MetaSlot st1.groups ∗
           sepList (GroupAt x86VmResources vg) st1.groups ∗
           X86.brkOwn st1.brkStart st1.brkCur ∗
           SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
           AllocatorExtraInv phys1 st1 ∗
           X86.ptsToU64 m .full 0#64 ∗
           X86.ptsToU64 (m + 8#64) .full 0#64 ∗
           X86.ptsToUninit (m + 16#64) 16) ⊢
          |==> ((X86.ptsToUninit grpAddr 8 ∗
                 X86.ptsToU8 (newG.groupAddr + 8#64) .full 0#8 ∗
                 (X86.ptsToUninit (newG.groupAddr + 9#64) 3 ∗
                  sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt newG p.2 p.1) newG.slots.zipIdx ∗
                  (if 0 < newG.mapPages then
                    X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                    X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                      (newG.physBytes - (13 + (newG.lastIdx + 1) * newG.stride)) ∗
                    x86VmResources.anonRange newG.groupAddr newG.physBytes ∗
                    x86VmResources.vmaTokenAt vg newG.groupAddr newG.physBytes
                   else if 12 + (newG.lastIdx + 1) * newG.stride < newG.nestedBytes then
                    X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                    X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                      (newG.nestedBytes - (13 + (newG.lastIdx + 1) * newG.stride))
                   else X86.emp))) ∗
                (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗
                 X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗
                 A1 ∗
                 AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
                 sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
                 FreeMetaRingSep st1.freeMetaRing ∗
                 sepList MetaSlot st1.groups ∗
                 sepList (GroupAt x86VmResources vg) st1.groups ∗
                 X86.brkOwn st1.brkStart st1.brkCur ∗
                 SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
                 AllocatorExtraInv phys1 st1 ∗
                 X86.ptsToU64 m .full 0#64 ∗
                 X86.ptsToU64 (m + 8#64) .full 0#64 ∗
                 X86.ptsToUninit (m + 16#64) 16)) := by
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗
                X86.anonRange grpAddr pgLen ∗
           X86.mappedPageRange (grpAddr.toNat / AsmCore.PAGE_SIZE) (pgLen / AsmCore.PAGE_SIZE) ∗
                X86.vmaTokenAt vg grpAddr pgLen) ∗
               (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗
                X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗
                A1 ∗
                AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
                sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
                FreeMetaRingSep st1.freeMetaRing ∗
                sepList MetaSlot st1.groups ∗
                sepList (GroupAt x86VmResources vg) st1.groups ∗
                X86.brkOwn st1.brkStart st1.brkCur ∗
                SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
                AllocatorExtraInv phys1 st1 ∗
                X86.ptsToU64 m .full 0#64 ∗
                X86.ptsToU64 (m + 8#64) .full 0#64 ∗
                X86.ptsToUninit (m + 16#64) 16))) ?_
        exact X86.Entails.trans (X86.sepConj_mono_left _ hMmapBupd) (X86.bupd_frame_r _ _)
      refine X86.Entails.trans (by
        change (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗ _) ⊢ _; sep_perm :
        _ ⊢ (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗
             X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 pgLen)) ∗
             A1 ∗
             X86.ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗
             X86.anonRange grpAddr pgLen ∗
           X86.mappedPageRange (grpAddr.toNat / AsmCore.PAGE_SIZE) (pgLen / AsmCore.PAGE_SIZE) ∗
             X86.vmaTokenAt vg grpAddr pgLen ∗
             AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
             sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
             FreeMetaRingSep st1.freeMetaRing ∗
             sepList MetaSlot st1.groups ∗
             sepList (GroupAt x86VmResources vg) st1.groups ∗
             X86.brkOwn st1.brkStart st1.brkCur ∗
             SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
             AllocatorExtraInv phys1 st1 ∗
             X86.ptsToU64 m .full 0#64 ∗
             X86.ptsToU64 (m + 8#64) .full 0#64 ∗
             X86.ptsToUninit (m + 16#64) 16)) ?_
      refine as_wpOps_bupd_store hUpdB82 ?_
      -- Store `flagsIn` into `m + 32`
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
        (a := m + 32#64)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w64]
      repeat wp_erased_pure
      -- `RMW.add.w32` on `ctx.mmap_counter` (`ctx + 12`)
      obtain ⟨Fmc, hMcOld, hMcNew⟩ := allocCtx_focus_mmapCounter (pl.atomAddr malloc_contextAtomId) st1
      refine X86.Entails.trans (by rw [hMcOld]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
               (AsmCore.leBytes32 (BitVec.ofNat 32 st1.mmapCounter)) ∗ _)) ?_
      refine as_rmw_add32 (a := pl.atomAddr malloc_contextAtomId + 12#64)
        (oldV := BitVec.ofNat 32 st1.mmapCounter) (deltaV := 1#32)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym10])
        (by simp [envGet, List.getD, Option.getD_some]) ?_
      repeat wp_erased_pure
      wp_erased_term
      -- Update `st1` with `mmapCounter := st1.mmapCounter + 1`, then open `usage_by_class[sc]` and `active[sc]`
      let mcNext := (st1.mmapCounter + 1) % 2 ^ 32
      let st1m : Pure.MallocngState := { st1 with mmapCounter := mcNext }
      have hMcAdd : BitVec.ofNat 32 st1.mmapCounter + 1#32 = BitVec.ofNat 32 mcNext := by
        apply BitVec.eq_of_toNat_eq; simp [mcNext]
      rw [hMcAdd]
      have hCtxMc : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
          (AsmCore.leBytes32 (BitVec.ofNat 32 mcNext)) ∗ Fmc) =
          AllocCtx (pl.atomAddr malloc_contextAtomId) st1m := hMcNew mcNext
      have hInv1m : Pure.MallocngStateInv st1m := by
        have := (updateUsageMmap_preserves hInv1 hVa1 mcNext (Nat.mod_lt _ (by decide)) sc (st1.usageByClass[sc]?.getD 0#64)).1
        have hEqSet : st1.usageByClass.set sc (st1.usageByClass[sc]?.getD 0#64) = st1.usageByClass := by
          have hUL : sc < st1.usageByClass.length := by rw [hInv1.2.2.2.2.1]; exact hsc
          rw [List.getElem?_eq_getElem hUL, Option.getD_some, List.set_getElem_self]
        simpa [st1m, hEqSet] using this
      obtain ⟨Fu, hUOld, hUNew⟩ := allocCtx_focus_usage (pl.atomAddr malloc_contextAtomId) st1m hInv1m hsc
      let oldUsage := st1m.usageByClass.getD sc 0#64
      let st1u : Pure.MallocngState :=
        { st1m with usageByClass := st1m.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cntF) }
      obtain ⟨hInv1u, hVa1u, hHead1u⟩ :=
        updateUsageMmap_preserves hInv1 hVa1 mcNext (Nat.mod_lt _ (by decide)) sc (oldUsage + BitVec.ofNat 64 cntF)
      have hSt1uEq : st1u = { st1 with mmapCounter := mcNext, usageByClass := st1.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cntF) } := rfl
      rw [← hSt1uEq] at hInv1u hVa1u hHead1u
      have hHead1u0 : activeRingHead st1u sc = 0#64 :=
        (hHead1u sc).trans ((activeRingHead_eq_zero_iff hInv1 hsc).mpr hRing1)
      obtain ⟨Fa, hActOld, hActNew⟩ :=
        allocCtx_insertRootMmap_active (ctxAddr := pl.atomAddr malloc_contextAtomId) hInv1u hsc newG rfl
      -- Simplify `B82` branch args to match `as_b83_wp`!
      have hTrCnt : BitVec.truncate 32 (BitVec.ofNat 64 cntF) = BitVec.ofNat 32 cntF := by
        apply BitVec.eq_of_toNat_eq; simp
      have hCntSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cntF)) =
          BitVec.ofNat 64 ((cntF - 1) + 1) := by
        rw [hCntSub1, hTrCnt]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        by_cases h32 : i < 32
        · simp [h32]
        · have h31 : (cntF).testBit 31 = false :=
            Nat.testBit_lt_two_pow (by omega : cntF < 2 ^ 31)
          have hi0 : (cntF).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : cntF < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [h32, BitVec.msb_eq_getLsbD_last, BitVec.getElem_eq_testBit_toNat,
            Nat.mod_eq_of_lt (by omega : cntF < 2 ^ 32), h31, hi0]
      have hLast64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cntF + 0xffffffffffffffff#64)) =
          BitVec.ofNat 64 (cntF - 1) := by
        have hfin : ∀ c : Fin 33, 1 ≤ c.val →
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val + 0xffffffffffffffff#64)) =
              BitVec.ofNat 64 (c.val - 1) := by decide
        exact hfin ⟨cntF, by omega⟩ hCnt1
      have hAct64 : BitVec.zeroExtend 64
          (if (if (BitVec.truncate 32 (BitVec.ofNat 64 cntF)).sle (BitVec.truncate 32 q - 1#32)
               then BitVec.truncate 32 (BitVec.ofNat 64 cntF + 0xffffffffffffffff#64)
               else BitVec.truncate 32 q - 1#32).slt 0#32
           then 0#32
           else if (BitVec.truncate 32 (BitVec.ofNat 64 cntF)).sle (BitVec.truncate 32 q - 1#32)
                then BitVec.truncate 32 (BitVec.ofNat 64 cntF + 0xffffffffffffffff#64)
                else BitVec.truncate 32 q - 1#32) =
          BitVec.ofNat 64 activeIdx := by
        have hL32 : BitVec.truncate 32 (BitVec.ofNat 64 cntF + 0xffffffffffffffff#64) =
            BitVec.ofNat 32 (cntF - 1) := by
          have := congrArg (BitVec.truncate 32) hLast64
          simpa [BitVec.truncate] using this
        rw [hTrCnt, hL32]
        apply BitVec.eq_of_toNat_eq
        simp [activeIdx, actBv, q32]
      rw [hCntSext, hLast64, hAct64]
      rw [show BitVec.ofNat 64 cntF = BitVec.ofNat 64 ((cntF - 1) + 1) by rw [hCntSub1]]
      -- Focus `ctx.usage_by_class[sc]` and `ctx.active[sc]` simultaneously from `AllocCtx st1m`:
      have hCtxSplit2 :
          ∃ Fua : X86.SepProp,
            AllocCtx (pl.atomAddr malloc_contextAtomId) st1m =
              (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
                  (AsmCore.leBytes64 oldUsage) ∗
               X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                  (AsmCore.leBytes64 0#64) ∗ Fua) ∧
            (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
                (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 cntF)) ∗
             X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                (AsmCore.leBytes64 m) ∗ Fua) =
              AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertRootMmapGroupState st1u sc newG) := by
        obtain ⟨hHeadSc, hHeadNe⟩ := activeRingHead_insertRootMmap hInv1u hsc newG rfl
        have hULen : st1m.usageByClass.length = 48 := hInv1m.2.2.2.2.1
        have hscU : sc < st1m.usageByClass.length := by omega
        obtain ⟨Fu', hUOld', hUNew'⟩ := u64ArrayAt_focus_update
          (pl.atomAddr malloc_contextAtomId + 464#64) st1m.usageByClass hscU
        have hGetEq : st1m.usageByClass[sc]'hscU = oldUsage := by
          dsimp only [oldUsage]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hscU, Option.getD_some]
        rw [hGetEq] at hUOld'
        obtain ⟨Fa', hAOld', hANew'⟩ := u64ArrayAt_focus_update
          (pl.atomAddr malloc_contextAtomId + 80#64)
          ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st1m)) (by simp [Pure.NUM_SIZE_CLASSES]; exact hsc)
        have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st1m))[sc]'(by simp [Pure.NUM_SIZE_CLASSES]; exact hsc) = 0#64 := by
          simp [List.getElem_map, List.getElem_range]
          exact hHead1u0
        rw [hGetAct] at hAOld'
        have hActSetEq : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st1m)).set sc m =
            (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertRootMmapGroupState st1u sc newG)) := by
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have hk48 : k < 48 := by simpa [Pure.NUM_SIZE_CLASSES] using hk1
          by_cases hks : k = sc
          · subst hks; simp only [List.getElem_set_self, List.getElem_map, List.getElem_range, hHeadSc]; rfl
          · simp [List.getElem_set_ne (Ne.symm hks), List.getElem_map, List.getElem_range, hHeadNe k hks]
            exact hHead1u k
        unfold AllocCtx
        have h464 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS =
            pl.atomAddr malloc_contextAtomId + 464#64 := rfl
        have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
            pl.atomAddr malloc_contextAtomId + 80#64 := rfl
        refine ⟨X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st1m.secret ∗
            X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st1m.initDone) ∗
            X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st1m.mmapCounter) ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st1m) ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st1m.availMeta ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st1m.availMetaCount) ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st1m.availMetaAreas) ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st1m.metaAllocShift) ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st1m.metaAreaHead ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st1m.metaAreaTail ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st1m.availMetaAreaBrk ∗
            Fa' ∗ Fu' ∗
            X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st1m.unmapSeq ∗
            X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st1m.bounces ∗
            X86.ptsToU8 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st1m.seq ∗
            X86.ptsToUninit (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
            X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st1m.ctxBrk, ?_, ?_⟩
        · rw [h80, h464, hAOld', hUOld']; unfold X86.ptsToU64; sep_perm
        · rw [h80, h464]
          change _ = (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
            u64ArrayAt (pl.atomAddr malloc_contextAtomId + 80#64)
              ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertRootMmapGroupState st1u sc newG))) ∗
            u64ArrayAt (pl.atomAddr malloc_contextAtomId + 464#64) (st1m.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cntF)) ∗
            _ ∗ _ ∗ _ ∗ _ ∗ _)
          rw [← hActSetEq, ← hANew' m, ← hUNew' (oldUsage + BitVec.ofNat 64 cntF)]
          dsimp only [Pure.insertRootMmapGroupState, freeMetaHead, st1u, st1m]
          unfold X86.ptsToU64; sep_perm
      obtain ⟨Fua, hUao, hUan⟩ := hCtxSplit2
      have hM16Split : X86.ptsToUninit (m + 16#64) 16 =
          (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 24#64) 4 ∗ X86.ptsToUninit (m + 28#64) 4) := by
        have h1 : X86.ptsToUninit (m + 16#64) (8 + 8) =
            (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 16#64 + 8#64) 8) :=
          X86.ptsToUninit_add (by decide)
        have h2 : X86.ptsToUninit (m + 24#64) (4 + 4) =
            (X86.ptsToUninit (m + 24#64) 4 ∗ X86.ptsToUninit (m + 24#64 + 4#64) 4) :=
          X86.ptsToUninit_add (by decide)
        change X86.ptsToUninit (m + 16#64) (8 + 8) = _
        rw [h1, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
        change (X86.ptsToUninit (m + 16#64) 8 ∗ X86.ptsToUninit (m + 24#64) (4 + 4)) = _
        rw [h2, BitVec.add_assoc, show (24#64 : BitVec 64) + 4#64 = 28#64 from rfl]
      have hFlagsPack :
          let flagsIn := (BitVec.ofNat 64 pgLen &&& 0xfffffffffffff000#64) |||
            (oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64
          let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
              ((BitVec.ofNat 32 (cntF - 1) &&& 0x1f#32) ||| 0x20#32) |||
              ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
          (flagsIn &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
            Pure.packMetaFlags (cntF - 1) true sc newG.mapPages := by
        dsimp only [newG, Pure.mkRootMmapGroup]
        rw [hPgEq]
        exact packMetaFlags_rootMmap_eq hLast hsc hMp20 oldFlags
      have hNewFields : newG.sc = sc ∧ newG.lastIdx = cntF - 1 ∧ newG.activeIdx = activeIdx ∧
          newG.freeable = true ∧ newG.prevMeta = newG.metaAddr ∧ newG.nextMeta = newG.metaAddr ∧
          newG.availMask = Pure.fullSlotMask32 activeIdx ∧
          newG.freedMask = (Pure.fullSlotMask32 (cntF - 1) &&& ~~~Pure.fullSlotMask32 activeIdx) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hB83 := as_b83_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (onExit := onExit) (mode := mode) (sc := sc) (req := req)
        (physAvail := physAvail) (slotsAvail := slotsAvail) (activeIdx := activeIdx)
        (lastIdx := cntF - 1) (st0 := st0) (newG := newG) (oldUsage := oldUsage)
        (flagsIn := (BitVec.ofNat 64 pgLen &&& 0xfffffffffffff000#64) |||
          (oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64)
        (oldActOpt := some 0#8) (A := X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 pgLen) ∗ A1)
        (F := Fua ∗
              sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
              FreeMetaRingSep st1.freeMetaRing ∗
              sepList MetaSlot st1.groups ∗
              sepList (GroupAt x86VmResources vg) st1.groups ∗
              (X86.ptsToUninit (newG.groupAddr + 9#64) 3 ∗
               sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt newG p.2 p.1) newG.slots.zipIdx ∗
               (if 0 < newG.mapPages then
                 X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                 X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                   (newG.physBytes - (13 + (newG.lastIdx + 1) * newG.stride)) ∗
                 x86VmResources.anonRange newG.groupAddr newG.physBytes ∗
                 x86VmResources.vmaTokenAt vg newG.groupAddr newG.physBytes
                else if 12 + (newG.lastIdx + 1) * newG.stride < newG.nestedBytes then
                 X86.ptsToU8 (newG.slotEndAddr newG.lastIdx) .full 0#8 ∗
                 X86.ptsToUninit (newG.groupAddr + BitVec.ofNat 64 (13 + (newG.lastIdx + 1) * newG.stride))
                   (newG.nestedBytes - (13 + (newG.lastIdx + 1) * newG.stride))
                else X86.emp)) ∗
              X86.brkOwn st1.brkStart st1.brkCur ∗
              SlabPool x86VmResources vg (phys1 - pgLen) (slots1 - 2) ∗
              AllocatorExtraInv phys1 st1)
        hsc hLast hActLe hNewFields hFlagsPack (fun _ => rfl) (hA1 (BitVec.ofNat 64 pgLen)) ?_
      · refine X86.Entails.trans ?_ hB83
        rw [hM16Split]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
                  (AsmCore.leBytes32 (BitVec.ofNat 32 mcNext)) ∗ Fmc) ∗ _)) ?_
        rw [hCtxMc, hUao]
        have hNewMA : newG.metaAddr = m := rfl
        have hNewGA : newG.groupAddr = grpAddr := rfl
        rw [hNewMA, hNewGA]
        dsimp only [as_optU8]
        unfold X86.ptsToU64 X86.ptsToU8
        sep_perm
      · dsimp only
        have hGrpNz : grpAddr ≠ 0#64 := fun h0 => by
          have := congrArg BitVec.toNat h0; simp at this; omega
        have hGeom' :
            (16 + ((cntF - 1) + 1) * Pure.sizeClassStride sc ≤ mapPages * 4096 ∧
              (((cntF - 1) + 1) * Pure.sizeClassStride sc ≤ 0xfffff ∨ cntF - 1 = 0)) ∨
            (cntF - 1 = 0 ∧ 28 ≤ sc ∧ mapPages * 4096 < Pure.sizeClassStride sc + 16 ∧
              req + 4 ≤ mapPages * 4096 - 16) := by
          rw [hCntSub1, ← hPgEq]
          rcases hGeom with h1 | ⟨hC1, h28, hTr, hReq⟩
          · exact Or.inl ⟨h1.1, Or.inl h1.2⟩
          · exact Or.inr ⟨by omega, h28, by omega, hReq⟩
        have hLast0Sc' : cntF - 1 = 0 → 28 ≤ sc ∨ sc = 27 ∧ mapPages = 1 := fun h0 => by
          rcases hLast0Sc (by omega) with h28 | ⟨h27, h4096⟩
          · exact Or.inl h28
          · exact Or.inr ⟨h27, by omega⟩
        have hPhysEq : (phys1 - pgLen) + mapPages * 4096 = phys1 := by omega
        have hModePost := hBudPost st1u grpAddr activeIdx rfl rfl rfl rfl rfl rfl
          rfl hActLe
        have hPack := rootMmap_mode_finalize_pack (vg := vg) (pl := pl) (mode := mode)
          (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
          (physRem := phys1 - pgLen) (slotsRem := slots1 - 2) (st0 := st0) (st1 := st1u)
          (metaAddr := m) (groupAddr := grpAddr) (vUnused := grpAddr)
          (lastIdx := cntF - 1) (activeIdx := activeIdx) (mapPages := mapPages)
          hInv1u hInit1 hVa1u hsc h7 hReqFit hRing1 hCm hMetaVa
          hGrpMin' hGrpPg (by rw [← hPgEq]; exact hGrpVa)
          hMpPos (by rw [← hPgEq]; exact hPgHi) hLast hActLe hLast0Sc' hGeom' hTbl1 hLow1 hMono1 hModePost
        rw [hPhysEq] at hPack
        have hExtraU : AllocatorExtraInv phys1 st1u = AllocatorExtraInv phys1 st1 := rfl
        have hSt1uF : st1u.secret = st1.secret ∧ st1u.metaAreas = st1.metaAreas ∧
            st1u.freeMetaRing = st1.freeMetaRing ∧ st1u.groups = st1.groups ∧
            st1u.brkStart = st1.brkStart ∧ st1u.brkCur = st1.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine X86.Entails.trans ?_ hPack
        rw [hExtraU, hSt1uF.1, hSt1uF.2.1, hSt1uF.2.2.1, hSt1uF.2.2.2.1, hSt1uF.2.2.2.2.1, hSt1uF.2.2.2.2.2]
        have hNewGEq : Pure.mkRootMmapGroup st1u m grpAddr sc (cntF - 1) activeIdx mapPages none = newG := rfl
        rw [hNewGEq, ← groupAt_of_parts (vg := vg) newG]
        rw [hCntSub1, ← hUan]
        sep_perm
    | _ => cases hTy
  | _ => cases hTy

/-- `B62 -> (B80 -> B81 | B63 -> (B81 | B64 -> B81))`: final single-slot trim check against
    `pageAlignUp (req + 20)`. Pure arithmetic, zero memory operations. -/
private theorem as_b62_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cntOrig cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 guardFlag64 : BitVec 64} {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hCntOrig : cntOrig = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cntOrig * Pure.sizeClassStride sc + 16)
    (hOv : Pure.GuardedCntOverride sc cntOrig cnt0)
    (hEffGuard : cnt0 = cntOrig ∨ (Pure.rootCntOverrideUsageBv st0 sc).toNat < 4 * cntOrig)
    (hGuard39 : 39 ≤ sc → guardFlag64.truncate 32 = 0#32)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pgLen0 := AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16)
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 62
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 pgLen0),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pgLen0
  have hReqPgEq :
      (BitVec.ofNat 64 req +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0xffffffffffffffec#64 - BitVec.ofNat 64 req) &&& 0xfff#32) +
        0x14#64) = BitVec.ofNat 64 (AsmCore.pageAlignUp (req + 20)) := by
    have hP := pageAlignUp_bv64_eq (x := req + 20) (by omega) (by unfold Pure.MMAP_THRESHOLD at hReqLt; omega)
    dsimp only at hP
    have hSub : (0xffffffffffffffec#64 - BitVec.ofNat 64 req) = (0#64 - BitVec.ofNat 64 (req + 20)) := by
      rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.zero_add,
          BitVec.neg_add, BitVec.add_comm, show (0xffffffffffffffec#64 : BitVec 64) = -(BitVec.ofNat 64 20) from rfl,
          BitVec.sub_eq_add_neg]
    have hAdd : BitVec.ofNat 64 req +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (req + 20)) &&& 0xfff#32) + 0x14#64 =
        BitVec.ofNat 64 (req + 20) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (req + 20)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc (BitVec.ofNat 64 req), BitVec.add_comm _ 0x14#64, ← BitVec.add_assoc]
    rw [hSub, hAdd]; exact hP.1
  have hStrLt : Pure.sizeClassStride sc ≤ 0xfffff := by
    have hfin : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 0xfffff := by decide
    exact hfin ⟨sc, hsc⟩
  have hReqPgBnd : AsmCore.pageAlignUp (req + 20) < 2 ^ 30 := by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; unfold Pure.MMAP_THRESHOLD at hReqLt; omega
  have hStr16 : BitVec.ofNat 64 (Pure.sizeClassStride sc) + 0x10#64 =
      BitVec.ofNat 64 (Pure.sizeClassStride sc + 16) := by
    rw [BitVec.ofNat_add]
  have hCall81 : ∀ (cntF pgLen : Nat),
      ((cntF = cnt0 ∧ pgLen = pgLen0) ∨
       (cntF = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20) ∧
         (pgLen < Pure.sizeClassStride sc + 16 ∨ 16384 ≤ pgLen))) →
      RootMmapChoice sc req cntOrig cntF pgLen guardFlag64 →
      RootCntInUseGuard sc req cntOrig cntF pgLen (Pure.rootCntOverrideUsageBv st0 sc) →
      (A0 ∗ A1 ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       sepList MetaSlot st1.groups ∗
       sepList (GroupAt x86VmResources vg) st1.groups ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg phys1 slots1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 81
          [.int .w64 (BitVec.ofNat 64 cntF), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 pgLen),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro cntF pgLen hChoice hRmChoice hInUse
    have hFp := rootMmap_final_props hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc hChoice
    have hPgCap : pgLen ≤ allocSlotRootMmapCap sc req :=
      rootMmap_pgLen_le_cap hsc hReqFit hCnt32 hFp.2.2.2.2.1
        (hChoice.imp (fun h => h.2) (fun h => h.2.1))
    obtain ⟨hP1, hS1, hBudPost⟩ := hBudFn cntOrig cntF pgLen guardFlag64
      hCntOrig hGt2048 hFp.1 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 hFp.2.2.2.2.1 hPgCap hGuard39 hRmChoice hInUse
    have hStrLe : Pure.sizeClassStride sc ≤ 0xfffff :=
      (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 0xfffff) ⟨sc, hsc⟩
    have hCase81 :
        (16 + cntF * Pure.sizeClassStride sc ≤ pgLen ∧ cntF * Pure.sizeClassStride sc ≤ 0xfffff) ∨
        (cntF = 1 ∧ 28 ≤ sc ∧ pgLen - 16 < Pure.sizeClassStride sc ∧ req + 4 ≤ pgLen - 16) :=
      hFp.2.2.2.2.2.2.2.2.imp
        (fun ⟨h1, h2⟩ => ⟨h1, h2.elim id (fun hc => by rw [hc, Nat.one_mul]; exact hStrLe)⟩)
        (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, by omega, h4⟩)
    exact as_b81_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hInv1 hInit1 hVa1 hRing1 hCm hMetaVa
      ⟨hFp.1, hFp.2.1, hFp.2.2.1, hFp.2.2.2.1, hFp.2.2.2.2.1,
        hCase81, hFp.2.2.2.2.2.2.2.1⟩
      hP1 hS1 hBudPost hTbl1 hLow1 hMono1 hA0 hA1
  alloc_slot_enter
  repeat wp_erased_pure
  wp_erased_term
  rw [hReqPgEq, hStr16]
  have hUlt1 : (BitVec.ofNat 64 (AsmCore.pageAlignUp (req + 20))).ult
      (BitVec.ofNat 64 (Pure.sizeClassStride sc + 16)) =
      decide (AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16) := by
    rw [BitVec.ult_eq_decide]
    simp [Nat.mod_eq_of_lt (by omega : AsmCore.pageAlignUp (req + 20) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)]
  rw [hUlt1]
  by_cases hLt1 : AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16
  · simp only [hLt1, decide_true, ↓reduceIte]
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    exact hCall81 1 (AsmCore.pageAlignUp (req + 20)) (Or.inr ⟨rfl, rfl, Or.inl hLt1⟩)
      (RootMmapChoice.of_postB62 hOv (Or.inl ⟨hLt1, rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl, Or.inl hLt1⟩))
  · simp only [hLt1, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hGe1 : Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) := by omega
    have hKeepChoice : RootMmapChoice sc req cntOrig cnt0 pgLen0 guardFlag64 :=
      RootMmapChoice.of_postB62 hOv (Or.inr ⟨hGe1, Or.inl ⟨rfl, rfl⟩⟩)
    have hKeepInUse : RootCntInUseGuard sc req cntOrig cnt0 pgLen0 (Pure.rootCntOverrideUsageBv st0 sc) := by
      rcases hEffGuard with hEq | hLt
      · exact Or.inl hEq
      · exact Or.inr (Or.inl ⟨hLt, hOv.to_isGuarded, rfl⟩)
    -- `B63`
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    have hUle : (BitVec.ofNat 64 (AsmCore.pageAlignUp (req + 20))).ule 0x3fff#64 =
        decide (AsmCore.pageAlignUp (req + 20) ≤ 0x3fff) := by
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : AsmCore.pageAlignUp (req + 20) < 2 ^ 64)]
    rw [hUle]
    by_cases hLe16k : AsmCore.pageAlignUp (req + 20) ≤ 0x3fff
    · simp only [hLe16k, decide_true, ↓reduceIte]
      exact hCall81 cnt0 pgLen0 (Or.inl ⟨rfl, rfl⟩) hKeepChoice hKeepInUse
    · simp only [hLe16k, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B64`
      alloc_slot_enter
      repeat wp_erased_pure
      wp_erased_term
      cases usage64.ult (BitVec.signExtend 64 (BitVec.truncate 32
          (BitVec.ofNat 64 cnt0 + BitVec.ofNat 64 cnt0)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hCntZ : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt0)) = BitVec.ofNat 64 cnt0 := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : cnt0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cnt0 < 2 ^ 64)]
        rw [hCntZ]
        exact hCall81 cnt0 pgLen0 (Or.inl ⟨rfl, rfl⟩) hKeepChoice hKeepInUse
      · simp only [↓reduceIte]
        exact hCall81 1 (AsmCore.pageAlignUp (req + 20)) (Or.inr ⟨rfl, rfl, Or.inr (by omega)⟩)
          (RootMmapChoice.of_postB62 hOv (Or.inr ⟨hGe1, Or.inr ⟨by omega, rfl, rfl⟩⟩))
          (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨hGe1, by omega⟩⟩))

/-- `B60 -> (B81 | B61 -> (B81 | B62))`: compute `pgLen = pageAlignUp (cnt0 * stride + 16)`
    and either enter `B81` directly or check `B62`. -/
private theorem as_b60_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 guardFlag64 : BitVec 64} {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hGuard39 : 39 ≤ sc → guardFlag64.truncate 32 = 0#32)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 60
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 guardFlag64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  let pgLen0 := AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16)
  have hPg0Eq :
      (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt0)) *
         BitVec.ofNat 64 (Pure.sizeClassStride sc) +
       BitVec.zeroExtend 64 (BitVec.truncate 32
         (0xfffffffffffffff0#64 -
           BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt0)) *
             BitVec.ofNat 64 (Pure.sizeClassStride sc)) &&& 0xfff#32) +
       0x10#64) = BitVec.ofNat 64 pgLen0 := by
    have hC : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt0)) = BitVec.ofNat 64 cnt0 := by
      have hfin : ∀ c : Fin 33, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) =
          BitVec.ofNat 64 c.val := by decide
      exact hfin ⟨cnt0, by omega⟩
    rw [hC]
    have hMul : BitVec.ofNat 64 cnt0 * BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc) := by rw [BitVec.ofNat_mul]
    rw [hMul]
    have hP := pageAlignUp_bv64_eq (x := cnt0 * Pure.sizeClassStride sc + 16) (by omega) (by omega)
    dsimp only at hP
    have hSub : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)) =
        (0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16)) := by
      rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.zero_add,
          BitVec.neg_add, BitVec.add_comm, show (0xfffffffffffffff0#64 : BitVec 64) = -(BitVec.ofNat 64 16) from rfl,
          BitVec.sub_eq_add_neg]
    have hAdd : BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) + 0x10#64 =
        BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)), BitVec.add_comm _ 0x10#64, ← BitVec.add_assoc]
    rw [hSub, hAdd]; exact hP.1
  have hDirect81 : ¬ (cnt0 ≤ 7 ∧ guardFlag64.truncate 32 = 0#32) →
      (A0 ∗ A1 ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       sepList MetaSlot st1.groups ∗
       sepList (GroupAt x86VmResources vg) st1.groups ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg phys1 slots1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 81
          [.int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 pgLen0),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro hNotTrim
    have hFp := rootMmap_final_props hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc (Or.inl ⟨rfl, rfl⟩)
    have hPgCap : pgLen0 ≤ allocSlotRootMmapCap sc req :=
      rootMmap_pgLen_le_cap hsc hReqFit hCnt32 hFp.2.2.2.2.1 (Or.inl rfl)
    obtain ⟨hP1, hS1, hBudPost⟩ := hBudFn cnt0 cnt0 pgLen0 guardFlag64
      hCntEq hGt2048 hFp.1 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 hFp.2.2.2.2.1 hPgCap hGuard39
      (RootMmapChoice.of_direct hNotTrim) (Or.inl rfl)
    have hStrLe : Pure.sizeClassStride sc ≤ 0xfffff :=
      (by decide : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 0xfffff) ⟨sc, hsc⟩
    have hCase81 :
        (16 + cnt0 * Pure.sizeClassStride sc ≤ pgLen0 ∧ cnt0 * Pure.sizeClassStride sc ≤ 0xfffff) ∨
        (cnt0 = 1 ∧ 28 ≤ sc ∧ pgLen0 - 16 < Pure.sizeClassStride sc ∧ req + 4 ≤ pgLen0 - 16) :=
      hFp.2.2.2.2.2.2.2.2.imp
        (fun ⟨h1, h2⟩ => ⟨h1, h2.elim id (fun hc => by rw [hc, Nat.one_mul]; exact hStrLe)⟩)
        (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, by omega, h4⟩)
    exact as_b81_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hInv1 hInit1 hVa1 hRing1 hCm hMetaVa
      ⟨hFp.1, hFp.2.1, hFp.2.2.1, hFp.2.2.2.1, hFp.2.2.2.2.1,
        hCase81, hFp.2.2.2.2.2.2.2.1⟩
      hP1 hS1 hBudPost hTbl1 hLow1 hMono1 hA0 hA1
  alloc_slot_enter
  repeat wp_erased_pure
  wp_erased_term
  rw [hPg0Eq]
  cases hG : ((guardFlag64.truncate 32 &&& guardFlag64.truncate 32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- `B61`
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    have hSlt7 : (7#32 : BitVec 32).slt (BitVec.truncate 32 (BitVec.ofNat 64 cnt0)) = decide (7 < cnt0) := by
      have hfin : ∀ c : Fin 33, (7#32 : BitVec 32).slt (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) = decide (7 < c.val) := by
        decide
      exact hfin ⟨cnt0, by omega⟩
    rw [hSlt7]
    by_cases hGt7 : 7 < cnt0
    · simp only [hGt7, decide_true, ↓reduceIte]
      exact hDirect81 (fun h => by omega)
    · simp only [hGt7, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact as_b62_wp (cntOrig := cnt0) (guardFlag64 := guardFlag64)
        hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hCntEq hGt2048 (Or.inl rfl) (Or.inl rfl) hGuard39
        hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
  · simp only [↓reduceIte]
    rw [BitVec.and_self, bne_iff_ne] at hG
    exact hDirect81 (fun h => hG h.2)

/-- `B69..B79 -> (B60 | B62)`: optional `cnt` reduction (`sc % 4 ∈ {0,1,2}` -> `cnt' ∈ {2,3,5}`)
    when `usage < threshold`. Pure arithmetic, zero memory operations. -/
private theorem as_b69_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 guardFlag64 : BitVec 64} {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hEffLt : (Pure.rootCntOverrideUsageBv st0 sc).toNat < 4 * cnt0)
    (hGuard39 : 39 ≤ sc → guardFlag64.truncate 32 = 0#32)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 69
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 guardFlag64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hTo60 := as_b60_wp (cfg := cfg) (onExit := onExit) (oldFlags := oldFlags)
    (usage64 := usage64) (guardFlag64 := guardFlag64)
    hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
    hCntEq hGt2048 hGuard39
    hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
  have hStep79 : ∀ (c' : Nat), 2 ≤ c' → c' ≤ 32 → c' * Pure.sizeClassStride sc ≤ 0xfffff →
      Pure.GuardedCntOverride sc cnt0 c' →
      (A0 ∗ A1 ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       sepList MetaSlot st1.groups ∗
       sepList (GroupAt x86VmResources vg) st1.groups ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg phys1 slots1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 79
          [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 c'), .int .w64 (BitVec.ofNat 64 c'),
           .int .w64 m, .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro c' hc2 hc32 hPr' hOv
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    have hMul : BitVec.ofNat 64 c' * BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) := by rw [BitVec.ofNat_mul]
    rw [hMul]
    have hP := pageAlignUp_bv64_eq (x := c' * Pure.sizeClassStride sc + 16) (by omega) (by omega)
    dsimp only at hP
    have hSub : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc)) =
        (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) := by
      rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.zero_add,
          BitVec.neg_add, BitVec.add_comm, show (0xfffffffffffffff0#64 : BitVec 64) = -(BitVec.ofNat 64 16) from rfl,
          BitVec.sub_eq_add_neg]
    have hAdd : BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) + 0x10#64 =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc (BitVec.ofNat 64 (c' * Pure.sizeClassStride sc)), BitVec.add_comm _ 0x10#64, ← BitVec.add_assoc]
    rw [hSub, hAdd, hP.1]
    exact as_b62_wp (cntOrig := cnt0) (cnt0 := c') (guardFlag64 := guardFlag64)
      hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit (by omega) hc32 hPr'
      (fun h1 => by omega) hCntEq hGt2048 hOv (Or.inr hEffLt) hGuard39
      hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
  have hModEq : (BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32) = BitVec.ofNat 32 (sc % 4) := by
    have hfin : ∀ s : Fin 48, (BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32) =
        BitVec.ofNat 32 (s.val % 4) := by decide
    exact hfin ⟨sc, hsc⟩
  have hProdGt : ∀ k : Nat, k < 2 ^ 64 →
      ((BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)).ule (BitVec.ofNat 64 k) =
        decide (cnt0 * Pure.sizeClassStride sc ≤ k)) ∧
      ((BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)) =
        decide (k < cnt0 * Pure.sizeClassStride sc)) := by
    intro k hk
    rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide]
    simp [Nat.mod_eq_of_lt (by omega : cnt0 * Pure.sizeClassStride sc < 2 ^ 64), Nat.mod_eq_of_lt hk]
  have hCnt2OfProd : ∀ k, 0x2000 ≤ k → k < cnt0 * Pure.sizeClassStride sc → 2 ≤ cnt0 → True := fun _ _ _ _ => trivial
  have hRedBnd : ∀ (c' : Nat),
      ((sc % 4 = 1 ∧ 0x8000 < cnt0 * Pure.sizeClassStride sc ∧ c' = 2) ∨
       (sc % 4 = 2 ∧ 0x4000 < cnt0 * Pure.sizeClassStride sc ∧ c' = 3) ∨
       (sc % 4 = 0 ∧ 0x8000 < cnt0 * Pure.sizeClassStride sc ∧ c' = 3) ∨
       (sc % 4 = 0 ∧ 0x2000 < cnt0 * Pure.sizeClassStride sc ∧ c' = 5)) →
      2 ≤ c' ∧ c' ≤ 32 ∧ c' * Pure.sizeClassStride sc ≤ 0xfffff := by
    intro c' hCase
    by_cases hc2 : 2 ≤ cnt0
    · exact rootMmap_reduce_props hsc hc2 hCnt32 hProd0 (Or.inr hCase)
    · have h1 : cnt0 = 1 := by omega
      have hStr : Pure.sizeClassStride sc ≤ 0x1fff ∨ 27 ≤ sc := Or.inr (hCnt1Sc h1).1
      rcases hCase with ⟨hm, hgt, rfl⟩ | ⟨hm, hgt, rfl⟩ | ⟨hm, hgt, rfl⟩ | ⟨hm, hgt, rfl⟩ <;>
      · refine ⟨by omega, by omega, ?_⟩
        have hfin : ∀ s : Fin 48,
            (s.val % 4 = 1 → 0x8000 < Pure.sizeClassStride s.val → 2 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
            (s.val % 4 = 2 → 0x4000 < Pure.sizeClassStride s.val → 3 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
            (s.val % 4 = 0 → 0x8000 < Pure.sizeClassStride s.val → 3 * Pure.sizeClassStride s.val ≤ 0xfffff) ∧
            (s.val % 4 = 0 → 0x2000 < Pure.sizeClassStride s.val → 5 * Pure.sizeClassStride s.val ≤ 0xfffff) := by
          decide
        have hf := hfin ⟨sc, hsc⟩
        rw [h1, Nat.one_mul] at hgt
        first | exact hf.1 hm hgt | exact hf.2.1 hm hgt | exact hf.2.2.1 hm hgt | exact hf.2.2.2 hm hgt
  alloc_slot_enter
  repeat wp_erased_pure
  wp_erased_term
  rw [hModEq]
  by_cases hm1 : sc % 4 = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte]
    -- `B75`
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    rw [(hProdGt 0x8000 (by decide)).1]
    by_cases hle : cnt0 * Pure.sizeClassStride sc ≤ 0x8000
    · simp only [hle, decide_true, ↓reduceIte]; exact hTo60
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      have hB := hRedBnd 2 (Or.inl ⟨hm1, by omega, rfl⟩)
      exact hStep79 2 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inl ⟨hm1, by omega, rfl⟩))
  · have hNe1 : (BitVec.ofNat 32 (sc % 4) == 1#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
    -- `B70`
    alloc_slot_enter
    repeat wp_erased_pure
    wp_erased_term
    have hTrMod : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc % 4))) =
        BitVec.ofNat 32 (sc % 4) := by apply BitVec.eq_of_toNat_eq; simp
    rw [hTrMod]
    by_cases hm2 : sc % 4 = 2
    · simp only [hm2, beq_self_eq_true, ↓reduceIte]
      -- `B77`
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      rw [(hProdGt 0x4000 (by decide)).1]
      by_cases hle : cnt0 * Pure.sizeClassStride sc ≤ 0x4000
      · simp only [hle, decide_true, ↓reduceIte]; exact hTo60
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
        have hB := hRedBnd 3 (Or.inr (Or.inl ⟨hm2, by omega, rfl⟩))
        exact hStep79 3 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inr (Or.inl ⟨hm2, by omega, rfl⟩)))
    · have hNe2 : (BitVec.ofNat 32 (sc % 4) == 2#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp only [hNe2, Bool.false_eq_true, ↓reduceIte]
      -- `B71`
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      rw [hTrMod]
      by_cases hm0 : sc % 4 = 0
      · simp only [hm0, BitVec.and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- `B72`
        alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
        rw [(hProdGt 0x8000 (by decide)).2]
        by_cases hgt8 : 0x8000 < cnt0 * Pure.sizeClassStride sc
        · simp only [hgt8, decide_true, ↓reduceIte]
          alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
          have hB := hRedBnd 3 (Or.inr (Or.inr (Or.inl ⟨hm0, hgt8, rfl⟩)))
          exact hStep79 3 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inr (Or.inr ⟨hm0, Or.inl ⟨hgt8, rfl⟩⟩)))
        · simp only [hgt8, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- `B73`
          alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
          rw [(hProdGt 0x2000 (by decide)).1]
          by_cases hle2 : cnt0 * Pure.sizeClassStride sc ≤ 0x2000
          · simp only [hle2, decide_true, ↓reduceIte]; exact hTo60
          · simp only [hle2, decide_false, Bool.false_eq_true, ↓reduceIte]
            alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
            have hB := hRedBnd 5 (Or.inr (Or.inr (Or.inr ⟨hm0, by omega, rfl⟩)))
            exact hStep79 5 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inr (Or.inr ⟨hm0, Or.inr ⟨by omega, rfl⟩⟩)))
      · have hMod3 : sc % 4 = 3 := by omega
        simp only [hMod3, BitVec.and_self]
        have hNe0 : (3#32 != 0#32) = true := by decide
        simp only [hNe0, ↓reduceIte]
        exact hTo60

/-- `B56 -> (B58 | B57 -> (B68 -> B58 | B58))`, `B58 -> (B60 | B59 -> (B69 | B60))`. -/
private theorem as_b56_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 thresh64 guardFlag64 canRed64 : BitVec 64}
    {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hThresh : thresh64 = BitVec.ofNat 64 (4 * cnt0))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hGuard39 : 39 ≤ sc → guardFlag64.truncate 32 = 0#32)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 56
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
         .int .w64 guardFlag64, .int .w64 canRed64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hStep58 : ∀ (u : BitVec 64), u = Pure.rootCntOverrideUsageBv st0 sc →
      (A0 ∗ A1 ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       sepList MetaSlot st1.groups ∗
       sepList (GroupAt x86VmResources vg) st1.groups ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg phys1 slots1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 58
          [.int .w64 u, .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
           .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
           .int .w64 guardFlag64, .int .w64 canRed64,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro u huEq
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    cases hUle : thresh64.ule u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEffLt : (Pure.rootCntOverrideUsageBv st0 sc).toNat < 4 * cnt0 := by
        rw [hThresh, huEq, BitVec.ule_eq_decide] at hUle
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * cnt0 < 2 ^ 64),
          decide_eq_false_iff_not] at hUle
        omega
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
      cases ((canRed64.truncate 8 &&& canRed64.truncate 8) != 0#8)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact as_b60_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
          hCntEq hGt2048 hGuard39
          hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
      · simp only [↓reduceIte]
        exact as_b69_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
          hCntEq hGt2048 hEffLt hGuard39
          hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
    · simp only [↓reduceIte]
      exact as_b60_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hCntEq hGt2048 hGuard39
        hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1
  have hOddSc : (((BitVec.ofNat 64 sc).truncate 8 &&& 1#8) != 0#8) = decide (sc % 2 ≠ 0) := by
    have hfin : ∀ s : Fin 48,
        (((BitVec.ofNat 64 s.val).truncate 8 &&& 1#8) != 0#8) = decide (s.val % 2 ≠ 0) := by decide
    exact hfin ⟨sc, hsc⟩
  alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
  rw [hOddSc]
  by_cases hOdd : sc % 2 ≠ 0
  · rw [decide_eq_true hOdd]; simp only [↓reduceIte]
    exact hStep58 usage64 (by
      unfold Pure.rootCntOverrideUsageBv
      simp [show ¬ (sc < 32 ∧ sc % 2 = 0) by omega, hUsage0])
  · rw [decide_eq_false hOdd]; simp only [Bool.false_eq_true, ↓reduceIte]
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    have hSle : (BitVec.truncate 32 (BitVec.ofNat 64 sc)).sle 0x1f#32 = decide (sc ≤ 31) := by
      have hfin : ∀ s : Fin 48, (BitVec.truncate 32 (BitVec.ofNat 64 s.val)).sle 0x1f#32 =
          decide (s.val ≤ 31) := by decide
      exact hfin ⟨sc, hsc⟩
    rw [hSle]
    by_cases h31 : sc ≤ 31
    · simp only [h31, decide_true, ↓reduceIte]
      -- `B68`: load `ctx.usage_by_class[sc + 1]`
      obtain ⟨Fu1, hU1Old, _⟩ := allocCtx_focus_usage (pl.atomAddr malloc_contextAtomId) st1 hInv1
        (show sc + 1 < 48 by omega)
      have hU1Addr : pl.atomAddr malloc_contextAtomId +
          (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc + 1#64)) <<< 3) + 0x1d0#64 =
          pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * (sc + 1)) := by
        have hfin : ∀ s : Fin 32,
            (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val + 1#64)) <<< 3) =
              BitVec.ofNat 64 (8 * (s.val + 1)) := by decide
        rw [hfin ⟨sc, by omega⟩, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * (sc + 1))) 0x1d0#64, ← BitVec.add_assoc]
      alloc_slot_enter; repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hU1Old]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * (sc + 1))) .full
               (AsmCore.leBytes64 (st1.usageByClass.getD (sc + 1) 0#64)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * (sc + 1))) (dq := .full)
        (bs := AsmCore.leBytes64 (st1.usageByClass.getD (sc + 1) 0#64))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hU1Addr])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
      repeat wp_erased_pure; wp_erased_term
      refine X86.Entails.trans (by
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * (sc + 1))) .full
          (AsmCore.leBytes64 (st1.usageByClass.getD (sc + 1) 0#64)) ∗ _) ⊢ _
        rw [hU1Old]; sep_perm : _ ⊢ _) (hStep58 _ (by
          unfold Pure.rootCntOverrideUsageBv
          simp [show sc < 32 ∧ sc % 2 = 0 by omega, hUsage0, hUsage1]))
    · simp only [h31, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hStep58 usage64 (by
        unfold Pure.rootCntOverrideUsageBv
        simp [show ¬ (sc < 32 ∧ sc % 2 = 0) by omega, hUsage0])

private theorem as_b66_zero_loop_wp {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {base : BitVec 64} {u p2 p3 p4 p5 p6 p7 p9 p10 p11 p12 p13 : Val} {F : X86.SepProp} :
    ∀ (k : Nat) (bs : List (BitVec 8)) (cur : BitVec 64),
      cur = base + BitVec.ofNat 64 (32 - k) →
      0 < k → k ≤ 32 → bs.length = 32 →
      (∀ bs' : List (BitVec 8), bs'.length = 32 →
        (X86.ptsTo base .full bs' ∗ F) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 67
            [u, p2, p3, p4, p5, p6, p7, p9, p10, p11, p12, p13]) →
      (X86.ptsTo base .full bs ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 66
          [u, .int .w64 cur, p2, p3, p4, p5, p6, p7,
           .int .w64 (base + 32#64), p9, p10, p11, p12, p13] := by
  intro k
  induction k with
  | zero => intro _ _ _ hPos; omega
  | succ n ih =>
    intro bs cur hCur _hPos hLe hLen hCont
    subst hCur
    have hIdx : 32 - (n + 1) < bs.length := by omega
    obtain ⟨Fb, hOpen, hClose⟩ := ptsTo_focus_byte_update base bs hIdx (by omega)
    alloc_slot_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hOpen]; sep_perm :
      _ ⊢ (X86.ptsTo (base + BitVec.ofNat 64 (32 - (n + 1))) .full [bs[32 - (n + 1)]'hIdx] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := base + BitVec.ofNat 64 (32 - (n + 1)))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    have hNextAddr : base + BitVec.ofNat 64 (32 - (n + 1)) + 1#64 = base + BitVec.ofNat 64 (32 - n) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    rw [hNextAddr]
    have hNeEnd : (base + 32#64 != base + BitVec.ofNat 64 (32 - n)) = decide (0 < n) := by
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne, decide_eq_true_iff]
      cases n with
      | zero => simp
      | succ m =>
        have hNe : base + 32#64 ≠ base + BitVec.ofNat 64 (32 - (m + 1)) := by
          intro hEq
          have hSub := congrArg (· - base) hEq
          rw [BitVec.add_comm base 32#64, BitVec.add_sub_cancel,
            BitVec.add_comm base (BitVec.ofNat 64 (32 - (m + 1))), BitVec.add_sub_cancel] at hSub
          have hN := congrArg BitVec.toNat hSub
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 - (m + 1) < 2 ^ 64)] at hN
          omega
        exact ⟨fun _ => Nat.succ_pos m, fun _ => hNe⟩
    have hRepack : (X86.ptsTo (base + BitVec.ofNat 64 (32 - (n + 1))) .full [0#8] ∗ Fb ∗ F) =
        (X86.ptsTo base .full (bs.set (32 - (n + 1)) 0#8) ∗ F) := by
      rw [← hClose 0#8, X86.sepConj_assoc]
    cases n with
    | zero =>
      simp only [Nat.sub_zero, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      change (X86.ptsTo (base + BitVec.ofNat 64 (32 - 1)) .full [0#8] ∗ Fb ∗ F) ⊢ _
      rw [hRepack]
      exact hCont (bs.set 31 0#8) (by simp [hLen])
    | succ m =>
      have hNeTrue : (base + 32#64 != base + BitVec.ofNat 64 (32 - (m + 1))) = true := by
        rw [hNeEnd]; simp
      simp only [hNeTrue, ↓reduceIte]
      change (X86.ptsTo (base + BitVec.ofNat 64 (32 - (m + 2))) .full [0#8] ∗ Fb ∗ F) ⊢ _
      rw [hRepack]
      exact ih (bs.set (32 - (m + 2)) 0#8) _ rfl (by omega) (by omega) (by simp [hLen]) hCont

private theorem allocCtx_focus_unmapSeq_all (ctxAddr : BitVec 64) (st1 : Pure.MallocngState) :
    ∃ Fu : X86.SepProp,
      AllocCtx ctxAddr st1 =
        (X86.ptsTo (ctxAddr + 848#64) .full st1.unmapSeq ∗ Fu) ∧
      ∀ bs' : List (BitVec 8),
        (X86.ptsTo (ctxAddr + 848#64) .full bs' ∗ Fu) =
          AllocCtx ctxAddr { st1 with unmapSeq := bs' } := by
  unfold AllocCtx
  have h848 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ = ctxAddr + 848#64 := rfl
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st1.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st1.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st1.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st1) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st1.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st1.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st1.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st1.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st1.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st1.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st1.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st1)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st1.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st1.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st1.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st1.ctxBrk, ?_, fun bs' => ?_⟩
  · rw [h848]; sep_perm
  · rw [h848]; sep_perm

/-- `B54 -> (B65 -> B66 × 32 -> B67 -> B56 | B55 -> B56)`: advance `ctx.seq` (clearing
    `ctx.unmap_seq` on `0xff` wraparound) and enter `B56`. -/
private theorem as_b54_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 thresh64 guardFlag64 canRed64 : BitVec 64}
    {A0 A1 : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hThresh : thresh64 = BitVec.ofNat 64 (4 * cnt0))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hGuard39 : 39 ≤ sc → guardFlag64.truncate 32 = 0#32)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hA0 : A0 ⊢ |==> X86.ptsToUninit (ab 0) 8)
    (hA1 : ∀ v : BitVec 64, (X86.ptsToU64 (ab 0) .full v ∗ A1) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (A0 ∗ A1 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 54
        [.int .w64 usage64, .int .w64 (st1.seq.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
         .int .w64 guardFlag64, .int .w64 canRed64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hTrSeq : BitVec.truncate 8 (st1.seq.zeroExtend 64) = st1.seq := by
    apply BitVec.eq_of_toNat_eq; simp
  alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
  rw [hTrSeq]
  by_cases hFF : st1.seq = 0xff#8
  · simp only [hFF, beq_self_eq_true, ↓reduceIte]
    -- `B65 -> B66 × 32 -> B67 -> B56`
    have hULen : st1.unmapSeq.length = 32 := hInv1.2.2.2.2.2.1
    -- Split `unmapSeq` out of `AllocCtx` directly
    obtain ⟨Fu, hUOld, hUNew⟩ := allocCtx_focus_unmapSeq_all (pl.atomAddr malloc_contextAtomId) st1
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    refine X86.Entails.trans (by rw [hUOld]; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full st1.unmapSeq ∗ _)) ?_
    rw [hEnv.sym8]
    refine as_b66_zero_loop_wp (base := pl.atomAddr malloc_contextAtomId + 848#64) 32 st1.unmapSeq
      (pl.atomAddr malloc_contextAtomId + 848#64) (by simp) (by omega) (Nat.le_refl _) hULen ?_
    intro bs' hLen'
    -- `B67`: store `1#8` to `ctx.seq` (`sym(7)`) -> `B56`
    let st1u : Pure.MallocngState := { st1 with unmapSeq := bs' }
    obtain ⟨Fs, hSOld, hSNew⟩ := allocCtx_focus_seq_update (pl.atomAddr malloc_contextAtomId) st1u
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full bs' ∗ Fu) ∗ _)) ?_
      rw [hUNew bs', hSOld]; unfold X86.ptsToU8; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st1u.seq] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 912#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym7])
      (by simp [MemW.bytes]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure; wp_erased_term
    let st2 : Pure.MallocngState := { st1 with unmapSeq := bs', seq := 1#8 }
    obtain ⟨hInv2, hVa2, _, hExtra2⟩ := updateSeqUnmap_preserves (physAvail := phys1) hInv1 hVa1 bs' hLen' 1#8
    refine X86.Entails.trans ?_
      (as_b56_wp (st1 := st2) (oldFlags := oldFlags) hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048 hGuard39
        hInv2 hInit1 hVa2 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1)
    have hEqSt2 : { st1u with seq := 1#8 } = st2 := rfl
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [1#8] ∗ _) ⊢ _
    rw [hExtra2, ← hEqSt2, ← hSNew 1#8]
    unfold X86.ptsToU8; sep_perm
  · have hNeFF : (st1.seq == 0xff#8) = false := beq_false_of_ne hFF
    simp only [hNeFF, Bool.false_eq_true, ↓reduceIte]
    -- `B55`: store `seq + 1` to `ctx.seq` (`sym(7)`) -> `B56`
    obtain ⟨Fs, hSOld, hSNew⟩ := allocCtx_focus_seq_update (pl.atomAddr malloc_contextAtomId) st1
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hSOld]; unfold X86.ptsToU8; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st1.seq] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 912#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym7])
      (by simp [MemW.bytes]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure; wp_erased_term
    let s' : BitVec 8 := ((st1.seq.zeroExtend 64).truncate 32 + 1#32).truncate 8
    let st2 : Pure.MallocngState := { st1 with seq := s' }
    have hULen : st1.unmapSeq.length = 32 := hInv1.2.2.2.2.2.1
    obtain ⟨hInv2, hVa2, _, hExtra2⟩ := updateSeqUnmap_preserves (physAvail := phys1) hInv1 hVa1 st1.unmapSeq hULen s'
    have hSt2Eq : { st1 with unmapSeq := st1.unmapSeq, seq := s' } = st2 := by cases st1; rfl
    rw [hSt2Eq] at hInv2 hVa2 hExtra2
    refine X86.Entails.trans ?_
      (as_b56_wp (st1 := st2) (oldFlags := oldFlags) hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048 hGuard39
        hInv2 hInit1 hVa2 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0 hA1)
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [s'] ∗ _) ⊢ _
    rw [hExtra2, ← hSNew s']
    unfold X86.ptsToU8; sep_perm

/-- `B48 -> (B54 | B49 -> B54)`: check `seq - uVal ≤ 9`, optionally bump `ctx.bounces[sc - 7]`,
    and enter `B54`. -/
private theorem as_b48_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 thresh64 guardFlag64 canRed64 : BitVec 64}
    {bVal uVal : BitVec 8}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc) (hLe38 : sc ≤ 38)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hThresh : thresh64 = BitVec.ofNat 64 (4 * cnt0))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hbValEq : bVal = st1.bounces[sc - 7]'(by have := hInv1.2.2.2.2.2.2.1; omega))
    (hA0B47 :
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
       X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)) ⊢
      |==> X86.ptsToUninit (ab 0) 8)
    (hA1B47 : ∀ v : BitVec 64,
      (X86.ptsToU64 (ab 0) .full v ∗
       (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
        X86.ptsToUninit (ab 0 + 16#64) 8)) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
     X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 48
        [.int .w64 usage64, .int .w64 (st1.seq.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
         .int .w64 guardFlag64, .int .w64 (bVal.zeroExtend 64), .int .w64 canRed64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hBLen : st1.bounces.length = 32 := hInv1.2.2.2.2.2.2.1
  obtain ⟨Fb, hBOld, hBClose⟩ := allocCtx_focus_bounce_update
    (pl.atomAddr malloc_contextAtomId) st1 (k := sc - 7) (by omega) (by omega)
  rw [← hbValEq] at hBOld
  alloc_slot_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0) (dq := .full) (bs := AsmCore.leBytes32 (uVal.zeroExtend 32))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure; wp_erased_term
  cases (9#32 : BitVec 32).slt ((BitVec.truncate 8 (st1.seq.zeroExtend 64)).zeroExtend 32 - uVal.zeroExtend 32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- `B49`: load `sc - 7` from `ab 0 + 8`, store updated bounce byte to `ctx.bounces[sc - 7]` -> `B54`
    alloc_slot_enter; repeat wp_erased_pure
    refine X86.Entails.trans (by
      change (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗ _) ⊢ _; sep_perm :
      _ ⊢ (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := ab 0 + 8#64) (dq := .full) (bs := AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7)))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    refine X86.Entails.trans (by
      change (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗ _) ⊢ _
      rw [hBOld]; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7))
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
          rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (sc - 7)) 0x370#64, ← BitVec.add_assoc])
      (by simp [MemW.bytes]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure; wp_erased_term
    let bNew : BitVec 8 := (if (BitVec.truncate 8 (bVal.zeroExtend 64)).ult 0x63#8
        then BitVec.truncate 32 (bVal.zeroExtend 64 + 1#64) else 0xffffff96#32).truncate 8
    let st1b : Pure.MallocngState := { st1 with bounces := st1.bounces.set (sc - 7) bNew }
    obtain ⟨hInv1b, hVa1b, _⟩ := updateBounce_preserves hInv1 hVa1 (k := sc - 7) bNew
    refine X86.Entails.trans ?_
      (as_b54_wp (st1 := st1b) (oldFlags := oldFlags)
        (A0 := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
               X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4))
        (A1 := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
               X86.ptsToUninit (ab 0 + 16#64) 8)
        hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048 (fun h39 => by omega)
        hInv1b hInit1 hVa1b hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0B47 hA1B47)
    have hExtraB : AllocatorExtraInv phys1 st1b = AllocatorExtraInv phys1 st1 := rfl
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bNew] ∗ _) ⊢ _
    rw [hExtraB, ← hBClose bNew]; sep_perm
  · simp only [↓reduceIte]
    refine X86.Entails.trans ?_
      (as_b54_wp (oldFlags := oldFlags)
        (A0 := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
               X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4))
        (A1 := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
               X86.ptsToUninit (ab 0 + 16#64) 8)
        hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048 (fun h39 => by omega)
        hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0B47 hA1B47)
    change (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗ _) ⊢ _
    sep_perm

/-- `B47 -> (B54 | B48 -> ...)`: when `7 ≤ sc ≤ 38`, load `bounces[sc - 7]` and `unmap_seq[sc - 7]`,
    spill to `ab 0 + 8` and `ab 0 + 0`, and dispatch to `B54` or `B48`. -/
private theorem as_b47_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 thresh64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc) (hLe38 : sc ≤ 38)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hThresh : thresh64 = BitVec.ofNat 64 (4 * cnt0))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 47
        [.int .w64 usage64, .int .w64 (st1.seq.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
         .int .w64 (BitVec.ofNat 64 (sc - 7)),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hBLen : st1.bounces.length = 32 := hInv1.2.2.2.2.2.2.1
  have hULen : st1.unmapSeq.length = 32 := hInv1.2.2.2.2.2.1
  have hSc7Lt : sc - 7 < 32 := by omega
  have hSext7 : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc - 7))) =
      BitVec.ofNat 64 (sc - 7) := by
    have hZ : BitVec.truncate 32 (BitVec.ofNat 64 (sc - 7)) = BitVec.ofNat 32 (sc - 7) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hZ]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · have h31 : (sc - 7).testBit 31 = false := Nat.testBit_lt_two_pow (by omega : sc - 7 < 2 ^ 31)
      have hi0 : (sc - 7).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : sc - 7 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h32, BitVec.msb_eq_getLsbD_last, BitVec.getElem_eq_testBit_toNat,
        Nat.mod_eq_of_lt (by omega : sc - 7 < 2 ^ 32), h31, hi0]
  have hBAddr : pl.atomAddr malloc_contextAtomId +
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc - 7))) + 0x370#64 =
      pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7) := by
    rw [hSext7, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (sc - 7)) 0x370#64, ← BitVec.add_assoc]
  have hUAddr : pl.atomAddr malloc_contextAtomId +
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc - 7))) + 0x350#64 =
      pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (sc - 7) := by
    rw [hSext7, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (sc - 7)) 0x350#64, ← BitVec.add_assoc]
  obtain ⟨Fb, hBOld, hBClose⟩ := allocCtx_focus_bounce_update
    (pl.atomAddr malloc_contextAtomId) st1 (k := sc - 7) (by omega) (by omega)
  let bVal : BitVec 8 := st1.bounces[sc - 7]'(by omega)
  obtain ⟨Fu, hUOld, _⟩ := allocCtx_focus_unmapSeq_update
    (pl.atomAddr malloc_contextAtomId) st1 (k := sc - 7) (by omega) (by omega)
  let uVal : BitVec 8 := st1.unmapSeq[sc - 7]'(by omega)
  have hAb0Split : X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) =
      (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗
       X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)) := by
    unfold X86.ptsToU64
    conv => lhs; rw [← List.take_append_drop 4 (AsmCore.leBytes64 (BitVec.ofNat 64 req))]
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
    simp [AsmCore.leBytes64]
  alloc_slot_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hBOld]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) (dq := .full) (bs := [bVal])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hBAddr)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0 + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by
    have hBack : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ Fb) =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st1 := hBOld.symm
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ Fb) ∗ _)) ?_
    rw [hBack, hUOld]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (sc - 7)) .full [uVal] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (sc - 7)) (dq := .full) (bs := [uVal])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hUAddr)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hAb0Split]; sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
  rw [ProofLib.V4.wpTerm_condBr_erased_eq]
  dsimp only [ProofLib.V4.envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.asBool, List.map, List.map_cons, List.map_nil]
  have hA0B47 :
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
       X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)) ⊢
      |==> X86.ptsToUninit (ab 0) 8 := by
    rw [alloca8_split_4_4 (ab 0)]
    have h1 : X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ⊢ |==> X86.ptsToUninit (ab 0) 4 := by
      simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes32 (uVal.zeroExtend 32))
    have h2 : X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ⊢
        |==> X86.ptsToUninit (ab 0 + 4#64) 4 := by
      simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 4#64)
        ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)
    exact X86.Entails.trans (X86.sepConj_mono h1 h2)
      (X86.Entails.trans (X86.bupd_frame_r _ _)
        (X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_l _ _)) (X86.bupd_idemp _)))
  have hA1B47 : ∀ v : BitVec 64,
      (X86.ptsToU64 (ab 0) .full v ∗
       (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
        X86.ptsToUninit (ab 0 + 16#64) 8)) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := fun v => by
    refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
      _ ⊢ (X86.ptsToU64 (ab 0) .full v ∗
           X86.ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (sc - 7)) ∗
           X86.ptsToUninit (ab 0 + 16#64) 8)) ?_
    exact alloca_reclaim_u64_u64 ab v (BitVec.ofNat 64 (sc - 7))
  refine X86.Entails.trans (by
    change (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (sc - 7)) .full [uVal] ∗ Fu) ∗ _)) ?_
    rw [← hUOld]; exact X86.Entails.rfl :
    _ ⊢ (AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗ _)) ?_
  rw [hSext7]
  cases (BitVec.zeroExtend 32 uVal &&& BitVec.zeroExtend 32 uVal == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_
      (as_b48_wp (oldFlags := oldFlags) hEnv hMmap hVmaMax hsc h7 hLe38 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048
        hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 rfl hA0B47 hA1B47)
    sep_perm
  · simp only [↓reduceIte]
    refine X86.Entails.trans ?_
      (as_b54_wp (oldFlags := oldFlags)
        (A0 := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (uVal.zeroExtend 32)) ∗
               X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4))
        (A1 := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 (sc - 7))) ∗
               X86.ptsToUninit (ab 0 + 16#64) 8)
        hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
        hUsage0 hUsage1 hThresh hCntEq hGt2048 (fun h39 => by omega)
        hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1 hA0B47 hA1B47)
    sep_perm

private theorem envGet_asBool_zero (b : Bool) (xs : List Val) :
    (envGet (.bool b :: xs) 0).asBool = b := rfl

/-- `B46 -> (B53 -> B54 | B47 -> (B54 | B48 -> (B54 | B49 -> B54)))`: read `ctx.seq`, optionally
    update `ctx.bounces[sc - 7]` when `7 ≤ sc ≤ 38`, and enter `B54`. -/
public theorem as_b46_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 thresh64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hThresh : thresh64 = BitVec.ofNat 64 (4 * cnt0))
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 46
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  obtain ⟨Fs, hSOld, _⟩ := allocCtx_focus_seq_update (pl.atomAddr malloc_contextAtomId) st1
  alloc_slot_enter; repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hSOld]; unfold X86.ptsToU8; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st1.seq] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 912#64) (dq := .full) (bs := [st1.seq])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym7])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased_eq (A := x86V4Arch)
    (b := (31#32 : BitVec 32).ult (BitVec.truncate 32 (BitVec.ofNat 64 sc + 0xfffffffffffffff9#64)))
    (tVs := [.int .w64 usage64, .int .w64 (BitVec.zeroExtend 64 st1.seq),
             .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
             .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
             .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
             .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
             .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
             .int .w64 (pl.atomAddr malloc_contextAtomId)])
    (eVs := [.int .w64 usage64, .int .w64 (BitVec.zeroExtend 64 st1.seq),
             .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
             .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
             .int .w64 (BitVec.ofNat 64 req), .int .w64 thresh64,
             .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc + 0xfffffffffffffff9#64))),
             .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
             .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
             .int .w64 (pl.atomAddr malloc_contextAtomId)])
    (envGet_asBool_zero _ _)
    (by dsimp only [ProofLib.V4.envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, List.map_cons, List.map_nil])
    (by dsimp only [ProofLib.V4.envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, List.map_cons, List.map_nil]) ?_
  have hTr7 : BitVec.truncate 32 (BitVec.ofNat 64 sc + 0xfffffffffffffff9#64) = BitVec.ofNat 32 (sc - 7) := by
    have h1 : (0xfffffffffffffff9#64 : BitVec 64).toNat = 2 ^ 64 - 7 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hTr7]
  have hSub7 : (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 (sc - 7)) = decide (38 < sc) := by
    rw [BitVec.ult_eq_decide]
    simp only [BitVec.toNat_ofNat]; by_cases h : 38 < sc <;> simp [h] <;> omega
  rw [hSub7]
  refine X86.Entails.trans (by
    have hBack := hSOld.symm; unfold X86.ptsToU8 at hBack; rw [← hBack]; sep_perm :
    _ ⊢ (X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
         (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
         sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
         FreeMetaRingSep st1.freeMetaRing ∗
         sepList MetaSlot st1.groups ∗
         sepList (GroupAt x86VmResources vg) st1.groups ∗
         X86.brkOwn st1.brkStart st1.brkCur ∗
         SlabPool x86VmResources vg phys1 slots1 ∗
         AllocatorExtraInv phys1 st1 ∗
         X86.ptsToU64 m .full 0#64 ∗
         X86.ptsToU64 (m + 8#64) .full 0#64 ∗
         X86.ptsToUninit (m + 16#64) 16 ∗
         X86.ptsToU64 (m + 32#64) .full oldFlags)) ?_
  by_cases hGt38 : 38 < sc
  · simp only [hGt38, decide_true, ↓reduceIte]
    -- `B53 -> B54`
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    refine as_b54_wp (oldFlags := oldFlags) (A0 := X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req))
      (A1 := X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8)
      hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
      hUsage0 hUsage1 hThresh hCntEq hGt2048 (fun _ => rfl)
      hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1
      (by simpa [X86.ptsToU64, AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 (BitVec.ofNat 64 req)))
      (fun v => by
        refine X86.Entails.trans (by sep_perm : _ ⊢ _) (alloca_reclaim_u64_uninit ab v))
  · simp only [hGt38, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hZ7 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc - 7)) = BitVec.ofNat 64 (sc - 7) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hZ7]
    exact as_b47_wp hEnv hMmap hVmaMax hsc h7 (by omega) hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
      hUsage0 hUsage1 hThresh hCntEq hGt2048
      hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1

/-- `B45 -> B46`: compute `threshold = 4 * cnt` and enter `B46`. -/
public theorem as_b45_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt0 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt0) (hCnt32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg phys1 slots1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 45
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt0), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hThreshEq : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt0 <<< 2)) =
      BitVec.ofNat 64 (4 * cnt0) :=
    (by decide : ∀ c : Fin 33,
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val <<< 2)) =
        BitVec.ofNat 64 (4 * c.val)) ⟨cnt0, by omega⟩
  alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
  exact as_b46_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
    hUsage0 hUsage1 hThreshEq hCntEq hGt2048
    hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1




end VerifiedLibraries.MallocngX86.AllocSlot
