/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V5.MidProg.Rules
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
import VerifiedLibraries.MallocngX86.Proofs.CertShards
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotMmap
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotNested
import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

/-!
# Verified Stock Musl 1.2.5 x86-64 `alloc_slot` (`AllocSlot`)

Closes the final atom (#19/19) of `VerifiedLibraries/MallocngX86`, proving
`public theorem alloc_slot_open_fnSpecAt` matching `MallocImplEnframe.allocSlotOpenFnSpec` over
arbitrary `pl : LinkPlacement` via ProofLib V5 (`AllocSlotCert`, strictly private), 6-shard
certificate lifting (`CertShards.l0L1BlocksOk_of_6shards`), and strong induction on
`Pure.allocSlotMaxDepth sc ≤ 6`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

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

/-! ## 1. Certificate Metadata, Alloca Helpers, & Return Block (`B34..B36`) -/

private theorem allocSlotCert_ccId :
    x86CertCallConvTable.lookup alloc_slotCert.ccId = some sysv6Ret2Cc := rfl

private theorem allocSlotCert_atom_id :
    alloc_slotCert.atom.id = alloc_slotAtomId := rfl

private theorem allocSlotCert_stackNeed :
    alloc_slotCert.stackNeed = 80 := by
  decide

private theorem allocSlotCert_frameSize :
    alloc_slotCert.frameSize = 72 := by
  decide

private theorem allocSlotCert_entry :
    alloc_slotCert.l2Fn.entry = 0 := by
  decide

private theorem allocSlotCert_allocas :
    alloc_slotCert.l2Fn.allocas = [{ size := 24, align := 8 }] := by
  decide

private theorem allocSlotCert_mach_len :
    alloc_slotCert.machCfg.blocks.length = 27 + 17 + 33 + 13 + 12 + 16 := by
  decide

private theorem allocSlotCert_l1_len :
    alloc_slotCert.l1Fn.blocks.length = 27 + 17 + 33 + 13 + 12 + 16 := by
  decide

private theorem allocSlotCert_no_callInd :
    alloc_slotCert.hasCallInd = false := by
  decide

private abbrev allocSlotFn : V4Fn :=
  L2.raiseFn .erased alloc_slotCert.l1Fn alloc_slotCert.l2Hints

private theorem allocSlotCert_l2Fn_eq :
    alloc_slotCert.l2Fn = allocSlotFn := rfl

private theorem allocSlotCert_no_switches :
    alloc_slotCert.switchSites = [] := by
  decide

private theorem allocSlotCert_callees_mem :
    ∀ c ∈ alloc_slotCert.callees,
      c.isGot = false ∧ c.isTail = false ∧
      c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
      ((c.symId = 3 ∧ c.ccId = ccSysv6 ∧ c.target = .sym "__malloc_alloc_meta" false) ∨
       (c.symId = 9 ∧ c.ccId = ccSysv6 ∧ c.target = .sym "__mmap" false) ∨
       (c.symId = 11 ∧ c.ccId = ccSysv6Ret2 ∧ c.target = .atom alloc_slotAtomId 0)) := by
  have hAll :
      (alloc_slotCert.callees.all fun c =>
        !c.isGot && !c.isTail &&
        (c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) == 0) &&
        ((c.symId == 3 && c.ccId == ccSysv6 && c.target == .sym "__malloc_alloc_meta" false) ||
         (c.symId == 9 && c.ccId == ccSysv6 && c.target == .sym "__mmap" false) ||
         (c.symId == 11 && c.ccId == ccSysv6Ret2 && c.target == .atom alloc_slotAtomId 0))) = true := by
    decide
  intro c hc
  have h := List.all_eq_true.mp hAll c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨hGot, hTail⟩, hOff0⟩, hCases⟩
  refine ⟨hGot, hTail, hOff0, ?_⟩
  rcases hCases with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.1, h1.2, h2⟩
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, h2⟩)
  · exact Or.inr (Or.inr ⟨h1.1, h1.2, h2⟩)

private theorem allocSlotCert_dataRefs_mem :
    ∀ d ∈ alloc_slotCert.dataRefs,
      d.isGot = false ∧
      ((d.symId = 1 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 0) ∨
       (d.symId = 2 ∧ d.target = .sym "__malloc_size_classes" false ∧ d.effAddend = 0) ∨
       (d.symId = 4 ∧ d.target = .atom small_cnt_tabAtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 5 ∧ d.target = .atom debruijn32_3108AtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 6 ∧ d.target = .atom med_cnt_tabAtomId 0 ∧ d.effAddend = 0) ∨
       (d.symId = 7 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 912) ∨
       (d.symId = 8 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 848) ∨
       (d.symId = 10 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 12) ∨
       (d.symId = 12 ∧ d.target = .sym "__malloc_context" false ∧ d.effAddend = 16)) := by
  have hAll :
      (alloc_slotCert.dataRefs.all fun d =>
        !d.isGot &&
        ((d.symId == 1 && d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
         (d.symId == 2 && d.target == .sym "__malloc_size_classes" false && d.effAddend == 0) ||
         (d.symId == 4 && d.target == .atom small_cnt_tabAtomId 0 && d.effAddend == 0) ||
         (d.symId == 5 && d.target == .atom debruijn32_3108AtomId 0 && d.effAddend == 0) ||
         (d.symId == 6 && d.target == .atom med_cnt_tabAtomId 0 && d.effAddend == 0) ||
         (d.symId == 7 && d.target == .sym "__malloc_context" false && d.effAddend == 912) ||
         (d.symId == 8 && d.target == .sym "__malloc_context" false && d.effAddend == 848) ||
         (d.symId == 10 && d.target == .sym "__malloc_context" false && d.effAddend == 12) ||
         (d.symId == 12 && d.target == .sym "__malloc_context" false && d.effAddend == 16))) = true := by
    decide
  intro d hd
  have h := List.all_eq_true.mp hAll d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨hGot, hCases⟩
  refine ⟨hGot, ?_⟩
  rcases hCases with (((((((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩
  · exact Or.inl ⟨a, b, c⟩
  · exact Or.inr (Or.inl ⟨a, b, c⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c⟩)))))))

/-- Bundled symbol-address equations for `alloc_slot`'s `envCtx`. -/
private structure AllocSlotSymEnv (pl : LinkPlacement) (envCtx : x86V4Arch.EnvCtx) : Prop where
  sym1 : x86V4Arch.symAddr envCtx 1 = pl.atomAddr malloc_contextAtomId
  sym2 : x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId
  sym4 : x86V4Arch.symAddr envCtx 4 = pl.atomAddr small_cnt_tabAtomId
  sym5 : x86V4Arch.symAddr envCtx 5 = pl.atomAddr debruijn32_3108AtomId
  sym6 : x86V4Arch.symAddr envCtx 6 = pl.atomAddr med_cnt_tabAtomId
  sym7 : x86V4Arch.symAddr envCtx 7 = pl.atomAddr malloc_contextAtomId + 912#64
  sym8 : x86V4Arch.symAddr envCtx 8 = pl.atomAddr malloc_contextAtomId + 848#64
  sym10 : x86V4Arch.symAddr envCtx 10 = pl.atomAddr malloc_contextAtomId + 12#64
  sym12 : x86V4Arch.symAddr envCtx 12 = pl.atomAddr malloc_contextAtomId + 16#64

/-- Persistent read-only tables needed by `alloc_slot`. -/
private abbrev AllocSlotROData (pl : LinkPlacement) : X86.SepProp :=
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_3108Atom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl

private instance allocSlotROData_pers (pl : LinkPlacement) :
    X86.SepPersistent (AllocSlotROData pl) := by
  unfold AllocSlotROData; infer_instance

private theorem rodata_dup_sc (pl : LinkPlacement) {s : Nat} (hs : s < 48) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * s)) .discarded
         (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits s)))) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_size_classes_u16 pl hs)))
    (X86.Entails.of_eq (by unfold X86.ptsToU16; exact X86.sepConj_comm _ _))

private theorem rodata_dup_db (pl : LinkPlacement) {i : Nat} (hi : i < 32) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 i) .discarded
         [Pure.debruijn32Bytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_debruijn32_3108_u8 pl hi))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

private theorem rodata_dup_small (pl : LinkPlacement) {i : Nat} (hi : i < 27) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
         [Pure.smallCntTabBytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _) (rodata_small_cnt_tab_u8 pl hi)))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

private theorem rodata_dup_med (pl : LinkPlacement) {i : Nat} (hi : i < 4) :
    AllocSlotROData pl ⊢
      (AllocSlotROData pl ∗
       X86.ptsTo (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 i) .discarded
         [Pure.medCntTabBytes.getD i 0#8]) :=
  X86.Entails.trans
    (X86.extract_pers (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (rodata_med_cnt_tab_u8 pl hi)))))
    (X86.Entails.of_eq (X86.sepConj_comm _ _))

/-- Root-`mmap` physical-memory cap for size class `sc` and request `req`, matching
    `Pure.allocSlotPhysNeed sc req` with `16 KiB` reserved for `__malloc_alloc_meta`. -/
private abbrev allocSlotRootMmapCap := allocSlotRootMmapCapPub

private theorem allocSlotRootMmapCap_add_16384_le (sc req : Nat) :
    16384 + allocSlotRootMmapCap sc req ≤ Pure.allocSlotPhysNeed sc req := by
  unfold allocSlotRootMmapCap allocSlotRootMmapCapPub Pure.allocSlotPhysNeed
  have hAlignEq : ∀ n, AsmCore.pageAlignUp n = AsmCore.Process.pageAlignUp n := fun n => by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE AsmCore.Process.pageAlignUp AsmCore.Obj.pageSize
    rfl
  split
  · omega
  · rw [hAlignEq]; simp only [Nat.min_def]; split <;> split <;> omega

private theorem rootMmap_pgLen_le_cap {sc req cnt0 pgLen : Nat}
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

/-- Return postcondition passed to `wpBlockTerm` across all `alloc_slot` blocks. -/
private abbrev AllocSlotRetPost (vg : VaGranularity) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (mode : AllocSlotMode) (sc req physAvail slotsAvail : Nat)
    (st0 : Pure.MallocngState) : List Val → X86.SepProp :=
  fun rets =>
    |==> (midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
          AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0 rets)

private theorem midAllocaRes_allocSlot_to_uninit24 (ab : AllocaId → BitVec 64) :
    midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ⊢ X86.ptsToUninit (ab 0) 24 := by
  rw [allocSlotCert_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem midAllocaRes_allocSlot_of_uninit24 (ab : AllocaId → BitVec 64) :
    X86.ptsToUninit (ab 0) 24 ⊢ midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  rw [allocSlotCert_allocas, ProofLib.Core.V5.midAllocaRes_singleton]
  refine X86.Entails.trans
    (X86.extract_pers (X86.ptsToUninit_va_bound (by decide : 0 < 24))) ?_
  refine X86.pure_sepConj_elim_left fun hVa => ?_
  have hU64 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by
    have hLim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := Nat.le_of_lt X86_USER_VA_LIMIT.isLt
    omega
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hU64 X86.Entails.rfl) ?_
  exact X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_emp _).symm)

private theorem alloca24_split (ab : AllocaId → BitVec 64) :
    X86.ptsToUninit (ab 0) 24 =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 16#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := ab 0) (n := 8) (m := 16) (by decide)
  have h2 := X86.ptsToUninit_add (addr := ab 0 + 8#64) (n := 8) (m := 8) (by decide)
  have ha : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  rw [ha] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem alloca8_split_4_4 (a : BitVec 64) :
    X86.ptsToUninit a 8 = (X86.ptsToUninit a 4 ∗ X86.ptsToUninit (a + 4#64) 4) := by
  have h := X86.ptsToUninit_add (addr := a) (n := 4) (m := 4) (by decide)
  exact h

private theorem alloca_reclaim_u64_uninit (ab : AllocaId → BitVec 64) (v0 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 v0)
  exact X86.Entails.trans (X86.sepConj_mono_left _ h0) (X86.bupd_frame_r _ _)

private theorem alloca_reclaim_u32_u64 (ab : AllocaId → BitVec 64) (v0 : BitVec 32) (v1 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ∗
     X86.ptsToUninit (ab 0 + 4#64) 4 ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split, alloca8_split_4_4 (ab 0)]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ⊢ |==> X86.ptsToUninit (ab 0) 4 := by
    simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes32 v0)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes64 v1)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v0) ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1)) ∗
         (X86.ptsToUninit (ab 0 + 4#64) 4 ∗ X86.ptsToUninit (ab 0 + 16#64) 8))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono h0 h1) (X86.bupd_sepConj _ _))) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

private theorem alloca_reclaim_u64_u64 (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 64) :
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ∗
     X86.ptsToUninit (ab 0 + 16#64) 8) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := by
  refine X86.Entails.trans ?_ (X86.bupd_mono (midAllocaRes_allocSlot_of_uninit24 ab))
  rw [alloca24_split]
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 v0)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 8#64) (AsmCore.leBytes64 v1)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (ab 0) .full (AsmCore.leBytes64 v0) ∗
          X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 v1)) ∗
         X86.ptsToUninit (ab 0 + 16#64) 8)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.sepConj_mono h0 h1) (X86.bupd_sepConj _ _))) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

/-- Shared `B36` (`ret [p0, p1]`) closure. -/
private theorem as_b36_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat} {st0 : Pure.MallocngState}
    {rIdx vUnused : BitVec 64} {A P : X86.SepProp}
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hP : P ⊢ AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
      [.int .w64 rIdx, .int .w64 vUnused]) :
    (A ∗ P) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 36 [.int .w64 rIdx, .int .w64 vUnused] := by
  wp_erased_enter_l2
  wp_erased_term
  exact X86.Entails.trans (X86.sepConj_mono hA hP) (X86.bupd_frame_r _ _)

/-- `B35 -> B36`: `a_ctz_32` via `debruijn32` lookup for `first = mask &&& (0 - mask)` (`mask ≠ 0`). -/
private theorem as_b35_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hgPos : gPos < st'.groups.length)
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hModePost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let mask := (st'.groups[gPos]'hgPos).availMask
    let first := mask &&& (0#32 - mask)
    (AllocSlotROData pl ∗ A ∗ PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 35 [.int .w64 (BitVec.zeroExtend 64 first)] := by
  intro mask first
  obtain ⟨hDbLt, hDbVal, _, _⟩ := debruijn32_ctz_lookup hNe
  have hFirstId : (0#32 - first) &&& first = first := by
    have hD := ctz32_double_lsb_and_sub hNe
    dsimp only at hD
    have hC : first = mask &&& (0#32 - mask) := rfl
    rw [hC, BitVec.and_comm mask (0#32 - mask)]
    exact hD.1
  let dbIdx := ((first * 0x076be629#32) >>> 27).toNat
  have hDbIdxEq :
      ((((0#32 - ((0#32 - mask) &&& mask)) &&& ((0#32 - mask) &&& mask)) * 0x076be629#32) >>> 27).toNat =
        dbIdx := by
    have hC : (0#32 - mask) &&& mask = first := BitVec.and_comm (0#32 - mask) mask
    rw [hC, hFirstId]
  rw [hDbIdxEq] at hDbLt hDbVal
  have hDbByte := rodata_dup_db pl hDbLt
  refine X86.Entails.trans (X86.sepConj_mono_left _ hDbByte) ?_
  wp_erased_enter_l2
  repeat wp_erased_pure
  have hAddr : (pl.atomAddr debruijn32_3108AtomId +
      BitVec.zeroExtend 64 ((((0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 first)) &&&
        BitVec.truncate 32 (BitVec.zeroExtend 64 first)) * 0x076be629#32) >>> 27)) =
      pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx := by
    have hT : BitVec.truncate 32 (BitVec.zeroExtend 64 first) = first := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hT, hFirstId]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [dbIdx, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) .discarded
           [Pure.debruijn32Bytes.getD dbIdx 0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded)
    (bs := [Pure.debruijn32Bytes.getD dbIdx 0#8])
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [hEnv.sym5, hAddr])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  have hIdxTr : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8))).truncate 32 =
      BitVec.ofNat 32 (Pure.ctz32Pure mask) := by
    have hT : (BitVec.zeroExtend 64 (BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8))).truncate 32 =
        BitVec.signExtend 32 (Pure.debruijn32Bytes.getD dbIdx 0#8) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hT]; exact hDbVal
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((A ∗ PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact as_b36_wp hA
    (allocSlotModeStrongPost_pack hgPos hIdxTr hOk hHead hTbl hLow hMono hModePost)

/-- `B34 -> B35 -> B36`: pop lowest set bit from `g.availMask ≠ 0#32` and return its index. -/
private theorem as_b34_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hgPos : gPos < st'.groups.length)
    (_hInv' : Pure.MallocngStateInv st') (hVa' : X86VaBounds st')
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hModePost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st'.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
     AllocatorExtraInv physRem st') ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 34
        [.int .w64 (BitVec.zeroExtend 64 g.availMask),
         .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         p3, p4, .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun _ => ?_
  have hMetaSplit := sepList_extract MetaSlot st'.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU32
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    rw [h24]; sep_perm
  rw [hMetaSplit, hMOpen]
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  obtain ⟨_, _, hPopEq, hFirstNe0'⟩ := debruijn32_ctz_lookup hNe
  have hTrMask : BitVec.truncate 32 (BitVec.zeroExtend 64 g.availMask) = g.availMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hFirstEq : (0#32 - g.availMask) &&& g.availMask = g.availMask &&& (0#32 - g.availMask) :=
    BitVec.and_comm _ _
  have hFirstNe0 : (g.availMask &&& (0#32 - g.availMask) == 0#32) = false := by
    rw [beq_eq_false_iff_ne, ← hFirstEq]; exact hFirstNe0'
  have hSubPop : g.availMask - (g.availMask &&& (0#32 - g.availMask)) = Pure.popLowestBit32 g.availMask := by
    rw [← hFirstEq]; exact hPopEq
  simp only [hTrMask, hFirstEq, hSubPop, hFirstNe0, Bool.false_eq_true, ↓reduceIte]
  let gPop : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask }
  have hMClose :
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.popLowestBit32 g.availMask)) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) = MetaSlot gPop := by
    unfold MetaSlot X86.ptsToU32; dsimp only [gPop]
    have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
    rw [h24]; sep_perm
  have hMetaSet : sepList MetaSlot (st'.groups.set gPos gPop) =
      (MetaSlot gPop ∗ sepList MetaSlot (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) := by
    have h := sepList_extract MetaSlot (st'.groups.set gPos gPop) gPos (by simp [hgPos])
    simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using h
  refine X86.Entails.trans ?_
    (as_b35_wp hEnv hgPos hNe hOk hHead hTbl hLow hMono hModePost hA)
  unfold PostPopUnlockedHeap
  refine X86.Entails.trans (by
    rw [hMetaSet, ← hMClose]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
         sepList MetaSlot (st'.groups.set gPos gPop) ∗
         sepList (GroupAt x86VmResources vg) st'.groups ∗
         sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
         FreeMetaRingSep st'.freeMetaRing ∗
         X86.brkOwn st'.brkStart st'.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st')) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  exact X86.pure_sepConj_intro_left hVa' X86.Entails.rfl


/-! ## 2. Active-Ring Path (`B1..B19`, `B25..B33`) -/

private theorem ptsToU64_split_lo16 (a v : BitVec 64) :
    X86.ptsToU64 a .full v =
      (X86.ptsTo a .full (AsmCore.leBytes16 (v.truncate 16)) ∗
       X86.ptsTo (a + 2#64) .full ((AsmCore.leBytes64 v).drop 2)) := by
  unfold X86.ptsToU64
  have hEq : AsmCore.leBytes64 v =
      AsmCore.leBytes16 (v.truncate 16) ++ (AsmCore.leBytes64 v).drop 2 := by
    simp only [AsmCore.leBytes64, AsmCore.leBytes16, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append]
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    · congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]; omega
  conv => lhs; rw [hEq]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes16, AsmCore.leBytes64])]
  simp [AsmCore.leBytes16]

private theorem ptsToU64_split_lo8 (a v : BitVec 64) :
    X86.ptsToU64 a .full v =
      (X86.ptsTo a .full [v.truncate 8] ∗
       X86.ptsTo (a + 1#64) .full ((AsmCore.leBytes64 v).drop 1)) := by
  unfold X86.ptsToU64
  have hEq : AsmCore.leBytes64 v = [v.truncate 8] ++ (AsmCore.leBytes64 v).drop 1 := by
    simp only [AsmCore.leBytes64, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append]
    rfl
  conv => lhs; rw [hEq]
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
  simp

private theorem ptsToU64_update_lo16 (a v : BitVec 64) (lo' : BitVec 16) :
    (X86.ptsTo a .full (AsmCore.leBytes16 lo') ∗
     X86.ptsTo (a + 2#64) .full ((AsmCore.leBytes64 v).drop 2)) =
      X86.ptsToU64 a .full ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64) := by
  rw [ptsToU64_split_lo16]
  have hMaskLo : ∀ j : Nat, j < 16 → (0xffffffffffff0000#64 : BitVec 64).getLsbD j = false :=
    fun j hj => (by decide : ∀ k : Fin 16, (0xffffffffffff0000#64 : BitVec 64).getLsbD k.val = false) ⟨j, hj⟩
  have hMaskHi : ∀ j : Nat, 16 ≤ j → j < 64 → (0xffffffffffff0000#64 : BitVec 64).getLsbD j = true :=
    fun j h1 h2 =>
      (by decide : ∀ k : Fin 64, 16 ≤ k.val → (0xffffffffffff0000#64 : BitVec 64).getLsbD k.val = true) ⟨j, h2⟩ h1
  have hLo : (((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64).truncate 16) = lo' := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, 
      hi]
  have hByteHi : ∀ k : Nat, 16 ≤ k → k + 8 ≤ 64 →
      BitVec.extractLsb' k 8 ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64) =
        BitVec.extractLsb' k 8 v := by
    intro k hk1 hk2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hLo0 : lo'.getLsbD (k + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, hi,
      hMaskHi (k + i) (by omega) (by omega), hLo0]
  have hDrop : (AsmCore.leBytes64 ((v &&& 0xffffffffffff0000#64) ||| lo'.zeroExtend 64)).drop 2 =
      (AsmCore.leBytes64 v).drop 2 := by
    simp only [AsmCore.leBytes64, List.drop_succ_cons, List.drop_zero,
      hByteHi 16 (by decide) (by decide), hByteHi 24 (by decide) (by decide),
      hByteHi 32 (by decide) (by decide), hByteHi 40 (by decide) (by decide),
      hByteHi 48 (by decide) (by decide), hByteHi 56 (by decide) (by decide)]
  rw [hLo, hDrop]

private theorem packMetaFlags_lo16_sc {lastIdx : Nat} {freeable : Bool} {sc mapPages : Nat}
    (hLast : lastIdx < 32) (hsc : sc < 48) :
    let flags := Pure.packMetaFlags lastIdx freeable sc mapPages
    let u16 := flags.truncate 16
    ((((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
        (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32) &&& 0x3f#32) : BitVec 32) =
      BitVec.ofNat 32 sc := by
  dsimp only [Pure.packMetaFlags]
  have hStep : ∀ (u16 : BitVec 16),
      (((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
          (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32) &&& 0x3f#32) =
      ((u16 >>> 6).zeroExtend 32 &&& 0x3f#32) := by
    intro u16
    have hIns : (bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
        (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 16 = u16 >>> 6 :=
      ProofLib.V4.trunc_w16_insertBits_low16 _ _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hk : i < 6
    · have h1 : ((bvInsertBits 0 16 (BitVec.zeroExtend 64 u16)
          (BitVec.zeroExtend 64 (u16 >>> 6))).truncate 32).getLsbD i =
          (u16 >>> 6).getLsbD i := by
        have h := congrArg (fun x : BitVec 16 => x.getLsbD i) hIns
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
          show i < 16 by omega, hi, decide_true, Bool.true_and] at h ⊢
        exact h
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, h1]
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    · have h0 : (0x3f#32 : BitVec 32).getLsbD i = false :=
        (by decide : ∀ j : Fin 32, 6 ≤ j.val → (0x3f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ (by dsimp; omega)
      simp [BitVec.getLsbD_and, h0]
  rw [hStep, Nat.mod_eq_of_lt hLast, Nat.mod_eq_of_lt (by omega : sc < 64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hk : i < 6
  · have hMask : (0x3f#32 : BitVec 32).getLsbD i = true :=
      (by decide : ∀ j : Fin 6, (0x3f#32 : BitVec 32).getLsbD j.val = true) ⟨i, hk⟩
    have hmp0 : ((BitVec.ofNat 64 mapPages <<< 12) : BitVec 64).getLsbD (6 + i) = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬ (12 ≤ 6 + i) by omega]
    have hfr0 : ((if freeable then 32#64 else 0#64) : BitVec 64).getLsbD (6 + i) = false := by
      cases freeable
      · simp
      · exact (by decide : ∀ j : Fin 6, (32#64 : BitVec 64).getLsbD (6 + j.val) = false) ⟨i, hk⟩
    have hl0 : (BitVec.ofNat 64 lastIdx).getLsbD (6 + i) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 64)]
      have hPow : 32 ≤ 2 ^ (6 + i) :=
        Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow (by omega)
    simp only [BitVec.getLsbD_and, hMask, Bool.and_true, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and, 
      show 6 + i < 16 by omega, BitVec.getLsbD_or,
      hmp0, hfr0, hl0, Bool.false_or, Bool.or_false]
    exact (by decide : ∀ (s : Fin 48) (j : Fin 6),
      (BitVec.ofNat 64 s.val <<< 6).getLsbD (6 + j.val) = (BitVec.ofNat 32 s.val).getLsbD j.val) ⟨sc, hsc⟩ ⟨i, hk⟩
  · have hMask : (0x3f#32 : BitVec 32).getLsbD i = false :=
      (by decide : ∀ j : Fin 32, 6 ≤ j.val → (0x3f#32 : BitVec 32).getLsbD j.val = false) ⟨i, hi⟩ (by dsimp; omega)
    have hs0 : (BitVec.ofNat 32 sc).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
      have hPow : 64 ≤ 2 ^ i :=
        Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow (by omega)
    simp [BitVec.getLsbD_and, hMask, hs0]

private theorem packMetaFlags_lo8_parts {lastIdx : Nat} {freeable : Bool} {sc mapPages : Nat}
    (hLast : lastIdx < 32) :
    let flags := Pure.packMetaFlags lastIdx freeable sc mapPages
    let b0 := flags.truncate 8
    ((b0.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 lastIdx) ∧
    ((2#32 <<< ((b0.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 lastIdx) ∧
    (((b0.zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) = !freeable) := by
  have hb0 : (Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8 =
      BitVec.ofNat 8 lastIdx ||| (if freeable then 32#8 else 0#8) ||| (BitVec.ofNat 8 (sc % 4) <<< 6) := by
    unfold Pure.packMetaFlags
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmp : ((BitVec.ofNat 64 mapPages <<< 12) : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD_shiftLeft, show ¬ (12 ≤ i) by omega]
    have hfr : ((if freeable then 32#64 else 0#64) : BitVec 64).getLsbD i =
        ((if freeable then 32#8 else 0#8) : BitVec 8).getLsbD i := by
      cases freeable
      · simp
      · exact (by decide : ∀ k : Fin 8, (32#64 : BitVec 64).getLsbD k.val = (32#8 : BitVec 8).getLsbD k.val) ⟨i, hi⟩
    have hscB : ((BitVec.ofNat 64 (sc % 64) <<< 6) : BitVec 64).getLsbD i =
        ((BitVec.ofNat 8 (sc % 4) <<< 6) : BitVec 8).getLsbD i := by
      simp only [BitVec.getLsbD_shiftLeft, show i < 64 by omega, hi, decide_true, Bool.true_and]
      by_cases h6 : i < 6
      · simp [h6]
      · simp only [h6, BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.testBit_mod_two_pow, show i - 6 < 64 by omega, show i - 6 < 8 by omega,
          decide_true, Bool.true_and]
        have h64 : (64 : Nat) = 2 ^ 6 := rfl
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h64, h4, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        simp [show i - 6 < 6 by omega, show i - 6 < 2 by omega]
    have hlB : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = (BitVec.ofNat 8 lastIdx).getLsbD i := by
      rw [Nat.mod_eq_of_lt hLast]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.testBit_mod_two_pow, show i < 64 by omega, hi, decide_true, Bool.true_and]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and, hmp, hfr, hscB, hlB, Bool.or_false]
  have hfin : ∀ (l : Fin 32) (fr : Bool) (s2 : Fin 4),
      let b0 := BitVec.ofNat 8 l.val ||| (if fr then 32#8 else 0#8) ||| (BitVec.ofNat 8 s2.val <<< 6)
      ((b0.zeroExtend 32 &&& 0x1f#32) = BitVec.ofNat 32 l.val) ∧
      ((2#32 <<< ((b0.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 l.val) ∧
      (((b0.zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) = !fr) := by
    decide
  dsimp only
  rw [hb0]
  exact hfin ⟨lastIdx, hLast⟩ freeable ⟨sc % 4, Nat.mod_lt _ (by decide)⟩

private theorem bv32_toInt_ofNat {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hn : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hn]
  simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]

/-- `B31 -> (B34 | B32 -> (B34 | B33 -> B34))`: decay `ctx.bounces[sc - 7]` when `7 ≤ sc ≤ 38`,
    then enter `B34` to pop the lowest set bit from `g.availMask ≠ 0`. -/
private theorem as_b31_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st' : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hgPos : gPos < st'.groups.length)
    (hInv' : Pure.MallocngStateInv st') (hVa' : X86VaBounds st')
    (hgSc : (st'.groups[gPos]'hgPos).sc = sc)
    (hNe : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st')
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st')
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st'.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
     AllocatorExtraInv physRem st') ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 31
        [.int .w64 (BitVec.zeroExtend 64 g.availMask),
         .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         p3, p4, .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hMetaSplit := sepList_extract MetaSlot st'.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo16 (g.metaAddr + 32#64) flags]; sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
        ((X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask) ∗
         sepList MetaSlot (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st'.groups ∗
        sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
        FreeMetaRingSep st'.freeMetaRing ∗
        X86.brkOwn st'.brkStart st'.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  have hScRead := packMetaFlags_lo16_sc (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
    (by rw [hgSc]; exact hsc)
  rw [hgSc] at hScRead
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flags.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  wp_erased_term
  have hReadEq : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
      (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
      BitVec.ofNat 32 sc := by
    dsimp only [flags]; rw [hgSc]; exact hScRead
  simp only [BitVec.truncate, hReadEq]
  refine X86.Entails.trans (by
    change (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _) ⊢ _
    rw [hUOpen]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
         AllocatorExtraInv physRem st')) ?_
  by_cases hIn : 7 ≤ sc ∧ sc ≤ 38
  · have hUgtFalse : (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 sc - 7#32) = false := by
      have hfin : ∀ s : Fin 48, 7 ≤ s.val → s.val ≤ 38 →
          (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 s.val - 7#32) = false := by decide
      exact hfin ⟨sc, hsc⟩ hIn.1 hIn.2
    simp only [hUgtFalse, Bool.false_eq_true, ↓reduceIte]
    -- `B32`: read `ctx.bounces[sc - 7]`
    have hBLen : st'.bounces.length = 32 := hInv'.2.2.2.2.2.2.1
    have hIdxLt : sc - 7 < st'.bounces.length := by omega
    obtain ⟨Fb, hCtxOpen, hCtxClose⟩ :=
      allocCtx_focus_bounce_update (pl.atomAddr malloc_contextAtomId) st' hIdxLt (by omega)
    let bVal : BitVec 8 := st'.bounces[sc - 7]'hIdxLt
    have hSextSub : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc - 7#32))) =
        BitVec.ofNat 64 (sc - 7) := by
      have hfin : ∀ s : Fin 48, 7 ≤ s.val → s.val ≤ 38 →
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.val - 7#32))) =
            BitVec.ofNat 64 (s.val - 7) := by decide
      exact hfin ⟨sc, hsc⟩ hIn.1 hIn.2
    have hBAddr : pl.atomAddr malloc_contextAtomId +
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc - 7#32))) + 0x370#64 =
        pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7) := by
      rw [hSextSub]; bv_omega
    have hUOpenB : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗
         (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ Fb ∗
          sepList MetaSlot st'.groups ∗
          sepList (GroupAt x86VmResources vg) st'.groups ∗
          sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
          FreeMetaRingSep st'.freeMetaRing ∗
          X86.brkOwn st'.brkStart st'.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem)) := by
      unfold UnlockedHeapInv; rw [hCtxOpen]; sep_perm
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hUOpenB]; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [bVal] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) (dq := .full) (bs := [bVal])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]; exact hBAddr)
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    by_cases hb0 : bVal = 0#8
    · rw [hb0] at hUOpenB ⊢
      simp only [beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans (by
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [0#8] ∗ _) ⊢ _
        rw [hUOpenB]; sep_perm :
        _ ⊢ (AllocSlotROData pl ∗ A ∗
             UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
             AllocatorExtraInv physRem st')) ?_
      exact as_b34_wp hEnv hgPos hInv' hVa' hNe hOk hHead hTbl hLow hMono
        (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req hRel) hA
    · have hbNe : (bVal == 0#8) = false := beq_false_of_ne hb0
      simp only [hbNe, Bool.false_eq_true, ↓reduceIte]
      -- `B33`: decrement `ctx.bounces[sc - 7]` by 1
      wp_erased_enter_l2
      repeat wp_erased_pure
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7))
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]; exact hBAddr)
        (by simp [MemW.bytes]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      let b' : BitVec 8 := ((bVal.zeroExtend 64).truncate 32 - 1#32).truncate 8
      let st'' : Pure.MallocngState := { st' with bounces := st'.bounces.set (sc - 7) b' }
      obtain ⟨hInv'', hVa'', _⟩ := updateBounce_preserves hInv' hVa' (k := sc - 7) b'
      have hOk'' : Pure.AllocSlotPostOk sc req st'' gPos := by
        have hFit : req + 4 ≤ (st'.groups[gPos]'hgPos).stride := by
          rcases hOk with ⟨_, _, _, _, hF⟩ | ⟨st1, ma, ga, mp, hdr3, hW, hStEq, hPosEq⟩
          · exact hF
          · subst hStEq hPosEq
            have hGet : (Pure.insertRootMmapGroupState st1 sc
                (Pure.mkRootMmapGroup st1 ma ga sc 0 0 mp hdr3)).groups[st1.groups.length]'hgPos =
                Pure.mkRootMmapGroup st1 ma ga sc 0 0 mp hdr3 := by
              simp [Pure.insertRootMmapGroupState]
            rw [hGet]
            exact hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact Pure.AllocSlotPostOk.of_inv hInv'' hgPos hgSc hNe hFit
      have hExtraEq : AllocatorExtraInv physRem st'' = AllocatorExtraInv physRem st' := rfl
      refine X86.Entails.trans ?_
        (as_b34_wp (physRem := physRem) (slotsRem := slotsRem) (st' := st'') hEnv hgPos hInv'' hVa'' hNe hOk''
          hHead hTbl hLow hMono
          (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req
                (AllocSlotPreActRel_set_bounces hRel (st'.bounces.set (sc - 7) b'))) hA)
      unfold UnlockedHeapInv
      change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 880#64 + BitVec.ofNat 64 (sc - 7)) .full [b'] ∗ _) ⊢ _
      rw [hExtraEq]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun _ => ?_
      refine X86.Entails.trans (by
        change _ ⊢ (AllocSlotROData pl ∗ A ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) { st' with bounces := st'.bounces.set (sc - 7) b' } ∗
              sepList MetaSlot st'.groups ∗
              sepList (GroupAt x86VmResources vg) st'.groups ∗
              sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
              FreeMetaRingSep st'.freeMetaRing ∗
              X86.brkOwn st'.brkStart st'.brkCur ∗
              SlabPool x86VmResources vg physRem slotsRem) ∗
             AllocatorExtraInv physRem st')
        rw [← hCtxClose b']; sep_perm :
        _ ⊢ (AllocSlotROData pl ∗ A ∗
             (AllocCtx (pl.atomAddr malloc_contextAtomId) st'' ∗
              sepList MetaSlot st''.groups ∗
              sepList (GroupAt x86VmResources vg) st''.groups ∗
              sepList (MetaAreaAt x86VmResources vg st''.secret) st''.metaAreas ∗
              FreeMetaRingSep st''.freeMetaRing ∗
              X86.brkOwn st''.brkStart st''.brkCur ∗
              SlabPool x86VmResources vg physRem slotsRem) ∗
             AllocatorExtraInv physRem st')) ?_
      exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨hInv'', hVa''⟩ X86.Entails.rfl)))
  · have hUgtTrue : (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 sc - 7#32) = true := by
      have hfin : ∀ s : Fin 48, ¬ (7 ≤ s.val ∧ s.val ≤ 38) →
          (0x1f#32 : BitVec 32).ult (BitVec.ofNat 32 s.val - 7#32) = true := by decide
      exact hfin ⟨sc, hsc⟩ hIn
    simp only [hUgtTrue, ↓reduceIte]
    exact as_b34_wp hEnv hgPos hInv' hVa' hNe hOk hHead hTbl hLow hMono
      (by rw [hPeq, hSeq]; exact AllocSlotModePost_of_preActRel mode sc req hRel) hA

/-- `B14 -> B16 -> B17 -> B18 -> B31`: activate head group `g` (possibly after `B30` bumped
    `[g.groupAddr + 8]` to `newActive`), transferring `freedMask & fullSlotMask32 newActive`
    into `availMask` via atomic CAS, and enter `B31`. -/
private theorem as_b14_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos newActive : Nat}
    {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hActGe : (st1.groups[gPos]'hgPos).activeIdx ≤ newActive)
    (hActLe : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hMaskNe : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    let gAct := { g with activeIdx := newActive }
    (AllocSlotROData pl ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     sepList MetaSlot st1.groups ∗
     sepList (GroupAt x86VmResources vg) (st1.groups.set gPos gAct) ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 14
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g gAct
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hActLe' : newActive ≤ g.lastIdx := hActLe
  have hNewLt : newActive < 32 := by omega
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hAv0]
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ X86.ptsTo (g.metaAddr + 32#64) .full _) = _
    sep_perm
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hGrpSplit : sepList (GroupAt x86VmResources vg) (st1.groups.set gPos gAct) =
      (GroupActiveIdxAt gAct ∗ Fg ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    rw [← sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos gAct, ← hGClose newActive,
      X86.sepConj_assoc]
  rw [hMetaSplit, hMOpen, hGrpSplit]
  -- Open `GroupActiveIdxAt gAct` once to obtain `actByte` with `actByte &&& 0x1f = newActive % 32`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt gAct ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open gAct hNewLt)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun actByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜actByte &&& 0x1f#8 = BitVec.ofNat 8 (gAct.activeIdx % 32) ∧
          (0 < gAct.mapPages → actByte = BitVec.ofNat 8 gAct.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_
  have hReAct : X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ⊢ GroupActiveIdxAt gAct := by
    unfold GroupActiveIdxAt
    by_cases hMp : 0 < gAct.mapPages
    · simp only [hMp, ↓reduceIte]; rw [hActMp hMp]; exact X86.Entails.rfl
    · simp only [hMp, ↓reduceIte]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
      exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
  obtain ⟨hShl2, _⟩ := shl2_activeByte_eq hNewLt hActMask
  have hMaskEq : (((2#32 <<< ((actByte.zeroExtend 32).toNat % 32)).zeroExtend 64 +
      0xffffffffffffffff#64).truncate 32) = Pure.fullSlotMask32 newActive := by
    rw [hShl2]
    have hZ : (BitVec.ofNat 32 newActive) = (BitVec.ofNat 8 newActive).zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : newActive < 256), Nat.mod_eq_of_lt (by omega : newActive < 2 ^ 32)]
    have hM := activate_mask_eq_fullSlotMask32 hNewLt
    rw [← hZ] at hM; exact hM
  have hNegEq : (0#32 - (2#32 <<< ((actByte.zeroExtend 32).toNat % 32))) =
      ~~~Pure.fullSlotMask32 newActive := by
    rw [hShl2]
    have hfin : ∀ a : Fin 32, 0#32 - (2#32 <<< BitVec.ofNat 32 a.val) =
        ~~~Pure.fullSlotMask32 a.val := by decide
    exact hfin ⟨newActive, hNewLt⟩
  -- `B14`: load `avail_mask` (`= 0`) -> `B16`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 0#32)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B16`: load `g.groupAddr` (`m+16`), load `actByte` (`g+8`), compute `mask` & `negMask` -> `B17`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [actByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, hMaskEq, hNegEq]
  -- `B17`: load `freedMask` (`m+28`), atomic CAS `m+28` to `freedMask &&& ~~~fullSlotMask32 newActive` -> `B18`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  have hTrNeg : BitVec.truncate 32 (BitVec.zeroExtend 64 (~~~Pure.fullSlotMask32 newActive)) =
      ~~~Pure.fullSlotMask32 newActive := by apply BitVec.eq_of_toNat_eq; simp
  refine as_cas32_eq (a := g.metaAddr + 28#64) (oldV := g.freedMask)
    (desV := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some])
    (by simp [envGet, List.getD, Option.getD_some, hTrNeg]) ?_
  repeat wp_erased_pure
  wp_erased_term
  have hCasDone : (g.freedMask != g.freedMask) = false := by simp
  have hTrSelf : BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) = g.freedMask := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [beq_self_eq_true, ↓reduceIte, hTrSelf, hCasDone, Bool.false_eq_true]
  -- `B18`: store `fullSlotMask32 newActive &&& g.freedMask` into `m+24`, branch to `B31`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  have hTrMask : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.fullSlotMask32 newActive)) =
      Pure.fullSlotMask32 newActive := by apply BitVec.eq_of_toNat_eq; simp
  have hNewAvNe : (Pure.fullSlotMask32 newActive &&& g.freedMask != 0#32) = true := by
    simp [g, hMaskNe]
  rw [hTrMask, hTrSelf, hNewAvNe]
  simp only [↓reduceIte]
  -- Transition pure state to `st2 = Pure.activateHeadGroupState st1 gPos newActive`
  let st2 := Pure.activateHeadGroupState st1 gPos newActive
  obtain ⟨gidA, restA, gPosA, hgPosA, hRingA, hGidA, _, hHeadA, _, _, _⟩ :=
    activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
  have hpEqA : gPosA = gPos := Pure.nodup_map_getElem_eq
    hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPosA hgPos (hHeadA.trans hHead1)
  subst gPosA
  obtain ⟨hActInv, hActTbl⟩ := Pure.activateHeadGroup_inv hInv1 hsc hgPos hRingA hGidA hAv0 hActGe hActLe hMaskNe
  have hVa2 : X86VaBounds st2 := x86VaBounds_activateHeadGroup hVa1
  have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
    allocatorExtraInv_activateHeadGroup
  have hCtx2 : AllocCtx (pl.atomAddr malloc_contextAtomId) st2 =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st1 :=
    allocCtx_activateHeadGroup_eq _ st1 hgPos
  have hgPos2 : gPos < st2.groups.length := by
    simp [st2, Pure.activateHeadGroupState, hgPos]
  have hG2 : st2.groups[gPos]'hgPos2 =
      { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
    have hSet : st2.groups = st1.groups.set gPos { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
      dsimp only [st2, Pure.activateHeadGroupState, g]
      rw [List.getElem?_eq_getElem hgPos]
      have hNeg : (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) = ~~~Pure.fullSlotMask32 newActive :=
        (by decide : ∀ a : Fin 32, 0#32 - (2#32 <<< BitVec.ofNat 32 a.val) = ~~~Pure.fullSlotMask32 a.val)
          ⟨newActive, hNewLt⟩
      simp only [hNeg]
    have hOpt : st2.groups[gPos]? = some { g with
        activeIdx := newActive
        availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
        freedMask := g.freedMask &&& ~~~Pure.fullSlotMask32 newActive } := by
      rw [hSet, List.getElem?_set_self hgPos]
    rw [List.getElem?_eq_getElem hgPos2] at hOpt
    exact Option.some.inj hOpt
  have hHead2 : activeRingHead st2 sc = (st2.groups[gPos]'hgPos2).metaAddr := by
    have hEqHead : activeRingHead st2 sc = activeRingHead st1 sc := by
      unfold activeRingHead st2 Pure.activateHeadGroupState
      simp only [List.getElem?_eq_getElem hgPos]
      cases (st1.activeRings.getD sc []).head? with
      | none => rfl
      | some gid =>
        have hF : ∀ gs : List Pure.GroupDesc, ∀ i (hi : i < gs.length) g',
            g'.groupId = (gs[i]'hi).groupId → g'.metaAddr = (gs[i]'hi).metaAddr →
            (match (gs.set i g').find? (fun x => x.groupId == gid) with
             | some x => x.metaAddr | none => 0#64) =
            (match gs.find? (fun x => x.groupId == gid) with
             | some x => x.metaAddr | none => 0#64) := by
          intro gs; induction gs with
          | nil => intro _ hi; nomatch hi
          | cons x xs ih =>
            intro i hi g' hId hMa
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero] at hId hMa
              simp only [List.set_cons_zero, List.find?_cons, hId]
              cases x.groupId == gid
              · rfl
              · exact hMa
            | succ n =>
              simp only [List.set_cons_succ, List.find?_cons]
              cases x.groupId == gid
              · exact ih n (Nat.lt_of_succ_lt_succ hi) g' hId hMa
              · rfl
        exact hF st1.groups gPos hgPos _ rfl rfl
    rw [hEqHead, hHead1, hG2]
  have hG2Sc : (st2.groups[gPos]'hgPos2).sc = sc := by rw [hG2]; exact hgSc
  have hG2Av : (st2.groups[gPos]'hgPos2).availMask = Pure.fullSlotMask32 newActive &&& g.freedMask := by
    rw [hG2]
  have hG2Ne : (st2.groups[gPos]'hgPos2).availMask ≠ 0#32 := by rw [hG2Av]; exact hMaskNe
  have hG2Str : Pure.sizeClassStride sc ≤ (st2.groups[gPos]'hgPos2).stride :=
    group_stride_ge_of_mask_ne hActInv (List.getElem_mem hgPos2) hsc hG2Sc (Or.inl hG2Ne)
  have hOk2 : Pure.AllocSlotPostOk sc req st2 gPos :=
    Pure.AllocSlotPostOk.of_inv hActInv hgPos2 hG2Sc hG2Ne (Nat.le_trans hReqFit hG2Str)
  have hTbl2 : st2.allocTable = st0.allocTable := hActTbl.trans hTbl
  have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := by
    simpa [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos] using hLow
  have hMono2 : Pure.AllocSlotMetaMono st0 st2 := by
    simpa [Pure.AllocSlotMetaMono, st2, Pure.activateHeadGroupState,
      List.getElem?_eq_getElem hgPos] using hMono
  have hMClose2 :
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 newActive &&& g.freedMask)) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) =
      MetaSlot (st2.groups[gPos]'hgPos2) := by
    rw [hG2]; unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    change _ = (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ X86.ptsTo (g.metaAddr + 32#64) .full _)
    sep_perm
  have hMetaSet2 : sepList MetaSlot st2.groups =
      (MetaSlot (st2.groups[gPos]'hgPos2) ∗
       sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    have hSet : st2.groups = st1.groups.set gPos (st2.groups[gPos]'hgPos2) := by
      simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
    have hM := sepList_set MetaSlot st1.groups gPos hgPos (st2.groups[gPos]'hgPos2)
    rw [← hSet] at hM; exact hM.symm
  have hGrpSet2 : sepList (GroupAt x86VmResources vg) st2.groups =
      (GroupActiveIdxAt gAct ∗ Fg ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) := by
    have hEqG : GroupAt x86VmResources vg (st2.groups[gPos]'hgPos2) = GroupAt x86VmResources vg gAct := by
      rw [hG2]; rfl
    have hSet : st2.groups = st1.groups.set gPos (st2.groups[gPos]'hgPos2) := by
      simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
    have hG := sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos (st2.groups[gPos]'hgPos2)
    rw [← hSet, hEqG, ← hGClose newActive, X86.sepConj_assoc] at hG
    exact hG.symm
  have hTarget := as_b31_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode)
    (p3 := .int .w64 (BitVec.zeroExtend 64
      (g.freedMask &&& BitVec.truncate 32 (BitVec.zeroExtend 64 (~~~Pure.fullSlotMask32 newActive)))))
    (p4 := .int .w64 (g.metaAddr + 28#64))
    (st' := st2) hEnv hsc hgPos2 hActInv hVa2 hG2Sc hG2Ne hOk2 hHead2
    hTbl2 hLow2 hMono2 hPeq hSeq
    (AllocSlotPreActRel_activate hInv1 hRel hgPos hAv0 hActLe hMaskNe) hA
  dsimp only at hTarget
  rw [hG2Av, show (st2.groups[gPos]'hgPos2).metaAddr = g.metaAddr by rw [hG2]] at hTarget
  refine X86.Entails.trans ?_ hTarget
  unfold UnlockedHeapInv
  rw [hCtx2, hExtra2, hMetaSet2, hGrpSet2, ← hMClose2]
  have hSecretEq : st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
      st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧
      st2.brkCur = st1.brkCur := by
    simp [st2, Pure.activateHeadGroupState, List.getElem?_eq_getElem hgPos]
  rw [hSecretEq.1, hSecretEq.2.1, hSecretEq.2.2.1, hSecretEq.2.2.2.1, hSecretEq.2.2.2.2]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         (AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
          (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 newActive &&& g.freedMask)) ∗
           X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
           X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (g.freedMask &&& ~~~Pure.fullSlotMask32 newActive)) ∗
           (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
            X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
            X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
              (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) ∗
          sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗
          GroupActiveIdxAt gAct ∗ Fg ∗
          sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
          FreeMetaRingSep st1.freeMetaRing ∗
          X86.brkOwn st1.brkStart st1.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem) ∗
         AllocatorExtraInv physRem st1)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))
  refine X86.pure_sepConj_intro_left ⟨hActInv, hVa2⟩ ?_
  sep_perm

/-! ### Page-Cross `active_idx` Bump (`B27 -> B29 <-> B28 -> B30 -> B14`) -/

private def bumpExitsAux (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpExitsAux stride n w2 else true

private def bumpChunk (stride : BitVec 32) : Nat → BitVec 32 → Option (BitVec 32)
  | 0, w1 => some w1
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpChunk stride n w2 else none

private def bumpChunksExit (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | c + 1, w1 =>
      match bumpChunk stride 16 w1 with
      | none => true
      | some w1' => bumpChunksExit stride c w1'

private theorem bumpChunk_sound (stride : BitVec 32) :
    ∀ (m k : Nat) (w1 : BitVec 32),
      (match bumpChunk stride m w1 with
       | none => true
       | some w1' => bumpExitsAux stride k w1') = true →
      bumpExitsAux stride (m + k) w1 = true
  | 0, k, w1, h => by simpa [bumpChunk] using h
  | m + 1, k, w1, h => by
      unfold bumpChunk at h
      rw [Nat.succ_add]
      unfold bumpExitsAux
      dsimp only at h ⊢
      cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
      · rfl
      · simp only [hsle, ↓reduceIte] at h ⊢
        exact bumpChunk_sound stride m k (stride + w1) h

private theorem bumpChunksExit_sound (stride : BitVec 32) :
    ∀ (c : Nat) (w1 : BitVec 32),
      bumpChunksExit stride c w1 = true →
      bumpExitsAux stride (16 * c) w1 = true
  | 0, _, h => by simp [bumpChunksExit] at h
  | c + 1, w1, h => by
      unfold bumpChunksExit at h
      have hmul : 16 * (c + 1) = 16 + 16 * c := by omega
      rw [hmul]
      apply bumpChunk_sound stride 16 (16 * c) w1
      cases hch : bumpChunk stride 16 w1 with
      | none => rfl
      | some w1' =>
          rw [hch] at h
          exact bumpChunksExit_sound stride c w1' h

private def bumpExits256ForPair (s : Fin 47) (oldAct : Fin 31) : Bool :=
  let stride : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride (s.val + 1))
  bumpChunksExit stride 16 (BitVec.ofNat 32 (oldAct.val + 2) * stride + 0x10#32)

private theorem bumpExits256_fin (s : Fin 47) (oldAct : Fin 31) :
    bumpExits256ForPair s oldAct = true := by
  revert s oldAct; decide

private theorem bumpExitsAux_256 {sc oldAct : Nat} (hscPos : 1 ≤ sc) (hsc : sc < 48) (hOld : oldAct < 31) :
    let stride : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride sc)
    bumpExitsAux stride 256 (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32) = true := by
  have h := bumpChunksExit_sound _ 16 _ (bumpExits256_fin ⟨sc - 1, by omega⟩ ⟨oldAct, hOld⟩)
  simpa [Nat.sub_add_cancel hscPos] using h

private theorem as_b29_loop_wp {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {req64 gAddr mAddr sc64 ctxAddr : BitVec 64} {stride : BitVec 32} {F : X86.SepProp} :
    ∀ (fuel c : Nat) (w1 : BitVec 32),
      c + fuel < 2 ^ 32 →
      bumpExitsAux stride fuel w1 = true →
      (∀ c' : Nat, c ≤ c' → c' ≤ c + fuel →
        F ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 30
          [.int .w64 req64, .int .w64 gAddr, .int .w64 ((BitVec.ofNat 32 c').zeroExtend 64),
           .int .w64 mAddr, .int .w64 sc64, .int .w64 sc64, .int .w64 ctxAddr]) →
      F ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 29
        [.int .w64 (w1.zeroExtend 64), .int .w64 req64, .int .w64 gAddr,
         .int .w64 ((BitVec.ofNat 32 c).zeroExtend 64), .int .w64 mAddr,
         .int .w64 (stride.zeroExtend 64), .int .w64 sc64, .int .w64 sc64, .int .w64 ctxAddr] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hEx _; simp [bumpExitsAux] at hEx
  | succ n ih =>
    intro c w1 hcf hEx hCont
    unfold bumpExitsAux at hEx; dsimp only at hEx
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    have hW2 : BitVec.truncate 32 (stride.zeroExtend 64 + w1.zeroExtend 64) = stride + w1 := by bv_omega
    have hXor : BitVec.truncate 32 ((stride + w1).zeroExtend 64 + 0xffffffffffffffff#64) ^^^
        BitVec.truncate 32 (w1.zeroExtend 64) = (stride + w1 - 1#32) ^^^ w1 := by
      have h1 : BitVec.truncate 32 ((stride + w1).zeroExtend 64 + 0xffffffffffffffff#64) = stride + w1 - 1#32 := by
        bv_omega
      have h2 : BitVec.truncate 32 (w1.zeroExtend 64) = w1 := by bv_omega
      rw [h1, h2]
    simp only [BitVec.truncate, hW2, hXor]
    cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hCont c (Nat.le_refl c) (by omega)
    · simp only [↓reduceIte]
      rw [hsle] at hEx; simp only [↓reduceIte] at hEx
      wp_erased_enter_l2
      repeat wp_erased_pure
      wp_erased_term
      have hC1 : BitVec.truncate 32 ((BitVec.ofNat 32 c).zeroExtend 64) + 1#32 =
          BitVec.ofNat 32 (c + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 32)]
      have hW2Id : BitVec.truncate 32 ((stride + w1).zeroExtend 64) = stride + w1 := by
        apply BitVec.eq_of_toNat_eq; simp
      simp only [BitVec.truncate, hC1, hW2Id]
      exact ih (c + 1) (stride + w1) (by omega) hEx fun c' hLo hHi => hCont c' (by omega) (by omega)

/-- `B27 -> B29 <-> B28 -> B30 -> B14`: singleton active-ring head with `activeIdx < lastIdx`
    and `fullSlotMask32 activeIdx &&& freedMask = 0`: bumps `active_idx` across the next 4 KiB
    page boundary (clamped to `lastIdx`) and enters `B14`. -/
private theorem as_b27_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hOldLt : (st1.groups[gPos]'hgPos).activeIdx < (st1.groups[gPos]'hgPos).lastIdx)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 27
        [.int .w64 (BitVec.ofNat 64 req), .int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 g.activeIdx), .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hOldLt' : g.activeIdx < g.lastIdx := hOldLt
  have hOldLt31 : g.activeIdx < 31 := by omega
  have hScPos : 1 ≤ sc := by
    by_cases h0 : sc = 0
    · exfalso; have := hInv1.sc0_active_eq_last g (List.getElem_mem hgPos) (by rw [hgSc, h0]); omega
    · omega
  have hVirgin : ∀ idx, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hScByte := rodata_dup_sc pl hsc
  refine X86.Entails.trans (X86.sepConj_mono_left _ hScByte) ?_
  unfold UnlockedHeapInv
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun _ => ?_
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flags).drop 2) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo16 (g.metaAddr + 32#64) flags]; sep_perm
  have hScRead := packMetaFlags_lo16_sc (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
    (by rw [hgSc]; exact hsc)
  rw [hgSc] at hScRead
  -- `B27`: load `m->flags` low 16 bits, read `size_classes[sc]`, compute `stride` & `w1`, branch to `B29`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaSplit, hMOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes16 (flags.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flags.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  have hScRead' : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
      (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
      BitVec.ofNat 32 sc := by dsimp only [flags]; rw [hgSc]; exact hScRead
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.zeroExtend 64 (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flags.truncate 16))
        (BitVec.zeroExtend 64 (flags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc) := by
    rw [hScRead']; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64)]; omega
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hEnv.sym2, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  wp_erased_term
  have hStrideEq : BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4 =
      BitVec.ofNat 32 (Pure.sizeClassStride sc) := by
    have hfin : ∀ s : Fin 48,
        BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) <<< 4 =
          BitVec.ofNat 32 (Pure.sizeClassStride s.val) := by decide
    exact hfin ⟨sc, hsc⟩
  have hCnt0 : BitVec.truncate 32 (BitVec.ofNat 64 g.activeIdx) + 2#32 =
      BitVec.ofNat 32 (g.activeIdx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx + 2 < 2 ^ 32)]
  have hW1Eq : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (Pure.sizeClassStride sc)) + 0x10#64) =
      BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (Pure.sizeClassStride sc) + 0x10#32 := by
    bv_omega
  simp only [BitVec.truncate, hStrideEq, hCnt0, hW1Eq]
  -- Drop discarded `.rodata` slice and repack `MetaSlot g`, then run `as_b29_loop_wp`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
      (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _) ⊢ _
    rw [hMetaSplit, hMOpen]
    sep_perm :
    _ ⊢ ((AllocSlotROData pl ∗ A ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
          sepList MetaSlot st1.groups ∗
          sepList (GroupAt x86VmResources vg) st1.groups ∗
          sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
          FreeMetaRingSep st1.freeMetaRing ∗
          X86.brkOwn st1.brkStart st1.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem ∗
          AllocatorExtraInv physRem st1) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine as_b29_loop_wp 256 (g.activeIdx + 2) _ (by omega) (bumpExitsAux_256 hScPos hsc hOldLt31) ?_
  intro cntCur hCntLo hCntHi
  -- `B30`: clamp `cntCur` to `lastIdx + 1`, update `[g.groupAddr + 8]` via 5-bit RMW -> `B14`
  have hBnd := bumpActiveIdx_loop_ok hOldLt hLast cntCur hCntLo
  let newAct := min cntCur (g.lastIdx + 1) - 1
  have hMinEq : (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) = min cntCur (g.lastIdx + 1) := by
    rw [Nat.min_def]; split <;> split <;> omega
  have hOldLtNew : g.activeIdx < newAct := by
    have h1 := hBnd.1; change g.activeIdx < (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) - 1 at h1
    rw [hMinEq] at h1; exact h1
  have hNewLeLast : newAct ≤ g.lastIdx := by
    have h2 := hBnd.2; change (if g.lastIdx + 1 < cntCur then g.lastIdx + 1 else cntCur) - 1 ≤ g.lastIdx at h2
    rw [hMinEq] at h2; exact h2
  have hNewLt32 : newAct < 32 := by omega
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st1.groups gPos hgPos
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hMOpen8 : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
    unfold MetaSlot
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    rw [h32, ptsToU64_split_lo8 (g.metaAddr + 32#64) flags]; sep_perm
  -- Open `GroupActiveIdxAt g` to read `[g.groupAddr + 8]`
  rw [hGrpSplit, hGOpen]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open g (by omega))) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun oldByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜oldByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
          (0 < g.mapPages → oldByte = BitVec.ofNat 8 g.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, hOldMp⟩ => ?_
  have hMpZero : 0 < g.mapPages → oldByte &&& 0xe0#8 = 0#8 := fun hMp => by
    rw [hOldMp hMp]
    have hfin : ∀ a : Fin 32, BitVec.ofNat 8 a.val &&& 0xe0#8 = 0#8 := by decide
    exact hfin ⟨g.activeIdx, by omega⟩
  have hLo8 := (packMetaFlags_lo8_parts (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast).1
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaSplit, hMOpen8]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := [flags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [oldByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [oldByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  have hNewActBv :
      (if (BitVec.ofNat 32 cntCur).slt (((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32)
       then BitVec.ofNat 32 cntCur
       else ((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32) - 1#32 =
      BitVec.ofNat 32 newAct := by
    rw [show (flags.truncate 8).zeroExtend 32 &&& 0x1f#32 = BitVec.ofNat 32 g.lastIdx from hLo8]
    have hL1 : BitVec.ofNat 32 g.lastIdx + 1#32 = BitVec.ofNat 32 (g.lastIdx + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32)]
    rw [hL1]
    have hSlt : (BitVec.ofNat 32 cntCur).slt (BitVec.ofNat 32 (g.lastIdx + 1)) =
        decide (cntCur < g.lastIdx + 1) := by
      rw [BitVec.slt_eq_decide, bv32_toInt_ofNat (by omega), bv32_toInt_ofNat (by omega)]
      simp only [decide_eq_decide]; omega
    rw [hSlt]
    by_cases hC : cntCur < g.lastIdx + 1
    · simp only [hC, decide_true, ↓reduceIte, newAct, Nat.min_eq_left (by omega : cntCur ≤ g.lastIdx + 1)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : cntCur < 2 ^ 32)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : cntCur < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cntCur - 1 < 2 ^ 32)]
    · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, newAct,
        Nat.min_eq_right (by omega : g.lastIdx + 1 ≤ cntCur)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32)])]
      simp [Nat.mod_eq_of_lt (by omega : g.lastIdx + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32)]
  have hTrC : BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64) = BitVec.ofNat 32 cntCur := by
    apply BitVec.eq_of_toNat_eq; simp
  have hByteEq :
      ((((if (BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64)).slt
            (((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32)
          then BitVec.truncate 32 ((BitVec.ofNat 32 cntCur).zeroExtend 64)
          else ((flags.truncate 8).zeroExtend 32 &&& 0x1f#32) + 1#32) - 1#32) &&& 0x1f#32) |||
        (oldByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8 =
      (((BitVec.ofNat 32 newAct &&& 0x1f#32) ||| (oldByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) := by
    rw [hTrC, hNewActBv]
  have hMaskNeNew : (Pure.fullSlotMask32 newAct &&& g.freedMask) ≠ 0#32 :=
    Pure.bumpActiveIdx_mask_ne_zero hOldLtNew hNewLeLast hLast hVirgin
  have hRmwPack := groupActiveIdxAt_of_rmw g hNewLt32 hMpZero
  refine X86.Entails.trans (by
    rw [hByteEq]; exact X86.sepConj_mono_left _ hRmwPack) ?_
  have hGrpSetNew : (GroupActiveIdxAt { g with activeIdx := newAct } ∗ Fg ∗
      sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) =
      sepList (GroupAt x86VmResources vg) (st1.groups.set gPos { g with activeIdx := newAct }) := by
    rw [← sepList_set (GroupAt x86VmResources vg) st1.groups gPos hgPos, ← hGClose newAct, X86.sepConj_assoc]
  refine X86.Entails.trans ?_
    (as_b14_wp (newActive := newAct) hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0
      (Nat.le_of_lt hOldLtNew) hNewLeLast hMaskNeNew hTbl hLow hMono hPeq hSeq hRel hA)
  change (GroupActiveIdxAt { g with activeIdx := newAct } ∗ _) ⊢ _
  rw [hMetaSplit, hMOpen8, ← hGrpSetNew]
  sep_perm

private theorem fullSlotMask32_and_eq_self {lastIdx : Nat} {m : BitVec 32}
    (hLast : lastIdx < 32) (hBnd : m.toNat < 2 ^ (lastIdx + 1)) :
    Pure.fullSlotMask32 lastIdx &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hle : i ≤ lastIdx
  · have ht : (Pure.fullSlotMask32 lastIdx).getLsbD i = true := by
      have hfin : ∀ (l : Fin 32) (j : Fin 32), j.val ≤ l.val →
          (Pure.fullSlotMask32 l.val).getLsbD j.val = true := by decide
      exact hfin ⟨lastIdx, hLast⟩ ⟨i, hi⟩ hle
    rw [ht, Bool.true_and]
  · have hge : lastIdx + 1 ≤ i := by omega
    have hpow : 2 ^ (lastIdx + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hzero : m.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (by omega)
    rw [hzero, Bool.and_false]

/-- `B11 -> (B14 | B12 -> (B27 | B13 -> B14))`: check whether head group `g` already has an
    active freed slot (`fullSlotMask32 g.activeIdx &&& g.freedMask ≠ 0`); if so enter `B14`,
    otherwise either bump `active_idx` (`B27` when singleton) or rotate to `g.nextMeta` (`B13 -> B14`). -/
private theorem as_b11_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gid0 gPos : Nat}
    {rest : List Nat} {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some (gid0 :: rest))
    (hGid0 : (st1.groups[gPos]'hgPos).groupId = gid0)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hFmNe : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 11
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.zeroExtend 64 g.freedMask),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hActLe : g.activeIdx ≤ g.lastIdx := hwf.2.2.2.2.2.2.1
  have hActLt : g.activeIdx < 32 := by omega
  have hFmBnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUniqAct := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (g.metaAddr + 16#64) .full _ ∗ _ ∗ _ ∗ _) = _
    sep_perm
  have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st1.groups gPos hgPos
  obtain ⟨Fg, hGOpen, hGClose⟩ := groupAt_focus_activeIdx vg g
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 =
      (GroupActiveIdxAt g ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
        ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        (Fg ∗ sepList (GroupAt x86VmResources vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen, hGrpSplit, hGOpen]; sep_perm
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm : _ ⊢ (GroupActiveIdxAt g ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open g hActLt)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun actByte => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜actByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) ∧
          (0 < g.mapPages → actByte = BitVec.ofNat 8 g.activeIdx)⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_
  have hReAct : X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ⊢ GroupActiveIdxAt g := by
    unfold GroupActiveIdxAt
    by_cases hMp : 0 < g.mapPages
    · simp only [hMp, ↓reduceIte]; rw [hActMp hMp]; exact X86.Entails.rfl
    · simp only [hMp, ↓reduceIte]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
      exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
  obtain ⟨hShl2, hAnd1f⟩ := shl2_activeByte_eq hActLt hActMask
  have hMaskAct : (2#32 <<< ((actByte.zeroExtend 32).toNat % 32)) - 1#32 = Pure.fullSlotMask32 g.activeIdx := by
    rw [hShl2]
    have hfin : ∀ a : Fin 32, (2#32 <<< BitVec.ofNat 32 a.val) - 1#32 = Pure.fullSlotMask32 a.val := by decide
    exact hfin ⟨g.activeIdx, hActLt⟩
  have hActZext : BitVec.zeroExtend 64 (actByte.zeroExtend 32 &&& 0x1f#32) =
      BitVec.ofNat 64 g.activeIdx := by
    rw [hAnd1f]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 64)]
  have hTrFm : BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) = g.freedMask := by
    apply BitVec.eq_of_toNat_eq; simp
  -- `B11`: load `g.groupAddr`, load `actByte`, test `(fullSlotMask32 g.activeIdx &&& g.freedMask) != 0`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr + 8#64) (dq := .full) (bs := [actByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, hMaskAct, hActZext, hTrFm]
  by_cases hM : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask) ≠ 0#32
  · have hMTrue : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask != 0#32) = true := by simp [hM]
    simp only [hMTrue, ↓reduceIte]
    have hSetId : st1.groups.set gPos { g with activeIdx := g.activeIdx } = st1.groups := by
      have hgId : ({ g with activeIdx := g.activeIdx } : Pure.GroupDesc) = g := by cases g; rfl
      rw [hgId, List.set_getElem_self]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
    refine X86.Entails.trans (by
      rw [hUOpen]
      sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
           AllocatorExtraInv physRem st1)) ?_
    unfold UnlockedHeapInv
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun _ => ?_
    refine X86.Entails.trans ?_
      (as_b14_wp (newActive := g.activeIdx) hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0
        (Nat.le_refl _) hActLe hM hTbl hLow hMono hPeq hSeq hRel hA)
    rw [hSetId]; sep_perm
  · have hM0 : Pure.fullSlotMask32 g.activeIdx &&& g.freedMask = 0#32 := Classical.not_not.mp hM
    have hMFalse : (Pure.fullSlotMask32 g.activeIdx &&& g.freedMask != 0#32) = false := by simp [hM0]
    simp only [hMFalse, Bool.false_eq_true, ↓reduceIte]
    have hActLtLast : g.activeIdx < g.lastIdx := by
      by_cases hLt : g.activeIdx < g.lastIdx
      · exact hLt
      · exfalso
        have hEq : g.activeIdx = g.lastIdx := by omega
        rw [hEq, fullSlotMask32_and_eq_self hLast hFmBnd] at hM0
        exact hFmNe hM0
    -- `B12`: load `g.nextMeta`, compare `g.metaAddr == g.nextMeta`
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    -- Repack `GroupActiveIdxAt g` and `UnlockedHeapInv` before splitting `rest`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU8 (g.groupAddr + 8#64) .full actByte ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hReAct) ?_
    refine X86.Entails.trans (by
      rw [hUOpen]
      sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
           AllocatorExtraInv physRem st1)) ?_
    cases rest with
    | nil =>
      obtain ⟨gid0', rest', gPos', hgPos', hRing', hGid0', _, _, _, hSing, _⟩ :=
        activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
      have hRingEq : gid0' :: rest' = [gid0] := Option.some.inj (hRing'.symm.trans hRing1)
      obtain ⟨rfl, rfl⟩ := List.cons.inj hRingEq
      have hpEq : gPos' = gPos := Pure.nodup_map_getElem_eq
        hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPos' hgPos (hGid0'.trans hGid0.symm)
      subst gPos'
      have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
      rw [hNextEq]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact as_b27_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hgSc hHead1 hAv0 hActLtLast
        hTbl hLow hMono hPeq hSeq hRel hA
    | cons gid1 rest1 =>
      obtain ⟨hHeadDeq, _, hNextNeSelf, p1, hp1, hGid1, hMa1, _⟩ :=
        sepList_metaSlot_dequeue_multi hInv1 hsc hgPos hRing1 hGid0
      have hEqFalse : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hNextNeSelf.symm
      simp only [hEqFalse, Bool.false_eq_true, ↓reduceIte]
      -- `B13`: store `g.nextMeta` into `ctx.active[sc]`, rotate ring to `g1`, enter `B14`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv1 hsc hgPos hRing1 hGid0
      have hActAddr : pl.atomAddr malloc_contextAtomId +
          (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
        have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
        rw [hSh]; bv_omega
      unfold UnlockedHeapInv
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun _ => ?_
      wp_erased_enter_l2
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
               (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w64]
      repeat wp_erased_pure
      wp_erased_term
      let st2 := Pure.rotateActiveRingState st1 sc gid0 (gid1 :: rest1)
      have hHeadMasks : ∀ gx ∈ st1.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
        intro gx hgx hgidX
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
        have hEq := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
        subst hEq; exact ⟨hAv0, hFmNe⟩
      obtain ⟨hInv2, hTbl2Eq, hGrps2⟩ := Pure.rotateActiveRing_inv hInv1 hsc hRing1 hHeadMasks
      have hVa2 : X86VaBounds st2 := x86VaBounds_rotateActiveRing hVa1
      have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
        allocatorExtraInv_rotateActiveRing
      have hp1_2 : p1 < st2.groups.length := by rw [hGrps2]; exact hp1
      have hg1Eq : st2.groups[p1]'hp1_2 = st1.groups[p1]'hp1 := by simp [st2, Pure.rotateActiveRingState]
      let g1 := st1.groups[p1]'hp1
      have hg1Mem : g1 ∈ st1.groups := List.getElem_mem hp1
      have hwf1 := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g1 hg1Mem
      have hG1Last : g1.lastIdx < 32 := hwf1.2.2.2.2.2.1
      have hG1ActLe : g1.activeIdx ≤ g1.lastIdx := hwf1.2.2.2.2.2.2.1
      have hG1FmBnd : g1.freedMask.toNat < 2 ^ (g1.lastIdx + 1) :=
        hwf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨hG1Av0, hG1FmNe⟩ := activeRing_tail_masks hInv1 hsc hRing1 List.mem_cons_self hg1Mem hGid1
      have hG1Sc : g1.sc = sc := by
        obtain ⟨p1', hp1', hGid1', hg1Sc', _⟩ := find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        exact hg1Sc'
      have hG1Ne0 : g1.groupId ≠ g.groupId := by
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        have hGet : st1.activeRings[sc]'hLen = gid0 :: gid1 :: rest1 :=
          Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hRing1)
        have hNd := (hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen).1
        rw [hGet] at hNd
        intro hEq; rw [hGid1, hGid0] at hEq; subst hEq
        exact (List.nodup_cons.mp hNd).1 List.mem_cons_self
      have hG1ActEq : g1.activeIdx = g1.lastIdx := by
        have hNotLt : ¬ (g1.activeIdx < g1.lastIdx) := fun hlt =>
          hG1Ne0 (hUniqAct (by rw [hgSc]; exact hsc) hActLtLast g1 hg1Mem (hG1Sc.trans hgSc.symm) hlt)
        omega
      have hG1MaskNe : (Pure.fullSlotMask32 g1.activeIdx &&& g1.freedMask) ≠ 0#32 := by
        rw [hG1ActEq, fullSlotMask32_and_eq_self hG1Last hG1FmBnd]; exact hG1FmNe
      have hHead2 : activeRingHead st2 sc = (st2.groups[p1]'hp1_2).metaAddr := by
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        obtain ⟨p1', hp1', hGid1', _, hFind1'⟩ :=
          find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        dsimp only [activeRingHead, st2, Pure.rotateActiveRingState]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
        dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
        dsimp only; rw [hFind1']; rfl
      have hSetId2 : st2.groups.set p1 { st2.groups[p1]'hp1_2 with activeIdx := (st2.groups[p1]'hp1_2).activeIdx } =
          st2.groups := by
        have hId : ({ st2.groups[p1]'hp1_2 with activeIdx := (st2.groups[p1]'hp1_2).activeIdx } : Pure.GroupDesc) =
            st2.groups[p1]'hp1_2 := by cases st2.groups[p1]'hp1_2; rfl
        rw [hId, List.set_getElem_self]
      have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getElem?_set_ne (by omega)]; exact hLow k hk
      have hMono2 : Pure.AllocSlotMetaMono st0 st2 := hMono
      have hTarget := as_b14_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (st1 := st2) (gPos := p1) (newActive := (st2.groups[p1]'hp1_2).activeIdx)
        hEnv hsc hReqFit hp1_2 hInv2 hVa2 (by rw [hg1Eq]; exact hG1Sc) hHead2
        (by rw [hg1Eq]; exact hG1Av0) (Nat.le_refl _) (by rw [hg1Eq]; exact hG1ActLe)
        (by rw [hg1Eq]; exact hG1MaskNe) (hTbl2Eq.trans hTbl) hLow2 hMono2 hPeq hSeq
        (AllocSlotPreActRel_rotate hRel (by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc) hRing1) hA
      dsimp only at hTarget
      rw [hSetId2, hg1Eq, hMa1] at hTarget
      refine X86.Entails.trans ?_ hTarget
      rw [← hCtxClose, hExtra2]
      have hSt2F : st2.groups = st1.groups ∧ st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
          st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧ st2.brkCur = st1.brkCur :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2.1, hSt2F.2.2.2.2.1, hSt2F.2.2.2.2.2]
      sep_perm

/-- `B10 -> (B25 -> (B11 | B26 -> B11) | B11)`: if the head group is completely freed and
    `freeable = true`, rotate to `g.nextMeta` before entering `B11`; otherwise enter `B11` directly. -/
private theorem as_b10_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gid0 gPos : Nat}
    {rest : List Nat} {st0 st1 : Pure.MallocngState} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hgPos : gPos < st1.groups.length)
    (hInv1 : Pure.MallocngStateInv st1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some (gid0 :: rest))
    (hGid0 : (st1.groups[gPos]'hgPos).groupId = gid0)
    (hgSc : (st1.groups[gPos]'hgPos).sc = sc)
    (hHead1 : activeRingHead st1 sc = (st1.groups[gPos]'hgPos).metaAddr)
    (hAv0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hFmNe : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hTbl : st1.allocTable = st0.allocTable)
    (hLow : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st0 st1)
    (hPeq : physRem = physAvail) (hSeq : slotsRem = slotsAvail)
    (hRel : AllocSlotPreActRel st0 st1)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let g := st1.groups[gPos]'hgPos
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
     AllocatorExtraInv physRem st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 10
        [.int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro g
  have hwf := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLast : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hMetaSplit := sepList_extract MetaSlot st1.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask)) := by
    unfold MetaSlot X86.ptsToU32
    have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
    have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
    have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
    rw [h32, h28, h8, ptsToU64_split_lo8 (g.metaAddr + 32#64) flags]; unfold X86.ptsToU64; sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 =
      (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
        ((X86.ptsTo (g.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 flags).drop 1) ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask) ∗
         sepList MetaSlot (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st1.groups ∗
        sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physRem slotsRem)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  obtain ⟨_, hFullEq, hFreeBit⟩ :=
    packMetaFlags_lo8_parts (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hLast
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full [flags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.metaAddr + 32#64) (dq := .full) (bs := [flags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, show (2#32 <<< (((flags.truncate 8).zeroExtend 32).toNat % 32)) - 1#32 =
    Pure.fullSlotMask32 g.lastIdx from hFullEq]
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗ A ∗
         UnlockedHeapInv x86VmResources vg pl physRem slotsRem st1 ∗
         AllocatorExtraInv physRem st1)) ?_
  cases hAllFree : (g.freedMask == Pure.fullSlotMask32 g.lastIdx)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
      hTbl hLow hMono hPeq hSeq hRel hA
  · simp only [↓reduceIte]
    -- `B25`: check `g.freeable` (`bit 5` of `flags.truncate 8`)
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    simp only [BitVec.truncate, show (((flags.truncate 8).zeroExtend 64).truncate 32 &&& 0x20#32 == 0#32) =
      !g.freeable from hFreeBit]
    cases hFr : g.freeable
    · simp only [Bool.not_false, ↓reduceIte]
      exact as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
        hTbl hLow hMono hPeq hSeq hRel hA
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- `B26`: load `g.nextMeta`, store to `ctx.active[sc]`, rotate ring, load `newHead.freedMask` -> `B11`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv1 hsc hgPos hRing1 hGid0
      have hActAddr : pl.atomAddr malloc_contextAtomId +
          (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
        have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
        rw [hSh]; bv_omega
      cases rest with
      | nil =>
        -- Singleton ring: `g.nextMeta = g.metaAddr`, rotation is identity on `st1`
        obtain ⟨gid0', rest', gPos', hgPos', hRing', hGid0', _, _, _, hSing, _⟩ :=
          activeRingHead_nonempty_group hInv1 hsc (by rw [hHead1]; exact hwf.2.1)
        have hRingEq : gid0' :: rest' = [gid0] := Option.some.inj (hRing'.symm.trans hRing1)
        obtain ⟨rfl, rfl⟩ := List.cons.inj hRingEq
        have hpEq : gPos' = gPos := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgPos' hgPos (hGid0'.trans hGid0.symm)
        subst gPos'
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        wp_erased_enter_l2
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
          (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hNextEq])
          (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
        repeat wp_erased_pure
        wp_erased_term
        rw [hNextEq]
        refine X86.Entails.trans ?_
          (as_b11_wp hEnv hsc hReqFit hgPos hInv1 hVa1 hRing1 hGid0 hgSc hHead1 hAv0 hFmNe
            hTbl hLow hMono hPeq hSeq hRel hA)
        have hCtxBack : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 g.metaAddr) ∗ Fc) = AllocCtx (pl.atomAddr malloc_contextAtomId) st1 := by
          rw [← hHead1]; exact hCtxOpen.symm
        rw [hUOpen, hNextEq, ← hCtxBack]; sep_perm
      | cons gid1 rest1 =>
        obtain ⟨_, _, hNextNeSelf, p1, hp1, hGid1, hMa1, _⟩ :=
          sepList_metaSlot_dequeue_multi hInv1 hsc hgPos hRing1 hGid0
        let g1 := st1.groups[p1]'hp1
        have hp01 : gPos ≠ p1 := fun h => by
          subst h; exact hNextNeSelf hMa1.symm
        obtain ⟨Fms, hMs2, _⟩ := sepList_extract_two MetaSlot st1.groups gPos p1 hgPos hp1 hp01
        have hM1Open : MetaSlot g1 =
            (X86.ptsTo (g1.metaAddr + 28#64) .full (AsmCore.leBytes32 g1.freedMask) ∗
             (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g1.nextMeta ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g1.groupAddr ∗
              X86.ptsToU32 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g1.availMask ∗
              X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g1.lastIdx g1.freeable g1.sc g1.mapPages))) := by
          unfold MetaSlot X86.ptsToU32
          have h28 : g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g1.metaAddr + 28#64 := rfl
          rw [h28]; sep_perm
        have hM0Next : MetaSlot g =
            (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          rw [h8]; sep_perm
        unfold UnlockedHeapInv
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        wp_erased_enter_l2
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hMs2, hM0Next, hM1Open, hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st1 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g1.metaAddr + 28#64) .full (AsmCore.leBytes32 g1.freedMask) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
          (a := g1.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g1.freedMask)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64, g1]
              try rw [hMa1]
              try rw [← hMa1])
          (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
        repeat wp_erased_pure
        wp_erased_term
        let st2 := Pure.rotateActiveRingState st1 sc gid0 (gid1 :: rest1)
        have hHeadMasks : ∀ gx ∈ st1.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
          intro gx hgx hgidX
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
          have hEq := Pure.nodup_map_getElem_eq
            hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
          subst hEq; exact ⟨hAv0, hFmNe⟩
        obtain ⟨hInv2, hTbl2Eq, hGrps2⟩ := Pure.rotateActiveRing_inv hInv1 hsc hRing1 hHeadMasks
        have hVa2 : X86VaBounds st2 := x86VaBounds_rotateActiveRing hVa1
        have hExtra2 : AllocatorExtraInv physRem st2 = AllocatorExtraInv physRem st1 :=
          allocatorExtraInv_rotateActiveRing
        have hp1_2 : p1 < st2.groups.length := by rw [hGrps2]; exact hp1
        have hg1Eq : st2.groups[p1]'hp1_2 = g1 := by simp [st2, Pure.rotateActiveRingState, g1]
        have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
        have hRing2 : st2.activeRings[sc]? = some (gid1 :: (rest1 ++ [gid0])) := by
          dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_self hLen]; rfl
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv1 hsc hRing1 List.mem_cons_self (List.getElem_mem hp1) hGid1
        obtain ⟨p1', hp1', hGid1', hG1Sc', hFind1'⟩ :=
          find_group_in_ring hInv1 hsc hRing1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        have hHead2 : activeRingHead st2 sc = (st2.groups[p1]'hp1_2).metaAddr := by
          dsimp only [activeRingHead, st2, Pure.rotateActiveRingState]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
          dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
          dsimp only; rw [hFind1']; rfl
        have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_ne (by omega)]; exact hLow k hk
        have hTarget := as_b11_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (st1 := st2) (gid0 := gid1) (gPos := p1) (rest := rest1 ++ [gid0])
          hEnv hsc hReqFit hp1_2 hInv2 hVa2 hRing2 (by rw [hg1Eq]; exact hGid1)
          (by rw [hg1Eq]; exact hG1Sc') hHead2 (by rw [hg1Eq]; exact hG1Av0)
          (by rw [hg1Eq]; exact hG1FmNe) (hTbl2Eq.trans hTbl) hLow2 hMono hPeq hSeq
          (AllocSlotPreActRel_rotate hRel hLen hRing1) hA
        dsimp only at hTarget
        rw [hg1Eq] at hTarget
        dsimp only [g1] at hTarget
        rw [hMa1] at hTarget
        refine X86.Entails.trans ?_ hTarget
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        unfold UnlockedHeapInv
        rw [← hCtxClose, hExtra2]
        have hSt2F : st2.groups = st1.groups ∧ st2.secret = st1.secret ∧ st2.metaAreas = st1.metaAreas ∧
            st2.freeMetaRing = st1.freeMetaRing ∧ st2.brkStart = st1.brkStart ∧ st2.brkCur = st1.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2.1, hSt2F.2.2.2.2.1, hSt2F.2.2.2.2.2,
          hMs2, hM0Next, hM1Open]
        refine X86.Entails.trans ?_
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.pure_sepConj_intro_left ⟨hInv2, hVa2⟩ X86.Entails.rfl))))
        sep_perm

/-- `B1 -> (B34 | B2 -> (B9 -> B10 | B3 -> (B8 | B4 -> (B7 | B5)) -> B5 -> (B10 | B6 -> B20)))`:
    non-empty active ring (`activeRingHead st0 sc ≠ 0`). Either pops directly (`B34`), activates
    a group in the ring (`B10`), or dequeues the empty singleton head and invokes `hToB20`. -/
private theorem as_b1_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat}
    {st0 : Pure.MallocngState} {p3 p4 : Val} {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hsc : sc < 48)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hInv0 : Pure.MallocngStateInv st0) (hVa0 : X86VaBounds st0)
    (hHeadNe : activeRingHead st0 sc ≠ 0#64)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hToB20 : ∀ (st1 : Pure.MallocngState) (v0 v1 v3 v4 : Val),
      Pure.MallocngStateInv st1 → X86VaBounds st1 →
      st1.activeRings[sc]? = some [] →
      st1.allocTable = st0.allocTable →
      (∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?) →
      Pure.AllocSlotMetaMono st0 st1 →
      st1.initDone = st0.initDone →
      st1.availMetaCount = st0.availMetaCount →
      st1.freeMetaRing = st0.freeMetaRing →
      AllocSlotEmptyRingRel st0 st1 →
      (AllocSlotROData pl ∗ A ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗
       AllocatorExtraInv physAvail st1) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 20
          [v0, v1, .int .w64 (BitVec.ofNat 64 req), v3, v4,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (pl.atomAddr malloc_contextAtomId)]) :
    (AllocSlotROData pl ∗ A ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
     AllocatorExtraInv physAvail st0) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 1
        [.int .w64 (BitVec.ofNat 64 (sc + 10)),
         .int .w64 (activeRingHead st0 sc),
         .int .w64 (BitVec.ofNat 64 req), p3, p4,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  obtain ⟨gid0, rest, gPos, hgPos, hRing0, hGid0, hgSc, hHead0, hMaNz, hSing, _⟩ :=
    activeRingHead_nonempty_group hInv0 hsc hHeadNe
  let g := st0.groups[gPos]'hgPos
  have hRel0 : AllocSlotPreActRel st0 st0 := AllocSlotPreActRel_refl st0
  have hMono0 : Pure.AllocSlotMetaMono st0 st0 := Pure.AllocSlotMetaMono.refl st0
  have hMetaSplit := sepList_extract MetaSlot st0.groups gPos hgPos
  have hMOpen : MetaSlot g =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    change (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
      _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗ X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ _) = _
    sep_perm
  have hUOpen : UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 =
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗
       X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗
       (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗
        AllocCtx (pl.atomAddr malloc_contextAtomId) st0 ∗
        ((X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
         sepList MetaSlot (st0.groups.take gPos ++ st0.groups.drop (gPos + 1))) ∗
        sepList (GroupAt x86VmResources vg) st0.groups ∗
        sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
        FreeMetaRingSep st0.freeMetaRing ∗
        X86.brkOwn st0.brkStart st0.brkCur ∗
        SlabPool x86VmResources vg physAvail slotsAvail)) := by
    unfold UnlockedHeapInv; rw [hMetaSplit, hMOpen]; sep_perm
  -- `B1`: load `g.availMask` (`m+24`)
  rw [show activeRingHead st0 sc = g.metaAddr from hHead0.symm]
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := g.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 g.availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  by_cases hAv : g.availMask ≠ 0#32
  · have hAvTrue : (g.availMask != 0#32) = true := by simp [hAv]
    simp only [hAvTrue, ↓reduceIte]
    have hStr : Pure.sizeClassStride sc ≤ g.stride :=
      group_stride_ge_of_mask_ne hInv0 (List.getElem_mem hgPos) hsc hgSc (Or.inl hAv)
    have hOk0 : Pure.AllocSlotPostOk sc req st0 gPos :=
      Pure.AllocSlotPostOk.of_inv hInv0 hgPos hgSc hAv (Nat.le_trans hReqFit hStr)
    refine X86.Entails.trans (by
      change (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ _) ⊢ _
      rw [hUOpen]; sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ A ∗
           UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
           AllocatorExtraInv physAvail st0)) ?_
    exact as_b34_wp hEnv hgPos hInv0 hVa0 hAv hOk0 hHead0.symm rfl (fun _ _ => rfl) hMono0
      (AllocSlotModePost_of_preActRel mode sc req hRel0) hA
  · have hAv0 : g.availMask = 0#32 := Classical.not_not.mp hAv
    have hAvFalse : (g.availMask != 0#32) = false := by simp [hAv0]
    simp only [hAvFalse, Bool.false_eq_true, ↓reduceIte]
    -- `B2`: load `g.freedMask` (`m+28`) and `g.nextMeta` (`m+8`)
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
      (a := g.metaAddr + 28#64) (dq := .full) (bs := AsmCore.leBytes32 g.freedMask)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    have hActAddr10 : pl.atomAddr malloc_contextAtomId +
        (BitVec.ofNat 64 (sc + 10) <<< 3) =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
      have hSh : (BitVec.ofNat 64 (sc + 10) <<< 3) =
          BitVec.ofNat 64 (80 + 8 * sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : sc + 10 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 80 + 8 * sc < 2 ^ 64)]; omega
      rw [hSh, BitVec.ofNat_add, BitVec.add_assoc]
    have hActAddr50 : pl.atomAddr malloc_contextAtomId +
        (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
      have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
      rw [hSh]; bv_omega
    by_cases hFm : g.freedMask ≠ 0#32
    · have hFmTrue : (g.freedMask != 0#32) = true := by simp [hFm]
      simp only [hFmTrue, ↓reduceIte]
      -- `B9`: store `g.nextMeta` into `ctx.active[sc]`, rotate ring -> `B10`
      obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
        allocCtx_rotateActiveRing (pl.atomAddr malloc_contextAtomId) hInv0 hsc hgPos hRing0 hGid0
      wp_erased_enter_l2
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
               (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w64]
      repeat wp_erased_pure
      wp_erased_term
      cases rest with
      | nil =>
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        rw [hNextEq] at hUOpen ⊢
        refine X86.Entails.trans ?_
          (as_b10_wp hEnv hsc hReqFit hgPos hInv0 hVa0 hRing0 hGid0 hgSc hHead0.symm hAv0 hFm
            rfl (fun _ _ => rfl) hMono0 rfl rfl hRel0 hA)
        have hCtxBack : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 g.metaAddr) ∗ Fc) = AllocCtx (pl.atomAddr malloc_contextAtomId) st0 := by
          rw [hHead0]; exact hCtxOpen.symm
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 g.metaAddr) ∗ _) ⊢ _
        rw [hUOpen, ← hCtxBack]; sep_perm
      | cons gid1 rest1 =>
        obtain ⟨_, _, _, p1, hp1, hGid1, hMa1, _⟩ :=
          sepList_metaSlot_dequeue_multi hInv0 hsc hgPos hRing0 hGid0
        let st1 := Pure.rotateActiveRingState st0 sc gid0 (gid1 :: rest1)
        have hHeadMasks : ∀ gx ∈ st0.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
          intro gx hgx hgidX
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
          have hEq := Pure.nodup_map_getElem_eq
            hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
          subst hEq; exact ⟨hAv0, hFm⟩
        obtain ⟨hInv1, hTbl1, hGrps1⟩ := Pure.rotateActiveRing_inv hInv0 hsc hRing0 hHeadMasks
        have hVa1 : X86VaBounds st1 := x86VaBounds_rotateActiveRing hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_rotateActiveRing
        have hp1_1 : p1 < st1.groups.length := by rw [hGrps1]; exact hp1
        have hg1Eq : st1.groups[p1]'hp1_1 = st0.groups[p1]'hp1 := rfl
        have hLen : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hsc
        have hRing1 : st1.activeRings[sc]? = some (gid1 :: (rest1 ++ [gid0])) := by
          dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hLen]; rfl
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv0 hsc hRing0 List.mem_cons_self (List.getElem_mem hp1) hGid1
        obtain ⟨p1', hp1', hGid1', hG1Sc', hFind1'⟩ :=
          find_group_in_ring hInv0 hsc hRing0 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
          hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
        subst p1'
        have hHead1 : activeRingHead st1 sc = (st1.groups[p1]'hp1_1).metaAddr := by
          dsimp only [activeRingHead, st1, Pure.rotateActiveRingState]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
          dsimp only [Option.getD_some]; rw [List.cons_append, List.head?_cons]
          dsimp only; rw [hFind1']; rfl
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.rotateActiveRingState]; rw [List.getElem?_set_ne (by omega)]
        have hTarget := as_b10_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (physAvail := physAvail) (slotsAvail := slotsAvail) (st1 := st1) (gid0 := gid1) (gPos := p1) (rest := rest1 ++ [gid0])
          hEnv hsc hReqFit hp1_1 hInv1 hVa1 hRing1 (by rw [hg1Eq]; exact hGid1)
          (by rw [hg1Eq]; exact hG1Sc') hHead1 (by rw [hg1Eq]; exact hG1Av0)
          (by rw [hg1Eq]; exact hG1FmNe) hTbl1 hLow1 hMono0 rfl rfl
          (AllocSlotPreActRel_rotate hRel0 hLen hRing0) hA
        dsimp only at hTarget
        rw [hg1Eq, hMa1] at hTarget
        refine X86.Entails.trans ?_ hTarget
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        unfold UnlockedHeapInv
        rw [← hCtxClose, hExtra1]
        have hSt1F : st1.groups = st0.groups ∧ st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2.1, hSt1F.2.2.2.2.2,
          hMetaSplit, hMOpen, BitVec.add_zero]
        refine X86.Entails.trans ?_
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
        sep_perm
    · have hFm0 : g.freedMask = 0#32 := Classical.not_not.mp hFm
      have hFmFalse : (g.freedMask != 0#32) = false := by simp [hFm0]
      simp only [hFmFalse, Bool.false_eq_true, ↓reduceIte]
      -- `B3`: compare `g.metaAddr == g.nextMeta`
      wp_erased_enter_l2
      repeat wp_erased_pure
      wp_erased_term
      have hEmptyHead : ∀ gx ∈ st0.groups, gx.groupId = gid0 → gx.availMask = 0#32 ∧ gx.freedMask = 0#32 := by
        intro gx hgx hgidX
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
        have hEq := Pure.nodup_map_getElem_eq
          hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hgPos (hgidX.trans hGid0.symm)
        subst hEq; exact ⟨hAv0, hFm0⟩
      have hLen : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hsc
      cases rest with
      | nil =>
        -- Singleton empty head: `B3 -> B8 -> B5 -> B6 -> B20`
        have hNextEq : g.nextMeta = g.metaAddr := (hSing rfl).2
        rw [hNextEq]
        simp only [beq_self_eq_true, ↓reduceIte]
        let st1 := Pure.dequeueEmptyHeadState st0 sc gid0 []
        obtain ⟨hInv1, hTbl1⟩ := Pure.dequeueEmptyHead_inv hInv0 hsc hRing0 hEmptyHead
        have hVa1 : X86VaBounds st1 := x86VaBounds_dequeueEmptyHead hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_dequeueEmptyHead
        obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
          allocCtx_dequeueEmptyHead (pl.atomAddr malloc_contextAtomId) st0 (gid0 := gid0) (rest := []) hsc
        obtain ⟨Fm, hMsOld, hMsNew⟩ := sepList_metaSlot_dequeue_singleton hInv0 (sc := sc) hgPos hGid0
        have hHead1Zero : activeRingHead st1 sc = 0#64 := by
          unfold activeRingHead st1 Pure.dequeueEmptyHeadState
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen]
        -- `B8`: store `0#64` to `ctx.active[sc]` -> `B5`
        wp_erased_enter_l2
        repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hCtxOpen]; sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        -- `B5`: zero `g->next`, zero `g->prev`, reload `ctx.active[sc]` (`= 0`) -> `B6 -> B20`
        wp_erased_enter_l2
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
          (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        wp_erased_term
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- `B6 -> B20`
        wp_erased_enter_l2
        wp_erased_term
        have hRing1 : st1.activeRings[sc]? = some [] := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hLen]
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_ne (by omega)]
        have hMono1 : Pure.AllocSlotMetaMono st0 st1 :=
          fun ma h => ⟨ma, h, rfl, Nat.le_refl _⟩
        have hEmpty1 : AllocSlotEmptyRingRel st0 st1 := by
          have hR := hRing0; rw [← hGid0] at hR
          have hE := AllocSlotEmptyRingRel_dequeueEmptyHead hInv0 hsc hgPos hR hAv0 hFm0
          simpa [st1, hGid0] using hE
        refine X86.Entails.trans ?_
          (hToB20 st1 _ _ _ _ hInv1 hVa1 hRing1 hTbl1 hLow1 hMono1 rfl rfl rfl hEmpty1)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        have hM0Deq :
            (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) =
            MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          change _ = (X86.ptsTo (g.metaAddr + 0#64) .full _ ∗ X86.ptsTo (g.metaAddr + 8#64) .full _ ∗
            _ ∗ X86.ptsTo (g.metaAddr + 24#64) .full _ ∗ X86.ptsTo (g.metaAddr + 28#64) .full _ ∗ _)
          sep_perm
        have hGrpEq1 : sepList (GroupAt x86VmResources vg) st1.groups =
            sepList (GroupAt x86VmResources vg) st0.groups := by
          have hMap : st1.groups.map (GroupAt x86VmResources vg) =
              st0.groups.map (GroupAt x86VmResources vg) := by
            simp only [st1, Pure.dequeueEmptyHeadState, List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply, Pure.dequeueGroupMap]
            by_cases hEq : (x.groupId == gid0) = true
            · simp only [hEq, ↓reduceIte]; rfl
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
              cases ([] : List Nat).idxOf? x.groupId <;> rfl
          clear hMsOld hMsNew hCtxOpen hCtxClose hUOpen
          have hSepMap : ∀ (l1 l2 : List Pure.GroupDesc),
              l1.map (GroupAt x86VmResources vg) = l2.map (GroupAt x86VmResources vg) →
              sepList (GroupAt x86VmResources vg) l1 = sepList (GroupAt x86VmResources vg) l2 := by
            intro l1; induction l1 with
            | nil => intro l2 h; cases l2 <;> simp_all
            | cons a xs ih =>
              intro l2 h; cases l2 with
              | nil => simp at h
              | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h
                simp only [sepList_cons, h.1, ih bs h.2]
          exact hSepMap _ _ hMap
        have hMs1 : (MetaSlot { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
            sepList MetaSlot (st0.groups.take gPos ++ st0.groups.drop (gPos + 1))) =
            sepList MetaSlot st1.groups := by
          have hMap : st1.groups = st0.groups.set gPos { g with prevMeta := 0#64, nextMeta := 0#64 } := by
            have hGidNd := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply List.ext_getElem (by simp [st1, Pure.dequeueEmptyHeadState])
            intro i hi1 _
            have hi : i < st0.groups.length := by simpa [st1, Pure.dequeueEmptyHeadState] using hi1
            simp only [st1, Pure.dequeueEmptyHeadState, List.getElem_map, List.getElem_set]
            unfold Pure.dequeueGroupMap
            by_cases hij : gPos = i
            · subst hij; simp [hGid0, g]
            · have hNe : (st0.groups[i]'hi).groupId ≠ gid0 := fun h =>
                hij (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hGid0.trans h.symm))
              simp [hij, beq_false_of_ne hNe]
          rw [hMap, ← sepList_set MetaSlot st0.groups gPos hgPos]
        unfold UnlockedHeapInv
        rw [hHead1Zero] at hCtxClose
        rw [hExtra1, hGrpEq1]
        have hSt1F : st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2]
        refine X86.Entails.trans (by
          change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
          rw [← hCtxClose, ← hMs1, ← hM0Deq]; sep_perm :
          _ ⊢ (AllocSlotROData pl ∗ A ∗
               ((AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
                 sepList MetaSlot st1.groups ∗
                 sepList (GroupAt x86VmResources vg) st0.groups ∗
                 sepList (MetaAreaAt x86VmResources vg st0.secret) st0.metaAreas ∗
                 FreeMetaRingSep st0.freeMetaRing ∗
                 X86.brkOwn st0.brkStart st0.brkCur ∗
                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                AllocatorExtraInv physAvail st0))) ?_
        refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))
        exact X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl
      | cons gid1 rest1 =>
        -- Multi-node empty head: `B3 -> B4 -> B7 -> B5 -> B10`
        obtain ⟨hHead1Eq, hNextNz, hNextNeSelf, p1, hp1, hGid1, hMa1, hCases⟩ :=
          sepList_metaSlot_dequeue_multi hInv0 hsc hgPos hRing0 hGid0
        have hEqFalse : (g.metaAddr == g.nextMeta) = false := beq_false_of_ne hNextNeSelf.symm
        simp only [hEqFalse, Bool.false_eq_true, ↓reduceIte]
        let st1 := Pure.dequeueEmptyHeadState st0 sc gid0 (gid1 :: rest1)
        obtain ⟨hInv1, hTbl1⟩ := Pure.dequeueEmptyHead_inv hInv0 hsc hRing0 hEmptyHead
        have hGrpsLen1 : st1.groups.length = st0.groups.length := by
          simp [st1, Pure.dequeueEmptyHeadState]
        have hVa1 : X86VaBounds st1 := x86VaBounds_dequeueEmptyHead hVa0
        have hExtra1 : AllocatorExtraInv physAvail st1 = AllocatorExtraInv physAvail st0 :=
          allocatorExtraInv_dequeueEmptyHead
        obtain ⟨Fc, hCtxOpen, hCtxClose⟩ :=
          allocCtx_dequeueEmptyHead (pl.atomAddr malloc_contextAtomId) st0 (gid0 := gid0)
            (rest := gid1 :: rest1) hsc
        have hGrpEq1 : sepList (GroupAt x86VmResources vg) st1.groups =
            sepList (GroupAt x86VmResources vg) st0.groups := by
          have hMap : st1.groups.map (GroupAt x86VmResources vg) =
              st0.groups.map (GroupAt x86VmResources vg) := by
            simp only [st1, Pure.dequeueEmptyHeadState, List.map_map]
            congr 1; funext x; dsimp only [Function.comp_apply, Pure.dequeueGroupMap]
            by_cases hEq : (x.groupId == gid0) = true
            · simp only [hEq, ↓reduceIte]; rfl
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
              cases (gid1 :: rest1).idxOf? x.groupId <;> rfl
          have hSepMap : ∀ (l1 l2 : List Pure.GroupDesc),
              l1.map (GroupAt x86VmResources vg) = l2.map (GroupAt x86VmResources vg) →
              sepList (GroupAt x86VmResources vg) l1 = sepList (GroupAt x86VmResources vg) l2 := by
            intro l1; induction l1 with
            | nil => intro l2 h; cases l2 <;> simp_all
            | cons a xs ih =>
              intro l2 h; cases l2 with
              | nil => simp at h
              | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h
                simp only [sepList_cons, h.1, ih bs h.2]
          exact hSepMap _ _ hMap
        have hp1_1 : p1 < st1.groups.length := by
          simp [st1, Pure.dequeueEmptyHeadState, hp1]
        have hG1Orig : st1.groups[p1]'hp1_1 =
            Pure.dequeueGroupMap gid0
              ((gid1 :: rest1).map fun gid =>
                match st0.groups.find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64)
              (gid1 :: rest1) (st0.groups[p1]'hp1) :=
          List.getElem_map _
        have hG1Id : (st1.groups[p1]'hp1_1).groupId = gid1 := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hGid1
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hGid1
        have hG1Meta : (st1.groups[p1]'hp1_1).metaAddr = g.nextMeta := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hMa1
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hMa1
        have hG1Sc : (st1.groups[p1]'hp1_1).sc = sc := by
          obtain ⟨p1', hp1', hGid1', hSc1', _⟩ :=
            find_group_in_ring hInv0 hsc hRing0 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpEq' : p1' = p1 := Pure.nodup_map_getElem_eq
            hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp1' hp1 (hGid1'.trans hGid1.symm)
          subst p1'
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact hSc1'
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact hSc1'
        obtain ⟨hG1Av0, hG1FmNe⟩ :=
          activeRing_tail_masks hInv0 hsc hRing0 List.mem_cons_self (List.getElem_mem hp1) hGid1
        have hG1Masks : (st1.groups[p1]'hp1_1).availMask = 0#32 ∧ (st1.groups[p1]'hp1_1).freedMask ≠ 0#32 := by
          rw [hG1Orig]; unfold Pure.dequeueGroupMap
          split
          · exact ⟨hG1Av0, hG1FmNe⟩
          · cases (gid1 :: rest1).idxOf? (st0.groups[p1]'hp1).groupId <;> exact ⟨hG1Av0, hG1FmNe⟩
        have hRing1 : st1.activeRings[sc]? = some (gid1 :: rest1) := by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_self hLen]
        have hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st1, Pure.dequeueEmptyHeadState]; rw [List.getElem?_set_ne (by omega)]
        have hMono1 : Pure.AllocSlotMetaMono st0 st1 :=
          fun ma h => ⟨ma, h, rfl, Nat.le_refl _⟩
        -- Repack `UnlockedHeapInv` back to clean form first, then open 2-node or 3-node `MetaSlot`s
        refine X86.Entails.trans (by
          change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
          rw [hUOpen]; sep_perm :
          _ ⊢ (AllocSlotROData pl ∗ A ∗
               UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
               AllocatorExtraInv physAvail st0)) ?_
        unfold UnlockedHeapInv
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
        refine X86.pure_sepConj_elim_left fun _ => ?_
        have hEmpty1 : AllocSlotEmptyRingRel st0 st1 := by
          have hR := hRing0; rw [← hGid0] at hR
          have hE := AllocSlotEmptyRingRel_dequeueEmptyHead hInv0 hsc hgPos hR hAv0 hFm0
          simpa [st1, hGid0] using hE
        have hFinishB10 := as_b10_wp (vg := vg) (cfg := cfg) (onExit := onExit) (mode := mode) (physAvail := physAvail) (slotsAvail := slotsAvail) (st1 := st1) (gid0 := gid1) (gPos := p1) (rest := rest1)
          hEnv hsc hReqFit hp1_1 hInv1 hVa1 hRing1 hG1Id hG1Sc
          (hHead1Eq.trans hG1Meta.symm) hG1Masks.1 hG1Masks.2 hTbl1 hLow1 hMono1 rfl rfl hEmpty1.1 hA
        dsimp only at hFinishB10
        rw [hG1Meta] at hFinishB10
        have hSt1F : st1.secret = st0.secret ∧ st1.metaAreas = st0.metaAreas ∧
            st1.freeMetaRing = st0.freeMetaRing ∧ st1.brkStart = st0.brkStart ∧ st1.brkCur = st0.brkCur :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hCases with ⟨hR1Nil, hg0Prev, hg1Prev, hg1Next, Fms, hMsOld, hMsNew⟩ |
            ⟨pL, hpL, hMaL, _, _, _, Fms, hMsOld, hMsNew⟩
        · -- 2-node ring: `g1 = g.next = g.prev`
          let g1 := st0.groups[p1]'hp1
          rw [hMsOld, metaSlot_split_links g, metaSlot_split_links g1, hCtxOpen]
          -- `B4`: unlink `g` from `g1`
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g1.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.prevMeta = g1.metaAddr from hg0Prev])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.nextMeta = g1.metaAddr from hMa1.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 (activeRingHead st0 sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hHeadEq : (g.metaAddr == activeRingHead st0 sc) = true := by rw [hHead0]; simp
          simp only [hHeadEq, ↓reduceIte]
          -- `B7`: store `g.nextMeta` to `ctx.active[sc]` -> `B5`
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          -- `B5`: zero `g->next`, zero `g->prev`, reload `ctx.active[sc]` (`= g.nextMeta ≠ 0`) -> `B10`
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hNzB : (g.nextMeta != 0#64) = true := by simp [g, hNextNz]
          simp only [hNzB, ↓reduceIte]
          refine X86.Entails.trans ?_ hFinishB10
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          unfold UnlockedHeapInv
          rw [hHead1Eq] at hCtxClose
          rw [← hCtxClose, ← hMsNew, hExtra1, hGrpEq1,
            hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2,
            ← metaSlot_update_links g 0#64 0#64, ← metaSlot_update_links g1 g1.metaAddr g1.metaAddr,
            ← hMa1, ← hg0Prev]
          refine X86.Entails.trans ?_
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          have hOff0 : BitVec.ofNat 64 Pure.META_OFF_PREV = 0#64 := rfl
          have hOff8 : BitVec.ofNat 64 Pure.META_OFF_NEXT = 8#64 := rfl
          unfold X86.ptsToU64
          rw [hOff0, hOff8, BitVec.add_zero]
          dsimp only [g, g1]
          sep_perm
        · -- 3+-node ring: `g1 = g.next`, `gL = g.prev` (`g1 ≠ gL`)
          let g1 := st0.groups[p1]'hp1
          let gL := st0.groups[pL]'hpL
          rw [hMsOld, metaSlot_split_links g, metaSlot_split_links g1, metaSlot_split_links gL, hCtxOpen]
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (gL.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gL.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := gL.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.prevMeta = gL.metaAddr from hMaL.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 g.prevMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 0#64) .full (AsmCore.leBytes64 g.prevMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g1.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g1.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g1.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64]; rw [show g.nextMeta = g1.metaAddr from hMa1.symm])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 (activeRingHead st0 sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hHeadEq : (g.metaAddr == activeRingHead st0 sc) = true := by rw [hHead0]; simp
          simp only [hHeadEq, ↓reduceIte]
          -- `B7` -> `B5` -> `B10`
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr10])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          wp_erased_enter_l2
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            unfold X86.ptsToU64; sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 8#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            unfold X86.ptsToU64
            rw [show g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr from BitVec.add_zero _]
            sep_perm :
            _ ⊢ (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
            (a := g.metaAddr + 0#64)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [envGet, List.getD, List.getElem?_cons_zero, 
            Option.getD_some, 
            ProofLib.V4.Tactics.val_encodeLE_w64]
          repeat wp_erased_pure
          refine X86.Entails.trans (by
            change (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
                   (AsmCore.leBytes64 g.nextMeta) ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
            (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
            (bs := AsmCore.leBytes64 g.nextMeta)
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr50])
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
          repeat wp_erased_pure
          wp_erased_term
          have hNzB : (g.nextMeta != 0#64) = true := by simp [g, hNextNz]
          simp only [hNzB, ↓reduceIte]
          refine X86.Entails.trans ?_ hFinishB10
          refine X86.Entails.trans (by
            change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 g.nextMeta) ∗ _) ⊢ _
            sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          unfold UnlockedHeapInv
          rw [hHead1Eq] at hCtxClose
          rw [← hCtxClose, ← hMsNew, hExtra1, hGrpEq1,
            hSt1F.1, hSt1F.2.1, hSt1F.2.2.1, hSt1F.2.2.2.1, hSt1F.2.2.2.2,
            ← metaSlot_update_links g 0#64 0#64, ← metaSlot_update_links g1 gL.metaAddr g1.nextMeta,
            ← metaSlot_update_links gL gL.prevMeta g1.metaAddr, ← hMa1, ← hMaL]
          refine X86.Entails.trans ?_
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
              (X86.pure_sepConj_intro_left ⟨hInv1, hVa1⟩ X86.Entails.rfl))))
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          have hOff0 : BitVec.ofNat 64 Pure.META_OFF_PREV = 0#64 := rfl
          have hOff8 : BitVec.ofNat 64 Pure.META_OFF_NEXT = 8#64 := rfl
          unfold X86.ptsToU64
          rw [hOff0, hOff8, BitVec.add_zero]
          dsimp only [g, g1, gL]
          sep_perm


/-! ## 3. Shared Finalize Path (`B83 -> B85 -> B87 -> B116 -> B36`) -/

/-- Absorb a `|==>` update right before any `.store` op in `wpOps x86V4Arch .erased`. -/
private theorem as_wpOps_bupd_store {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {P Q : X86.SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  simp only [wpOps] at hCont ⊢
  refine X86.Entails.trans hUpd ?_
  refine X86.Entails.trans (X86.bupd_mono hCont) ?_
  rw [wpOp_store_erased_eq (A := x86V4Arch) envCtx cfg ab onExit w addrVar valVar env _]
  exact X86.bupd_idemp _

/-- `fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (fullSlotMask32 activeIdx)` since bit 0 is set. -/
private theorem fullSlotMask32_sub_one_eq_pop {activeIdx : Nat} (hAct : activeIdx < 32) :
    Pure.fullSlotMask32 activeIdx - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx) := by
  have hfin : ∀ a : Fin 32,
      Pure.fullSlotMask32 a.val - 1#32 = Pure.popLowestBit32 (Pure.fullSlotMask32 a.val) := by decide
  exact hfin ⟨activeIdx, hAct⟩

private abbrev as_optU8 (a : BitVec 64) (v : Option (BitVec 8)) : X86.SepProp :=
  match v with
  | none => X86.ptsToUninit a 1
  | some b => X86.ptsTo a .full [b]

private abbrev as_optU16 (a : BitVec 64) (v : Option (BitVec 16)) : X86.SepProp :=
  match v with
  | none => X86.ptsToUninit a 2
  | some w => X86.ptsTo a .full (AsmCore.leBytes16 w)

private theorem as_wpOps_load_optU8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 8)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ b : BitVec 8, (∀ b0, old = some b0 → b = b0) → (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (as_optU8 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.Core.V5.wpOps_load_uninit_erased (A := x86V4Arch) (w := .w8) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b, _ | _⟩ <;> simp [MemW.bytes] at hLen
    rw [ProofLib.V4.Tactics.val_decodeLE_w8]
    exact hCont b (fun _ h => by cases h)
  | some b =>
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := a) (dq := .full) (bs := [b]) hAddr (by simp [MemW.bytes]) ?_
    rw [ProofLib.V4.Tactics.val_decodeLE_w8]
    exact hCont b (fun _ h => by cases h; rfl)

private theorem as_leBytes16_of_pair (b0 b1 : BitVec 8) :
    let v : BitVec 16 := b0.zeroExtend 16 ||| (b1.zeroExtend 16 <<< 8)
    AsmCore.leBytes16 v = [b0, b1] ∧ Val.decodeLE .w16 [b0, b1] = .int .w16 v := by
  intro v
  have h1 : AsmCore.leBytes16 v = [b0, b1] := by
    simp only [AsmCore.leBytes16, List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show i < 16 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [v, hi, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega]
  refine ⟨h1, ?_⟩
  rw [← h1, ProofLib.V4.Tactics.val_decodeLE_w16]

private theorem as_wpOps_load_optU16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 16)} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ v : BitVec 16, (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (as_optU16 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.Core.V5.wpOps_load_uninit_erased (A := x86V4Arch) (w := .w16) hAddr fun bs hLen => ?_
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp [MemW.bytes] at hLen
    have ⟨hLe, hDec⟩ := as_leBytes16_of_pair b0 b1
    rw [hDec, ← hLe]
    exact hCont _
  | some v =>
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := a) (dq := .full) (bs := AsmCore.leBytes16 v) hAddr (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    rw [ProofLib.V4.Tactics.val_decodeLE_w16]
    exact hCont v

private theorem as_wpOps_store_optU8 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 8)} {b : BitVec 8} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hCont : (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (as_optU8 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8) hAddr ?_
    rw [hVal]; exact hCont
  | some oldB =>
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := a) (oldBs := [oldB]) hAddr (by simp [MemW.bytes]) ?_
    rw [hVal]; exact hCont

private theorem as_wpOps_store_optU16 {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {a : BitVec 64} {old : Option (BitVec 16)} {w : BitVec 16} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : Val.encodeLE .w16 (envGet env valVar) = AsmCore.leBytes16 w)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes16 w) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (as_optU16 a old ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit (.store .w16 addrVar valVar :: rest) env k := by
  cases old with
  | none =>
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w16) hAddr ?_
    rw [hVal]; exact hCont
  | some oldW =>
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w16)
      (a := a) (oldBs := AsmCore.leBytes16 oldW) hAddr (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    rw [hVal]; exact hCont

private theorem as_slot_free_split (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16))
    (hStrGe4 : 4 ≤ g.stride) (hStrLt : g.stride < 2 ^ 64) :
    SlotAt g idx (.free hdr3) =
      (X86.ptsTo (g.slotAddr idx + 0xfffffffffffffffc#64) .full [0#8] ∗
       as_optU8 (g.slotAddr idx + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗
       as_optU16 (g.slotAddr idx + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗
       X86.ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  unfold SlotAt as_optU8 as_optU16
  have ha4 : g.slotAddr idx - 4#64 = g.slotAddr idx + 0xfffffffffffffffc#64 := by bv_omega
  have ha3 : g.slotAddr idx - 3#64 = g.slotAddr idx + 0xfffffffffffffffd#64 := by bv_omega
  have ha2 : g.slotAddr idx - 2#64 = g.slotAddr idx + 0xfffffffffffffffe#64 := by bv_omega
  cases hdr3 with
  | none =>
    simp only [Option.map_none, X86.ptsToU8, ha4, ha3]
    have hS : 1 + (2 + (g.stride - 4)) = g.stride - 1 := by omega
    have h0 := X86.ptsToUninit_add (addr := g.slotAddr idx + 0xfffffffffffffffd#64)
      (n := 1) (m := 2 + (g.stride - 4)) (by omega)
    rw [hS] at h0
    rw [h0, show g.slotAddr idx + 0xfffffffffffffffd#64 + BitVec.ofNat 64 1 =
        g.slotAddr idx + 0xfffffffffffffffe#64 by bv_omega,
        X86.ptsToUninit_add (by omega),
        show g.slotAddr idx + 0xfffffffffffffffe#64 + BitVec.ofNat 64 2 = g.slotAddr idx by bv_omega]
  | some pair =>
    rcases pair with ⟨b3, off16⟩
    simp only [Option.map_some, ← ha4, ← ha3, ← ha2]
    have hCons : ([0#8, b3] ++ AsmCore.leBytes16 off16) = [0#8] ++ ([b3] ++ AsmCore.leBytes16 off16) := rfl
    rw [hCons, X86.ptsTo_append (by simp [AsmCore.leBytes16]),
        X86.ptsTo_append (by simp [AsmCore.leBytes16])]
    have h1 : (g.slotAddr idx - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length =
        g.slotAddr idx - 3#64 := by simp; bv_omega
    have h2 : (g.slotAddr idx - 3#64) + BitVec.ofNat 64 ([b3] : List (BitVec 8)).length =
        g.slotAddr idx - 2#64 := by simp; bv_omega
    rw [h1, h2, X86.sepConj_assoc, X86.sepConj_assoc]

/-- Unified finalize stepper `B83 -> B85 -> B87 -> B116 -> B36` shared by both root-`mmap`
    (`0 < newG.mapPages`, `oldActOpt = some 0#8`) and nested-group (`newG.mapPages = 0`, `none`) paths. -/
private theorem as_b83_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail activeIdx lastIdx : Nat}
    {st0 : Pure.MallocngState} {newG : Pure.GroupDesc}
    {oldUsage flagsIn : BitVec 64} {oldActOpt : Option (BitVec 8)} {A F : X86.SepProp}
    (hsc : sc < 48) (hLast : lastIdx < 32) (hActLe : activeIdx ≤ lastIdx)
    (hNewFields : newG.sc = sc ∧ newG.lastIdx = lastIdx ∧ newG.activeIdx = activeIdx ∧
      newG.freeable = true ∧ newG.prevMeta = newG.metaAddr ∧ newG.nextMeta = newG.metaAddr ∧
      newG.availMask = Pure.fullSlotMask32 activeIdx ∧
      newG.freedMask = (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx))
    (hFlagsFinal :
      let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
          ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
          ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
      (flagsIn &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
        Pure.packMetaFlags lastIdx true sc newG.mapPages)
    (hOldActMp : 0 < newG.mapPages → oldActOpt = some 0#8)
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hPack :
      let poppedNewG := { newG with availMask := Pure.popLowestBit32 newG.availMask }
      (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 (lastIdx + 1))) ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 newG.metaAddr) ∗
       MetaSlot poppedNewG ∗
       X86.ptsToU64 newG.groupAddr .full newG.metaAddr ∗
       GroupActiveIdxAt newG ∗
       F) ⊢ AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
              [.int .w64 0#64, .int .w64 newG.groupAddr]) :
    (A ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 oldUsage) ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 0#64) ∗
     X86.ptsToU64 newG.metaAddr .full 0#64 ∗
     X86.ptsToU64 (newG.metaAddr + 8#64) .full 0#64 ∗
     X86.ptsToUninit (newG.metaAddr + 16#64) 8 ∗
     X86.ptsToUninit (newG.metaAddr + 24#64) 4 ∗
     X86.ptsToUninit (newG.metaAddr + 28#64) 4 ∗
     X86.ptsToU64 (newG.metaAddr + 32#64) .full flagsIn ∗
     X86.ptsToUninit newG.groupAddr 8 ∗
     as_optU8 (newG.groupAddr + 8#64) oldActOpt ∗
     F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 83
        [.int .w64 (BitVec.ofNat 64 activeIdx),
         .int .w64 (BitVec.ofNat 64 (lastIdx + 1)),
         .int .w64 (BitVec.ofNat 64 (lastIdx + 1)),
         .int .w64 newG.metaAddr, .int .w64 newG.groupAddr,
         .int .w64 (BitVec.ofNat 64 lastIdx),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hActLt : activeIdx < 32 := by omega
  have hUsageAddr : pl.atomAddr malloc_contextAtomId +
      (BitVec.ofNat 64 sc <<< 3) + 0x1d0#64 =
      pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc) := by
    have hSh : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
    rw [hSh]; bv_omega
  have hActAddr10 : pl.atomAddr malloc_contextAtomId +
      ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    have hSh : ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
        BitVec.ofNat 64 (80 + 8 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
        
        Nat.mod_eq_of_lt (by omega : 80 + 8 * sc < 2 ^ 64)]; omega
    rw [hSh, BitVec.ofNat_add, BitVec.add_assoc]
  have hTrAct : BitVec.truncate 32 (BitVec.ofNat 64 activeIdx) = BitVec.ofNat 32 activeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : activeIdx < 2 ^ 32)]
  have hTrLast : BitVec.truncate 32 (BitVec.ofNat 64 lastIdx) = BitVec.ofNat 32 lastIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hTrCnt : BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32 = BitVec.ofNat 32 lastIdx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [
      Nat.mod_eq_of_lt (by omega : lastIdx + 1 < 2 ^ 32)])]
    simp [
      Nat.mod_eq_of_lt (by omega : lastIdx + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hTrSc : BitVec.truncate 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
  have hAvMaskEq : (2#32 <<< ((BitVec.ofNat 32 activeIdx).toNat % 32)) - 1#32 =
      Pure.fullSlotMask32 activeIdx := by
    have hfin : ∀ a : Fin 32, (2#32 <<< ((BitVec.ofNat 32 a.val).toNat % 32)) - 1#32 =
        Pure.fullSlotMask32 a.val := by decide
    exact hfin ⟨activeIdx, hActLt⟩
  have hFmMaskEq : (2#32 <<< ((BitVec.ofNat 32 lastIdx).toNat % 32)) + ~~~Pure.fullSlotMask32 activeIdx =
      Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx := by
    have hSh : (2#32 <<< ((BitVec.ofNat 32 lastIdx).toNat % 32)) = 2#32 <<< BitVec.ofNat 32 lastIdx := by
      have hfin : ∀ a : Fin 32, (2#32 <<< ((BitVec.ofNat 32 a.val).toNat % 32)) = 2#32 <<< BitVec.ofNat 32 a.val := by decide
      exact hfin ⟨lastIdx, hLast⟩
    rw [hSh]; exact newGroup_freedMask_bv32 hActLe hLast
  -- `B83`: atomic add `usage_by_class[sc]`, initialize `m` & `g`, pop slot 0 -> `B85`
  wp_erased_enter_l2
  repeat wp_erased_pure
  -- 1. `RMW.add.w64` on `ctx.usage_by_class[sc]`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 oldUsage) ∗ _)) ?_
  refine as_rmw_add64 (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc))
    (oldV := oldUsage) (deltaV := BitVec.ofNat 64 (lastIdx + 1))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hUsageAddr])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- 2. `ST.w64 [m + 16] := groupAddr`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 16#64) 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 16#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  -- 3. `ST.w32 [m + 24] := fullSlotMask32 activeIdx`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 24#64) 4 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, BitVec.truncate, hTrAct, hAvMaskEq]
  repeat wp_erased_pure
  -- 4. `LD.w32 [m + 24]` (`= fullSlotMask32 activeIdx`)
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  -- 5. `ST.w32 [m + 28] := fullSlotMask32 lastIdx &&& ~~~fullSlotMask32 activeIdx`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit (newG.metaAddr + 28#64) 4 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 28#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, BitVec.truncate, hTrLast, hFmMaskEq]
  repeat wp_erased_pure
  -- 6. `ST.w64 [groupAddr] := newG.metaAddr`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToUninit newG.groupAddr 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := newG.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  -- 7. `LD.w64 [m + 16]` (`= groupAddr`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 16#64) .full (AsmCore.leBytes64 newG.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 newG.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  -- 8. `LD.w8 [groupAddr + 8]` (`oldActOpt` -> `oldActByte`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (as_optU8 (newG.groupAddr + 8#64) oldActOpt ∗ _)) ?_
  refine as_wpOps_load_optU8 (a := newG.groupAddr + 8#64) (old := oldActOpt)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) fun oldActByte hOldActEq => ?_
  have hOldActMp' : 0 < newG.mapPages → oldActByte &&& 0xe0#8 = 0#8 := fun hPos => by
    rw [hOldActEq 0#8 (hOldActMp hPos)]; rfl
  repeat wp_erased_pure
  -- 9. `ST.w8 [groupAddr + 8]` (5-bit RMW -> `GroupActiveIdxAt newG`)
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := newG.groupAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, BitVec.truncate]
  repeat wp_erased_pure
  -- 10. `LD.w16 [m + 32]` (split `ptsToU64 (m + 32) .full flagsIn`)
  refine X86.Entails.trans (by
    rw [ptsToU64_split_lo16 (newG.metaAddr + 32#64) flagsIn]; sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 32#64) .full (AsmCore.leBytes16 (flagsIn.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := newG.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (flagsIn.truncate 16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure
  -- 11. `LD.w32 [m + 24]` (`= fullSlotMask32 activeIdx`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64) (dq := .full) (bs := AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  -- 12. `LD.w64 [m + 8]` (`= 0#64`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  -- 13. `ST.w16 [m + 32]` (flags low 16 bits)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 32#64) .full (AsmCore.leBytes16 (flagsIn.truncate 16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w16)
    (a := newG.metaAddr + 32#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w16]
  repeat wp_erased_pure
  -- 14. `ST.w32 [m + 24] := fullSlotMask32 activeIdx - 1`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 activeIdx)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := newG.metaAddr + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, fullSlotMask32_sub_one_eq_pop hActLt]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B85`: `LD.w64 [m + 0]` (`= 0#64`) -> `B87`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 0#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B87`: `LD.w64 [ctx.active[sc]]` (`= 0#64`) -> `B116`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
    (bs := AsmCore.leBytes64 0#64)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hActAddr10)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `B116`: `ST.w64 [m + 8] := m`, `ST.w64 [m + 0] := m`, `ST.w64 [ctx.active[sc]] := m` -> `B36`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 8#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := newG.metaAddr + 0#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 0#64) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; exact hActAddr10)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  wp_erased_term
  -- Repack `MetaSlot poppedNewG` and `GroupActiveIdxAt newG`, then finish via `as_b36_wp`
  have hLo16Eq :
      ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
        (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
       (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
          (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32).truncate 16 =
      (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
        ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16 := by
    rw [hTrSc, hTrCnt]
    have hIns16 : (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
        (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 16 =
        flagsIn.truncate 16 &&& 0xf000#16 :=
      ProofLib.V4.trunc_w16_insertBits_low16 _ _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hBitIns : ((bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
        (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32).getLsbD i =
        ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32).getLsbD i := by
      have h := congrArg (fun x : BitVec 16 => x.getLsbD i) hIns16
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at h
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      simp only [hi, show i < 32 by omega, decide_true, Bool.true_and] at h ⊢
      exact h
    have hSh6 : (BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32 = (BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6 := rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and, hBitIns, hSh6]
  have hFlagsClose :
      (X86.ptsTo (newG.metaAddr + 32#64) .full
         (AsmCore.leBytes16
           (BitVec.truncate 16
             ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
               (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
              (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
                 (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32))) ∗
       X86.ptsTo (newG.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flagsIn).drop 2)) =
      X86.ptsToU64 (newG.metaAddr + 32#64) .full (Pure.packMetaFlags lastIdx true sc newG.mapPages) := by
    rw [hLo16Eq, ptsToU64_update_lo16, hFlagsFinal]
  have hMetaClose :
      (X86.ptsTo (newG.metaAddr + 0#64) .full (AsmCore.leBytes64 newG.metaAddr) ∗
       X86.ptsTo (newG.metaAddr + 8#64) .full (AsmCore.leBytes64 newG.metaAddr) ∗
       X86.ptsTo (newG.metaAddr + 16#64) .full (AsmCore.leBytes64 newG.groupAddr) ∗
       X86.ptsTo (newG.metaAddr + 24#64) .full (AsmCore.leBytes32 (Pure.popLowestBit32 (Pure.fullSlotMask32 activeIdx))) ∗
       X86.ptsTo (newG.metaAddr + 28#64) .full (AsmCore.leBytes32 (Pure.fullSlotMask32 lastIdx &&& ~~~Pure.fullSlotMask32 activeIdx)) ∗
       X86.ptsToU64 (newG.metaAddr + 32#64) .full (Pure.packMetaFlags lastIdx true sc newG.mapPages)) =
      MetaSlot { newG with availMask := Pure.popLowestBit32 newG.availMask } := by
    rcases hNewFields with ⟨hScG, hLastG, _, hFrG, hPrevG, hNextG, hAvG, hFmG⟩
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hScG, hLastG, hFrG, hPrevG, hNextG, hAvG, hFmG]
    change _ = (X86.ptsTo (newG.metaAddr + 0#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 8#64) .full _ ∗
      X86.ptsTo (newG.metaAddr + 16#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 24#64) .full _ ∗
      X86.ptsTo (newG.metaAddr + 28#64) .full _ ∗ X86.ptsTo (newG.metaAddr + 32#64) .full _)
    sep_perm
  have hActPack :
      X86.ptsTo (newG.groupAddr + 8#64) .full
        [((BitVec.ofNat 32 activeIdx &&& 0x1f#32) ||| (oldActByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8] ⊢
      GroupActiveIdxAt newG := by
    have hId : ({ newG with activeIdx := activeIdx } : Pure.GroupDesc) = newG := by
      cases newG; simp_all
    rw [← hId]
    exact groupActiveIdxAt_of_rmw newG hActLt hOldActMp'
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ (X86.ptsTo (newG.groupAddr + 8#64) .full
           [((BitVec.ofNat 32 activeIdx &&& 0x1f#32) ||| (oldActByte.zeroExtend 32 &&& 0xffffffe0#32)).truncate 8] ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hActPack) ?_
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((X86.ptsTo (newG.metaAddr + 32#64) .full
           (AsmCore.leBytes16
             (BitVec.truncate 16
               ((((BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 0x3f#32) <<< 6) |||
                 (((BitVec.truncate 32 (BitVec.ofNat 64 (lastIdx + 1)) - 1#32) &&& 0x1f#32) ||| 0x20#32)) |||
                (bvInsertBits 0 16 (BitVec.zeroExtend 64 (flagsIn.truncate 16))
                   (BitVec.zeroExtend 64 (flagsIn.truncate 16 &&& 0xf000#16))).truncate 32))) ∗
          X86.ptsTo (newG.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 flagsIn).drop 2)) ∗ _)) ?_
  rw [hFlagsClose]
  refine X86.Entails.trans (by
    rw [← hMetaClose]
    sep_perm :
    _ ⊢ (A ∗
         (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 (lastIdx + 1))) ∗
          X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 newG.metaAddr) ∗
          MetaSlot { newG with availMask := Pure.popLowestBit32 newG.availMask } ∗
          X86.ptsToU64 newG.groupAddr .full newG.metaAddr ∗
          GroupActiveIdxAt newG ∗ F))) ?_
  exact as_b36_wp hA hPack


/-! ## 4. Root-`mmap` Path (`B45..B49`, `B53..B82`) -/

private theorem u64ArrayAt_focus_update (base : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hi : i < xs.length) :
    ∃ F : X86.SepProp,
      u64ArrayAt base xs = (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (xs[i]'hi) ∗ F) ∧
      ∀ v : BitVec 64,
        (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v ∗ F) =
          u64ArrayAt base (xs.set i v) := by
  unfold u64ArrayAt
  have hzi : i < xs.zipIdx.length := by simpa using hi
  refine ⟨sepList (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1)
      (xs.zipIdx.take i ++ xs.zipIdx.drop (i + 1)), ?_, fun v => ?_⟩
  · have h := sepList_extract (fun (p : BitVec 64 × Nat) =>
      X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1) xs.zipIdx i hzi
    simpa [List.getElem_zipIdx] using h
  · have hEq : (xs.set i v).zipIdx = xs.zipIdx.set i (v, i) := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hki : k = i
      · subst hki; simp [List.getElem_zipIdx]
      · simp [List.getElem_zipIdx, List.getElem_set_ne (Ne.symm hki)]
    rw [hEq, ← sepList_set _ xs.zipIdx i hzi (v, i)]

private theorem allocCtx_focus_usage (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc : Nat} (hInv : Pure.MallocngStateInv st) (hsc : sc < 48) :
    let oldUsage := st.usageByClass.getD sc 0#64
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 oldUsage) ∗ F) ∧
      ∀ v : BitVec 64,
        (X86.ptsTo (ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc)) .full (AsmCore.leBytes64 v) ∗ F) =
          AllocCtx ctxAddr { st with usageByClass := st.usageByClass.set sc v } := by
  intro oldUsage
  have hULen : st.usageByClass.length = 48 := hInv.2.2.2.2.1
  have hscU : sc < st.usageByClass.length := by omega
  have hGetEq : st.usageByClass[sc]'hscU = oldUsage := by
    dsimp only [oldUsage]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hscU, Option.getD_some]
  obtain ⟨Fu, hUOld, hUNew⟩ := u64ArrayAt_focus_update
    (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass hscU
  have h464 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS = ctxAddr + 464#64 := rfl
  rw [h464, hGetEq] at hUOld
  rw [h464] at hUNew
  unfold AllocCtx
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      Fu ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun v => ?_⟩
  · rw [h464, hUOld]; unfold X86.ptsToU64; sep_perm
  · have hHeadEq : ∀ k, activeRingHead { st with usageByClass := st.usageByClass.set sc v } k =
        activeRingHead st k := fun _ => rfl
    have hMapEq : ((List.range Pure.NUM_SIZE_CLASSES).map
        (activeRingHead { st with usageByClass := st.usageByClass.set sc v })) =
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) := by
      congr 1
    rw [h464, hMapEq, ← hUNew v]; unfold X86.ptsToU64; sep_perm

private theorem allocCtx_focus_mmapCounter (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 12#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 st.mmapCounter)) ∗ F) ∧
      ∀ n : Nat,
        (X86.ptsTo (ctxAddr + 12#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 n)) ∗ F) =
          AllocCtx ctxAddr { st with mmapCounter := n } := by
  unfold AllocCtx
  have h12 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER = ctxAddr + 12#64 := rfl
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun n => ?_⟩
  · rw [h12]; unfold X86.ptsToU32; sep_perm
  · rw [h12]; unfold X86.ptsToU32; sep_perm

private theorem updateUsageMmap_preserves {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (n : Nat) (hn : n < 2 ^ 32) (sc : Nat) (v : BitVec 64) :
    let st' : Pure.MallocngState :=
      { st with mmapCounter := n, usageByClass := st.usageByClass.set sc v }
    Pure.MallocngStateInv st' ∧ X86VaBounds st' ∧
    (∀ k, activeRingHead st' k = activeRingHead st k) := by
  intro st'
  rcases hInv with ⟨h1, _h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  refine ⟨⟨h1, hn, h3, h4, by simpa [st'] using h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩,
    hVa, fun _ => rfl⟩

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
  wp_erased_enter_l2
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
  wp_erased_enter_l2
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
      rw [BitVec.ofNat_add]; bv_omega
    have hAdd : BitVec.ofNat 64 req +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (req + 20)) &&& 0xfff#32) + 0x14#64 =
        BitVec.ofNat 64 (req + 20) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (req + 20)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add]; bv_omega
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
  wp_erased_enter_l2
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
    wp_erased_enter_l2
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
    wp_erased_enter_l2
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
      wp_erased_enter_l2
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
      rw [BitVec.ofNat_add]; bv_omega
    have hAdd : BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) + 0x10#64 =
        BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (cnt0 * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add]; bv_omega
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
  wp_erased_enter_l2
  repeat wp_erased_pure
  wp_erased_term
  rw [hPg0Eq]
  cases hG : ((guardFlag64.truncate 32 &&& guardFlag64.truncate 32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- `B61`
    wp_erased_enter_l2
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
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    have hMul : BitVec.ofNat 64 c' * BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) := by rw [BitVec.ofNat_mul]
    rw [hMul]
    have hP := pageAlignUp_bv64_eq (x := c' * Pure.sizeClassStride sc + 16) (by omega) (by omega)
    dsimp only at hP
    have hSub : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc)) =
        (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) := by
      rw [BitVec.ofNat_add]; bv_omega
    have hAdd : BitVec.ofNat 64 (c' * Pure.sizeClassStride sc) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) + 0x10#64 =
        BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16) +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 - BitVec.ofNat 64 (c' * Pure.sizeClassStride sc + 16)) &&& 0xfff#32) := by
      rw [BitVec.ofNat_add]; bv_omega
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
  wp_erased_enter_l2
  repeat wp_erased_pure
  wp_erased_term
  rw [hModEq]
  by_cases hm1 : sc % 4 = 1
  · simp only [hm1, beq_self_eq_true, ↓reduceIte]
    -- `B75`
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    rw [(hProdGt 0x8000 (by decide)).1]
    by_cases hle : cnt0 * Pure.sizeClassStride sc ≤ 0x8000
    · simp only [hle, decide_true, ↓reduceIte]; exact hTo60
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      have hB := hRedBnd 2 (Or.inl ⟨hm1, by omega, rfl⟩)
      exact hStep79 2 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inl ⟨hm1, by omega, rfl⟩))
  · have hNe1 : (BitVec.ofNat 32 (sc % 4) == 1#32) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hNe1, Bool.false_eq_true, ↓reduceIte]
    -- `B70`
    wp_erased_enter_l2
    repeat wp_erased_pure
    wp_erased_term
    have hTrMod : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc % 4))) =
        BitVec.ofNat 32 (sc % 4) := by apply BitVec.eq_of_toNat_eq; simp
    rw [hTrMod]
    by_cases hm2 : sc % 4 = 2
    · simp only [hm2, beq_self_eq_true, ↓reduceIte]
      -- `B77`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      rw [(hProdGt 0x4000 (by decide)).1]
      by_cases hle : cnt0 * Pure.sizeClassStride sc ≤ 0x4000
      · simp only [hle, decide_true, ↓reduceIte]; exact hTo60
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
        have hB := hRedBnd 3 (Or.inr (Or.inl ⟨hm2, by omega, rfl⟩))
        exact hStep79 3 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inr (Or.inl ⟨hm2, by omega, rfl⟩)))
    · have hNe2 : (BitVec.ofNat 32 (sc % 4) == 2#32) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp only [hNe2, Bool.false_eq_true, ↓reduceIte]
      -- `B71`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      rw [hTrMod]
      by_cases hm0 : sc % 4 = 0
      · simp only [hm0, BitVec.and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        -- `B72`
        wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
        rw [(hProdGt 0x8000 (by decide)).2]
        by_cases hgt8 : 0x8000 < cnt0 * Pure.sizeClassStride sc
        · simp only [hgt8, decide_true, ↓reduceIte]
          wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
          have hB := hRedBnd 3 (Or.inr (Or.inr (Or.inl ⟨hm0, hgt8, rfl⟩)))
          exact hStep79 3 hB.1 hB.2.1 hB.2.2 (Or.inr (Or.inr (Or.inr ⟨hm0, Or.inl ⟨hgt8, rfl⟩⟩)))
        · simp only [hgt8, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- `B73`
          wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
          rw [(hProdGt 0x2000 (by decide)).1]
          by_cases hle2 : cnt0 * Pure.sizeClassStride sc ≤ 0x2000
          · simp only [hle2, decide_true, ↓reduceIte]; exact hTo60
          · simp only [hle2, decide_false, Bool.false_eq_true, ↓reduceIte]
            wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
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
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    cases hUle : thresh64.ule u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEffLt : (Pure.rootCntOverrideUsageBv st0 sc).toNat < 4 * cnt0 := by
        rw [hThresh, huEq, BitVec.ule_eq_decide] at hUle
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * cnt0 < 2 ^ 64),
          decide_eq_false_iff_not] at hUle
        omega
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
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
  wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
  rw [hOddSc]
  by_cases hOdd : sc % 2 ≠ 0
  · rw [decide_eq_true hOdd]; simp only [↓reduceIte]
    exact hStep58 usage64 (by
      unfold Pure.rootCntOverrideUsageBv
      simp [show ¬ (sc < 32 ∧ sc % 2 = 0) by omega, hUsage0])
  · rw [decide_eq_false hOdd]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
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
        rw [hfin ⟨sc, by omega⟩]; bv_omega
      wp_erased_enter_l2; repeat wp_erased_pure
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
    wp_erased_enter_l2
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
  wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
  rw [hTrSeq]
  by_cases hFF : st1.seq = 0xff#8
  · simp only [hFF, beq_self_eq_true, ↓reduceIte]
    -- `B65 -> B66 × 32 -> B67 -> B56`
    have hULen : st1.unmapSeq.length = 32 := hInv1.2.2.2.2.2.1
    -- Split `unmapSeq` out of `AllocCtx` directly
    obtain ⟨Fu, hUOld, hUNew⟩ := allocCtx_focus_unmapSeq_all (pl.atomAddr malloc_contextAtomId) st1
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    refine X86.Entails.trans (by rw [hUOld]; sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full st1.unmapSeq ∗ _)) ?_
    rw [hEnv.sym8]
    refine as_b66_zero_loop_wp (base := pl.atomAddr malloc_contextAtomId + 848#64) 32 st1.unmapSeq
      (pl.atomAddr malloc_contextAtomId + 848#64) (by simp) (by omega) (Nat.le_refl _) hULen ?_
    intro bs' hLen'
    -- `B67`: store `1#8` to `ctx.seq` (`sym(7)`) -> `B56`
    let st1u : Pure.MallocngState := { st1 with unmapSeq := bs' }
    obtain ⟨Fs, hSOld, hSNew⟩ := allocCtx_focus_seq_update (pl.atomAddr malloc_contextAtomId) st1u
    wp_erased_enter_l2; repeat wp_erased_pure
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
    wp_erased_enter_l2; repeat wp_erased_pure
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
  wp_erased_enter_l2; repeat wp_erased_pure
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
    wp_erased_enter_l2; repeat wp_erased_pure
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
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]; bv_omega)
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

set_option maxRecDepth 2048 in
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
    rw [hSext7]; bv_omega
  have hUAddr : pl.atomAddr malloc_contextAtomId +
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (sc - 7))) + 0x350#64 =
      pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (sc - 7) := by
    rw [hSext7]; bv_omega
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
  wp_erased_enter_l2; repeat wp_erased_pure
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
private theorem as_b46_wp {vg : VaGranularity} {pl : LinkPlacement}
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
  wp_erased_enter_l2; repeat wp_erased_pure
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
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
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
private theorem as_b45_wp {vg : VaGranularity} {pl : LinkPlacement}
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
  wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
  exact as_b46_wp hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit hCnt1 hCnt32 hProd0 hCnt1Sc
    hUsage0 hUsage1 hThreshEq hCntEq hGt2048
    hInv1 hInit1 hVa1 hRing1 hCm hMetaVa hBudFn hTbl1 hLow1 hMono1


/-! ## 5. Nested-Group Path (`B89..B95`, `B99..B115`) -/

/-- `B114 -> B83 -> B85 -> B87 -> B116 -> B36`: finalize a freshly carved nested child group
    (`childG.mapPages = 0`) and pack into `AllocSlotStrongPost`. Keeps `pIdx : Nat` abstract
    until the final `nested_finalize_pack` rewrite to avoid `ctz32Pure` blowup. -/
private theorem as_b114_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
    (A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full (oldFlags &&& 0xfff#64) ∗
     X86.ptsToUninit childG.groupAddr 8 ∗
     X86.ptsToUninit (childG.groupAddr + 8#64) 1 ∗
     X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
     sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
     (if 12 + cnt * childG.stride < parentReq then
        X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
        X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
          (parentReq - (13 + cnt * childG.stride))
      else X86.emp)) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 114
        [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childG.groupAddr,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' childG
  have hLast : cnt - 1 < 32 := by omega
  have hCntSub1 : (cnt - 1) + 1 = cnt := by omega
  have hLast64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (cnt - 1) := by
    have hfin : ∀ c : Fin 33, 2 ≤ c.val →
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val + 0xffffffffffffffff#64)) =
          BitVec.ofNat 64 (c.val - 1) := by decide
    exact hfin ⟨cnt, by omega⟩ hCnt2
  wp_erased_enter_l2
  repeat wp_erased_pure
  wp_erased_term
  rw [hLast64, show BitVec.ofNat 64 cnt = BitVec.ofNat 64 ((cnt - 1) + 1) by rw [hCntSub1]]
  let oldUsage := st3.usageByClass.getD sc 0#64
  let st3u : Pure.MallocngState :=
    { st3 with usageByClass := st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt) }
  obtain ⟨hInv3u, hVa3u, hHead3u⟩ :=
    updateUsageMmap_preserves hInv3 hVa3 st3.mmapCounter hInv3.2.1 sc (oldUsage + BitVec.ofNat 64 cnt)
  have hSt3uEq : st3u = { st3 with mmapCounter := st3.mmapCounter, usageByClass := st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt) } := rfl
  rw [← hSt3uEq] at hInv3u hVa3u hHead3u
  have hHead3u0 : activeRingHead st3u sc = 0#64 :=
    (hHead3u sc).trans ((activeRingHead_eq_zero_iff hInv3 hsc).mpr hRing0)
  obtain ⟨hHeadSc, hHeadNe⟩ :=
    activeRingHead_insertNested (st3 := st3u) (pPos := pPos) (pg' := pg') (childG := childG)
      hInv3u hpPos hsc rfl rfl rfl
  have hULen : st3.usageByClass.length = 48 := hInv3.2.2.2.2.1
  have hscU : sc < st3.usageByClass.length := by omega
  obtain ⟨Fu', hUOld', hUNew'⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 464#64) st3.usageByClass hscU
  have hGetEq : st3.usageByClass[sc]'hscU = oldUsage := by
    dsimp only [oldUsage]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hscU, Option.getD_some]
  rw [hGetEq] at hUOld'
  obtain ⟨Fa', hAOld', hANew'⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 80#64)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3)) (by simp [Pure.NUM_SIZE_CLASSES]; exact hsc)
  have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))[sc]'(by
      simp [Pure.NUM_SIZE_CLASSES]; exact hsc) = 0#64 := by
    simp [List.getElem_map, List.getElem_range]
    exact (activeRingHead_eq_zero_iff hInv3 hsc).mpr hRing0
  rw [hGetAct] at hAOld'
  have hActSetEq : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3)).set sc m =
      (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertNestedGroupState st3u pPos pg' sc childG)) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hk48 : k < 48 := by simpa [Pure.NUM_SIZE_CLASSES] using hk1
    by_cases hks : k = sc
    · subst hks; rw [List.getElem_set_self, List.getElem_map, List.getElem_range, hHeadSc]; rfl
    · simp [List.getElem_set_ne (Ne.symm hks), List.getElem_map, List.getElem_range, hHeadNe k hk48 hks]
      exact hHead3u k
  have hCtxSplit2 :
      ∃ Fua : X86.SepProp,
        AllocCtx (pl.atomAddr malloc_contextAtomId) st3 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 oldUsage) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 0#64) ∗ Fua) ∧
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
         X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 m) ∗ Fua) =
          AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertNestedGroupState st3u pPos pg' sc childG) := by
    unfold AllocCtx
    have h464 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS =
        pl.atomAddr malloc_contextAtomId + 464#64 := rfl
    have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
        pl.atomAddr malloc_contextAtomId + 80#64 := rfl
    refine ⟨X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st3.secret ∗
        X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st3.initDone) ∗
        X86.ptsToU32 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st3) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st3.availMeta ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st3.availMetaCount) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st3.availMetaAreas) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st3.metaAllocShift) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st3.metaAreaHead ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st3.metaAreaTail ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st3.availMetaAreaBrk ∗
        Fa' ∗ Fu' ∗
        X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st3.unmapSeq ∗
        X86.ptsTo (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st3.bounces ∗
        X86.ptsToU8 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st3.seq ∗
        X86.ptsToUninit (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st3.ctxBrk, ?_, ?_⟩
    · rw [h80, h464, hAOld', hUOld']; unfold X86.ptsToU64; sep_perm
    · rw [h80, h464, hCntSub1]
      change _ = (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗
        u64ArrayAt (pl.atomAddr malloc_contextAtomId + 80#64)
          ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead (Pure.insertNestedGroupState st3u pPos pg' sc childG))) ∗
        u64ArrayAt (pl.atomAddr malloc_contextAtomId + 464#64) (st3.usageByClass.set sc (oldUsage + BitVec.ofNat 64 cnt)) ∗
        _ ∗ _ ∗ _ ∗ _ ∗ _)
      rw [← hActSetEq, ← hANew' m, ← hUNew' (oldUsage + BitVec.ofNat 64 cnt)]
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
  have hNewFields : childG.sc = sc ∧ childG.lastIdx = cnt - 1 ∧ childG.activeIdx = cnt - 1 ∧
      childG.freeable = true ∧ childG.prevMeta = childG.metaAddr ∧ childG.nextMeta = childG.metaAddr ∧
      childG.availMask = Pure.fullSlotMask32 (cnt - 1) ∧
      childG.freedMask = (Pure.fullSlotMask32 (cnt - 1) &&& ~~~Pure.fullSlotMask32 (cnt - 1)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
      dsimp only [childG, Pure.mkNestedChildGroup]; exact (BitVec.and_not_self _).symm⟩
  have hFlagsFinal :
      let flagsIn := oldFlags &&& 0xfff#64
      let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
          ((BitVec.ofNat 32 (cnt - 1) &&& 0x1f#32) ||| 0x20#32) |||
          ((flagsIn.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
      (flagsIn &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
        Pure.packMetaFlags (cnt - 1) true sc childG.mapPages := by
    dsimp only [childG, Pure.mkNestedChildGroup]
    exact packMetaFlags_nested_eq hLast hsc oldFlags
  have hChildMap0 : childG.mapPages = 0 := rfl
  have hB83 := as_b83_wp (vg := vg) (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (mode := mode) (sc := sc) (req := req)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (activeIdx := cnt - 1) (lastIdx := cnt - 1)
    (st0 := st0) (newG := childG) (oldUsage := oldUsage) (flagsIn := oldFlags &&& 0xfff#64)
    (oldActOpt := none) (A := A)
    (F := Fua ∗
          sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
          FreeMetaRingSep st3.freeMetaRing ∗
          sepList MetaSlot (st3.groups.set pPos pg') ∗
          sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
          X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
          sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
          (if 12 + cnt * childG.stride < parentReq then
             X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
             X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
               (parentReq - (13 + cnt * childG.stride))
           else X86.emp) ∗
          X86.brkOwn st3.brkStart st3.brkCur ∗
          SlabPool x86VmResources vg physRem slotsRem ∗
          AllocatorExtraInv physRem st3)
    hsc hLast (Nat.le_refl _) hNewFields hFlagsFinal (fun hPos => by rw [hChildMap0] at hPos; omega)
    hA ?_
  · refine X86.Entails.trans ?_ hB83
    rw [hUao, hM16Split]
    dsimp only [as_optU8]
    have hCmEq : childG.metaAddr = m := rfl
    rw [hCmEq]; sep_perm
  · dsimp only
    have hGrpPack :
        (X86.ptsToU64 childG.groupAddr .full childG.metaAddr ∗
         GroupActiveIdxAt childG ∗
         X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
         sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
         (if 12 + cnt * childG.stride < parentReq then
            X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
            X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
              (parentReq - (13 + cnt * childG.stride))
          else X86.emp)) =
        GroupAt x86VmResources vg childG := by
      have hNb : childG.nestedBytes = parentReq := rfl
      have hLi : childG.lastIdx = cnt - 1 := rfl
      by_cases hLt : 12 + cnt * childG.stride < parentReq
      · simp only [hLt, ↓reduceIte]
        have hLt' : 12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes := by
          rw [hLi, hCntSub1, hNb]; exact hLt
        have hG := nested_groupAt_of_parts_lt (vg := vg) childG rfl hLt'
        dsimp only at hG
        rw [hLi, hCntSub1, hNb] at hG
        unfold X86.ptsToU64; exact hG
      · simp only [hLt, ↓reduceIte, X86.sepConj_emp]
        have hNotLt' : ¬ (12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes) := by
          rw [hLi, hCntSub1, hNb]; exact hLt
        have hG := nested_groupAt_of_parts_eq (vg := vg) childG rfl hNotLt'
        unfold X86.ptsToU64; exact hG
    have hCm3u : CarvedMetaOk st3u m := hCm
    have hIdx3u' : Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask = pIdx := hpIdxEq.symm
    have hModePost' :
        let pg0 := st3u.groups[pPos]'hpPos
        let pIdx0 := Pure.ctz32Pure pg0.availMask
        let pg0' : Pure.GroupDesc := { pg0 with
          availMask := Pure.popLowestBit32 pg0.availMask
          slots := pg0.slots.set pIdx0 (.nestedGroup st3u.nextGroupId parentReq pOff) }
        let childG0 := Pure.mkNestedChildGroup st3u pg0 pIdx0 pOff m sc (cnt - 1) parentReq
        AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
          (Pure.insertNestedGroupState st3u pPos pg0' sc childG0) := by
      dsimp only; rw [hIdx3u']
      dsimp only [st3u] at hModePost ⊢
      exact hModePost
    have hFinal := nested_mode_finalize_pack (vg := vg) (pl := pl) (mode := mode)
      (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (physRem := physRem) (slotsRem := slotsRem) (pPos := pPos) (pOff := pOff)
      (lastIdx := cnt - 1) (parentReq := parentReq) (st0 := st0) (st3 := st3u)
      (childMeta := m) (vUnused := childG.groupAddr)
      hInv3u hVa3u hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hRing0 hCm3u hMetaVa
      hLast hpOffLe hpFit (by rw [hCntSub1]; exact hcSmall) (by rw [hCntSub1]; exact hcFit)
      hTbl3 hLow3 hMono3 hModePost'
    dsimp only at hFinal
    have hPg3u : st3u.groups[pPos]'hpPos = pg := rfl
    have hIdx3u : Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask = pIdx := hpIdxEq.symm
    have hPg'Eq : ({ st3u.groups[pPos]'hpPos with
        availMask := Pure.popLowestBit32 (st3u.groups[pPos]'hpPos).availMask,
        slots := (st3u.groups[pPos]'hpPos).slots.set
          (Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask)
          (.nestedGroup st3u.nextGroupId parentReq pOff) } : Pure.GroupDesc) = pg' := by
      rw [hIdx3u]
    have hChildEq : Pure.mkNestedChildGroup st3u (st3u.groups[pPos]'hpPos)
        (Pure.ctz32Pure (st3u.groups[pPos]'hpPos).availMask) pOff m sc (cnt - 1) parentReq = childG := by
      rw [hIdx3u]; rfl
    rw [hPg'Eq, hChildEq] at hFinal
    refine X86.Entails.trans ?_ hFinal
    have hCtxDone : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
      X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 childG.metaAddr) ∗ Fua) =
      AllocCtx (pl.atomAddr malloc_contextAtomId) (Pure.insertNestedGroupState st3u pPos pg' sc childG) := hUan
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (oldUsage + BitVec.ofNat 64 ((cnt - 1) + 1))) ∗
            X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 childG.metaAddr) ∗ Fua) ∗
           (X86.ptsToU64 childG.groupAddr .full childG.metaAddr ∗
            GroupActiveIdxAt childG ∗
            X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
            sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
            (if 12 + cnt * childG.stride < parentReq then
               X86.ptsTo (childG.slotEndAddr (cnt - 1)) .full [0#8] ∗
               X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
                 (parentReq - (13 + cnt * childG.stride))
             else X86.emp)) ∗ _)) ?_
    rw [hCtxDone, hGrpPack]
    have hSt3uF : st3u.secret = st3.secret ∧ st3u.metaAreas = st3.metaAreas ∧
        st3u.freeMetaRing = st3.freeMetaRing ∧ st3u.groups = st3.groups ∧
        st3u.brkStart = st3.brkStart ∧ st3u.brkCur = st3.brkCur ∧
        AllocatorExtraInv physRem st3u = AllocatorExtraInv physRem st3 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hSt3uF.1, hSt3uF.2.1, hSt3uF.2.2.1, hSt3uF.2.2.2.1, hSt3uF.2.2.2.2.1, hSt3uF.2.2.2.2.2.1,
      hSt3uF.2.2.2.2.2.2]
    sep_perm

/-- `B113` child-slot canary loop (`i = 0 .. cnt`): zeroes the leading canary byte of all `cnt`
    slots and the end canary at `childAddr + 12 + cnt * stride` (borrowing from the parent group
    via `nested_endCanary_exact_borrow` when `12 + cnt * stride = parentReq`), then exits to `B114`. -/
private theorem as_b113_loop_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    ∀ (rem i : Nat), i + rem = cnt →
      let pg := st3.groups[pPos]'hpPos
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
      (A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pg') ∗
       sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full (oldFlags &&& 0xfff#64) ∗
       X86.ptsToUninit childG.groupAddr 8 ∗
       X86.ptsToUninit (childG.groupAddr + 8#64) 1 ∗
       X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
       sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1)
         ((List.replicate i (.free none)).zipIdx) ∗
       X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) (rem * childG.stride) ∗
       X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
         (parentReq - (12 + cnt * childG.stride))) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 113
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 childG.groupAddr,
           .int .w64 (BitVec.ofNat 64 (cnt + 1)),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hChildStr : ∀ (pg : Pure.GroupDesc),
      (Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq).stride = Pure.sizeClassStride sc := by
    intro pg; unfold Pure.GroupDesc.stride Pure.groupStride Pure.mkNestedChildGroup; simp [hsc]
  have hStrBounds := Pure.sizeClassStride_bounds hsc
  intro rem
  induction rem with
  | zero =>
    intro i hSum pg pg' childG
    have hiEq : i = cnt := by omega
    subst i
    have hCS : childG.stride = Pure.sizeClassStride sc := hChildStr pg
    have hNextI : BitVec.truncate 32 (BitVec.ofNat 64 cnt) + 1#32 = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hTrCnt1 : BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hSlotsEq : childG.slots = List.replicate cnt (.free none) := by
      dsimp only [childG, Pure.mkNestedChildGroup]; congr 1; omega
    have hZeroUn : X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (0 * childG.stride) = X86.emp := by
      simp [X86.ptsToUninit_zero]
    rw [hZeroUn, X86.emp_sepConj]
    by_cases hLt : 12 + cnt * childG.stride < parentReq
    · -- Strict interior: split 1-byte end canary from `parentReq - (12 + cnt * childG.stride)`
      have hTailSplit :
          X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
            (parentReq - (12 + cnt * childG.stride)) =
          (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) 1 ∗
           X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (13 + cnt * childG.stride))
             (parentReq - (13 + cnt * childG.stride))) := by
        have hS : parentReq - (12 + cnt * childG.stride) = 1 + (parentReq - (13 + cnt * childG.stride)) := by omega
        have hLim : 1 + (parentReq - (13 + cnt * childG.stride)) ≤ 2 ^ 64 := by
          have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
          have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
          have hLim64 := X86_USER_VA_LIMIT.isLt
          have : pg.stride ≤ X86_USER_VA_LIMIT.toNat := by
            have hB := hPgVa.2
            by_cases hMp : 0 < pg.mapPages
            · simp only [hMp, ↓reduceIte] at hB
              have hWf := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
              have hFit := (hWf.2.2.2.2.2.2.2.2.2.2.2.1 hMp).2.2.2.1
              have hPhys : pg.physBytes = pg.mapPages * 4096 := rfl
              have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              omega
            · simp only [hMp, ↓reduceIte] at hB
              have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              omega
          omega
        conv => lhs; rw [hS]
        rw [X86.ptsToUninit_add hLim, BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, show 12 + cnt * childG.stride + 1 = 13 + cnt * childG.stride by omega]
      have hEndCanEq : childG.slotEndAddr (cnt - 1) =
          childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride) := by
        unfold Pure.GroupDesc.slotEndAddr
        congr 2; rw [show (cnt - 1) + 1 = cnt by omega]
      wp_erased_enter_l2
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hTailSplit]; sep_perm :
        _ ⊢ (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) 1 ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
        (a := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      rw [hNextI, hTrCnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_
        (as_b114_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA)
      change (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _) ⊢ _
      dsimp only [pg, childG] at hCS hLt hSlotsEq hEndCanEq ⊢
      rw [hCS] at hLt hEndCanEq
      simp only [hCS, hLt, ↓reduceIte, hSlotsEq, hEndCanEq]; sep_perm
    · -- Exact fit (`12 + cnt * childG.stride = parentReq`): borrow end canary from parent group
      have hEqPar : 12 + cnt * childG.stride = parentReq := by rw [hCS] at hLt ⊢; omega
      have hTailZero : X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
          (parentReq - (12 + cnt * childG.stride)) = X86.emp := by
        rw [hEqPar, Nat.sub_self, X86.ptsToUninit_zero]
      rw [hTailZero, X86.sepConj_emp]
      obtain ⟨RestCan, hCan⟩ :=
        nested_endCanary_exact_borrow (vg := vg) (cgid := st3.nextGroupId) hInv3 hpPos hpIdxLt hpFit
      have hAddrEq : childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride) =
          pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff) + BitVec.ofNat 64 parentReq := by
        rw [hEqPar]; rfl
      wp_erased_enter_l2
      repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hCan, ← hAddrEq]; unfold X86.ptsToU8; sep_perm :
        _ ⊢ (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes]) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure
      wp_erased_term
      rw [hNextI, hTrCnt1]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_
        (as_b114_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA)
      change (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)) .full [0#8] ∗ _) ⊢ _
      dsimp only [pg, childG] at hCS hLt hSlotsEq hAddrEq ⊢
      rw [hCS] at hLt hAddrEq
      simp only [hCS, hLt, ↓reduceIte, X86.sepConj_emp, hSlotsEq]
      rw [hCan, ← hAddrEq]; unfold X86.ptsToU8; sep_perm
  | succ k ih =>
    intro i hSum pg pg' childG
    have hCS : childG.stride = Pure.sizeClassStride sc := hChildStr pg
    have hSplit := nested_slot_uninit_split childG (i := i) (rem := k)
      (by rw [hCS]; omega)
      (by
        rw [hCS]
        have : (k + 1) * Pure.sizeClassStride sc ≤ cnt * Pure.sizeClassStride sc :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
    dsimp only at hSplit
    have hNextI : BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32)]
    have hNextI64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (i + 1)) = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    have hTrCnt1 : BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) = BitVec.ofNat 32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
    have hNe : (BitVec.ofNat 32 (i + 1) != BitVec.ofNat 32 (cnt + 1)) = true := by
      rw [bne_iff_ne]; intro hEq
      have := congrArg BitVec.toNat hEq
      simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)] at this
      omega
    have hNextPtr :
        (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) +
          BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
      rw [← hCS, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
    have hZipStep :
        (List.replicate (i + 1) (Pure.SlotStatus.free none)).zipIdx =
          (List.replicate i (.free none)).zipIdx ++ [(.free none, i)] := by
      rw [List.replicate_succ', List.zipIdx_append, List.length_replicate, Nat.zero_add]
      rfl
    wp_erased_enter_l2
    repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hSplit]; sep_perm :
      _ ⊢ (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) 1 ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
      (a := childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w8]
    repeat wp_erased_pure
    wp_erased_term
    rw [hNextI, hNextI64, hTrCnt1, hNe, hNextPtr]
    simp only [↓reduceIte]
    refine X86.Entails.trans ?_ (ih (i + 1) (by omega))
    rw [hZipStep, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp,
      ← nested_slot_pack_free childG i]
    sep_perm

set_option maxHeartbeats 400000 in
/-- `B112 -> B113`: finish in-band header write, clear high flags bits on `m + 32` via atomic `and`,
    tag `childAddr - 3` with `0xc0` (`nested_b112_hdr_byte`), pack the parent slot as `.nestedGroup`,
    split the carved child buffer, and enter the `B113` canary loop. -/
private theorem as_b112_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m oldFlags remOff64 : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : A ⊢ |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab)
    (hIbEq :
      let remSlack := ((st3.groups[pPos]'hpPos).stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
      (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
        BitVec.truncate 32 remOff64).truncate 8 = Pure.ibHdrByte pIdx remSlack) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let slot := pg.slotAddr pIdx
    let childAddr := slot + BitVec.ofNat 64 (16 * pOff)
    let totalOff := pIdx * (pg.stride / 16) + pOff
    let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
    (A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      GroupActiveIdxAt pg ∗
      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
        (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
      (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
       else X86.emp)) ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
     (if pOff == 0 then X86.emp
      else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
           X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
     X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
     X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗
     X86.ptsTo (childAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsToUninit childAddr parentReq ∗
     activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 112
        [.int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)),
         .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childAddr, .int .w64 remOff64,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' slot childAddr totalOff remSlack
  have ha3 : childAddr + 0xfffffffffffffffd#64 = childAddr - 3#64 := by bv_omega
  have hCnt1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt + 1#64)) =
      BitVec.ofNat 64 (cnt + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)]
  wp_erased_enter_l2
  repeat wp_erased_pure
  -- 1. `ST.w8 [childAddr - 3] := Pure.ibHdrByte pIdx remSlack`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, hIbEq]
  repeat wp_erased_pure
  -- 2. `RMW.and.w64 [m + 32], 0xfff#64`
  refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
    _ ⊢ (X86.ptsTo (m + 32#64) .full (AsmCore.leBytes64 oldFlags) ∗ _)) ?_
  refine as_rmw_and64 (a := m + 32#64) (oldV := oldFlags) (maskV := 0xfff#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some]) ?_
  repeat wp_erased_pure
  -- 3. `LD.w8 [childAddr - 3]` (`= Pure.ibHdrByte pIdx remSlack`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [Pure.ibHdrByte pIdx remSlack] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64) (dq := .full) (bs := [Pure.ibHdrByte pIdx remSlack])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure
  -- 4. `ST.w8 [childAddr - 3] := (pIdx % 32) ||| 0xc0#8`
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := childAddr - 3#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [MemW.bytes]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w8, nested_b112_hdr_byte hpIdx32]
  repeat wp_erased_pure
  wp_erased_term
  rw [hCnt1_64]
  let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff m sc (cnt - 1) parentReq
  have hChildAddrEq : childG.groupAddr = childAddr := rfl
  have hChildStr : childG.stride = Pure.sizeClassStride sc := by
    unfold Pure.GroupDesc.stride Pure.groupStride childG Pure.mkNestedChildGroup; simp [hsc]
  have hPtr0 : childAddr + 12#64 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) := by
    rw [hChildAddrEq]; simp
  rw [hPtr0, ← hChildAddrEq]
  have hPrefixPack := nested_pack_prefix slot pIdx (pIdx * (pg.stride / 16)) pOff
  dsimp only [Pure.UNIT] at hPrefixPack
  have hSlotPack :
      (nestedSlotPrefixSep slot pIdx (pIdx * (pg.stride / 16)) pOff ∗
       activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack) =
      SlotAt pg pIdx (.nestedGroup st3.nextGroupId parentReq pOff) := by
    unfold SlotAt; dsimp only [slot, remSlack, Pure.UNIT, Pure.IB]
    have hEndEq : pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff + parentReq) =
        childAddr + BitVec.ofNat 64 parentReq := by
      dsimp only [childAddr, slot]; rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [hEndEq]
  have hGrpSet := sepList_groupAt_set_nested (vg := vg) (pOff := pOff) (parentReq := parentReq)
    (cgid := st3.nextGroupId) hpPos hpIdxLt
  dsimp only at hGrpSet
  have hReq64 : parentReq ≤ 2 ^ 64 := by
    have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
    have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
    have hLim64 := X86_USER_VA_LIMIT.isLt
    have : pg.stride ≤ X86_USER_VA_LIMIT.toNat := by
      have hB := hPgVa.2
      by_cases hMp : 0 < pg.mapPages
      · simp only [hMp, ↓reduceIte] at hB
        have hWf := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
        have hFit := (hWf.2.2.2.2.2.2.2.2.2.2.2.1 hMp).2.2.2.1
        have hPhys : pg.physBytes = pg.mapPages * 4096 := rfl
        have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      · simp only [hMp, ↓reduceIte] at hB
        have hGe : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
    omega
  have hBodySplit := nested_child_body_split childAddr (cnt := cnt) (stride := childG.stride)
    (parentReq := parentReq) (by rw [hChildStr]; exact hcFit) hReq64
  refine X86.Entails.trans ?_
    (as_b113_loop_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq
      hRing0 hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA
      cnt 0 (Nat.zero_add cnt))
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ (((if pOff == 0 then X86.emp
           else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
                X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
          X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
          X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ∗
          X86.ptsTo (childAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))) ∗ _)) ?_
  dsimp only [Pure.UNIT, totalOff]
  rw [hPrefixPack]
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((nestedSlotPrefixSep slot pIdx (pIdx * (pg.stride / 16)) pOff ∗
          activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack) ∗ _)) ?_
  rw [hSlotPack]
  refine X86.Entails.trans (by
    sep_perm :
    _ ⊢ ((SlotAt pg pIdx (.nestedGroup st3.nextGroupId parentReq pOff) ∗
          (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
           GroupActiveIdxAt pg ∗
           X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
           sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
             (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
           (if 0 < pg.mapPages then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
              x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
              x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
            else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
            else X86.emp)) ∗
          sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) ∗ _)) ?_
  rw [← hChildAddrEq] at hBodySplit
  rw [hGrpSet, hBodySplit]
  simp only [List.replicate_zero, List.zipIdx_nil, sepList_nil, X86.emp_sepConj]
  unfold X86.ptsToU64; sep_perm

set_option maxHeartbeats 400000 in
/-- `B109 -> (B112 | B110 -> (B115 -> B112 | B111 -> B112))`: write inner in-band header
    (`childAddr - 3`, `childAddr - 2`), read `parentReq32` from `ab 0`, write `activeSlotSuffixSep`
    tail bytes (`0`, `1..4`, `5`, `≥ 6`), and enter `B112`. -/
private theorem as_b109_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx pOff cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags : BitVec 64} {A : X86.SepProp}
    {b3Opt : Option (BitVec 8)} {w16Opt : Option (BitVec 16)}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hpOffLe : pOff ≤ 255)
    (hParReqLt : parentReq < 4096)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx pOff m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let slot := pg.slotAddr pIdx
    let childAddr := slot + BitVec.ofNat 64 (16 * pOff)
    let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      GroupActiveIdxAt pg ∗
      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
        (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
      (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
       else X86.emp)) ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
     (if pOff == 0 then X86.emp
      else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 pOff)) ∗
           X86.ptsToUninit slot (Pure.UNIT * pOff - 4)) ∗
     X86.ptsTo (childAddr - 4#64) .full [0#8] ∗
     as_optU8 (childAddr - 3#64) b3Opt ∗
     as_optU16 (childAddr - 2#64) w16Opt ∗
     X86.ptsToUninit childAddr parentReq ∗
     X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 109
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 m, .int .w64 childAddr, .int .w64 pg.metaAddr,
         .int .w64 (pg.slotEndAddr pIdx),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pg' slot childAddr remSlack
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  have hPgSc48 : pg.sc < 48 := hpSc48
  have hPgStr16 : pg.stride % 16 = 0 := by
    unfold Pure.GroupDesc.stride Pure.groupStride Pure.sizeClassStride Pure.UNIT
    by_cases hCond : (pg.lastIdx == 0 && decide (0 < pg.mapPages)) = true
    · simp only [hCond, hPgSc48, ↓reduceIte]
      have hMpPos : 0 < pg.mapPages := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
      have h16 : 16 ≤ pg.mapPages * 4096 := by omega
      omega
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, hPgSc48]
      exact Nat.mul_mod_left _ 16
  have hPgStrLt : pg.stride < 2 ^ 31 :=
    hInv3.stride_lt_2pow31 pg (List.getElem_mem hpPos) hpSc48
  have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
  have hpIdxTr8 : pIdx64.truncate 8 = BitVec.ofNat 8 pIdx := by
    have h1 : pIdx64.truncate 8 = (pIdx64.truncate 32).truncate 8 := by bv_omega
    rw [h1, hpIdxTr]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 8)]
  have hpIdxZext : BitVec.zeroExtend 64 (pIdx64.truncate 32) =
      BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx) := by
    rw [hpIdxTr]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pIdx < 2 ^ 8)]
  have hTotalOff :
      BitVec.truncate 16 (((childAddr - pg.groupAddr) - 0x10#64) >>> 4) =
      BitVec.ofNat 16 (pIdx * (pg.stride / 16) + pOff) := by
    have hDiff : (childAddr - pg.groupAddr) - 0x10#64 =
        BitVec.ofNat 64 (pIdx * pg.stride + 16 * pOff) := by
      dsimp only [childAddr, slot, Pure.GroupDesc.slotAddr]
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
    rw [hDiff]
    have hBnd : pIdx * pg.stride + 16 * pOff < 2 ^ 64 := by
      have : pIdx * pg.stride < 32 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt hpIdx32 hPgStrLt
      omega
    have hDiv : (pIdx * pg.stride + 16 * pOff) / 16 = pIdx * (pg.stride / 16) + pOff := by
      have hMul : pg.stride = 16 * (pg.stride / 16) := by omega
      conv => lhs; arg 1; arg 1; arg 2; rw [hMul]
      rw [← Nat.mul_assoc, Nat.mul_comm pIdx 16, Nat.mul_assoc, ← Nat.mul_add]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hBnd, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl, hDiv]
  have hDiffEnd : BitVec.truncate 32 (pg.slotEndAddr pIdx - childAddr) =
      BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) := by
    have hEq64 : pg.slotEndAddr pIdx - childAddr = BitVec.ofNat 64 (pg.stride - 4 - 16 * pOff) := by
      dsimp only [childAddr, slot, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr]
      have hMul : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by rw [Nat.add_mul, Nat.one_mul]
      have h12 : 12 + (pIdx + 1) * pg.stride = (16 + pIdx * pg.stride) + 16 * pOff + (pg.stride - 4 - 16 * pOff) := by omega
      rw [h12, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
    rw [hEq64]; apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32)]
  have hRem32 : BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) - BitVec.ofNat 32 parentReq =
      BitVec.ofNat 32 remSlack := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp [Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32)]; omega)]
    simp [remSlack, Pure.IB, Pure.UNIT,
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (pg.stride - 4) - (16 * pOff + parentReq) < 2 ^ 32)]
    omega
  have hRemEq0 : (BitVec.ofNat 32 (pg.stride - 4 - 16 * pOff) == BitVec.ofNat 32 parentReq) =
      decide (remSlack = 0) := by
    by_cases h0 : remSlack = 0
    · have hE : pg.stride - 4 - 16 * pOff = parentReq := by dsimp only [remSlack, Pure.IB, Pure.UNIT] at h0; omega
      simp [h0, hE]
    · have hNe : pg.stride - 4 - 16 * pOff ≠ parentReq := by dsimp only [remSlack, Pure.IB, Pure.UNIT] at h0; omega
      simp only [h0, decide_false]
      refine beq_false_of_ne fun hBv => hNe ?_
      have := congrArg BitVec.toNat hBv
      simp [Nat.mod_eq_of_lt (by omega : pg.stride - 4 - 16 * pOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 32)] at this
      exact this
  -- Extract `pg'.metaAddr + 16 -> pg.groupAddr` from `sepList MetaSlot (st3.groups.set pPos pg')`
  have hpPos' : pPos < (st3.groups.set pPos pg').length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pg') pPos hpPos'
  have hGetPg' : (st3.groups.set pPos pg')[pPos]'hpPos' = pg' := by simp
  rw [hGetPg'] at hMetaEx
  have hMetaMemOpen : MetaSlot pg' =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       (X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg'.prevMeta ∗
        X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg'.nextMeta ∗
        X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pg'.availMask ∗
        X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pg'.freedMask ∗
        X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags pg'.lastIdx pg'.freeable pg'.sc pg'.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change _ = (X86.ptsTo (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full (AsmCore.leBytes64 pg'.groupAddr) ∗ _)
    sep_perm
  have ha3 : childAddr + 0xfffffffffffffffd#64 = childAddr - 3#64 := by bv_omega
  have ha2 : childAddr + 0xfffffffffffffffe#64 = childAddr - 2#64 := by bv_omega
  wp_erased_enter_l2
  repeat wp_erased_pure
  -- 1. `LD.w64 [pg.metaAddr + 16]` (`= pg.groupAddr`)
  refine X86.Entails.trans (by rw [hMetaEx, hMetaMemOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pg.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `sepList MetaSlot (st3.groups.set pPos pg')` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
            (X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg'.prevMeta ∗
             X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg'.nextMeta ∗
             X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pg'.availMask ∗
             X86.ptsToU32 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pg'.freedMask ∗
             X86.ptsToU64 (pg'.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
               (Pure.packMetaFlags pg'.lastIdx pg'.freeable pg'.sc pg'.mapPages))) ∗ _)) ?_
    rw [← hMetaMemOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pg' ∗
            sepList MetaSlot ((st3.groups.set pPos pg').take pPos ++ (st3.groups.set pPos pg').drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pg') ∗ _)) ?_
  repeat wp_erased_pure
  -- 2. `ST.w8 [childAddr - 3] := BitVec.ofNat 8 pIdx`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (as_optU8 (childAddr - 3#64) b3Opt ∗ _)) ?_
  refine as_wpOps_store_optU8 (a := childAddr - 3#64) (old := b3Opt) (b := BitVec.ofNat 8 pIdx)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
    (by simp [envGet, List.getD, Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w8, hpIdxTr8]) ?_
  repeat wp_erased_pure
  -- 3. `ST.w16 [childAddr - 2] := totalOff`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (as_optU16 (childAddr - 2#64) w16Opt ∗ _)) ?_
  refine as_wpOps_store_optU16 (a := childAddr - 2#64) (old := w16Opt)
    (w := BitVec.ofNat 16 (pIdx * (pg.stride / 16) + pOff))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha2])
    (by simp [envGet, List.getD, Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w16, hTotalOff]) ?_
  repeat wp_erased_pure
  -- 4. `LD.w32 [ab 0]` (`= BitVec.ofNat 32 parentReq`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0) (dq := .full) (bs := AsmCore.leBytes32 (BitVec.ofNat 32 parentReq))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure
  wp_erased_term
  rw [hDiffEnd, hRemEq0, hRem32, hpIdxZext]
  have hB3Mod : BitVec.ofNat 8 (pIdx % 32) = BitVec.ofNat 8 pIdx := by rw [Nat.mod_eq_of_lt hpIdx32]
  have hB3And : (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8) = BitVec.ofNat 8 pIdx := by
    rw [hB3Mod]; have hfin : ∀ i : Fin 32, (BitVec.ofNat 8 i.val &&& 0x1f#8) = BitVec.ofNat 8 i.val := by decide
    exact hfin ⟨pIdx, hpIdx32⟩
  by_cases hRem0 : remSlack = 0
  · -- `remSlack = 0`: branch directly to `B112` with `remOff = 0#64`
    simp only [hRem0, decide_true, ↓reduceIte]
    have hSuf0 : X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack =
        activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
      unfold activeSlotSuffixSep; simp [hRem0, X86.ptsToUninit_zero]
    have hIb0 : (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
        BitVec.truncate 32 0#64).truncate 8 = Pure.ibHdrByte pIdx remSlack := by
      rw [hRem0]
      have hEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
          (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by rw [hB3And]; bv_omega
      rw [hEq]; exact enframe_b112_ibByte_zero pIdx hpIdx32
    refine X86.Entails.trans ?_
      (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
        hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
        hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIb0)
    rw [hRem0] at hSuf0
    have hRemEq : (st3.groups[pPos]'hpPos).stride - Pure.IB - (Pure.UNIT * pOff + parentReq) = 0 := hRem0
    rw [hRemEq, hSuf0]; sep_perm
  · -- `0 < remSlack`: enter `B110`
    simp only [hRem0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hEndSum : (childAddr + BitVec.ofNat 64 parentReq) + BitVec.ofNat 64 remSlack = pg.slotEndAddr pIdx := by
      dsimp only [childAddr, slot, remSlack, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr, Pure.UNIT, Pure.IB]
      have hNat : 16 + pIdx * pg.stride + (16 * pOff + (parentReq + ((pg.stride - 4) - (16 * pOff + parentReq)))) =
          12 + (pIdx + 1) * pg.stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, hNat]
    have hNegRemAddr : pg.slotEndAddr pIdx +
        BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack))) =
        childAddr + BitVec.ofNat 64 parentReq := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
        bv_omega
      have hSext : BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) = 0#64 - BitVec.ofNat 64 remSlack := by
        have hLt31 : remSlack < 2 ^ 31 := by dsimp only [remSlack, Pure.IB, Pure.UNIT]; omega
        have hPos : 0 < remSlack := Nat.pos_of_ne_zero hRem0
        have hNeg32 : (0#32 - BitVec.ofNat 32 remSlack).toNat = 2 ^ 32 - remSlack := by
          rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)]; omega
        have hToInt : (0#32 - BitVec.ofNat 32 remSlack).toInt = -(remSlack : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, hNeg32]
          have hGe : ¬ (2 * (2 ^ 32 - remSlack) < 2 ^ 32) := by omega
          simp only [hGe, ↓reduceIte]; omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.signExtend, hToInt, BitVec.toNat_ofInt, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
        omega
      rw [hTr, hSext, ← hEndSum]; bv_omega
    have hSle4 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack))).sle 4#32 =
        decide (remSlack ≤ 4) := by
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = BitVec.ofNat 32 remSlack := by
        bv_omega
      have hLt31 : remSlack < 2 ^ 31 := by dsimp only [remSlack, Pure.IB, Pure.UNIT]; omega
      rw [hTr, BitVec.sle_eq_decide, bv32_toInt_ofNat hLt31, show (4#32 : BitVec 32).toInt = 4 from rfl]
      simp only [decide_eq_decide]; omega
    have hRemNe0B : (remSlack == 0) = false := beq_false_of_ne hRem0
    by_cases hLe4 : remSlack ≤ 4
    · -- `1 ≤ remSlack ≤ 4`: `B110 -> B115 -> B112`
      have hSplit1 : X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) remSlack =
          (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗
           X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) := by
        have hS : remSlack = 1 + (remSlack - 1) := by omega
        conv => lhs; rw [hS]
        exact X86.ptsToUninit_add (by omega)
      wp_erased_enter_l2; repeat wp_erased_pure
      refine X86.Entails.trans (by rw [hSplit1]; sep_perm :
        _ ⊢ (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
        (a := childAddr + BitVec.ofNat 64 parentReq)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]; exact hNegRemAddr) ?_
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, 
        ProofLib.V4.Tactics.val_encodeLE_w8]
      repeat wp_erased_pure; wp_erased_term
      rw [hSle4]; simp only [hLe4, decide_true, ↓reduceIte]
      -- `B115`: load `childAddr - 3` (`= BitVec.ofNat 8 pIdx`), shift `remSlack << 5` -> `B112`
      wp_erased_enter_l2; repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure; wp_erased_term
      have hSufSmall :
          (X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
           X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) =
          activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
        unfold activeSlotSuffixSep X86.ptsToU8; simp [hRemNe0B, hLe4]
      have hIbSmall :
          (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
            BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) <<< 5))).truncate 8 =
          Pure.ibHdrByte pIdx remSlack := by
        have hEq1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
            (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by rw [hB3And]; bv_omega
        have hEq2 : BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) <<< 5)) =
            BitVec.ofNat 32 remSlack <<< 5 := by bv_omega
        rw [hEq1, hEq2]
        exact enframe_b112_ibByte_small pIdx remSlack hpIdx32 (by omega) hLe4
      refine X86.Entails.trans ?_
        (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
          hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
          hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbSmall)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
              X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 1)) ∗ _)) ?_
      rw [hSufSmall]; sep_perm
    · -- `5 ≤ remSlack`: `B110 -> B111 -> B112`
      have hGe5 : 5 ≤ remSlack := by omega
      have hIbLarge :
          (((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx))) &&& 0x1f#32) +
            BitVec.truncate 32 0x00000000ffffffa0#64).truncate 8 =
          Pure.ibHdrByte pIdx remSlack := by
        have hEq1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pIdx)) =
            (BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 := by rw [hB3And]; bv_omega
        have hEq2 : BitVec.truncate 32 0x00000000ffffffa0#64 = 0xffffffa0#32 := rfl
        rw [hEq1, hEq2]; exact enframe_b112_ibByte_large pIdx remSlack hpIdx32 hGe5
      have hRemTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) =
          BitVec.ofNat 32 remSlack := by bv_omega
      by_cases hEq5 : remSlack = 5
      · -- `remSlack = 5`: `B110` writes `[slotEnd - 5] := 0`, `B111` writes `[slotEnd - 4] := 5`, `[slotEnd - 5] := 0`
        have hSuf5 := enframe_split_suffix_eq5 (childAddr + BitVec.ofNat 64 parentReq)
          (pg.slotEndAddr pIdx) (by rw [← hEq5]; exact hEndSum)
        have hA5 : childAddr + BitVec.ofNat 64 parentReq = pg.slotEndAddr pIdx + 0xfffffffffffffffb#64 := by
          rw [← hEndSum, hEq5]; bv_omega
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hEq5, hSuf5]; sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]; rw [hNegRemAddr, hA5]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        rw [hSle4]; simp only [hLe4, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `B111`
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffc#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w32, hRemTr]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        have hSuf5Pack :
            (X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) =
            activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
          rw [enframe_pack_footer5 (pg.slotEndAddr pIdx) remSlack]
          unfold activeSlotSuffixSep; simp [hEq5]
        refine X86.Entails.trans ?_
          (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
            hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbLarge)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) ∗ _)) ?_
        rw [hSuf5Pack]; sep_perm
      · -- `6 ≤ remSlack`: `enframe_split_suffix_ge6`
        have hGe6 : 6 ≤ remSlack := by omega
        have hSuf6 := enframe_split_suffix_ge6 (childAddr + BitVec.ofNat 64 parentReq)
          (pg.slotEndAddr pIdx) remSlack hGe6 hEndSum (by dsimp only [remSlack]; omega)
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by rw [hSuf6]; sep_perm :
          _ ⊢ (X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr + BitVec.ofNat 64 parentReq)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]; exact hNegRemAddr) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        rw [hSle4]; simp only [hLe4, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `B111`
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) 4 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w32)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffc#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w32, hRemTr]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsToUninit (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) 1 ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w8)
          (a := pg.slotEndAddr pIdx + 0xfffffffffffffffb#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, 
          ProofLib.V4.Tactics.val_encodeLE_w8]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (childAddr - 3#64) .full [BitVec.ofNat 8 pIdx] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := childAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 pIdx])
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, ha3])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        repeat wp_erased_pure; wp_erased_term
        have hSuf6Pack :
            (X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
             X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 6) ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
             X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) =
            activeSlotSuffixSep (childAddr + BitVec.ofNat 64 parentReq) (pg.slotEndAddr pIdx) remSlack := by
          have hF5 := enframe_pack_footer5 (pg.slotEndAddr pIdx) remSlack
          unfold activeSlotSuffixSep X86.ptsToU8
          simp only [hRemNe0B, hLe4, show (remSlack == 5) = false from beq_false_of_ne hEq5,
            Bool.false_eq_true, ↓reduceIte]
          rw [← hF5]
        refine X86.Entails.trans ?_
          (as_b112_wp (oldFlags := oldFlags) (A := X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe hpIdxEq hRing0
            hCm hMetaVa hCnt2 hCnt32 hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3 hModePost hA hIbLarge)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (childAddr + BitVec.ofNat 64 parentReq) .full [0#8] ∗
                X86.ptsToUninit (childAddr + BitVec.ofNat 64 parentReq + 1#64) (remSlack - 6) ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffb#64) .full [0#8] ∗
                X86.ptsTo (pg.slotEndAddr pIdx + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) ∗ _)) ?_
        rw [hSuf6Pack]; sep_perm

/-- `B100 -> (B101 ->) B102 -> B104 -> (B105 ->) B107 -> (B108 ->) B109`: read cycling offset
    from the parent's free slot, clamp to `maxSlack / 16` via `enframe_cycling_reduce_bv`, write
    optional outer `0xe0` prefix in `B108`, and enter `B109`. -/
private theorem as_b100_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pIdx cnt parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags mmapCtr64 : BitVec 64} {A : X86.SepProp}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hParReqLt : parentReq < 4096)
    (hParFit0 : parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hStrideEq : (st3.groups[pPos]'hpPos).stride = parentReq + 4)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pgPop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pgPop) ∗
     sepList (GroupAt x86VmResources vg) st3.groups ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 100
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 mmapCtr64,
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 pg.metaAddr,
         .int .w64 (BitVec.ofNat 64 parentReq), .int .w64 (BitVec.ofNat 64 pg.stride),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pgPop
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  have hPgStrLt : pg.stride < 2 ^ 31 :=
    hInv3.stride_lt_2pow31 pg (List.getElem_mem hpPos) hpSc48
  have hParFit0' : parentReq + 4 ≤ pg.stride := hParFit0
  have hAvailBit : pg.availMask.getLsbD pIdx = true := by
    rw [hpIdxEq]
    exact (Pure.lsb_eq_shiftLeft_ctz32 hpMaskNe).2
  have hSlotFree : ∃ hdr3, pg.slots[pIdx]'hpIdxLt = .free hdr3 := by
    have hSlotWf := hPgWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pIdx hpIdxLt
    dsimp only at hSlotWf
    cases hS : pg.slots[pIdx]'hpIdxLt with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc aid req off =>
      rw [hS] at hSlotWf; dsimp only at hSlotWf
      simp only [BitVec.getLsbD_or, hAvailBit, Bool.true_or] at hSlotWf
      cases hSlotWf.1
    | nestedGroup cgid preq off =>
      rw [hS] at hSlotWf; dsimp only at hSlotWf
      simp only [BitVec.getLsbD_or, hAvailBit, Bool.true_or] at hSlotWf
      cases hSlotWf.1
  obtain ⟨hdr3, hSlotEq⟩ := hSlotFree
  have hGrpEx := sepList_extract (GroupAt x86VmResources vg) st3.groups pPos hpPos
  have hSlotEx := groupAt_extract_slot (vm := x86VmResources) (vg := vg) (g := pg) hpIdxLt
  rw [hSlotEq] at hSlotEx
  have hFreeSplit := as_slot_free_split pg pIdx hdr3 (by omega) (by omega)
  -- `MetaSlot` of `pgPop` is identical to `MetaSlot` of `pg'` (`slots` doesn't appear in `MetaSlot`)
  have hpPos' : pPos < (st3.groups.set pPos pgPop).length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pgPop) pPos hpPos'
  have hGetPop : (st3.groups.set pPos pgPop)[pPos]'hpPos' = pgPop := by simp
  rw [hGetPop] at hMetaEx
  have hMetaMemOpen : MetaSlot pgPop =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags pgPop.lastIdx pgPop.freeable pgPop.sc pgPop.mapPages))) := by
    unfold MetaSlot X86.ptsToU64
    change _ = (X86.ptsTo (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full (AsmCore.leBytes64 pgPop.groupAddr) ∗ _)
    sep_perm
  have hpIdxSext : BitVec.signExtend 64 (pIdx64.truncate 32) = BitVec.ofNat 64 pIdx := by
    rw [hpIdxTr]
    have hfin : ∀ i : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 i.val) = BitVec.ofNat 64 i.val := by decide
    exact hfin ⟨pIdx, hpIdx32⟩
  let maxSlack := pg.stride - parentReq - 4
  have hMaxSlack64 : (BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 parentReq) + 0xfffffffffffffffc#64 =
      BitVec.ofNat 64 maxSlack := by
    apply BitVec.eq_of_toNat_eq
    have hSub : BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 parentReq = BitVec.ofNat 64 (pg.stride - parentReq) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 64)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64), Nat.mod_eq_of_lt (by omega : parentReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64)]
    rw [hSub, show (0xfffffffffffffffc#64 : BitVec 64) = 0#64 - 4#64 from rfl]
    have h4 : BitVec.ofNat 64 (pg.stride - parentReq) + (0#64 - 4#64) =
        BitVec.ofNat 64 (pg.stride - parentReq) - BitVec.ofNat 64 4 := by bv_omega
    rw [h4, BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64)]; omega)]
    simp [maxSlack, Nat.mod_eq_of_lt (by omega : pg.stride - parentReq < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pg.stride - parentReq - 4 < 2 ^ 64)]
  have hMaxSlackU : BitVec.ofNat 64 maxSlack >>> 4 =
      BitVec.ofNat 64 (maxSlack / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : maxSlack < 2 ^ 64), Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  have hSlotAddrEq : pg.groupAddr + (BitVec.signExtend 64 (pIdx64.truncate 32) * BitVec.ofNat 64 pg.stride) + 0x10#64 =
      pg.slotAddr pIdx := by
    rw [hpIdxSext]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega
  have hSlotEndEq' : pg.slotAddr pIdx + BitVec.ofNat 64 pg.stride + 0xfffffffffffffffc#64 =
      pg.slotEndAddr pIdx := by
    unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    have hEq : (12 + (pIdx + 1) * pg.stride) + 4 = (16 + pIdx * pg.stride) + pg.stride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hBv : BitVec.ofNat 64 (12 + (pIdx + 1) * pg.stride) + 4#64 =
        BitVec.ofNat 64 (16 + pIdx * pg.stride) + BitVec.ofNat 64 pg.stride := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, hEq]
    have hSub : BitVec.ofNat 64 (16 + pIdx * pg.stride) + BitVec.ofNat 64 pg.stride + 0xfffffffffffffffc#64 =
        BitVec.ofNat 64 (12 + (pIdx + 1) * pg.stride) := by
      rw [← hBv]; bv_omega
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (16 + pIdx * pg.stride)), hSub]
  -- Shared continuation from `B102` for any `off8 : BitVec 8` and materialized `b3` + `w16Opt`
  have hFromB102 : ∀ (off8 : BitVec 8) (b3 : BitVec 8) (w16Opt : Option (BitVec 16)),
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pgPop) ∗
       (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
        GroupActiveIdxAt pg ∗
        X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
          (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
        (if 0 < pg.mapPages then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
           x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
           x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
         else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
         else X86.emp)) ∗
       sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
       X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffd#64) .full [b3] ∗
       as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) w16Opt ∗
       X86.ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 102
          [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (BitVec.zeroExtend 64 off8),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 (pg.slotAddr pIdx),
           .int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 maxSlack),
           .int .w64 (BitVec.ofNat 64 (maxSlack / 16)),
           .int .w64 (pg.slotEndAddr pIdx),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro off8 b3 w16Opt
    -- Shared continuation from `B107` for any clamped `pOff ≤ min 255 (maxSlack / 16)`
    have hFromB107 : ∀ (pOff : Nat), pOff ≤ 255 → pOff ≤ maxSlack / 16 →
        (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         FreeMetaRingSep st3.freeMetaRing ∗
         sepList MetaSlot (st3.groups.set pPos pgPop) ∗
         (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
          GroupActiveIdxAt pg ∗
          X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
          sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
            (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
          (if 0 < pg.mapPages then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
             x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
             x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
           else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
           else X86.emp)) ∗
         sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1)) ∗
         X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffd#64) .full [b3] ∗
         as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) w16Opt ∗
         X86.ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3 ∗
         X86.ptsToU64 m .full 0#64 ∗
         X86.ptsToU64 (m + 8#64) .full 0#64 ∗
         X86.ptsToUninit (m + 16#64) 16 ∗
         X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
              (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
              (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
              onExit 107
              [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
               .int .w64 (BitVec.ofNat 64 pOff),
               .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 (pg.slotAddr pIdx),
               .int .w64 pg.metaAddr, .int .w64 (pg.slotEndAddr pIdx),
               .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
               .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
               .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
      intro pOff hpOffLe hpOffMax
      have hpFit : 16 * pOff + parentReq + 4 ≤ pg.stride := by dsimp only [maxSlack] at hpOffMax; omega
      have hMetaSetEq : sepList MetaSlot (st3.groups.set pPos pgPop) =
          sepList MetaSlot (st3.groups.set pPos
            { pg with availMask := Pure.popLowestBit32 pg.availMask,
                      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }) := by
        have hEq1 : MetaSlot pgPop = MetaSlot { pg with
            availMask := Pure.popLowestBit32 pg.availMask,
            slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) } := rfl
        rw [← sepList_set MetaSlot st3.groups pPos hpPos pgPop, hEq1, sepList_set MetaSlot st3.groups pPos hpPos]
      have hTrOff : (BitVec.truncate 32 (BitVec.ofNat 64 pOff) &&& BitVec.truncate 32 (BitVec.ofNat 64 pOff) == 0#32) =
          decide (pOff = 0) := by
        have hTr : BitVec.truncate 32 (BitVec.ofNat 64 pOff) = BitVec.ofNat 32 pOff := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : pOff < 2 ^ 32)]
        rw [hTr, BitVec.and_self]
        by_cases h0 : pOff = 0
        · simp [h0]
        · simp only [h0, decide_false]
          refine beq_false_of_ne fun h => h0 ?_
          have := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : pOff < 2 ^ 32)] at this; exact this
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      rw [hTrOff]
      by_cases h0 : pOff = 0
      · subst h0
        simp only [decide_true, ↓reduceIte]
        have hZero := enframe_split_uninit_zero (pg.slotAddr pIdx) pg.stride parentReq hParFit0 (by omega)
        have hAddr0 : pg.slotAddr pIdx + BitVec.ofNat 64 (16 * 0) = pg.slotAddr pIdx := by simp
        have ha4 : pg.slotAddr pIdx + 0xfffffffffffffffc#64 = pg.slotAddr pIdx - 4#64 := by bv_omega
        have ha3 : pg.slotAddr pIdx + 0xfffffffffffffffd#64 = pg.slotAddr pIdx - 3#64 := by bv_omega
        have ha2 : pg.slotAddr pIdx + 0xfffffffffffffffe#64 = pg.slotAddr pIdx - 2#64 := by bv_omega
        rw [← hAddr0]
        refine X86.Entails.trans ?_
          (as_b109_wp (oldFlags := oldFlags) (pOff := 0) (b3Opt := some b3) (w16Opt := w16Opt)
            hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtP hpSc48 hpMaskNe
            hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 (by omega) hParReqLt hpFit hcSmall hcFit
            hTbl3 hLow3 hMono3 hModePost hA)
        dsimp only [as_optU8, Pure.UNIT, Pure.IB]
        simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj, hAddr0, Nat.mul_zero, Nat.zero_add,
          BitVec.add_zero]
        rw [hZero, ha4, ha3, ha2, hMetaSetEq]; sep_perm
      · exfalso
        have hMs0 : maxSlack = 0 := by dsimp only [maxSlack, pg]; omega
        omega
    -- `B102`: load `slot - 4` (`= 0#8`) -> `B104`
    wp_erased_enter_l2; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pg.slotAddr pIdx + 0xfffffffffffffffc#64) (dq := .full) (bs := [0#8])
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    repeat wp_erased_pure; wp_erased_term
    simp only [beq_self_eq_true, ↓reduceIte]
    -- `B104`: compare `(maxSlack / 16).uge off8`
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    have hOffSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 off8)) =
        BitVec.ofNat 64 off8.toNat := by
      apply BitVec.eq_of_toNat_eq
      have h8 : off8.toNat < 256 := off8.isLt
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 off8) = BitVec.ofNat 32 off8.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 32)]
      rw [hTr]
      have hfin : ∀ o : Fin 256, (BitVec.signExtend 64 (BitVec.ofNat 32 o.val)).toNat =
          (BitVec.ofNat 64 o.val).toNat := by decide
      exact hfin ⟨off8.toNat, h8⟩
    have hUge : (BitVec.ofNat 64 off8.toNat).ule (BitVec.ofNat 64 (maxSlack / 16)) =
        decide (off8.toNat ≤ maxSlack / 16) := by
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 64)]
    rw [hOffSext, hUge]
    by_cases hLeMax : off8.toNat ≤ maxSlack / 16
    · simp only [hLeMax, decide_true, ↓reduceIte]
      have hZext : BitVec.zeroExtend 64 off8 = BitVec.ofNat 64 off8.toNat := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : off8.toNat < 2 ^ 64)]
      rw [hZext]
      refine X86.Entails.trans ?_ (hFromB107 off8.toNat (by have := off8.isLt; omega) hLeMax)
      change (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _) ⊢ _; sep_perm
    · simp only [hLeMax, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- `B105`: reduce `off8` via `enframe_cycling_reduce_bv` -> `B107`
      have hRed := enframe_cycling_reduce_bv maxSlack off8 (by omega) (by omega)
      dsimp only at hRed
      obtain ⟨hResNat, hResLe, hResSext⟩ := hRed
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      have hOff32Eq : BitVec.truncate 32 (BitVec.zeroExtend 64 off8) = BitVec.zeroExtend 32 off8 := by bv_omega
      have hAddComm : ∀ a b : BitVec 32, (~~~a) + b = b + (~~~a) := fun a b => BitVec.add_comm _ _
      simp only [hOff32Eq, hAddComm]
      let m0 : BitVec 64 := BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)
      let m1 : BitVec 64 := m0 >>> 2 ||| m0
      have hm1 : m0 ||| (m0 >>> 2) = m1 := BitVec.or_comm _ _
      have hm2 : m1 ||| (m1 >>> 4) = (m1 >>> 4) ||| m1 := BitVec.or_comm _ _
      rw [show (BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)) |||
            (BitVec.ofNat 64 maxSlack >>> 5 ||| BitVec.ofNat 64 (maxSlack / 16)) >>> 2 = m1 from hm1, hm2]
      have hUgeTrue : (BitVec.ofNat 64 (Pure.reduceCyclingOff maxSlack off8)).ule
          (BitVec.ofNat 64 (maxSlack / 16)) = true := by
        rw [BitVec.ule_eq_decide]
        have hLt64 : Pure.reduceCyclingOff maxSlack off8 < 2 ^ 64 := by omega
        simp [Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 64), Nat.mod_eq_of_lt hLt64]
        omega
      have hZextRes : ∀ r : BitVec 32, r.toNat = Pure.reduceCyclingOff maxSlack off8 →
          BitVec.zeroExtend 64 r = BitVec.ofNat 64 (Pure.reduceCyclingOff maxSlack off8) := by
        intro r hr; apply BitVec.eq_of_toNat_eq
        simp [hr, Nat.mod_eq_of_lt (by omega : Pure.reduceCyclingOff maxSlack off8 < 2 ^ 64)]
      rw [hResSext, hUgeTrue, hZextRes _ hResNat]
      simp only [↓reduceIte]
      have hOffLt256 : off8.toNat < 256 := off8.isLt
      refine X86.Entails.trans ?_ (hFromB107 (Pure.reduceCyclingOff maxSlack off8) (by omega) (by omega))
      change (X86.ptsTo (pg.slotAddr pIdx + 0xfffffffffffffffc#64) .full [0#8] ∗ _) ⊢ _; sep_perm
  -- `B100`: load `pg.groupAddr` from `pg.metaAddr + 16`, load `slot - 3` (`b3`) via `as_wpOps_load_optU8`
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hMetaEx, hMetaMemOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pg.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pg.groupAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `sepList MetaSlot` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
            (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
               (Pure.packMetaFlags pgPop.lastIdx pgPop.freeable pgPop.sc pgPop.mapPages))) ∗ _)) ?_
    rw [← hMetaMemOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pgPop ∗
            sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
  repeat wp_erased_pure
  -- Load `slot - 3` (`b3`)
  refine X86.Entails.trans (by rw [hGrpEx, hSlotEx, hFreeSplit]; sep_perm :
    _ ⊢ (as_optU8 (pg.slotAddr pIdx + 0xfffffffffffffffd#64) (hdr3.map Prod.fst) ∗ _)) ?_
  refine as_wpOps_load_optU8 (a := pg.slotAddr pIdx + 0xfffffffffffffffd#64) (old := hdr3.map Prod.fst)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hSlotAddrEq]) fun b3 _ => ?_
  repeat wp_erased_pure
  wp_erased_term
  rw [hSlotAddrEq, hMaxSlack64, hMaxSlackU, hSlotEndEq']
  by_cases hb3 : b3 = 0#8
  · simp only [hb3, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ (hFromB102 (mmapCtr64.truncate 8) 0#8 (hdr3.map Prod.snd))
    sep_perm
  · have hb3F : (b3 == 0#8) = false := beq_false_of_ne hb3
    simp only [hb3F, Bool.false_eq_true, ↓reduceIte]
    -- `B101`: load `slot - 2` (`w16`) via `as_wpOps_load_optU16`, compute `(w16 + 1).truncate 8` -> `B102`
    wp_erased_enter_l2; repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (as_optU16 (pg.slotAddr pIdx + 0xfffffffffffffffe#64) (hdr3.map Prod.snd) ∗ _)) ?_
    refine as_wpOps_load_optU16 (a := pg.slotAddr pIdx + 0xfffffffffffffffe#64) (old := hdr3.map Prod.snd)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) fun w16 => ?_
    repeat wp_erased_pure; wp_erased_term
    refine X86.Entails.trans ?_ (hFromB102 ((w16.zeroExtend 32 + 1#32).truncate 8) b3 (some w16))
    dsimp only [as_optU16]; sep_perm

/-- `B92 -> (B99 | B93 -> (B99 | B94)) -> B100`: load `ctx.mmap_counter`, `ctx.active[pSc]`,
    `size_classes[pSc]` (`parentReq = sizeClassStride pSc - 4`), spill `parentReq` to `ab 0`,
    compute `pg.stride` from `pg.flags`, and enter `B100`. -/
private theorem as_b92_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc pSc req physAvail slotsAvail physRem slotsRem pPos pIdx cnt : Nat}
    {st0 st3 : Pure.MallocngState} {m pIdx64 oldFlags : BitVec 64} {ab0Old : BitVec 32}
    {A : X86.SepProp}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpIdx32 : pIdx < 32)
    (hpIdxTr : pIdx64.truncate 32 = BitVec.ofNat 32 pIdx)
    (hsc : sc < 48) (hpScLe23 : pSc ≤ 23) (hScLtP : sc < pSc)
    (hPgSc : (st3.groups[pPos]'hpPos).sc = pSc)
    (hPgHead : activeRingHead st3 pSc = (st3.groups[pPos]'hpPos).metaAddr)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hpIdxEq : pIdx = Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hPgStrideGe : Pure.sizeClassStride pSc ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + cnt * Pure.sizeClassStride sc ≤ Pure.sizeClassStride pSc - 4)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let parentReq := Pure.sizeClassStride pSc - 4
      let st3u := { st3 with
        usageByClass := st3.usageByClass.set sc
          (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
      let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
        (Pure.insertNestedGroupState st3u pPos pg' sc childG))
    (hA : ∀ v : BitVec 32, (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗ A) ⊢
      |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) :
    let pg := st3.groups[pPos]'hpPos
    let pgPop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    (AllocSlotROData pl ∗
     X86.ptsTo (ab 0) .full (AsmCore.leBytes32 ab0Old) ∗ A ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pgPop) ∗
     sepList (GroupAt x86VmResources vg) st3.groups ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 92
        [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 pSc),
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
         .int .w64 (pl.atomAddr malloc_size_classesAtomId),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  intro pg pgPop
  have hpSc48 : pSc < 48 := by omega
  have hPgSc48 : pg.sc < 48 := by rw [hPgSc]; exact hpSc48
  have hScLtPg : sc < pg.sc := by rw [hPgSc]; exact hScLtP
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  rcases hPgWf with ⟨_, _, _, _, _, hPgLast32, _, _, _, _, _, hPgMpPos, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let parentReq := Pure.sizeClassStride pSc - 4
  have hParReqLt : parentReq < 4096 := by
    have hfin : ∀ s : Fin 24, Pure.sizeClassStride s.val ≤ 2048 := by decide
    have hLe2048 : Pure.sizeClassStride pSc ≤ 2048 := hfin ⟨pSc, by omega⟩
    dsimp only [parentReq]; omega
  have hParFit0 : parentReq + 4 ≤ pg.stride := by
    have hGe16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds hpSc48).1
    have hGeStr : Pure.sizeClassStride pSc ≤ pg.stride := hPgStrideGe
    dsimp only [parentReq]; omega
  obtain ⟨hPar32, hPar64⟩ := nested_b92_parentReq_eq hpScLe23
  have hpScSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pSc)) = BitVec.ofNat 64 pSc := by
    have hfin : ∀ s : Fin 24, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) =
        BitVec.ofNat 64 s.val := by decide
    exact hfin ⟨pSc, by omega⟩
  have hActAddr : pl.atomAddr malloc_contextAtomId +
      (BitVec.ofNat 64 pSc <<< 3) + 0x50#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc) := by
    have hSh : BitVec.ofNat 64 pSc <<< 3 = BitVec.ofNat 64 (8 * pSc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * pSc < 2 ^ 64)]; omega
    rw [hSh]; bv_omega
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.ofNat 64 pSc <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc) := by
    have hSh : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * pSc < 2 ^ 64)]; omega
    rw [hSh]
  -- Extract `ctx.mmapCounter` and `ctx.active[pSc]` from `AllocCtx st3`
  obtain ⟨Fmc, hMcOld, _⟩ := allocCtx_focus_mmapCounter (pl.atomAddr malloc_contextAtomId) st3
  obtain ⟨Fact, hActOld, _⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 80#64)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))
    (by simp [Pure.NUM_SIZE_CLASSES]; exact hpSc48)
  have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st3))[pSc]'(by
      simp [Pure.NUM_SIZE_CLASSES]; exact hpSc48) = pg.metaAddr := by
    simp [List.getElem_map, List.getElem_range, hPgHead, pg]
  rw [hGetAct] at hActOld
  have hCtxActOpen : ∃ Fca : X86.SepProp,
      AllocCtx (pl.atomAddr malloc_contextAtomId) st3 =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
            (AsmCore.leBytes64 pg.metaAddr) ∗ Fca) := by
    unfold AllocCtx
    have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
        pl.atomAddr malloc_contextAtomId + 80#64 := rfl
    rw [h80, hActOld]; unfold X86.ptsToU64; exact ⟨_, by sep_perm⟩
  obtain ⟨Fca, hActCtxOpen⟩ := hCtxActOpen
  -- Open `pgPop.flags` (`pg.metaAddr + 32`) from `sepList MetaSlot (st3.groups.set pPos pgPop)`
  have hpPos' : pPos < (st3.groups.set pPos pgPop).length := by simp [hpPos]
  have hMetaEx := sepList_extract MetaSlot (st3.groups.set pPos pgPop) pPos hpPos'
  have hGetPop : (st3.groups.set pPos pgPop)[pPos]'hpPos' = pgPop := by simp
  rw [hGetPop] at hMetaEx
  let pgFlags := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  have hMetaFlagsOpen : MetaSlot pgPop =
      (X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
       (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
        X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
        X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) := by
    unfold MetaSlot; change _ = (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full _ ∗ _)
    sep_perm
  -- Shared `B99` handler (when `pg.stride = Pure.sizeClassStride pg.sc`)
  have hB99 : (pg.stride = Pure.sizeClassStride pSc) →
      (AllocSlotROData pl ∗
       X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 parentReq)) ∗ A ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
       sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
       FreeMetaRingSep st3.freeMetaRing ∗
       sepList MetaSlot (st3.groups.set pPos pgPop) ∗
       sepList (GroupAt x86VmResources vg) st3.groups ∗
       X86.brkOwn st3.brkStart st3.brkCur ∗
       SlabPool x86VmResources vg physRem slotsRem ∗
       AllocatorExtraInv physRem st3 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 99
          [.int .w64 pIdx64, .int .w64 (BitVec.ofNat 64 cnt),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 st3.mmapCounter)),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m, .int .w64 pg.metaAddr,
           .int .w64 (pl.atomAddr malloc_size_classesAtomId),
           .int .w64 (BitVec.ofNat 64 parentReq),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro hStrEq
    have hLo16Sc := packMetaFlags_lo16_sc (freeable := pg.freeable) (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32 hPgSc48
    rw [hPgSc] at hLo16Sc
    have hStride64 : BitVec.signExtend 64
        ((BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) <<< 4) =
        BitVec.ofNat 64 pg.stride := by
      rw [hStrEq]
      have hfin : ∀ s : Fin 24,
          BitVec.signExtend 64
            ((BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val))) <<< 4) =
          BitVec.ofNat 64 (Pure.sizeClassStride s.val) := by decide
      exact hfin ⟨pSc, by omega⟩
    wp_erased_enter_l2; repeat wp_erased_pure
    -- Load `u16` at `pg.metaAddr + 32`
    refine X86.Entails.trans (by
      rw [hMetaEx, hMetaFlagsOpen, ptsToU64_split_lo16 (pg.metaAddr + 32#64) pgFlags]; sep_perm :
      _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pg.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes16 (pgFlags.truncate 16))
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    -- Repack `sepList MetaSlot` immediately
    refine X86.Entails.trans (by
      change (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes16 (pgFlags.truncate 16)) ∗
              X86.ptsTo (pg.metaAddr + 32#64 + 2#64) .full ((AsmCore.leBytes64 pgFlags).drop 2)) ∗ _)) ?_
      rw [← ptsToU64_split_lo16 (pg.metaAddr + 32#64) pgFlags]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
              (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
      rw [← hMetaFlagsOpen]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((MetaSlot pgPop ∗
              sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
      rw [← hMetaEx]; sep_perm :
      _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    repeat wp_erased_pure
    -- Load `size_classes[pSc]`
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hpSc48)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc))
      (dq := .discarded) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc)))
      (by have hLo16Sc' : (((bvInsertBits 0 16 (BitVec.zeroExtend 64 (pgFlags.truncate 16))
              (BitVec.zeroExtend 64 (pgFlags.truncate 16 >>> 6))).truncate 32) &&& 0x3f#32) =
              BitVec.ofNat 32 pSc := by dsimp only [pgFlags]; rw [hPgSc]; exact hLo16Sc
          have hZextPsc : BitVec.zeroExtend 64 (BitVec.ofNat 32 pSc) = BitVec.ofNat 64 pSc := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64)]
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [hLo16Sc', hZextPsc, hScAddr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    repeat wp_erased_pure; wp_erased_term
    rw [hStride64]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine X86.Entails.trans ?_
      (as_b100_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtPg
        hPgSc48 hpMaskNe hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 hParReqLt hParFit0
        (by
          have hS := group_stride_eq_of_sc_le_23 hInv3 (List.getElem_mem hpPos) (by rw [hPgSc]; exact hpScLe23)
          rw [hPgSc] at hS; dsimp only [parentReq]
          have h16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds (by omega)).1
          omega)
        hcSmall hcFit hTbl3 hLow3 hMono3 hModePost (hA (BitVec.ofNat 32 parentReq)))
    sep_perm
  -- `B92` body
  wp_erased_enter_l2; repeat wp_erased_pure
  -- 1. `LD.w32 [ctx + 12]` (`mmapCounter`)
  refine X86.Entails.trans (by rw [hMcOld]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
           (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pl.atomAddr malloc_contextAtomId + 12#64) (dq := .full)
    (bs := AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym10])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  -- Repack `AllocCtx st3`, then open `ctx.active[pSc]`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
      (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 12#64) .full
              (AsmCore.leBytes32 (BitVec.ofNat 32 st3.mmapCounter)) ∗ Fmc) ∗ _)) ?_
    rw [← hMcOld, hActCtxOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
           (AsmCore.leBytes64 pg.metaAddr) ∗ _)) ?_
  repeat wp_erased_pure
  -- 2. `LD.w64 [ctx.active[pSc]]` (`= pg.metaAddr`)
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) (dq := .full)
    (bs := AsmCore.leBytes64 pg.metaAddr)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hpScSext, hActAddr])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `AllocCtx st3`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
      (AsmCore.leBytes64 pg.metaAddr) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * pSc)) .full
              (AsmCore.leBytes64 pg.metaAddr) ∗ Fca) ∗ _)) ?_
    rw [← hActCtxOpen]; sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
  repeat wp_erased_pure
  -- 3. `LD.w16 [size_classes[pSc]]`
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hpSc48)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc)))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]; rw [hpScSext, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  repeat wp_erased_pure
  -- 4. `ST.w32 [ab 0] := parentReq32`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 ab0Old) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := ab 0)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    ProofLib.V4.Tactics.val_encodeLE_w32, hPar32]
  repeat wp_erased_pure
  -- 5. `LD.w8 [pg.metaAddr + 32]` (low byte of `pgFlags`)
  refine X86.Entails.trans (by
    rw [hMetaEx, hMetaFlagsOpen, ptsToU64_split_lo8 (pg.metaAddr + 32#64) pgFlags]; sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pg.metaAddr + 32#64) (dq := .full) (bs := [pgFlags.truncate 8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  -- Repack `sepList MetaSlot` immediately
  refine X86.Entails.trans (by
    change (X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full [pgFlags.truncate 8] ∗
            X86.ptsTo (pg.metaAddr + 32#64 + 1#64) .full ((AsmCore.leBytes64 pgFlags).drop 1)) ∗ _)) ?_
    rw [← ptsToU64_split_lo8 (pg.metaAddr + 32#64) pgFlags]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗
            (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
             X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
             X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
    rw [← hMetaFlagsOpen]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((MetaSlot pgPop ∗
            sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
    rw [← hMetaEx]; exact X86.Entails.rfl :
    _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
  repeat wp_erased_pure; wp_erased_term
  have hPar64' : BitVec.signExtend 64 (BitVec.ofNat 32 (Pure.sizeClassStride pSc - 4)) =
      BitVec.ofNat 64 parentReq := by
    dsimp only [parentReq]; rw [← hPar32]; exact hPar64
  rw [hPar64']
  have hLo8 := (packMetaFlags_lo8_parts (freeable := pg.freeable) (sc := pg.sc) (mapPages := pg.mapPages) hPgLast32).1
  have hLo8_8 : BitVec.truncate 8 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) &&& 0x1f#8 =
      BitVec.ofNat 8 pg.lastIdx := by
    have h1 := congrArg (BitVec.truncate 8) hLo8
    have hL : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 x &&& 0x1f#32) = x &&& 0x1f#8 := by decide
    have hR : BitVec.truncate 8 (BitVec.ofNat 32 pg.lastIdx) = BitVec.ofNat 8 pg.lastIdx := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pg.lastIdx < 2 ^ 8)]
    rw [hL, hR] at h1; exact h1
  dsimp only [pgFlags]
  rw [hLo8_8]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * pSc)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits pSc))) ∗
          AllocSlotROData pl) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  by_cases hL0 : pg.lastIdx = 0
  · simp only [hL0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- `B93`: load full `u64` at `pg.metaAddr + 32`, mask `0xfffffffffffff000#64`
    wp_erased_enter_l2; repeat wp_erased_pure
    refine X86.Entails.trans (by rw [hMetaEx, hMetaFlagsOpen]; unfold X86.ptsToU64; sep_perm :
      _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := pg.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 pgFlags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    -- Repack `sepList MetaSlot`
    refine X86.Entails.trans (by
      change (X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (pg.metaAddr + 32#64) .full (AsmCore.leBytes64 pgFlags) ∗
              (X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pgPop.prevMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pgPop.nextMeta ∗
               X86.ptsToU64 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full pgPop.groupAddr ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full pgPop.availMask ∗
               X86.ptsToU32 (pgPop.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full pgPop.freedMask)) ∗ _)) ?_
      have hMFO := hMetaFlagsOpen
      unfold X86.ptsToU64 at hMFO ⊢
      rw [← hMFO]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((MetaSlot pgPop ∗
              sepList MetaSlot ((st3.groups.set pPos pgPop).take pPos ++ (st3.groups.set pPos pgPop).drop (pPos + 1))) ∗ _)) ?_
      rw [← hMetaEx]; exact X86.Entails.rfl :
      _ ⊢ (sepList MetaSlot (st3.groups.set pPos pgPop) ∗ _)) ?_
    repeat wp_erased_pure; wp_erased_term
    have hHiMask : pgFlags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pg.mapPages * 4096) := by
      dsimp only [pgFlags, Pure.packMetaFlags]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h12 : i < 12
      · have hm : Nat.testBit 18446744073709547520 i = false :=
          (by decide : ∀ j : Fin 12, Nat.testBit 18446744073709547520 j.val = false) ⟨i, h12⟩
        have h4096 : (pg.mapPages * 4096).testBit i = false := by
          have hEq : pg.mapPages * 4096 = pg.mapPages <<< 12 := by rw [Nat.shiftLeft_eq]
          rw [hEq, Nat.testBit_shiftLeft]; simp [show ¬ (12 ≤ i) by omega]
        rw [hm, Bool.and_false, h4096]
      · have hm : Nat.testBit 18446744073709547520 i = true :=
          (by decide : ∀ j : Fin 64, ¬ (j.val < 12) → Nat.testBit 18446744073709547520 j.val = true) ⟨i, hi⟩ h12
        have hl0 : (pg.lastIdx % 32).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 32))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
        have hfr0 : ((if pg.freeable then 32#64 else 0#64) : BitVec 64).getLsbD i = false := by
          cases pg.freeable
          · simp
          · exact (by decide : ∀ j : Fin 64, ¬ (j.val < 12) → (32#64 : BitVec 64).getLsbD j.val = false) ⟨i, hi⟩ h12
        have hsc0 : (pg.sc % 64).testBit (i - 6) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 64))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i - 6)))
        have hSh : (pg.mapPages * 4096).testBit i = pg.mapPages.testBit (i - 12) := by
          have hEq : pg.mapPages * 4096 = pg.mapPages <<< 12 := by rw [Nat.shiftLeft_eq]
          rw [hEq, Nat.testBit_shiftLeft]; simp [show 12 ≤ i by omega]
        simp only [hm, hl0, hfr0, hsc0, hSh, show ¬ (i < 6) by omega, show ¬ (i < 12) by omega,
          show i - 12 < 64 by omega, decide_true, decide_false, Bool.not_false,
          Bool.false_or, Bool.and_true, Bool.true_and, Bool.and_false]
    rw [hHiMask]
    by_cases hMp0 : pg.mapPages = 0
    · simp only [hMp0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
      have hStrEq : pg.stride = Pure.sizeClassStride pSc := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        rw [hPgSc, hMp0]; simp [hpSc48]
      refine X86.Entails.trans ?_ (hB99 hStrEq); sep_perm
    · have hMpPos : 0 < pg.mapPages := by omega
      have hPgVa := (hVa3.2.1 pg (List.getElem_mem hpPos)).2
      simp only [hMpPos, ↓reduceIte] at hPgVa
      have hPhysEq : pg.physBytes = pg.mapPages * 4096 := rfl
      have hLim64 := X86_USER_VA_LIMIT.isLt
      have hMpLt : pg.mapPages * 4096 < 2 ^ 64 := by omega
      have hNe0 : (BitVec.ofNat 64 (pg.mapPages * 4096) == 0#64) = false := by
        refine beq_false_of_ne fun h => hMp0 ?_
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64)] at this; omega
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
      -- `B94`: `(pgFlags &&& ~0xfff) - 16 = pg.stride` -> `B100`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      have hStr94 : (pgFlags &&& 0xfffffffffffff000#64) - 0x10#64 = BitVec.ofNat 64 pg.stride := by
        rw [hHiMask]
        have hPgStr : pg.stride = pg.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride
          rw [hPgSc, hL0]; simp [hpSc48, hMpPos]
        rw [hPgStr]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64)]; omega)]
        simp [Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 - 16 < 2 ^ 64)]
      rw [hStr94]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_
        (as_b100_wp (oldFlags := oldFlags) hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hReqLt hReqFit hScLtPg
          hPgSc48 hpMaskNe hpIdxEq hRing0 hCm hMetaVa hCnt2 hCnt32 hParReqLt hParFit0
          (by
            have hS := group_stride_eq_of_sc_le_23 hInv3 (List.getElem_mem hpPos) (by rw [hPgSc]; exact hpScLe23)
            rw [hPgSc] at hS; dsimp only [parentReq]
            have h16 : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds (by omega)).1
            omega)
          hcSmall hcFit hTbl3 hLow3 hMono3 hModePost (hA (BitVec.ofNat 32 parentReq)))
      sep_perm
  · have hNe0 : (BitVec.ofNat 8 pg.lastIdx != 0#8) = true := by
      rw [bne_iff_ne]; intro h; apply hL0
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : pg.lastIdx < 256)] at this; exact this
    simp only [hNe0, ↓reduceIte]
    have hStrEq : pg.stride = Pure.sizeClassStride pSc := by
      unfold Pure.GroupDesc.stride Pure.groupStride
      rw [hPgSc]; simp [hpSc48, hL0]
    refine X86.Entails.trans ?_ (hB99 hStrEq); sep_perm

/-- Family-preservation predicate for recursive `alloc_slot` calls: `.legacy _` stays in `.legacy`,
    while `.openStep fastSmall` stays at the exact same `fastSmall`. -/
private def AllocSlotMode.sameFamily (m1 m2 : AllocSlotMode) : Prop :=
  match m1, m2 with
  | .legacy _, .legacy _ => True
  | .openStep fs1, .openStep fs2 => fs2 = fs1
  | _, _ => False

/-- Bundled mode-polymorphic nested-recursion transition constructed once at `B20`. -/
private abbrev NestedModeStepFn (vg : VaGranularity) (mode : AllocSlotMode)
    (sc req physAvail slotsAvail phys1 slots1 : Nat)
    (st0 st1 : Pure.MallocngState) (m : BitVec 64) : Prop :=
  ∀ (cnt : Nat), 2 ≤ cnt →
    cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat →
    cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
    let preq := cnt * Pure.sizeClassStride sc + 12
    let pSc := Pure.sizeToClass preq
    ∃ mode' : AllocSlotMode,
      AllocSlotMode.sameFamily mode mode' ∧
      AllocSlotModePre vg mode' pSc preq phys1 slots1 st1 ∧
      ∀ (st3 : Pure.MallocngState) (pPos physRem slotsRem : Nat)
        (hpPos : pPos < st3.groups.length),
        Pure.MallocngStateInv st3 →
        Pure.AllocSlotPostOk pSc preq st3 pPos →
        st3.activeRings[sc]? = some [] →
        AllocSlotModePost mode' pSc preq phys1 slots1 physRem slotsRem pPos st1 st3 →
        let pg := st3.groups[pPos]'hpPos
        let pIdx := Pure.ctz32Pure pg.availMask
        let parentReq := Pure.sizeClassStride pSc - 4
        let st3u := { st3 with
          usageByClass := st3.usageByClass.set sc
            (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
        let pg' : Pure.GroupDesc := { pg with
          availMask := Pure.popLowestBit32 pg.availMask
          slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
        let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
        AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
          (Pure.insertNestedGroupState st3u pPos pg' sc childG)

/-- `B89 -> (B95 | B90) -> B91 -> B92`: compute `pSc = sizeToClass (cnt * stride + 12)`,
    spill `cnt` and `pSc`, invoke recursive `alloc_slot(pSc, preq)` via `hRecCall` (`call 11 10`),
    verify `ret0 ≥ 0`, and enter `B92`. -/
private theorem as_b89_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hCntEq : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hFit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (_hInv1 : Pure.MallocngStateInv st1) (_hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm1 : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (AllocSlotROData pl ∗
     X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 89
        [.int .w64 (BitVec.ofNat 64 cnt),
         .int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)),
         .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
         .int .w64 (pl.atomAddr malloc_size_classesAtomId),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  let prod := cnt * Pure.sizeClassStride sc
  let preq := prod + 12
  let pSc := Pure.sizeToClass preq
  have hBounds := nested_preq_bounds hsc hCnt2 hCnt32 hFit
  dsimp only at hBounds
  obtain ⟨hMod16, hProdLe, hPreqLt, hScLtP, hpSc23, hDepLt, hPreqFit, _, _, _, hcFit⟩ := hBounds
  have hpSc23' : pSc ≤ 23 := hpSc23
  obtain ⟨hUleEq, hQEq⟩ := nested_b89_ule_eq hMod16 hProdLe
  obtain ⟨mode', hFamRec, hPreRec, hPostRec⟩ := hNestedFn cnt hCnt2 hCntEq hFit
  have hPreq64 : BitVec.ofNat 64 prod + 0xc#64 = BitVec.ofNat 64 preq := by
    rw [BitVec.ofNat_add]
  have hProdSh4 : BitVec.ofNat 64 prod >>> 4 = BitVec.ofNat 64 (prod / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64), Nat.mod_eq_of_lt (by omega : prod / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  -- Shared `B91` handler for any `vJunk : Val`
  have hB91 : ∀ vJunk : Val,
      (AllocSlotROData pl ∗
       X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
       X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       X86.ptsToUninit (ab 0 + 16#64) 8 ∗
       UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 91
          [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 (BitVec.ofNat 64 pSc),
           .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 preq),
           .int .w64 (pl.atomAddr malloc_size_classesAtomId), vJunk,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro vJunk
    have hpScTr : BitVec.truncate 32 (BitVec.ofNat 64 pSc) = BitVec.ofNat 32 pSc := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32)]
    have hpScZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pSc) = BitVec.ofNat 64 pSc := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : pSc < 2 ^ 64)]
    -- Split `X86.ptsToU64 (ab 0) .full req` into `lo32` (`ab 0`) + `hi32` (`ab 0 + 4`)
    have hAb0Split : X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) =
        (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗
         X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)) := by
      unfold X86.ptsToU64
      have hApp : AsmCore.leBytes64 (BitVec.ofNat 64 req) =
          (AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4 ++
          (AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4 := (List.take_append_drop 4 _).symm
      conv => lhs; rw [hApp]
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes64])]
      simp [AsmCore.leBytes64]
    have hRecSpec := hRecCall mode' pSc preq phys1 slots1 st1 hFamRec (by omega) hPreqLt hPreqFit hDepLt hPreRec
    wp_erased_enter_l2; repeat wp_erased_pure
    -- 1. `ST.w64 [ab 0 + 8] := cnt`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
      (a := ab 0 + 8#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w64]
    repeat wp_erased_pure
    -- 2. `ST.w32 [ab 0] := pSc`
    refine X86.Entails.trans (by rw [hAb0Split]; sep_perm :
      _ ⊢ (X86.ptsTo (ab 0) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).take 4) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
      (a := ab 0)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [envGet, List.getD, List.getElem?_cons_zero, 
      Option.getD_some, 
      ProofLib.V4.Tactics.val_encodeLE_w32, hpScTr]
    repeat wp_erased_pure
    -- 3. `call 11 10`: recursive `alloc_slot(pSc, preq)`
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hRecSpec
      (F := AllocSlotROData pl ∗
            X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗
            X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
            X86.ptsToUninit (ab 0 + 16#64) 8 ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            X86.ptsToU64 (m + 32#64) .full oldFlags) ?_ ?_
    · change (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ AllocatorExtraInv phys1 st1) ∗
             (AllocSlotROData pl ∗
              X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗
              X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
              X86.ptsToUninit (ab 0 + 16#64) 8 ∗
              X86.ptsToU64 m .full 0#64 ∗
              X86.ptsToU64 (m + 8#64) .full 0#64 ∗
              X86.ptsToUninit (m + 16#64) 16 ∗
              X86.ptsToU64 (m + 32#64) .full oldFlags))) ?_
      change ((UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ AllocatorExtraInv phys1 st1) ∗ _) ⊢
        (X86.sepConj _ _)
      refine X86.sepConj_mono_left _ ?_
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      dsimp only [envGetList, envGet, List.map, List.getD, Option.getD_some]
      exact X86.pure_sepConj_intro_left ⟨by rw [hpScZ64, hpScTr], rfl⟩ X86.Entails.rfl
    · intro retsR
      rcases retsR with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 _ => cases w0 <;> (dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 pIdx64 =>
          cases w0 with
          | w64 =>
            dsimp only [AllocSlotModeStrongPost]
            change ((∃ₛ _st', _) ∗ _) ⊢ _
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st3 => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun pPos => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun physRem => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slotsRem => ?_
            rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hpPos => ?_
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left
              fun ⟨hpIdxTr, hOk3, hHead3, hTbl31, hLow31, hMono31, hBudRec⟩ => ?_
            -- Extract `CarvedMetaOk st3 m` before unpacking `PostPopUnlockedHeap`
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToU64 m .full 0#64 ∗
                    PostPopUnlockedHeap vg pl physRem slotsRem st3 pPos hpPos) ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _
              (carvedMetaOk_of_postPop hCm1 hMono31)) ?_
            rw [X86.sepConj_assoc]
            refine X86.pure_sepConj_elim_left fun hCm3 => ?_
            unfold PostPopUnlockedHeap; dsimp only
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (⌜X86VaBounds st3⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun hVa3 => ?_
            -- Reload `pSc` from `ab 0` and `cnt` from `ab 0 + 8`
            repeat wp_erased_pure
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 (BitVec.ofNat 32 pSc)) ∗ _)) ?_
            refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
              (a := ab 0) (dq := .full) (bs := AsmCore.leBytes32 (BitVec.ofNat 32 pSc))
              (by simp [envGet, List.getD, Option.getD_some, Val.as64])
              (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
            simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
            repeat wp_erased_pure
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗ _)) ?_
            refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
              (a := ab 0 + 8#64) (dq := .full) (bs := AsmCore.leBytes64 (BitVec.ofNat 64 cnt))
              (by simp [envGet, List.getD, Option.getD_some, Val.as64])
              (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
            simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
            repeat wp_erased_pure; wp_erased_term
            -- Generalize `Pure.ctz32Pure pg.availMask` into free `pIdx : Nat`!
            have ⟨hInv3, _, hPgSc, hpMaskNe, _⟩ := Pure.AllocSlotPostOk.inv_of_le24 (by omega) hOk3
            have hPgWf : Pure.GroupWf st3 (st3.groups[pPos]'hpPos) :=
              hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hpPos)
            rcases hPgWf with ⟨_, _, _, _, _, hpLast32, hpActLe, _, _, _, _, _, _, _, _, _, hPgSlotsLen,
              hpDisj, hpAvBnd, _, _, _, _, _⟩
            generalize hpIdxEq : Pure.ctz32Pure (st3.groups[pPos]'hpPos).availMask = pIdx at hpIdxTr
            have hpIdxLe : pIdx ≤ (st3.groups[pPos]'hpPos).lastIdx := by
              rw [← hpIdxEq]
              exact (Pure.popLowestBit32_props hpMaskNe hpActLe hpLast32 hpAvBnd hpDisj).2.1
            have hpIdx32 : pIdx < 32 := by omega
            have hpIdxLt : pIdx < (st3.groups[pPos]'hpPos).slots.length := by rw [hPgSlotsLen]; omega
            have hSltFalse : ((pIdx64.truncate 32 &&& pIdx64.truncate 32).slt 0#32) = false := by
              rw [BitVec.and_self, hpIdxTr]
              have hfin : ∀ i : Fin 32, (BitVec.ofNat 32 i.val).slt 0#32 = false := by decide
              exact hfin ⟨pIdx, hpIdx32⟩
            rw [hSltFalse, hpScZ64]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hPgStrideGe : Pure.sizeClassStride pSc ≤ (st3.groups[pPos]'hpPos).stride :=
              group_stride_ge_of_mask_ne hInv3 (List.getElem_mem hpPos) (by omega) hPgSc (Or.inl hpMaskNe)
            have hRing3 : st3.activeRings[sc]? = some [] := (hLow31 sc hScLtP).trans hRing1
            have hScLtP' : sc < pSc := hScLtP
            have hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]? := fun k hk =>
              (hLow31 k (by omega)).trans (hLow1 k hk)
            have hA92 : ∀ v : BitVec 32,
                (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                 (X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
                  X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                  X86.ptsToUninit (ab 0 + 16#64) 8)) ⊢
                |==> midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab := fun v => by
              have hDrop : X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ⊢
                  |==> X86.ptsToUninit (ab 0 + 4#64) 4 := by
                simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (ab 0 + 4#64)
                  ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (X86.ptsTo (ab 0 + 4#64) .full ((AsmCore.leBytes64 (BitVec.ofNat 64 req)).drop 4) ∗
                     (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                      X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                      X86.ptsToUninit (ab 0 + 16#64) 8))) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hDrop) ?_
              refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
              refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes32 v) ∗
                     X86.ptsToUninit (ab 0 + 4#64) 4 ∗
                     X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 cnt)) ∗
                     X86.ptsToUninit (ab 0 + 16#64) 8)) ?_
              exact alloca_reclaim_u32_u64 ab v (BitVec.ofNat 64 cnt)
            rw [hEnv.sym2]
            have hPostNested := hPostRec st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hBudRec
            dsimp only at hPostNested
            rw [hpIdxEq] at hPostNested
            refine X86.Entails.trans ?_
              (as_b92_wp (oldFlags := oldFlags) (ab0Old := BitVec.ofNat 32 pSc) hEnv hInv3 hVa3 hpPos hpIdxLt hpIdx32 hpIdxTr hsc hpSc23 hScLtP hPgSc
                hHead3 hReqLt hReqFit hpMaskNe hpIdxEq.symm hRing3 hCm3 hMetaVa hCnt2 hCnt32
                hPgStrideGe (by omega) hcFit (hTbl31.trans hTbl1) hLow3
                (Pure.AllocSlotMetaMono.trans hMono1 hMono31) hPostNested hA92)
            sep_perm
          | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
      · cases r0 with
        | int w0 _ => cases w0 <;> (dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim)
        | _ => dsimp only [AllocSlotModeStrongPost]; change (X86.sepConj ⌜False⌝ _) ⊢ _; exact X86.pure_sepConj_elim_left False.elim
  -- `B89`: compare `prod.ule 0x90#64`
  wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
  rw [hUleEq, hPreq64, hProdSh4]
  by_cases hLe144 : cnt * Pure.sizeClassStride sc ≤ 144
  · simp only [hLe144, decide_true, ↓reduceIte]
    -- `B95`: direct `pSc = prod / 16` -> `B91`
    have hpScDirect : pSc = prod / 16 := nested_b95_sizeToClass_eq hMod16 hLe144
    have hZextQ : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (prod / 16))) =
        BitVec.ofNat 64 pSc := by
      rw [hpScDirect]; dsimp only [prod]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc / 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cnt * Pure.sizeClassStride sc / 16 < 2 ^ 32)]
    wp_erased_enter_l2; repeat wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun v _ => ?_
    wp_erased_term
    rw [hZextQ]
    exact hB91 v
  · simp only [hLe144, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- `B90`: 8-bit smear + `debruijn32` + 2 `size_classes` refinements -> `B91`
    have hGt144 : 144 < prod := by omega
    have hSm := nested_b90_smear_eq hMod16 hGt144 hProdLe
    dsimp only at hSm
    obtain ⟨hDbLt, hIdx1Lt, hIdx2Lt, _, hRes64⟩ := hSm
    let q := prod / 16
    let d32 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let a0 : BitVec 32 := (d32 >>> 2) ||| (d32 >>> 1)
    let a1 : BitVec 32 := (a0 >>> 2) ||| a0
    let a2 : BitVec 32 := (a1 >>> 4) ||| a1
    let p2 : BitVec 32 := (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32
    let dbIdx := ((p2 * 0x076be629#32) >>> 27).toNat
    let k := (Pure.debruijn32Bytes.getD dbIdx 0#8).signExtend 32
    let base32 := (k - 1#32) <<< 2
    let idx1 := (base32 + 1#32).signExtend 64
    let u1 := Pure.sizeClassUnits idx1.toNat
    let step1 := if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1 then base32 + 2#32 else base32
    let idx2 := step1.signExtend 64
    let u2 := Pure.sizeClassUnits idx2.toNat
    have hqLt : q + 1 < 65536 := by dsimp only [q, prod]; omega
    have hDbLt' : dbIdx < 32 := hDbLt
    have hIdx1Lt' : idx1.toNat < 48 := hIdx1Lt
    have hIdx2Lt' : idx2.toNat < 48 := hIdx2Lt
    have hQ1 : BitVec.ofNat 64 (prod / 16) + 1#64 = BitVec.ofNat 64 (q + 1) := by
      dsimp only [q]; rw [BitVec.ofNat_add]
    have hD32Eq : BitVec.truncate 32 (BitVec.ofNat 64 (q + 1)) = d32 := by
      apply BitVec.eq_of_toNat_eq
      simp [d32, Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32)]
    have hDbOff : BitVec.zeroExtend 64 ((p2 * 0x076be629#32) >>> 27) =
        BitVec.ofNat 64 dbIdx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dbIdx < 2 ^ 64)]
    have hBase32Eq : BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64) =
        base32 := by
      have hfin : ∀ b : BitVec 8,
          BitVec.truncate 32 ((BitVec.zeroExtend 64 (b.signExtend 32) <<< 2) + 0xfffffffffffffffc#64) =
            (b.signExtend 32 - 1#32) <<< 2 := by decide
      exact hfin (Pure.debruijn32Bytes.getD dbIdx 0#8)
    have hIdx1Addr : (idx1 <<< 1) = BitVec.ofNat 64 (2 * idx1.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 2 * idx1.toNat < 2 ^ 64)]; omega
    have hIdx2Addr : (idx2 <<< 1) = BitVec.ofNat 64 (2 * idx2.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 2 * idx2.toNat < 2 ^ 64)]; omega
    have hAdd1 : BitVec.truncate 32 (BitVec.zeroExtend 64 base32 + 1#64) = base32 + 1#32 := by bv_omega
    have hAdd2 : BitVec.truncate 32 (BitVec.zeroExtend 64 base32 + 2#64) = base32 + 2#32 := by bv_omega
    have hUgt1 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u1)).ult (BitVec.ofNat 64 (q + 1)) =
        decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) := by
      have hu1Lt : u1 < 65536 := by
        have hfin : ∀ s : Fin 48, Pure.sizeClassUnits s.val < 65536 := by decide
        exact hfin ⟨idx1.toNat, hIdx1Lt'⟩
      rw [BitVec.ult_eq_decide, BitVec.zeroExtend_eq_setWidth]
      simp only [GT.gt, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hUlt2 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u2)).ult (BitVec.ofNat 64 (q + 1)) =
        decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2) := by
      have hu2Lt : u2 < 65536 := by
        have hfin : ∀ s : Fin 48, Pure.sizeClassUnits s.val < 65536 := by decide
        exact hfin ⟨idx2.toNat, hIdx2Lt'⟩
      rw [BitVec.ult_eq_decide, BitVec.zeroExtend_eq_setWidth]
      simp only [GT.gt, BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 16), Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    wp_erased_enter_l2; repeat wp_erased_pure
    -- 1. `LD.w8 [debruijn32 + dbIdx]`
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_db pl hDbLt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) .discarded
             [Pure.debruijn32Bytes.getD dbIdx 0#8] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 dbIdx) (dq := .discarded)
      (bs := [Pure.debruijn32Bytes.getD dbIdx 0#8])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [hEnv.sym5, hQ1, hD32Eq]
          have ha0 : (d32 >>> 2) ||| (d32 >>> 1) = a0 := rfl
          have ha1 : a0 ||| (a0 >>> 2) = a1 := BitVec.or_comm _ _
          have ha2 : a1 ||| (a1 >>> 4) = a2 := BitVec.or_comm _ _
          have hp2 : (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32 = p2 := rfl
          rw [ha0, ha1, ha2, hp2, hDbOff])
      (by simp [MemW.bytes]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure
    -- 2. `LD.w16 [size_classes + 2 * idx1]`
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hIdx1Lt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx1.toNat)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 u1)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx1.toNat)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 u1))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [← List.getD_eq_getElem?_getD, hBase32Eq, hAdd1, hIdx1Addr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure
    -- 3. `LD.w16 [size_classes + 2 * idx2]`
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hIdx2Lt)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx2.toNat)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 u2)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
      (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * idx2.toNat)) (dq := .discarded)
      (bs := AsmCore.leBytes16 (BitVec.ofNat 16 u2))
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Val.as64]
          rw [← List.getD_eq_getElem?_getD, hQ1, hBase32Eq, hAdd2, hUgt1]
          have hStepEq : (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) = true
              then base32 + 2#32 else base32) = step1 := by simp [step1]
          rw [hStepEq, hIdx2Addr])
      (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    repeat wp_erased_pure; wp_erased_term
    have hFinal64 :
        BitVec.zeroExtend 64
          ((if (BitVec.zeroExtend 64 (BitVec.ofNat 16 u1)).ult (BitVec.ofNat 64 (q + 1))
            then BitVec.truncate 32 (BitVec.zeroExtend 64
              (BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64)) + 2#64)
            else BitVec.truncate 32 ((BitVec.zeroExtend 64 k <<< 2) + 0xfffffffffffffffc#64)) +
           0#32 +
           BitVec.ofNat W.w32.bits
             (if (BitVec.zeroExtend 64 (BitVec.ofNat 16 u2)).ult (BitVec.ofNat 64 (q + 1)) then 1 else 0)) =
        BitVec.ofNat 64 pSc := by
      rw [hBase32Eq, hAdd2, hUgt1, hUlt2]
      have hS1 : (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1) = true
          then base32 + 2#32 else base32) = step1 := by simp [step1]
      rw [hS1, BitVec.add_zero]
      have hAdc : (step1 + BitVec.ofNat W.w32.bits
            (if decide (BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2) = true then 1 else 0)) =
          (if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2 then step1 + 1#32 else step1) := by
        by_cases h : BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2 <;> simp [h]
      rw [hAdc]; exact hRes64
    rw [hQ1]
    dsimp only [evalAdc]
    rw [hFinal64]
    refine X86.Entails.trans ?_ (hB91 _)
    sep_perm


/-! ## 6. Count Selection & Function Entry (`B20..B24`, `B37..B44`, `B50..B52`, `B0`) -/

/-- `B43 -> (B50 -> (B51 -> B44 | B52 -> B46) | B44 -> (B89 | B45))`: dispatch between the
    nested-group path (`cnt * stride + 16 ≤ 2048`) and root-`mmap` path (`B45`/`B46`). -/
private theorem as_b43_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 cnt : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hCnt1 : 1 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hProd : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hSm : sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31 ∧ (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048))
    (hMed : 9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt)
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hCntBase : (sc ≤ 8 → cnt = Pure.exactAllocSlotCnt sc usage64.toNat) ∧
      (9 ≤ sc → cnt = Pure.allocSlotBaseCnt sc usage64.toNat))
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm1 : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    (AllocSlotROData pl ∗
     X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
     X86.ptsToUninit (ab 0 + 8#64) 8 ∗
     X86.ptsToUninit (ab 0 + 16#64) 8 ∗
     UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
     AllocatorExtraInv phys1 st1 ∗
     X86.ptsToU64 m .full 0#64 ∗
     X86.ptsToU64 (m + 8#64) .full 0#64 ∗
     X86.ptsToUninit (m + 16#64) 16 ∗
     X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 43
        [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
         .int .w64 (BitVec.ofNat 64 req),
         .int .w64 (pl.atomAddr malloc_size_classesAtomId),
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  obtain ⟨hB1, hB2, hB3, hB4⟩ := cnt_branch_props hsc hCnt1 hCnt32 hProd hSm hMed
  have hMedExact : 9 ≤ sc →
      (if cnt = 1 ∧ Pure.sizeClassStride sc + 16 ≤ 2048 then 2 else cnt) =
        Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := fun h9 => by
    rw [← hUsage0]
    refine exactAllocSlotCnt_of_med_base h9 ?_
    have hBase := hCntBase.2 h9
    unfold Pure.allocSlotBaseCnt at hBase
    simpa [show ¬ sc ≤ 8 by omega] using hBase
  -- Helper to unpack `UnlockedHeapInv` for `as_b45_wp` / `as_b46_wp`
  have hUnpack : UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ⊢
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       sepList MetaSlot st1.groups ∗
       sepList (GroupAt x86VmResources vg) st1.groups ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg phys1 slots1) := by
    unfold UnlockedHeapInv
    refine X86.pure_sepConj_elim_left fun _ => by sep_perm
  -- Shared `B44` handler for any `c : Nat` with `2 ≤ c ≤ 32`, `c * stride ≤ 0xfffff`, and `sc ≤ 6 → c * stride + 16 ≤ 2048`
  have hB44 : ∀ (c : Nat), 2 ≤ c → c ≤ 32 → c * Pure.sizeClassStride sc ≤ 0xfffff →
      (sc ≤ 6 → c * Pure.sizeClassStride sc + 16 ≤ 2048) →
      c = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat →
      (AllocSlotROData pl ∗
       X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
       X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       X86.ptsToUninit (ab 0 + 16#64) 8 ∗
       UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
            (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
            (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
            onExit 44
            [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 c), .int .w64 (BitVec.ofNat 64 c),
             .int .w64 m, .int .w64 (BitVec.ofNat 64 req),
             .int .w64 (pl.atomAddr malloc_size_classesAtomId),
             .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
             .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
             .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
    intro c hc2 hc32 hcProd hcSm6 hcEq
    have hMul : BitVec.ofNat 64 (Pure.sizeClassStride sc) * BitVec.ofNat 64 c =
        BitVec.ofNat 64 (c * Pure.sizeClassStride sc) := by
      rw [BitVec.mul_comm, BitVec.ofNat_mul]
    have hAdd16 : BitVec.ofNat 64 (c * Pure.sizeClassStride sc) + 0x10#64 =
        BitVec.ofNat 64 (c * Pure.sizeClassStride sc + 16) := by
      rw [BitVec.ofNat_add]
    have hUle : (BitVec.ofNat 64 (c * Pure.sizeClassStride sc + 16)).ule 0x800#64 =
        decide (c * Pure.sizeClassStride sc + 16 ≤ 2048) := by
      rw [BitVec.ule_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : c * Pure.sizeClassStride sc + 16 < 2 ^ 64)]
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    rw [hMul, hAdd16, hUle]
    by_cases hFit : c * Pure.sizeClassStride sc + 16 ≤ 2048
    · simp only [hFit, decide_true, ↓reduceIte]
      exact as_b89_wp hEnv hRecCall hsc hReqLt hReqFit hc2 hc32 hcEq hFit hInv1 hVa1 hRing1
        hCm1 hMetaVa hNestedFn hTbl1 hLow1 hMono1
    · simp only [hFit, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h7 : 7 ≤ sc := by
        by_cases hLt : 7 ≤ sc
        · exact hLt
        · exfalso; exact hFit (hcSm6 (by omega))
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hUnpack) ?_
      refine X86.Entails.trans ?_
        (as_b45_wp (oldFlags := oldFlags) hEnv hMmap hVmaMax hsc h7 hReqLt hReqFit (by omega) hc32 hcProd
          (fun h1 => by omega) hUsage0 hUsage1 hcEq (by omega)
          hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hBudFn hTbl1 hLow1 hMono1)
      sep_perm
  have hCntSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) = BitVec.ofNat 64 cnt := by
    have hfin : ∀ c : Fin 33, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) =
        BitVec.ofNat 64 c.val := by decide
    exact hfin ⟨cnt, by omega⟩
  have hEq1 : (BitVec.truncate 32 (BitVec.ofNat 64 cnt) == 1#32) = decide (cnt = 1) := by
    have hfin : ∀ c : Fin 33, (BitVec.truncate 32 (BitVec.ofNat 64 c.val) == 1#32) = decide (c.val = 1) := by decide
    exact hfin ⟨cnt, by omega⟩
  wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
  rw [hCntSext, hEq1]
  by_cases hC1 : cnt = 1
  · subst hC1
    simp only [decide_true, ↓reduceIte]
    have h9 : 9 ≤ sc := by
      by_cases h8 : sc ≤ 8
      · exfalso; have := (hSm h8).1; omega
      · omega
    -- `B50`: compare `stride + 16 > 2048`
    have hStrLt : Pure.sizeClassStride sc ≤ 0xfffff := by omega
    have hStr16 : BitVec.ofNat 64 (Pure.sizeClassStride sc) + 0x10#64 =
        BitVec.ofNat 64 (Pure.sizeClassStride sc + 16) := by rw [BitVec.ofNat_add]
    have hUgt : (0x800#64 : BitVec 64).ult (BitVec.ofNat 64 (Pure.sizeClassStride sc + 16)) =
        decide (2048 < Pure.sizeClassStride sc + 16) := by
      rw [BitVec.ult_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc + 16 < 2 ^ 64)]
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    rw [hStr16, hUgt]
    by_cases hGt2048 : 2048 < Pure.sizeClassStride sc + 16
    · simp only [hGt2048, decide_true, ↓reduceIte]
      obtain ⟨h27, hSc27⟩ := hB2 rfl hGt2048
      have hCnt1Eq : 1 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
        simpa [show ¬ Pure.sizeClassStride sc + 16 ≤ 2048 by omega] using hMedExact h9
      -- `B52`: threshold = 4 -> `B46` with `cnt0 = 1`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hUnpack) ?_
      have hB46 := as_b46_wp (cnt0 := 1) (cfg := cfg) (ab := ab) (onExit := onExit)
        (oldFlags := oldFlags) (usage64 := usage64) (thresh64 := 4#64)
        hEnv hMmap hVmaMax hsc (by omega) hReqLt hReqFit
        (by omega) (by omega) hProd (fun _ => ⟨h27, hSc27⟩)
        hUsage0 hUsage1 rfl hCnt1Eq (by simpa using hGt2048)
        hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hBudFn hTbl1 hLow1 hMono1
      simp only [Nat.one_mul] at hB46
      refine X86.Entails.trans ?_ hB46
      sep_perm
    · simp only [hGt2048, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hProd2, hSc23⟩ := hB1 rfl (by omega)
      have hCnt2Eq : 2 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
        simpa [show Pure.sizeClassStride sc + 16 ≤ 2048 by omega] using hMedExact h9
      -- `B51`: bump `cnt` from `1` to `2` -> `B44`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      have hScSm6 : sc ≤ 6 → 2 * Pure.sizeClassStride sc + 16 ≤ 2048 := by
        intro h6; have hfin : ∀ s : Fin 7, 2 * Pure.sizeClassStride s.val + 16 ≤ 2048 := by decide
        exact hfin ⟨sc, by omega⟩
      exact hB44 2 (by omega) (by omega) hProd2 hScSm6 hCnt2Eq
  · simp only [hC1, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hCntEq : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
      by_cases h8 : sc ≤ 8
      · rw [← hUsage0]; exact hCntBase.1 h8
      · simpa [hC1] using hMedExact (by omega)
    exact hB44 cnt (by omega) hCnt32 hProd (fun h6 => (hSm (by omega)).2.2 h6) hCntEq

/-- `B42 <-> B41 -> B43`: halve `cnt` while `cnt * stride > 0xfffff` (`medHalve2_step`). -/
private theorem as_b42_loop_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h9 : 9 ≤ sc) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm1 : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    ∀ (fuel cnt : Nat), cnt ≤ 2 ^ fuel → 1 ≤ cnt → cnt ≤ 32 →
      (sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) →
      Pure.medHalve2Pure (Pure.sizeClassStride sc) fuel cnt = Pure.allocSlotBaseCnt sc usage64.toNat →
      (AllocSlotROData pl ∗
       X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
       X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       X86.ptsToUninit (ab 0 + 16#64) 8 ∗
       UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 42
          [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (pl.atomAddr malloc_size_classesAtomId),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hStrHi : Pure.sizeClassStride sc ≤ 0xfffff := by
    have hfin : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 0xfffff := by decide
    exact hfin ⟨sc, hsc⟩
  intro fuel
  induction fuel with
  | zero =>
    intro cnt hF h1 h32 hMed hHalve2
    have hCntEq1 : cnt = 1 := by omega
    subst hCntEq1
    have hBaseEq : 1 = Pure.allocSlotBaseCnt sc usage64.toNat := by
      simpa [Pure.medHalve2Pure] using hHalve2
    have hSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 1)) = BitVec.ofNat 64 1 := by decide
    have hMul : BitVec.ofNat 64 1 * BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        BitVec.ofNat 64 (1 * Pure.sizeClassStride sc) := by rw [BitVec.ofNat_mul]
    have hUgt : (0xfffff#64 : BitVec 64).ult (BitVec.ofNat 64 (1 * Pure.sizeClassStride sc)) = false := by
      rw [BitVec.ult_eq_decide]
      simp
      omega
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    rw [hSext, hMul, hUgt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact as_b43_wp hEnv hMmap hRecCall hVmaMax hsc hReqLt hReqFit h1 h32 (by omega)
      (fun h8 => by omega) (fun _ h26 hMod => hMed h26 hMod) hUsage0 hUsage1
      ⟨fun h8 => by omega, fun _ => hBaseEq⟩
      hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hNestedFn hBudFn hTbl1 hLow1 hMono1
  | succ fuel' ih =>
    intro cnt hF h1 h32 hMed hHalve2
    rw [medHalve2Pure_unroll h1 hF hStrHi] at hHalve2
    have hSext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) = BitVec.ofNat 64 cnt := by
      have hfin : ∀ c : Fin 33, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) =
          BitVec.ofNat 64 c.val := by decide
      exact hfin ⟨cnt, by omega⟩
    have hMul : BitVec.ofNat 64 cnt * BitVec.ofNat 64 (Pure.sizeClassStride sc) =
        BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc) := by rw [BitVec.ofNat_mul]
    have hProdLt64 : cnt * Pure.sizeClassStride sc < 2 ^ 64 := by
      have : cnt * Pure.sizeClassStride sc ≤ 32 * 0xfffff := Nat.mul_le_mul h32 hStrHi
      omega
    have hUgt : (0xfffff#64 : BitVec 64).ult (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)) =
        decide (0xfffff < cnt * Pure.sizeClassStride sc) := by
      rw [BitVec.ult_eq_decide]; simp [Nat.mod_eq_of_lt hProdLt64]
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    rw [hSext, hMul, hUgt]
    by_cases hGt : 0xfffff < cnt * Pure.sizeClassStride sc
    · simp only [hGt, decide_true, ↓reduceIte]
      simp only [hGt, ↓reduceIte, Nat.add_sub_cancel] at hHalve2
      obtain ⟨h27, _, hHalf1, hHalfLt⟩ := medHalve2_step hsc h1 h32 hGt
      have hAshr : BitVec.zeroExtend 64 (BitVec.sshiftRight (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) 1) =
          BitVec.ofNat 64 (cnt / 2) := by
        have hfin : ∀ c : Fin 33,
            BitVec.zeroExtend 64 (BitVec.sshiftRight (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) 1) =
              BitVec.ofNat 64 (c.val / 2) := by decide
        exact hfin ⟨cnt, by omega⟩
      have hF' : cnt / 2 ≤ 2 ^ fuel' := by
        have hPow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      -- `B41`: `cnt := cnt >>> 1` -> loop back to `B42`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      rw [hAshr]
      exact ih (cnt / 2) hF' hHalf1 (by omega) (fun h26 _ => by omega) hHalve2
    · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hGt, ↓reduceIte] at hHalve2
      exact as_b43_wp hEnv hMmap hRecCall hVmaMax hsc hReqLt hReqFit h1 h32 (by omega)
        (fun h8 => by omega) (fun _ h26 hMod => hMed h26 hMod) hUsage0 hUsage1
        ⟨fun h8 => by omega, fun _ => hHalve2⟩
        hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hNestedFn hBudFn hTbl1 hLow1 hMono1

/-- `B38 -> B39 -> B40 -> B38 | B42`: halve even `cnt` while `usage < 4 * cnt` (`MedHalve1Inv`). -/
private theorem as_b38_loop_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail phys1 slots1 : Nat}
    {st0 st1 : Pure.MallocngState} {m oldFlags usage64 : BitVec 64}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (h9 : 9 ≤ sc) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hUsage0 : usage64 = st0.usageByClass.getD sc 0#64)
    (hUsage1 : st1.usageByClass = st0.usageByClass)
    (hInv1 : Pure.MallocngStateInv st1) (hInit1 : st1.initDone = 1) (hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm1 : CarvedMetaOk st1 m)
    (hMetaVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys1 slots1 st0 st1 m)
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1) :
    ∀ (fuel cnt : Nat), cnt ≤ 2 ^ fuel → MedHalve1Inv sc cnt →
      Pure.medHalve1Pure usage64.toNat fuel cnt =
        Pure.medHalve1Pure usage64.toNat 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat →
      (AllocSlotROData pl ∗
       X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
       X86.ptsToUninit (ab 0 + 8#64) 8 ∗
       X86.ptsToUninit (ab 0 + 16#64) 8 ∗
       UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
       AllocatorExtraInv phys1 st1 ∗
       X86.ptsToU64 m .full 0#64 ∗
       X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗
       X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
          onExit 38
          [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
           .int .w64 (BitVec.ofNat 64 req),
           .int .w64 (pl.atomAddr malloc_size_classesAtomId),
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
           .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
           .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hBaseOfH1 : ∀ cnt,
      cnt = Pure.medHalve1Pure usage64.toNat 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat →
      Pure.medHalve2Pure (Pure.sizeClassStride sc) 5 cnt = Pure.allocSlotBaseCnt sc usage64.toNat := by
    intro cnt hEq
    unfold Pure.allocSlotBaseCnt
    simp only [show ¬ sc ≤ 8 by omega, ↓reduceIte, ← hEq]
  intro fuel
  induction fuel with
  | zero =>
    intro cnt hF hInvC hHalve1
    have hBnd : 1 ≤ cnt ∧ cnt ≤ 32 := by unfold MedHalve1Inv at hInvC; omega
    have hCntEq1 : cnt = 1 := by omega
    subst hCntEq1
    have hEqH1 : 1 = Pure.medHalve1Pure usage64.toNat 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat := by
      simpa [Pure.medHalve1Pure] using hHalve1
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    exact as_b42_loop_wp (cfg := cfg) (ab := ab) (onExit := onExit)
      (oldFlags := oldFlags) (usage64 := usage64)
      hEnv hMmap hRecCall hVmaMax hsc h9 hReqLt hReqFit hUsage0 hUsage1
      hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hNestedFn hBudFn hTbl1 hLow1 hMono1
      5 1 (by decide) hBnd.1 hBnd.2 (fun _ hMod => medHalve1Inv_ge3 hInvC hMod)
      (hBaseOfH1 1 hEqH1)
  | succ fuel' ih =>
    intro cnt hF hInvC hHalve1
    have hBnd : 1 ≤ cnt ∧ cnt ≤ 32 := by unfold MedHalve1Inv at hInvC; omega
    rw [medHalve1Pure_unroll hBnd.1 hF] at hHalve1
    have hOdd : (BitVec.truncate 8 (BitVec.ofNat 64 cnt) &&& 1#8 != 0#8) = decide (cnt % 2 ≠ 0) := by
      have hfin : ∀ c : Fin 33,
          (BitVec.truncate 8 (BitVec.ofNat 64 c.val) &&& 1#8 != 0#8) = decide (c.val % 2 ≠ 0) := by decide
      exact hfin ⟨cnt, by omega⟩
    have hToB42 : cnt = Pure.medHalve1Pure usage64.toNat 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat →
        (AllocSlotROData pl ∗
         X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
         X86.ptsToUninit (ab 0 + 8#64) 8 ∗
         X86.ptsToUninit (ab 0 + 16#64) 8 ∗
         UnlockedHeapInv x86VmResources vg pl phys1 slots1 st1 ∗
         AllocatorExtraInv phys1 st1 ∗
         X86.ptsToU64 m .full 0#64 ∗
         X86.ptsToU64 (m + 8#64) .full 0#64 ∗
         X86.ptsToUninit (m + 16#64) 16 ∗
         X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
            (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
            (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
            onExit 42
            [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 cnt), .int .w64 m,
             .int .w64 (BitVec.ofNat 64 req),
             .int .w64 (pl.atomAddr malloc_size_classesAtomId),
             .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
             .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
             .int .w64 (pl.atomAddr malloc_contextAtomId)] := fun hEqH1 =>
      as_b42_loop_wp (cfg := cfg) (ab := ab) (onExit := onExit)
        (oldFlags := oldFlags) (usage64 := usage64)
        hEnv hMmap hRecCall hVmaMax hsc h9 hReqLt hReqFit hUsage0 hUsage1
        hInv1 hInit1 hVa1 hRing1 hCm1 hMetaVa hNestedFn hBudFn hTbl1 hLow1 hMono1
        5 cnt (by omega) hBnd.1 hBnd.2 (fun _ hMod => medHalve1Inv_ge3 hInvC hMod)
        (hBaseOfH1 cnt hEqH1)
    wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
    rw [hOdd]
    by_cases hOddC : cnt % 2 ≠ 0
    · rw [decide_eq_true hOddC]; simp only [↓reduceIte]
      have hMod1 : cnt % 2 = 1 := by omega
      simp only [hMod1, ↓reduceIte] at hHalve1
      exact hToB42 hHalve1
    · rw [decide_eq_false hOddC]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hEven : cnt % 2 = 0 := by omega
      simp only [hEven, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hHalve1
      -- `B39`: check `usage64 >= 4 * cnt`
      wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
      rw [medHalve1_cmp_ule_eq hBnd.2 usage64]
      by_cases hUle : 4 * cnt ≤ usage64.toNat
      · simp only [hUle, decide_true, ↓reduceIte]
        simp only [show ¬ usage64.toNat < 4 * cnt by omega, ↓reduceIte] at hHalve1
        exact hToB42 hHalve1
      · simp only [hUle, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [show usage64.toNat < 4 * cnt by omega, ↓reduceIte, Nat.add_sub_cancel] at hHalve1
        -- `B40`: `cnt := cnt >>> 1` -> loop back to `B38`
        obtain ⟨hInvHalf, hHalfLt⟩ := medHalve1Inv_step hInvC hEven
        have hAshr : BitVec.zeroExtend 64 (BitVec.sshiftRight (BitVec.truncate 32 (BitVec.ofNat 64 cnt)) 1) =
            BitVec.ofNat 64 (cnt / 2) := by
          have hfin : ∀ c : Fin 33,
              BitVec.zeroExtend 64 (BitVec.sshiftRight (BitVec.truncate 32 (BitVec.ofNat 64 c.val)) 1) =
                BitVec.ofNat 64 (c.val / 2) := by decide
          exact hfin ⟨cnt, by omega⟩
        have hF' : cnt / 2 ≤ 2 ^ fuel' := by
          have hPow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        wp_erased_enter_l2; repeat wp_erased_pure; wp_erased_term
        rw [hAshr]
        exact ih (cnt / 2) hF' hInvHalf hHalve1

/-- `B20 -> B21 -> (B37 -> B38.. | B22 -> B23 -> B24 -> B43)`: spill `req` to `ab 0`, allocate
    fresh `struct meta` via `__malloc_alloc_meta` (`call 3 0`), read `ctx.usage_by_class[sc]`,
    select `cnt` from `med_cnt_tab` (`sc > 8`) or `small_cnt_tab` (`sc ≤ 8`), and dispatch. -/
private theorem as_b20_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {v0 v1 v3 v4 : Val}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hAllocMeta : ∀ physM slotsM stM,
      x86V4Arch.hasCall envCtx 3 ccSysv6 (allocMetaFnSpecForMode vg mode pl physM slotsM stM 128).spec)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hPre0 : AllocSlotModePre vg mode sc req physAvail slotsAvail st0)
    (hInv0 : Pure.MallocngStateInv st0)
    (_hInv1 : Pure.MallocngStateInv st1) (_hVa1 : X86VaBounds st1)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hInitEq : st1.initDone = st0.initDone)
    (hAvCntEq : st1.availMetaCount = st0.availMetaCount)
    (_hFmrEq : st1.freeMetaRing = st0.freeMetaRing)
    (hEmpty1 : AllocSlotEmptyRingRel st0 st1) :
    (AllocSlotROData pl ∗
     midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗
     AllocatorExtraInv physAvail st1) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 20
        [v0, v1, .int .w64 (BitVec.ofNat 64 req), v3, v4,
         .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
         .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.ofNat 64 sc <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc) := by
    have hSh : BitVec.ofNat 64 sc <<< 1 = BitVec.ofNat 64 (2 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64)]; omega
    rw [hSh]
  have hStride64 : BitVec.signExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride sc) := by
    have hfin : ∀ s : Fin 48,
        BitVec.signExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val))) <<< 4) =
        BitVec.ofNat 64 (Pure.sizeClassStride s.val) := by decide
    exact hfin ⟨sc, hsc⟩
  wp_erased_enter_l2; repeat wp_erased_pure
  -- 1. `ST.w64 [ab 0] := req`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (midAllocaRes_allocSlot_to_uninit24 ab)) ?_
  refine X86.Entails.trans (by rw [alloca24_split]; sep_perm :
    _ ⊢ (X86.ptsToUninit (ab 0) 8 ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64)
    (a := ab 0)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some,
    ProofLib.V4.Tactics.val_encodeLE_w64]
  repeat wp_erased_pure
  -- 2. `LD.w16 [size_classes[sc]]`
  refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_sc pl hsc)) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym2, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  change (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
    (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _) ⊢ _
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  repeat wp_erased_pure
  -- 3. `call 3 0`: `__malloc_alloc_meta()`
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (hAllocMeta physAvail slotsAvail st1)
    (F := AllocSlotROData pl ∗
          X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 req)) ∗
          X86.ptsToUninit (ab 0 + 8#64) 8 ∗
          X86.ptsToUninit (ab 0 + 16#64) 8) ?_ ?_
  · refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗ AllocatorExtraInv physAvail st1) ∗
           (AllocSlotROData pl ∗
            X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 req)) ∗
            X86.ptsToUninit (ab 0 + 8#64) 8 ∗
            X86.ptsToUninit (ab 0 + 16#64) 8))) ?_
    change ((UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗ AllocatorExtraInv physAvail st1) ∗ _) ⊢
      (X86.sepConj _ _)
    refine X86.sepConj_mono_left _ ?_
    cases mode with
    | legacy fastMeta =>
      have hMetaPre : (st1.initDone = 1 ∧ (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount)) ∨
          (16384 ≤ physAvail ∧ 10 ≤ slotsAvail) := by
        cases fastMeta with
        | true =>
          simp only [AllocSlotModePre, AllocSlotBudgetPre, ↓reduceIte] at hPre0
          exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        | false =>
          simp only [AllocSlotModePre, AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte] at hPre0
          have hNeedGe : 16384 ≤ Pure.allocSlotPhysNeed sc req := Pure.allocSlotPhysNeed_ge_16384 sc req
          exact Or.inr ⟨by omega, by omega⟩
      exact X86.pure_sepConj_intro_left hMetaPre X86.Entails.rfl
    | openStep fastSmall =>
      have hMetaPre : (st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount) ∨
          (fastSmall = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧
            metaShiftGuardAt vg st1 0) := by
        cases fastSmall with
        | true =>
          have hSup0 : Pure.allocSlotMaxDepth sc + 1 ≤ st0.freeMetaRing.length + st0.availMetaCount :=
            hPre0.2.1
          have hSup1 : 0 < st1.freeMetaRing.length + st1.availMetaCount := by
            have := hEmpty1.1.2.2.2.2.1; omega
          by_cases hFmr : st1.freeMetaRing = []
          · rw [hFmr] at hSup1; exact Or.inl (Or.inr (by simpa using hSup1))
          · exact Or.inl (Or.inl hFmr)
        | false =>
          obtain ⟨hPhys, hSlots, hGuard0⟩ := hPre0
          have hNeedGe : 16384 ≤ Pure.allocSlotPhysNeed sc req := Pure.allocSlotPhysNeed_ge_16384 sc req
          have hSlotsGe : 2 ≤ Pure.allocSlotSlotsNeed sc := by
            have hfin : ∀ s : Fin 48, 2 ≤ Pure.allocSlotSlotsNeed s.val := by decide
            exact hfin ⟨sc, hsc⟩
          have hGuard1 : metaShiftGuardAt vg st1 0 :=
            metaShiftGuardAt_mono hGuard0 (by rw [hEmpty1.1.2.2.2.1]; omega)
          exact Or.inr ⟨rfl, by omega, by omega, hGuard1⟩
      exact X86.pure_sepConj_intro_left hMetaPre X86.Entails.rfl
  · intro retsM
    have hPostElim : ∀ argsM,
        (allocMetaFnSpecForMode vg mode pl physAvail slotsAvail st1 128).spec.post argsM retsM ⊢
          ∃ₛ (m oldFlags : BitVec 64) (st2 : Pure.MallocngState) (phys2 slots2 : Nat),
            ⌜retsM = [.int .w64 m] ∧
              Pure.AllocMetaPostPure st1 st2 m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              (match (motive := AllocSlotMode → Prop) mode with
               | .legacy _ =>
                 (phys2 = physAvail ∧ slots2 = slotsAvail ∧ st1.availMetaCount - 1 ≤ st2.availMetaCount) ∨
                 (st1.freeMetaRing = [] ∧ st1.availMetaCount = 0 ∧
                   physAvail - 16384 ≤ phys2 ∧ slotsAvail - 10 ≤ slots2 ∧ st2.availMetaCount = 100)
               | .openStep fastSmall =>
                 AllocMetaStepOutcome fastSmall st1 st2 physAvail slotsAvail phys2 slots2)⌝ ∗
            X86.ptsToU64 (m + 32#64) .full oldFlags ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2 ∗
            AllocatorExtraInv phys2 st2 := by
      intro _argsM
      cases mode with
      | legacy fastMeta =>
        rcases retsM with _ | ⟨r0, _ | _⟩
        · dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; exact X86.pure_elim False.elim
        · cases r0 with
          | int w0 m =>
            cases w0 with
            | w64 =>
              dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]
              refine X86.sepExists_elim fun st2 => X86.sepExists_elim fun phys2 =>
                X86.sepExists_elim fun slots2 => ?_
              refine X86.pure_sepConj_elim_left fun ⟨hPostM, hmVa, _, hBudM⟩ => ?_
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗ _)) ?_
              rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun oldFlags => ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ m)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldFlags)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ phys2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ slots2)
              refine X86.pure_sepConj_intro_left ⟨rfl, hPostM, hmVa, hBudM⟩ ?_
              sep_perm
            | _ => dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; exact X86.pure_elim False.elim
          | _ => dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; exact X86.pure_elim False.elim
        · cases r0 with
          | int w0 _ => cases w0 <;> (dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; exact X86.pure_elim False.elim)
          | _ => dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; exact X86.pure_elim False.elim
      | openStep fastSmall =>
        rcases retsM with _ | ⟨r0, _ | _⟩
        · dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; exact X86.pure_elim False.elim
        · cases r0 with
          | int w0 m =>
            cases w0 with
            | w64 =>
              dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]
              refine X86.sepExists_elim fun st2 => X86.sepExists_elim fun phys2 =>
                X86.sepExists_elim fun slots2 => ?_
              refine X86.pure_sepConj_elim_left fun ⟨hPostM, hmVa, _, hOutM⟩ => ?_
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ((∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗ _)) ?_
              rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun oldFlags => ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ m)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ oldFlags)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ phys2)
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ slots2)
              refine X86.pure_sepConj_intro_left ⟨rfl, hPostM, hmVa, hOutM⟩ ?_
              sep_perm
            | _ => dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; exact X86.pure_elim False.elim
          | _ => dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; exact X86.pure_elim False.elim
        · cases r0 with
          | int w0 _ => cases w0 <;> (dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; exact X86.pure_elim False.elim)
          | _ => dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; exact X86.pure_elim False.elim
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hPostElim _)) ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun m => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun oldFlags => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun st2 => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun phys2 => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun slots2 => ?_
    rw [X86.sepConj_assoc]
    refine X86.pure_sepConj_elim_left fun ⟨hRetsEq, hPostM, hmVa, hStepM⟩ => ?_
    subst hRetsEq
    repeat wp_erased_pure; wp_erased_term
    refine ?_
    · obtain ⟨hCm2, hInit2⟩ := carvedMetaOk_of_allocMeta hPostM
      have hmNz : m ≠ 0#64 := hCm2.1
      have hmEqFalse : (m &&& m == 0#64) = false := by rw [BitVec.and_self]; exact beq_false_of_ne hmNz
      dsimp only [W.bits]
      rw [hmEqFalse, show (4#32 : BitVec 32).toNat % 32 = 4 from rfl, hStride64]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hInv2 : Pure.MallocngStateInv st2 := hPostM.1
      have hRing2 : st2.activeRings[sc]? = some [] := by rw [hPostM.2.2.2.1]; exact hRing1
      have hTbl2 : st2.allocTable = st0.allocTable := by
        have hG : st2.groups = st1.groups := hPostM.2.2.1
        have hN : st2.nextAllocId = st1.nextAllocId := hPostM.2.2.2.2.2.2.2.2.2.2.1
        have hT : st2.allocTable = st1.allocTable := by
          funext aid; unfold Pure.MallocngState.allocTable; rw [hG, hN]
        exact hT.trans hTbl1
      have hLow2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        rw [hPostM.2.2.2.1]; exact hLow1 k hk
      have hMono2 : Pure.AllocSlotMetaMono st0 st2 :=
        Pure.AllocSlotMetaMono.trans hMono1 hPostM.metaMono
      have hUsage20 : st2.usageByClass = st0.usageByClass := hPostM.2.2.2.2.1.trans hEmpty1.2.1
      have hBudFn : RootMmapBudFn mode sc req physAvail slotsAvail phys2 slots2 st0 st2 m :=
        rootMmap_budFn_of_mode hsc hReqFit hInv0 hInv2 hEmpty1 hRing2 hPostM hPre0
          (by cases mode <;> exact hStepM)
      have hNestedFn : NestedModeStepFn vg mode sc req physAvail slotsAvail phys2 slots2 st0 st2 m := by
        intro cnt hCnt2 hCntEq hFit
        obtain ⟨mode', hFam, hPreR, hPostR⟩ :=
          nested_rec_mode_step hsc hReqFit hInv0 hInv2 hEmpty1 hInitEq hAvCntEq hRing2 hPostM
            hCnt2 hCntEq hFit rfl hPre0 (by
              cases mode with
              | legacy _ =>
                rcases hStepM with ⟨hp, hs, hav⟩ | ⟨hf, ha, hp, hs, h100⟩
                · exact Or.inl ⟨hp, hs, fun _ => hInit2, hav⟩
                · exact Or.inr ⟨Or.inr ⟨ha, hf⟩, hp, hs, hInit2, h100⟩
              | openStep _ => exact hStepM)
        exact ⟨mode', by cases mode <;> cases mode' <;> simp_all [AllocSlotMode.sameFamily], hPreR, hPostR⟩
      -- Extract `hVa2` and `usage_by_class[sc]` from `UnlockedHeapInv ... st2`
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2 ∗ _)) ?_
      have hExtractVa : UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2 ⊢
          (⌜X86VaBounds st2⌝ ∗ UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2) := by
        unfold UnlockedHeapInv
        refine X86.pure_sepConj_elim_left fun ⟨hI, hV⟩ => ?_
        exact X86.pure_sepConj_intro_left hV (X86.pure_sepConj_intro_left ⟨hI, hV⟩ X86.Entails.rfl)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hExtractVa) ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hVa2 => ?_
      -- `B21`: load `ctx.usage_by_class[sc]` and reload `req` from `ab 0`, branch `sc > 8` vs `sc ≤ 8`
      let usage64 := st2.usageByClass.getD sc 0#64
      have hUsage0 : usage64 = st0.usageByClass.getD sc 0#64 := by dsimp only [usage64]; rw [hUsage20]
      obtain ⟨Fu, hUOld, _⟩ := allocCtx_focus_usage (pl.atomAddr malloc_contextAtomId) st2 hInv2 hsc
      have hUsageAddr : pl.atomAddr malloc_contextAtomId +
          (BitVec.ofNat 64 sc <<< 3) + 0x1d0#64 =
          pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc) := by
        have hSh : BitVec.ofNat 64 sc <<< 3 = BitVec.ofNat 64 (8 * sc) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * sc < 2 ^ 64)]; omega
        rw [hSh]; bv_omega
      have hUnlockedFocusUsage : UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 usage64) ∗
           (⌜Pure.MallocngStateInv st2 ∧ X86VaBounds st2⌝ ∗
            Fu ∗
            sepList MetaSlot st2.groups ∗
            sepList (GroupAt x86VmResources vg) st2.groups ∗
            sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
            FreeMetaRingSep st2.freeMetaRing ∗
            X86.brkOwn st2.brkStart st2.brkCur ∗
            SlabPool x86VmResources vg phys2 slots2)) := by
        unfold UnlockedHeapInv; rw [hUOld]; sep_perm
      have hSgt8 : (8#32 : BitVec 32).slt (BitVec.truncate 32 (BitVec.ofNat 64 sc)) = decide (8 < sc) := by
        have hfin : ∀ s : Fin 48, (8#32 : BitVec 32).slt (BitVec.truncate 32 (BitVec.ofNat 64 s.val)) = decide (8 < s.val) := by
          decide
        exact hfin ⟨sc, hsc⟩
      wp_erased_enter_l2; repeat wp_erased_pure
      -- Load `ctx.usage_by_class[sc]`
      refine X86.Entails.trans (by rw [hUnlockedFocusUsage]; sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
               (AsmCore.leBytes64 usage64) ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
        (a := pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
        (bs := AsmCore.leBytes64 usage64)
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, hUsageAddr])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
      -- Repack `UnlockedHeapInv`
      refine X86.Entails.trans (by
        change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 usage64) ∗ _) ⊢ _
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 464#64 + BitVec.ofNat 64 (8 * sc)) .full
                  (AsmCore.leBytes64 usage64) ∗
                (⌜Pure.MallocngStateInv st2 ∧ X86VaBounds st2⌝ ∗
                 Fu ∗
                 sepList MetaSlot st2.groups ∗
                 sepList (GroupAt x86VmResources vg) st2.groups ∗
                 sepList (MetaAreaAt x86VmResources vg st2.secret) st2.metaAreas ∗
                 FreeMetaRingSep st2.freeMetaRing ∗
                 X86.brkOwn st2.brkStart st2.brkCur ∗
                 SlabPool x86VmResources vg phys2 slots2)) ∗ _)) ?_
        rw [← hUnlockedFocusUsage]; sep_perm :
        _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 req)) ∗ _)) ?_
      repeat wp_erased_pure
      -- Reload `req` from `ab 0`
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
        (a := ab 0) (dq := .full) (bs := AsmCore.leBytes64 (BitVec.ofNat 64 req))
        (by simp [envGet, List.getD, Option.getD_some, Val.as64])
        (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
      repeat wp_erased_pure; wp_erased_term
      rw [hSgt8]
      by_cases hGt8 : 8 < sc
      · -- `9 ≤ sc`: `B37 -> B38`
        simp only [hGt8, decide_true, ↓reduceIte]
        have hMod4 : sc % 4 < 4 := Nat.mod_lt sc (by decide)
        have hIdxMod4 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) &&& 3#32) =
            BitVec.ofNat 64 (sc % 4) := by
          have hfin : ∀ s : Fin 48,
              BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) &&& 3#32) =
                BitVec.ofNat 64 (s.val % 4) := by decide
          exact hfin ⟨sc, hsc⟩
        let cInit := (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
        have hCInitLe32 : cInit ≤ 2 ^ 5 := by
          have hfin : ∀ r : Fin 4, (Pure.medCntTabBytes.getD r.val 0#8).toNat ≤ 32 := by decide
          exact hfin ⟨sc % 4, hMod4⟩
        have hCInit64 : BitVec.zeroExtend 64 (Pure.medCntTabBytes.getD (sc % 4) 0#8) =
            BitVec.ofNat 64 cInit := by
          apply BitVec.eq_of_toNat_eq
          simp [cInit, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 8 < 2 ^ 64))]
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_med pl hMod4)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) .discarded
                 [Pure.medCntTabBytes.getD (sc % 4) 0#8] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := pl.atomAddr med_cnt_tabAtomId + BitVec.ofNat 64 (sc % 4)) (dq := .discarded)
          (bs := [Pure.medCntTabBytes.getD (sc % 4) 0#8])
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, Val.as64]; rw [hEnv.sym6, hIdxMod4])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
        repeat wp_erased_pure; wp_erased_term
        rw [hCInit64, hEnv.sym2]
        refine X86.Entails.trans ?_
          (as_b38_loop_wp (oldFlags := oldFlags) hEnv hMmap hRecCall hVmaMax hsc (by omega) hReqLt hReqFit
            hUsage0 hUsage20 hInv2 hInit2 hVa2 hRing2 hCm2 hmVa hNestedFn hBudFn hTbl2 hLow2 hMono2
            5 cInit hCInitLe32 (medHalve1Inv_init sc) rfl)
        unfold X86.ptsToU64; sep_perm
      · -- `sc ≤ 8`: `B22 -> (B43 | B23 -> (B43 | B24 -> B43))`
        simp only [hGt8, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hScLe8 : sc ≤ 8 := by omega
        have hIdx0 : 3 * sc < 27 := by omega
        have hIdx1 : 3 * sc + 1 < 27 := by omega
        have hIdx2 : 3 * sc + 2 < 27 := by omega
        have hSmallLt64 : ∀ i : Fin 27, (Pure.smallCntTabBytes.getD i.val 0#8).toNat < 64 := by decide
        have hAddr0 : pl.atomAddr small_cnt_tabAtomId +
            (BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc <<< 1)) =
            pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc) := by
          have hSh : BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc <<< 1) =
              BitVec.ofNat 64 (3 * sc) := by
            have hfin : ∀ s : Fin 9,
                BitVec.ofNat 64 s.val + (BitVec.ofNat 64 s.val <<< 1) = BitVec.ofNat 64 (3 * s.val) := by decide
            exact hfin ⟨sc, by omega⟩
          rw [hSh]
        have hCall43 : ∀ j : Nat, j < 3 →
            let c := (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
            c = Pure.exactAllocSlotCnt sc usage64.toNat →
            (AllocSlotROData pl ∗
             X86.ptsToU64 (ab 0) .full (BitVec.ofNat 64 req) ∗
             X86.ptsToUninit (ab 0 + 8#64) 8 ∗
             X86.ptsToUninit (ab 0 + 16#64) 8 ∗
             UnlockedHeapInv x86VmResources vg pl phys2 slots2 st2 ∗
             AllocatorExtraInv phys2 st2 ∗
             X86.ptsToU64 m .full 0#64 ∗
             X86.ptsToU64 (m + 8#64) .full 0#64 ∗
             X86.ptsToUninit (m + 16#64) 16 ∗
             X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
              wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
                (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
                (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
                onExit 43
                [.int .w64 usage64, .int .w64 (BitVec.ofNat 64 c), .int .w64 m,
                 .int .w64 (BitVec.ofNat 64 req),
                 .int .w64 (pl.atomAddr malloc_size_classesAtomId),
                 .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 sc),
                 .int .w64 (BitVec.ofNat 64 (Pure.sizeClassStride sc)),
                 .int .w64 (pl.atomAddr malloc_contextAtomId)] := by
          intro j hj c hcEq
          obtain ⟨hc4, hc31, hcProd, hcSm6⟩ := smallCntTab_bounds hScLe8 hj
          exact as_b43_wp hEnv hMmap hRecCall hVmaMax hsc hReqLt hReqFit (by omega) (by omega)
            hcProd (fun _ => ⟨hc4, hc31, hcSm6⟩) (fun h9 => by omega)
            hUsage0 hUsage20 ⟨fun _ => hcEq, fun h9 => by omega⟩
            hInv2 hInit2 hVa2 hRing2 hCm2 hmVa hNestedFn hBudFn hTbl2 hLow2 hMono2
        have hZextB : ∀ b : BitVec 8, BitVec.zeroExtend 64 b = BitVec.ofNat 64 b.toNat := fun b => by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]
        -- `B22`: load `small_cnt_tab[3 * sc]`
        wp_erased_enter_l2; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_small pl hIdx0)) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) .discarded
                 [Pure.smallCntTabBytes.getD (3 * sc) 0#8] ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
          (a := pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc)) (dq := .discarded)
          (bs := [Pure.smallCntTabBytes.getD (3 * sc) 0#8])
          (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym4, hAddr0])
          (by simp [MemW.bytes]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
        refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
        repeat wp_erased_pure; wp_erased_term
        rw [hEnv.sym2, hEnv.sym4, hAddr0, hZextB, smallCnt_cmp_ule_eq (hSmallLt64 ⟨3 * sc, hIdx0⟩) usage64]
        by_cases hB0 : 4 * (Pure.smallCntTabBytes.getD (3 * sc) 0#8).toNat ≤ usage64.toNat
        · simp only [hB0, decide_true, ↓reduceIte]
          have hc0Eq : (Pure.smallCntTabBytes.getD (3 * sc + 0) 0#8).toNat =
              Pure.exactAllocSlotCnt sc usage64.toNat := by
            unfold Pure.exactAllocSlotCnt Pure.exactSmallCntIdx
            simp only [hScLe8, ↓reduceIte, hB0, Nat.add_zero]
          refine X86.Entails.trans ?_ (hCall43 0 (by decide) hc0Eq)
          unfold X86.ptsToU64; sep_perm
        · simp only [hB0, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- `B23`: load `small_cnt_tab[3 * sc + 1]`
          have hAddr1 : pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc) + 1#64 =
              pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          wp_erased_enter_l2; repeat wp_erased_pure
          refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_small pl hIdx1)) ?_
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) .discarded
                   [Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8] ∗ _)) ?_
          refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
            (a := pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 1)) (dq := .discarded)
            (bs := [Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8])
            (by simp [envGet, List.getD, Option.getD_some, Val.as64, hAddr1])
            (by simp [MemW.bytes]) ?_
          simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
          refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
          repeat wp_erased_pure; wp_erased_term
          rw [hZextB, smallCnt_cmp_ule_eq (hSmallLt64 ⟨3 * sc + 1, hIdx1⟩) usage64]
          by_cases hB1 : 4 * (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat ≤ usage64.toNat
          · simp only [hB1, decide_true, ↓reduceIte]
            have hc1Eq : (Pure.smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat =
                Pure.exactAllocSlotCnt sc usage64.toNat := by
              unfold Pure.exactAllocSlotCnt Pure.exactSmallCntIdx
              simp only [hScLe8, ↓reduceIte, hB0, hB1]
            refine X86.Entails.trans ?_ (hCall43 1 (by decide) hc1Eq)
            unfold X86.ptsToU64; sep_perm
          · simp only [hB1, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- `B24`: load `small_cnt_tab[3 * sc + 2]` -> `B43`
            have hAddr2 : pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc) + 2#64 =
                pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            wp_erased_enter_l2; repeat wp_erased_pure
            refine X86.Entails.trans (by sep_perm : _ ⊢ (AllocSlotROData pl ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ (rodata_dup_small pl hIdx2)) ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsTo (pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)) .discarded
                     [Pure.smallCntTabBytes.getD (3 * sc + 2) 0#8] ∗ _)) ?_
            refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
              (a := pl.atomAddr small_cnt_tabAtomId + BitVec.ofNat 64 (3 * sc + 2)) (dq := .discarded)
              (bs := [Pure.smallCntTabBytes.getD (3 * sc + 2) 0#8])
              (by simp [envGet, List.getD, Option.getD_some, Val.as64, hAddr2])
              (by simp [MemW.bytes]) ?_
            simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            repeat wp_erased_pure; wp_erased_term
            rw [hZextB]
            have hc2Eq : (Pure.smallCntTabBytes.getD (3 * sc + 2) 0#8).toNat =
                Pure.exactAllocSlotCnt sc usage64.toNat := by
              unfold Pure.exactAllocSlotCnt Pure.exactSmallCntIdx
              simp only [hScLe8, ↓reduceIte, hB0, hB1]
            refine X86.Entails.trans ?_ (hCall43 2 (by decide) hc2Eq)
            unfold X86.ptsToU64; sep_perm

/-- `B0 -> (B20 | B1)`: load `ctx.active[sc]` and branch to `B20` (empty ring) or `B1` (`try_avail`). -/
private theorem as_b0_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail : Nat}
    {st0 : Pure.MallocngState} {aSc : BitVec 64} {a2 a3 a4 a5 : Val}
    (hEnv : AllocSlotSymEnv pl envCtx)
    (hAllocMeta : ∀ physM slotsM stM,
      x86V4Arch.hasCall envCtx 3 ccSysv6 (allocMetaFnSpecForMode vg mode pl physM slotsM stM 128).spec)
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec)
    (hRecCall : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
      AllocSlotMode.sameFamily mode mode' →
      pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
      Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
      AllocSlotModePre vg mode' pSc preq physR slotsR stR →
      x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
        { cc := ccSysv6Ret2
          pre := fun args =>
            |==> (match args with
              | .int .w64 aSc :: .int .w64 aReq :: _ =>
                ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                AllocatorExtraInv physR stR
              | _ => ⌜False⌝)
          post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (haScTr : aSc.truncate 32 = BitVec.ofNat 32 sc)
    (hsc : sc < 48) (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hPre0 : AllocSlotModePre vg mode sc req physAvail slotsAvail st0) :
    (AllocSlotROData pl ∗
     midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
     UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
     AllocatorExtraInv physAvail st0) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg allocSlotFn ab
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        (AllocSlotRetPost vg pl ab mode sc req physAvail slotsAvail st0)
        onExit 0
        [.int .w64 aSc, .int .w64 (BitVec.ofNat 64 req), a2, a3, a4, a5] := by
  have hExtractInv : UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ⊢
      (⌜Pure.MallocngStateInv st0 ∧ X86VaBounds st0⌝ ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0) := by
    unfold UnlockedHeapInv
    refine X86.pure_sepConj_elim_left fun h => ?_
    exact X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hExtractInv) ?_
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun ⟨hInv0, hVa0⟩ => ?_
  have hScSext : BitVec.signExtend 64 (aSc.truncate 32) = BitVec.ofNat 64 sc := by
    rw [haScTr]
    have hfin : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.ofNat 32 s.val) = BitVec.ofNat 64 s.val := by decide
    exact hfin ⟨sc, hsc⟩
  have hScAdd10 : BitVec.ofNat 64 sc + 0xa#64 = BitVec.ofNat 64 (sc + 10) := by
    rw [BitVec.ofNat_add]
  have hActAddr10 : pl.atomAddr malloc_contextAtomId +
      (BitVec.ofNat 64 (sc + 10) <<< 3) =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    have hSh : BitVec.ofNat 64 (sc + 10) <<< 3 =
        BitVec.ofNat 64 (80 + 8 * sc) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : sc + 10 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 80 + 8 * sc < 2 ^ 64)]; omega
    rw [hSh, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨Fact, hActOld, _⟩ := u64ArrayAt_focus_update
    (pl.atomAddr malloc_contextAtomId + 80#64)
    ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st0))
    (by simp [Pure.NUM_SIZE_CLASSES]; exact hsc)
  have hGetAct : ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st0))[sc]'(by
      simp [Pure.NUM_SIZE_CLASSES]; exact hsc) = activeRingHead st0 sc := by
    simp [List.getElem_map, List.getElem_range]
  rw [hGetAct] at hActOld
  have hUnlockedAct : ∃ Fu : X86.SepProp,
      UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
            (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ Fu) := by
    unfold UnlockedHeapInv AllocCtx
    have h80 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE =
        pl.atomAddr malloc_contextAtomId + 80#64 := rfl
    rw [h80, hActOld]; unfold X86.ptsToU64; exact ⟨_, by sep_perm⟩
  obtain ⟨Fu, hUActOpen⟩ := hUnlockedAct
  wp_erased_enter_l2; repeat wp_erased_pure
  refine X86.Entails.trans (by rw [hUActOpen]; sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
           (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
    (bs := AsmCore.leBytes64 (activeRingHead st0 sc))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hEnv.sym1, hScSext, hScAdd10, hActAddr10])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  -- Repack `UnlockedHeapInv`
  refine X86.Entails.trans (by
    change (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
        (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
              (AsmCore.leBytes64 (activeRingHead st0 sc)) ∗ Fu) ∗ _)) ?_
    rw [← hUActOpen]; sep_perm :
    _ ⊢ (AllocSlotROData pl ∗
         midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
         UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
         AllocatorExtraInv physAvail st0)) ?_
  repeat wp_erased_pure; wp_erased_term
  rw [hScSext, hScAdd10, hEnv.sym1]
  by_cases hHead0 : activeRingHead st0 sc = 0#64
  · rw [hHead0]; simp only [beq_self_eq_true, ↓reduceIte]
    have hRing0 : st0.activeRings[sc]? = some [] := (activeRingHead_eq_zero_iff hInv0 hsc).mp hHead0
    exact as_b20_wp hEnv hAllocMeta hMmap hRecCall hVmaMax hsc hReqLt hReqFit hPre0
      hInv0 hInv0 hVa0 hRing0 rfl (fun _ _ => rfl) (Pure.AllocSlotMetaMono.refl st0) rfl rfl rfl
      (AllocSlotEmptyRingRel_refl st0)
  · have hEqF : (activeRingHead st0 sc == 0#64) = false := beq_false_of_ne hHead0
    simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
    exact as_b1_wp hEnv hsc hReqFit hInv0 hVa0 hHead0 (X86.bupd_intro _)
      (fun st1 _ _ _ _ hI1 hV1 hR1 hT1 hL1 hM1 hIn1 hAv1 hFmr1 hEmpty1 =>
        as_b20_wp hEnv hAllocMeta hMmap hRecCall hVmaMax hsc hReqLt hReqFit hPre0
          hInv0 hI1 hV1 hR1 hT1 hL1 hM1 hIn1 hAv1 hFmr1 hEmpty1)


/-! ## 7. Strong Induction & Public Exports (`alloc_slot_open_fnSpecAt`, `alloc_slot_open_step_fnSpecAt`) -/

private theorem allocMetaFnSpecForMode_eq_of_sameFamily {vg : VaGranularity}
    {m0 m1 : AllocSlotMode} (hFam : AllocSlotMode.sameFamily m0 m1)
    (pl : LinkPlacement) (physM slotsM : Nat) (stM : Pure.MallocngState) (sn : Nat) :
    allocMetaFnSpecForMode vg m1 pl physM slotsM stM sn =
      allocMetaFnSpecForMode vg m0 pl physM slotsM stM sn := by
  cases m0 with
  | legacy _ =>
    cases m1 with
    | legacy _ => rfl
    | openStep _ => exact False.elim hFam
  | openStep _ =>
    cases m1 with
    | legacy _ => exact False.elim hFam
    | openStep _ =>
      dsimp only [AllocSlotMode.sameFamily] at hFam
      subst hFam; rfl

private theorem allocSlotMode_sameFamily_trans {m0 m1 m2 : AllocSlotMode}
    (h01 : AllocSlotMode.sameFamily m0 m1) (h12 : AllocSlotMode.sameFamily m1 m2) :
    AllocSlotMode.sameFamily m0 m2 := by
  cases m0 <;> cases m1 <;> cases m2 <;> simp_all [AllocSlotMode.sameFamily]

private theorem alloc_slot_strong_ind {runCfg : X86.RunCfg}
    {vg : VaGranularity} {mode0 : AllocSlotMode} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hRO : ctx ⊢ AllocSlotROData pl)
    (hAllocMeta : ∀ physM slotsM stM,
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        { allocMetaFnSpecForMode vg mode0 pl physM slotsM stM 128 with tls := tls })
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        { mmapAnonRwZeroVmaFnSpecAt vg len with tls := tls })
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hSmallDef : pl.isUndefWeakTarget (.atom small_cnt_tabAtomId 0) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom debruijn32_3108AtomId 0) = false)
    (hMedDef : pl.isUndefWeakTarget (.atom med_cnt_tabAtomId 0) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hSelfDef : pl.isUndefWeakTarget (.atom alloc_slotAtomId 0) = false) :
    ∀ (fuel : Nat) (mode : AllocSlotMode) (sc req physAvail slotsAvail sn : Nat)
      (st0 : Pure.MallocngState),
      AllocSlotMode.sameFamily mode0 mode →
      sc < 48 → req < Pure.MMAP_THRESHOLD → req + 4 ≤ Pure.sizeClassStride sc →
      Pure.allocSlotMaxDepth sc + 1 ≤ fuel →
      allocSlotStackNeed 80 128 sc ≤ sn →
      AllocSlotModePre vg mode sc req physAvail slotsAvail st0 →
      FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
        { cc := sysv6Ret2Cc
          stackNeed := sn
          tls := tls
          spec :=
            { cc := ccSysv6Ret2
              pre := fun args =>
                match args with
                | [a0, a1, _, _, _, _] =>
                  match a0, a1 with
                  | .int .w64 aSc, .int .w64 aReq =>
                    ⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req⌝ ∗
                    UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
                    AllocatorExtraInv physAvail st0
                  | _, _ => ⌜False⌝
                | _ => ⌜False⌝
              post := fun _ rets =>
                AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0 rets } } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hF; omega
  | succ fuel' ih =>
    intro mode sc req physAvail slotsAvail sn st0 hFam0 hsc hReqLt hReqFit hFuel hSn hPre0
    have hLeafSn : 80 + 128 ≤ sn := Nat.le_trans (allocSlotStackNeed_leaf 80 128 sc) hSn
    have hSnGe80 : 80 ≤ sn := by omega
    let certS : X86AtomCert := { alloc_slotCert with stackNeed := sn }
    have hHdrS : checkX86AtomCertHeader certS .erased = true :=
      checkX86AtomCertHeader_mono_stackNeed alloc_slotCert_header_ok
        (by rw [allocSlotCert_stackNeed]; exact hSnGe80)
    have hS0 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_0
    have hS1 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_1
    have hS2 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_2
    have hS3 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_3
    have hS4 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_4
    have hS5 := checkX86AtomCertShard_mono_stackNeed (s := sn) alloc_slotCert_shard_5
    have hBlocksS : ProofLib.V4.L1.L0L1BlocksOk (x86AtomCheckData certS .erased) certS.machCfg certS.l1Fn :=
      l0L1BlocksOk_of_6shards (cert := certS) (n0 := 27) (n1 := 17) (n2 := 33) (n3 := 13) (n4 := 12) (n5 := 16)
        allocSlotCert_mach_len allocSlotCert_l1_len hS0 hS1 hS2 hS3 hS4 hS5
    let envCtx : ProofLib.X86.V4.X86EnvCtx :=
      { symAddr := fun s =>
          if s = 1 then pl.atomAddr malloc_contextAtomId
          else if s = 2 then pl.atomAddr malloc_size_classesAtomId
          else if s = 3 then pl.symAddr "__malloc_alloc_meta"
          else if s = 4 then pl.atomAddr small_cnt_tabAtomId
          else if s = 5 then pl.atomAddr debruijn32_3108AtomId
          else if s = 6 then pl.atomAddr med_cnt_tabAtomId
          else if s = 7 then pl.atomAddr malloc_contextAtomId + 912#64
          else if s = 8 then pl.atomAddr malloc_contextAtomId + 848#64
          else if s = 9 then pl.symAddr "__mmap"
          else if s = 10 then pl.atomAddr malloc_contextAtomId + 12#64
          else if s = 11 then pl.atomAddr alloc_slotAtomId
          else if s = 12 then pl.atomAddr malloc_contextAtomId + 16#64
          else 0#64
        calls := fun s ccId sp =>
          (s = 3 ∧ ccId = ccSysv6 ∧
            ∃ physM slotsM stM, sp = (allocMetaFnSpecForMode vg mode pl physM slotsM stM 128).spec) ∨
          (s = 9 ∧ ccId = ccSysv6 ∧
            ∃ len, 0 < len ∧ len ≤ vg.maxVmaBytes ∧ sp = (mmapAnonRwZeroVmaFnSpecAt vg len).spec) ∨
          (s = 11 ∧ ccId = ccSysv6Ret2 ∧
            ∃ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
              AllocSlotMode.sameFamily mode mode' ∧
              pSc < 48 ∧ preq < Pure.MMAP_THRESHOLD ∧ preq + 4 ≤ Pure.sizeClassStride pSc ∧
              Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc ∧
              AllocSlotModePre vg mode' pSc preq physR slotsR stR ∧
              sp = { cc := ccSysv6Ret2
                     pre := fun args =>
                       |==> (match args with
                         | .int .w64 aSc :: .int .w64 aReq :: _ =>
                           ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                           UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                           AllocatorExtraInv physR stR
                         | _ => ⌜False⌝)
                     post := fun _ rets =>
                       AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets })
        callsInd := fun _ _ _ => False }
    let calleeStack : SymId → Nat := fun _ => sn - 80
    have hEnvOk : X86AtomEnvExtOk runCfg .erased tls ctx pl envCtx calleeStack certS :=
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          obtain ⟨_, _, hOff0, hCases⟩ := allocSlotCert_callees_mem c hc
          rcases hCases with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
          · rw [h1, h3, hOff0]; exact ⟨hAllocMetaDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]⟩
          · rw [h1, h3, hOff0]; exact ⟨hMmapDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]⟩
          · rw [h1, h3, hOff0]; exact ⟨hSelfDef, by simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]⟩
        calleeSound := fun c _hc cc' sp hLk hCall => by
          rcases hCall with ⟨hs, hcc, physM, slotsM, stM, rfl⟩ |
              ⟨hs, hcc, len, hPos, hLe, rfl⟩ |
              ⟨hs, hcc, mode', pSc, preq, physR, slotsR, stR, hFamRec, hpSc48, hPreqLt, hPreqFit, hDepLt, hPreR, rfl⟩
          · have hCcEq : cc' = sysv6Cc := by
              rw [hcc] at hLk
              have hL : x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl
              rw [hL] at hLk; exact Option.some.inj hLk.symm
            subst hCcEq; rw [hs]; dsimp only [envCtx, calleeStack]
            intro rb retAddr cap hsp hdf hcap
            dsimp only [calleeStack] at hcap
            have hAmEq := allocMetaFnSpecForMode_eq_of_sameFamily (vg := vg) hFam0 pl physM slotsM stM 128
            rw [hAmEq]
            cases mode0 with
            | legacy _ =>
              exact hAllocMeta physM slotsM stM rb retAddr cap hsp hdf (by
                dsimp only [allocMetaFnSpecForMode, allocMetaExactFnSpec]; omega)
            | openStep _ =>
              exact hAllocMeta physM slotsM stM rb retAddr cap hsp hdf (by
                dsimp only [allocMetaFnSpecForMode, allocMetaOpenStepFnSpec]; omega)
          · have hCcEq : cc' = sysv6Cc := by
              rw [hcc] at hLk
              have hL : x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl
              rw [hL] at hLk; exact Option.some.inj hLk.symm
            subst hCcEq; rw [hs]; dsimp only [envCtx, calleeStack]
            intro rb retAddr cap hsp hdf hcap
            dsimp only [calleeStack] at hcap
            exact hMmap len hPos hLe rb retAddr cap hsp hdf (by
              dsimp only [mmapAnonRwZeroVmaFnSpecAt]; omega)
          · have hCcEq : cc' = sysv6Ret2Cc := by
              rw [hcc] at hLk
              have hL : x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl
              rw [hL] at hLk; exact Option.some.inj hLk.symm
            subst hCcEq; rw [hs]; dsimp only [envCtx, calleeStack]
            have hFuel1 : Pure.allocSlotMaxDepth pSc + 1 ≤ fuel' := by omega
            have hSn1 : allocSlotStackNeed 80 128 pSc ≤ sn - 80 := by
              have hStep := allocSlotStackNeed_step (frameStride := 80) (leafMax := 128) hDepLt
              omega
            have hRec := ih mode' pSc preq physR slotsR (sn - 80) stR
              (allocSlotMode_sameFamily_trans hFam0 hFamRec) hpSc48 hPreqLt hPreqFit
              hFuel1 hSn1 hPreR
            have hW : FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
                { cc := sysv6Ret2Cc, stackNeed := sn - 80, tls := tls
                  spec :=
                    { cc := ccSysv6Ret2
                      pre := fun args =>
                        match args with
                        | .int .w64 aSc :: .int .w64 aReq :: _ =>
                          ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                          UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                          AllocatorExtraInv physR stR
                        | _ => ⌜False⌝
                      post := fun _ rets =>
                        AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets } } := by
              intro rb retAddr cap hsp hdf hcap
              refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) (hRec rb retAddr cap hsp hdf hcap)
              refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
              simp [readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
              exact X86.Entails.rfl
            exact FnSpecAt.bupd_pre hW
        calleeGotSlots := fun c hc hGot => by
          obtain ⟨hF, _, _, _⟩ := allocSlotCert_callees_mem c hc
          rw [hF] at hGot; cases hGot
        calleeStacks := fun c hc => by
          obtain ⟨_, hT, _, _⟩ := allocSlotCert_callees_mem c hc
          rw [hT]; dsimp only [calleeStack, certS]
          change sn - 80 + 8 + alloc_slotCert.frameSize ≤ sn
          rw [allocSlotCert_frameSize]; omega
        dataRefAddrs := fun d hd => by
          obtain ⟨_, hCases⟩ := allocSlotCert_dataRefs_mem d hd
          rcases hCases with
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hScDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]⟩
          · rw [h1, h2, h3]; exact ⟨hSmallDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h3]; exact ⟨hDbDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h3]; exact ⟨hMedDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
          · rw [h1, h2, h3]; exact ⟨hCtxDef, by
              simp [envCtx, X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]⟩
        dataRefGotSlots := fun d hd hGot => by
          obtain ⟨hF, _⟩ := allocSlotCert_dataRefs_mem d hd
          rw [hF] at hGot; cases hGot
        callIndSound := fun hInd => by
          dsimp only [certS] at hInd; rw [allocSlotCert_no_callInd] at hInd; cases hInd
        switchTables := fun sw hsw => by
          dsimp only [certS] at hsw; rw [allocSlotCert_no_switches] at hsw; cases hsw }
    have hLower : ProofLib.X86.Program.X86LowerCert runCfg (pl.atomAddr alloc_slotAtomId) ctx envCtx
        sysv6Ret2Cc sn .erased tls certS.toMidFn := by
      have h := x86LowerCert_of_shards_ext (cert := certS) (lm := .erased) (tls := tls)
        allocSlotCert_ccId hHdrS hBlocksS hEnvOk
      simpa [certS, allocSlotCert_atom_id] using h
    refine FnSpec.of_wpFnTerm_ctx (fn := alloc_slotCert.l2Fn) (envCtx := envCtx) hLower ?_
    intro ab args _
    have hFalseElim : ∀ {Q : X86.SepProp}, (ctx ∗ ⌜False⌝ ∗ midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) ⊢ Q :=
      fun {Q} =>
        X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.pure_sepConj_elim_left False.elim)
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩
    · dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim
    · cases a0 with
      | int w0 aSc =>
        cases w0 with
        | w64 =>
          cases a1 with
          | int w1 aReq =>
            cases w1 with
            | w64 =>
              dsimp only
              refine X86.Entails.trans (by sep_perm :
                (ctx ∗
                 (⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req⌝ ∗
                  UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
                  AllocatorExtraInv physAvail st0) ∗
                 midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab) ⊢
                (⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req⌝ ∗
                 (ctx ∗ midAllocaRes x86V4Arch.logic alloc_slotCert.l2Fn.allocas ab ∗
                  UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st0 ∗
                  AllocatorExtraInv physAvail st0))) ?_
              refine X86.pure_sepConj_elim_left fun ⟨haScTr, haReq⟩ => ?_
              subst haReq
              have hSymEnv : AllocSlotSymEnv pl envCtx :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hCallAM : ∀ physM slotsM stM,
                  x86V4Arch.hasCall envCtx 3 ccSysv6 (allocMetaFnSpecForMode vg mode pl physM slotsM stM 128).spec :=
                fun physM slotsM stM => Or.inl ⟨rfl, rfl, physM, slotsM, stM, rfl⟩
              have hCallMm : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
                  x86V4Arch.hasCall envCtx 9 ccSysv6 (mmapAnonRwZeroVmaFnSpecAt vg len).spec :=
                fun len hP hL => Or.inr (Or.inl ⟨rfl, rfl, len, hP, hL, rfl⟩)
              have hCallRec : ∀ (mode' : AllocSlotMode) (pSc preq physR slotsR : Nat) (stR : Pure.MallocngState),
                  AllocSlotMode.sameFamily mode mode' →
                  pSc < 48 → preq < Pure.MMAP_THRESHOLD → preq + 4 ≤ Pure.sizeClassStride pSc →
                  Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc →
                  AllocSlotModePre vg mode' pSc preq physR slotsR stR →
                  x86V4Arch.hasCall envCtx 11 ccSysv6Ret2
                    { cc := ccSysv6Ret2
                      pre := fun args =>
                        |==> (match args with
                          | .int .w64 aSc :: .int .w64 aReq :: _ =>
                            ⌜aSc.truncate 32 = BitVec.ofNat 32 pSc ∧ aReq = BitVec.ofNat 64 preq⌝ ∗
                            UnlockedHeapInv x86VmResources vg pl physR slotsR stR ∗
                            AllocatorExtraInv physR stR
                          | _ => ⌜False⌝)
                      post := fun _ rets => AllocSlotModeStrongPost vg pl mode' pSc preq physR slotsR stR rets } :=
                fun mode' pSc preq pR sR stR h0 h1 h2 h3 h4 h5 =>
                  Or.inr (Or.inr ⟨rfl, rfl, mode', pSc, preq, pR, sR, stR, h0, h1, h2, h3, h4, h5, rfl⟩)
              unfold ProofLib.V4.wpFnTerm
              rw [allocSlotCert_entry, allocSlotCert_l2Fn_eq]
              refine X86.Entails.trans (X86.sepConj_mono_left _ hRO) ?_
              exact as_b0_wp (cfg := mkCallCfg tls) (ab := ab)
                (onExit := fun o _ => runCfg.onExit o)
                hSymEnv hCallAM hCallMm hCallRec hVmaMax haScTr hsc hReqLt hReqFit hPre0
            | _ => dsimp only; exact hFalseElim
          | _ => dsimp only; exact hFalseElim
        | _ => dsimp only; exact hFalseElim
      | _ => dsimp only; exact hFalseElim
    · dsimp only; exact hFalseElim

private theorem allocSlotROData_of_ctx {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hSmallRodata : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hMedRodata : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl) :
    ctx ⊢ AllocSlotROData pl := by
  have hDup : ctx ⊢ (ctx ∗ ctx) :=
    X86.Entails.trans X86.SepPersistent.persistent
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup_box ctx))
        (X86.sepConj_mono (X86.pers_elim ctx) (X86.pers_elim ctx)))
  unfold AllocSlotROData
  exact X86.Entails.trans hDup (X86.sepConj_mono hScRodata
    (X86.Entails.trans hDup (X86.sepConj_mono hDbRodata
      (X86.Entails.trans hDup (X86.sepConj_mono hSmallRodata hMedRodata)))))

/-- Full ProofLib V5 proof of `alloc_slot(sc, req)` over arbitrary `pl : LinkPlacement`,
    directly matching `MallocImplEnframe.allocSlotOpenFnSpec` (with optional `tls` and any
    `stackNeed ≥ 688`, `vg.maxVmaBytes ≥ 1048576`). Closes the final atom (#19/19) of
    `VerifiedLibraries/MallocngX86`. -/
public theorem alloc_slot_open_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    {sc req physAvail slotsAvail stackNeed : Nat}
    {st : Pure.MallocngState}
    (hPhysLe : Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req)
    (hSn : 688 ≤ stackNeed)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hSmallRodata : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hMedRodata : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hAllocMeta : ∀ physM slotsM stM,
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        { allocMetaExactFnSpec vg pl physM slotsM stM 128 with tls := tls })
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        { mmapAnonRwZeroVmaFnSpecAt vg len with tls := tls })
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hSmallDef : pl.isUndefWeakTarget (.atom small_cnt_tabAtomId 0) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom debruijn32_3108AtomId 0) = false)
    (hMedDef : pl.isUndefWeakTarget (.atom med_cnt_tabAtomId 0) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hSelfDef : pl.isUndefWeakTarget (.atom alloc_slotAtomId 0) = false) :
    FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
      { allocSlotOpenFnSpec vg pl sc req physAvail slotsAvail st stackNeed with tls := tls } := by
  have hRO := allocSlotROData_of_ctx hScRodata hDbRodata hSmallRodata hMedRodata
  intro rb retAddr cap hsp hdf hcap
  by_cases hCond : sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
      req + 4 ≤ Pure.sizeClassStride sc ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail
  · obtain ⟨hsc, hReqLt, hReqFit, hPhys, hSlots⟩ := hCond
    have hSlotsCost : Pure.mallocSlotsCost req = 32 := by
      unfold Pure.mallocSlotsCost; simp [hReqLt]
    have hPre0 : AllocSlotModePre vg (.legacy false) sc req physAvail slotsAvail st := by
      simp only [AllocSlotModePre, AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    have hSnSc : allocSlotStackNeed 80 128 sc ≤ stackNeed :=
      Nat.le_trans (allocSlotStackNeed_le 80 128 sc) hSn
    have hCore := alloc_slot_strong_ind (vg := vg) (mode0 := .legacy false) (tls := tls)
      hVmaMax hNoExt hPl hCode hRO hAllocMeta hMmap
      hCtxDef hScDef hSmallDef hDbDef hMedDef hAllocMetaDef hMmapDef hSelfDef
      (Pure.allocSlotMaxDepth sc + 1) (.legacy false) sc req physAvail slotsAvail stackNeed st
      trivial hsc hReqLt hReqFit (Nat.le_refl _) hSnSc hPre0
    refine X86.Reaches.conseq ?_ ?_ (hCore rb retAddr cap hsp hdf hcap)
    · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      simp only [allocSlotOpenFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
      refine X86.pure_sepConj_elim_left fun ⟨hTr, hReq, _, _, _, _, _⟩ => ?_
      exact X86.pure_sepConj_intro_left ⟨hTr, hReq⟩ X86.Entails.rfl
    · intro pc'
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      dsimp only [allocSlotOpenFnSpec]
      have hLegacyEq : ∀ rets,
          AllocSlotModeStrongPost vg pl (.legacy false) sc req physAvail slotsAvail st rets =
            AllocSlotStrongPost vg pl false sc req physAvail slotsAvail st rets := fun rets => by
        rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> rfl
      rw [hLegacyEq]
      exact allocSlotStrongPost_to_open vg pl sc req physAvail slotsAvail st hReqLt hPhysLe _
  · refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl)
      (X86.Reaches.pure_left
        (φ := (rb.readReg64 .rdi).truncate 32 = BitVec.ofNat 32 sc ∧
              rb.readReg64 .rsi = BitVec.ofNat 64 req ∧
              sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
              req + 4 ≤ Pure.sizeClassStride sc ∧
              Pure.mallocPhysCost req ≤ physAvail ∧
              Pure.mallocSlotsCost req ≤ slotsAvail)
        (P := X86.emp) fun ⟨_, _, h1, h2, h3, h4, h5⟩ => False.elim (hCond ⟨h1, h2, h3, h4, h5⟩))
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)))))
    simp only [allocSlotOpenFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    rw [X86.sepConj_emp]; exact X86.Entails.rfl

/-- Granularity- and `fastSmall`-parameterized open-step proof of `alloc_slot(sc, req)` over
    arbitrary `pl : LinkPlacement`, matching `allocSlotOpenStepFnSpec` and `HeapP.SlottedOpenStepAt`
    (supporting `.gib64`, `.gib2`, `.gib1`, `.mib512`, `.mib256`, `.mib64` with `1048576 ≤ vg.maxVmaBytes`). -/
public theorem alloc_slot_open_step_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {fastSmall : Bool} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)}
    {sc req physAvail slotsAvail stackNeed : Nat}
    {st : Pure.MallocngState}
    (hSn : 688 ≤ stackNeed)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hScRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hDbRodata : ctx ⊢ RODataAtomLoaded debruijn32_3108Atom pl)
    (hSmallRodata : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hMedRodata : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hAllocMeta : ∀ physM slotsM stM,
      FnSpecAt runCfg (pl.symAddr "__malloc_alloc_meta") ctx
        { allocMetaOpenStepFnSpec vg fastSmall pl physM slotsM stM 128 with tls := tls })
    (hMmap : ∀ len, 0 < len → len ≤ vg.maxVmaBytes →
      FnSpecAt runCfg (pl.symAddr "__mmap") ctx
        { mmapAnonRwZeroVmaFnSpecAt vg len with tls := tls })
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hSmallDef : pl.isUndefWeakTarget (.atom small_cnt_tabAtomId 0) = false)
    (hDbDef : pl.isUndefWeakTarget (.atom debruijn32_3108AtomId 0) = false)
    (hMedDef : pl.isUndefWeakTarget (.atom med_cnt_tabAtomId 0) = false)
    (hAllocMetaDef : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false)
    (hMmapDef : pl.isUndefWeakTarget (.sym "__mmap" false) = false)
    (hSelfDef : pl.isUndefWeakTarget (.atom alloc_slotAtomId 0) = false) :
    FnSpecAt runCfg (pl.atomAddr alloc_slotAtomId) ctx
      { allocSlotOpenStepFnSpec vg fastSmall pl sc req physAvail slotsAvail st stackNeed with tls := tls } := by
  have hRO := allocSlotROData_of_ctx hScRodata hDbRodata hSmallRodata hMedRodata
  intro rb retAddr cap hsp hdf hcap
  by_cases hCond : sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
      req + 4 ≤ Pure.sizeClassStride sc ∧
      AllocSlotModePre vg (.openStep fastSmall) sc req physAvail slotsAvail st
  · obtain ⟨hsc, hReqLt, hReqFit, hPre0⟩ := hCond
    have hSnSc : allocSlotStackNeed 80 128 sc ≤ stackNeed :=
      Nat.le_trans (allocSlotStackNeed_le 80 128 sc) hSn
    have hCore := alloc_slot_strong_ind (vg := vg) (mode0 := .openStep fastSmall) (tls := tls)
      hVmaMax hNoExt hPl hCode hRO hAllocMeta hMmap
      hCtxDef hScDef hSmallDef hDbDef hMedDef hAllocMetaDef hMmapDef hSelfDef
      (Pure.allocSlotMaxDepth sc + 1) (.openStep fastSmall) sc req physAvail slotsAvail stackNeed st
      rfl hsc hReqLt hReqFit (Nat.le_refl _) hSnSc hPre0
    refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) (hCore rb retAddr cap hsp hdf hcap)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    simp only [allocSlotOpenStepFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
    refine X86.pure_sepConj_elim_left fun ⟨hTr, hReq, _, _, _, _⟩ => ?_
    exact X86.pure_sepConj_intro_left ⟨hTr, hReq⟩ X86.Entails.rfl
  · refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl)
      (X86.Reaches.pure_left
        (φ := (rb.readReg64 .rdi).truncate 32 = BitVec.ofNat 32 sc ∧
              rb.readReg64 .rsi = BitVec.ofNat 64 req ∧
              sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
              req + 4 ≤ Pure.sizeClassStride sc ∧
              (if fastSmall then
                AllocSlotFastSmallPre sc req st physAvail slotsAvail
              else
                Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
                Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
                metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)))
        (P := X86.emp) fun ⟨_, _, h1, h2, h3, h4⟩ => False.elim (by
          apply hCond
          refine ⟨h1, h2, h3, ?_⟩
          cases fastSmall <;> simpa [AllocSlotModePre] using h4))
    refine X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_)))))
    simp only [allocSlotOpenStepFnSpec, readCallConvArgs, sysv6Ret2Cc, mkX86Cc]
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    rw [X86.sepConj_emp]; exact X86.Entails.rfl

end VerifiedLibraries.MallocngX86.AllocSlot

