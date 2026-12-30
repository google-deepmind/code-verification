/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotSpecs

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V5.MidProg.Rules
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
import VerifiedLibraries.MallocngX86.Proofs.CertShards
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotMmap
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotNested
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotCertEnv
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotTryAvailWp
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotRootMmapWp
import VerifiedLibraries.MallocngX86.Proofs.AllocSlotNestedWp
import VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert

/-!
# Verified Stock Musl 1.2.5 x86-64 `alloc_slot` (`VerifiedLibraries.MallocngX86.Proofs.AllocSlot`)

Top-level count-selection, function-entry (`B0`, `B20..B24`, `B37..B44`, `B50..B52`), strong
induction (`alloc_slot_strong_ind`), and exported `FnSpecAt` contracts
(`alloc_slot_open_fnSpecAt`, `alloc_slot_open_step_fnSpecAt`), composing the parallel path modules
`AllocSlotTryAvailWp`, `AllocSlotRootMmapWp`, and `AllocSlotNestedWp`.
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
open VerifiedLibraries.MallocngX86.Generated.X86.AllocSlotCert
open scoped X86.SepNotation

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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
  alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
    rw [hStr16, hUgt]
    by_cases hGt2048 : 2048 < Pure.sizeClassStride sc + 16
    · simp only [hGt2048, decide_true, ↓reduceIte]
      obtain ⟨h27, hSc27⟩ := hB2 rfl hGt2048
      have hCnt1Eq : 1 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
        simpa [show ¬ Pure.sizeClassStride sc + 16 ≤ 2048 by omega] using hMedExact h9
      -- `B52`: threshold = 4 -> `B46` with `cnt0 = 1`
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
    alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
      alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
        alloc_slot_enter; repeat wp_erased_pure; wp_erased_term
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
  alloc_slot_enter; repeat wp_erased_pure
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
        rw [hSh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * sc)) 0x1d0#64, ← BitVec.add_assoc]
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
      alloc_slot_enter; repeat wp_erased_pure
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
        alloc_slot_enter; repeat wp_erased_pure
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
        alloc_slot_enter; repeat wp_erased_pure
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
          alloc_slot_enter; repeat wp_erased_pure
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
            alloc_slot_enter; repeat wp_erased_pure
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
  alloc_slot_enter; repeat wp_erased_pure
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

