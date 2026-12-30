/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapP
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSpecs
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe

import ProofLib.X86.Sep.Tactics

/-!
# Shared Mode, Budget, & Relation Specs for x86-64 `alloc_slot` (`AllocSlotSpecs`)

Lightweight shared specifications (`AllocSlotBudgetPre`, `AllocSlotBudgetPost`,
`AllocSlotStrongPost`, `AllocMetaStepOutcome`, `AllocSlotMode*`, `AllocSlotPreActRel`,
`AllocSlotEmptyRingRel`, `CarvedMetaOk`, `packMetaFlags_rootMmap_eq`, `ptsTo_focus_byte_update`)
factored out of `AllocSlotActive.lean` and `AllocSlotMmap.lean` so `AllocSlotActive`,
`AllocSlotMmap`, and `AllocSlotNested` compile in parallel.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. Inductive Budget & Strong Postcondition (`AllocSlotStrongPost`) -/

/-- Two-mode physical and VA-slot budget precondition for recursive `alloc_slot(sc, req)`:
    - `fastMeta = false` (cold): full `Pure.allocSlotPhysNeed sc req` physical bytes and `12` VA slots
      (allowing at most one slow-path `__malloc_alloc_meta` + one root `mmap` across the entire
      recursion tree);
    - `fastMeta = true` (warm, `sc ≤ 24`): `st.initDone = 1`, `allocSlotMaxDepth sc + 1 ≤ st.availMetaCount`
      (so every `__malloc_alloc_meta` in the subtree runs on the zero-cost fast path), `77824`
      physical bytes, and `2` VA slots. -/
@[expose] public def AllocSlotBudgetPre (fastMeta : Bool) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) : Prop :=
  if fastMeta then
    sc ≤ 24 ∧ st.initDone = 1 ∧ Pure.allocSlotMaxDepth sc + 1 ≤ st.availMetaCount ∧
    77824 ≤ physAvail ∧ 2 ≤ slotsAvail
  else
    Pure.allocSlotPhysNeed sc req ≤ physAvail ∧ 12 ≤ slotsAvail

/-- Corresponding post-budget bound preserved by `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotBudgetPost (fastMeta : Bool) (sc req physAvail slotsAvail
    physRem slotsRem : Nat) : Prop :=
  if fastMeta then
    physAvail - 77824 ≤ physRem ∧ slotsAvail - 2 ≤ slotsRem
  else
    physAvail - Pure.allocSlotPhysNeed sc req ≤ physRem ∧ slotsAvail - 12 ≤ slotsRem

/-- Strong inductive postcondition for `alloc_slot(sc, req)` carrying `AllocSlotPostOk`,
    lower-ring preservation (`∀ k < sc`), `AllocSlotMetaMono`, `AllocSlotBudgetPost`,
    and `PostPopUnlockedHeap`. -/
@[expose] public def AllocSlotStrongPost (vg : VaGranularity) (pl : LinkPlacement)
    (fastMeta : Bool) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (rets : List Val) : X86.SepProp :=
  match rets with
  | [.int .w64 rIdx, _] =>
    ∃ₛ (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
      ∃ₛ (hgPos : gPos < st'.groups.length),
        let g := st'.groups[gPos]'hgPos
        let idx := Pure.ctz32Pure g.availMask
        ⌜rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
          Pure.AllocSlotPostOk sc req st' gPos ∧
          activeRingHead st' sc = g.metaAddr ∧
          st'.allocTable = st.allocTable ∧
          (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
          Pure.AllocSlotMetaMono st st' ∧
          AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem⌝ ∗
        PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
  | _ => ⌜False⌝

/-- Weaken `AllocSlotStrongPost ... false` directly to `(allocSlotOpenFnSpec ...).spec.post`
    whenever `Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req` and `req < MMAP_THRESHOLD`. -/
public theorem allocSlotStrongPost_to_open (vg : VaGranularity) (pl : LinkPlacement)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hPhysLe : Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req)
    (rets : List Val) :
    AllocSlotStrongPost vg pl false sc req physAvail slotsAvail st rets ⊢
      (allocSlotOpenFnSpec vg pl sc req physAvail slotsAvail st).spec.post [] rets := by
  dsimp only [AllocSlotStrongPost, allocSlotOpenFnSpec]
  rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
  · exact X86.Entails.rfl
  · simp only; exact X86.Entails.rfl
  · cases r0 with
    | int w0 rIdx =>
      cases w0 with
      | w64 =>
        refine X86.sepExists_elim fun st' => X86.sepExists_elim fun gPos =>
          X86.sepExists_elim fun physRem => X86.sepExists_elim fun slotsRem =>
          X86.sepExists_elim fun hgPos => ?_
        refine X86.pure_sepConj_elim_left fun ⟨hIdx, hOk, hHead, hTbl, _, _, hBud⟩ => ?_
        simp only [AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hBud
        have hSlotsCost : Pure.mallocSlotsCost req = 32 := by
          unfold Pure.mallocSlotsCost; simp [hReqLt]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
        exact X86.pure_sepConj_intro_left
          ⟨hIdx, hOk, hHead, hTbl, by omega, by rw [hSlotsCost]; omega⟩
          X86.Entails.rfl
      | _ => simp only; exact X86.Entails.rfl
    | _ => simp only; exact X86.Entails.rfl
  · simp only; exact X86.Entails.rfl

public theorem allocSlotBudgetPost_refl (fastMeta : Bool) (sc req physAvail slotsAvail : Nat) :
    AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physAvail slotsAvail := by
  unfold AllocSlotBudgetPost; split <;> omega

/-- Focus byte `k` out of a contiguous byte array `X86.ptsTo base .full bs` and update it in place. -/
public theorem ptsTo_focus_byte_update (base : BitVec 64) (bs : List (BitVec 8)) {k : Nat}
    (hk : k < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ∃ F : X86.SepProp,
      X86.ptsTo base .full bs =
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [bs[k]'hk] ∗ F) ∧
      ∀ (b' : BitVec 8),
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [b'] ∗ F) =
          X86.ptsTo base .full (bs.set k b') := by
  have hDecomp : ∀ (v : BitVec 8) (l : List (BitVec 8)),
      l = bs.take k ++ [v] ++ bs.drop (k + 1) →
      X86.ptsTo base .full l =
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [v] ∗
         (X86.ptsTo base .full (bs.take k) ∗
          X86.ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1)))) := by
    intro v l hl
    have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
    have hLen2 : (bs.drop (k + 1)).length = bs.length - (k + 1) := List.length_drop
    rw [hl, List.append_assoc,
      X86.ptsTo_append (by simp [hLen1, hLen2]; omega), hLen1,
      X86.ptsTo_append (by simp [hLen2]; omega)]
    have hAddr : base + BitVec.ofNat 64 k + BitVec.ofNat 64 ([v] : List (BitVec 8)).length =
        base + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAddr]; sep_perm
  refine ⟨X86.ptsTo base .full (bs.take k) ∗
      X86.ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1)), ?_, fun b' => ?_⟩
  · exact hDecomp (bs[k]'hk) bs (by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
        by_cases h1 : i < k
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : i = k
          · subst i
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
            simp [hLen1]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega)
  · exact (hDecomp b' (bs.set k b') (by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
        by_cases h1 : i < k
        · rw [List.getElem_set_ne (by omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : i = k
          · subst i
            rw [List.getElem_set_self,
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
            simp [hLen1]
          · rw [List.getElem_set_ne (by omega),
              List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega)).symm

/-- Pack `PostPopUnlockedHeap` into `AllocSlotStrongPost` after popping `availMask` in memory
    on active head group `gPos`. -/
public theorem allocSlotStrongPost_pack {vg : VaGranularity} {pl : LinkPlacement}
    {fastMeta : Bool} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st st' : Pure.MallocngState} {rIdx vUnused : BitVec 64}
    (hgPos : gPos < st'.groups.length)
    (hIdx : rIdx.truncate 32 = BitVec.ofNat 32 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st st')
    (hBud : AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem) :
    PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos ⊢
      AllocSlotStrongPost vg pl fastMeta sc req physAvail slotsAvail st
        [.int .w64 rIdx, .int .w64 vUnused] := by
  dsimp only [AllocSlotStrongPost]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
  exact X86.pure_sepConj_intro_left ⟨hIdx, hOk, hHead, hTbl, hLow, hMono, hBud⟩ X86.Entails.rfl

/-! ## 2. Open-Step Mode, `AllocMetaStepOutcome`, & Pre-Activation / Empty-Ring Relations -/

/-- Exact fast-vs-slow step outcome of `__malloc_alloc_meta` (aligned with ARM64 `AllocMetaFast`
    and `HeapP.Mmap63OpenStepAt`). -/
@[expose] public def AllocMetaStepOutcome (fastOnly : Bool) (st st' : Pure.MallocngState)
    (physB slotsB physB' slotsB' : Nat) : Prop :=
  ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.freeMetaRing.length + st'.availMetaCount + 1 = st.freeMetaRing.length + st.availMetaCount ∧
    physB' = physB ∧
    slotsB' = slotsB) ∨
  (fastOnly = false ∧
    st'.metaAreas.length = st.metaAreas.length + 1 ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.availMetaCount = 100 ∧
    physB - 4096 ≤ physB' ∧
    physB' ≤ physB ∧
    slotsB - 2 ≤ slotsB' ∧
    slotsB' ≤ slotsB ∧
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    4096 + physB' = physB)

public theorem AllocMetaStepOutcome.metaSupplyStep {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.MetaSupplyStep st st' := by
  rcases h with ⟨_, hma, hcnt, _, _⟩ | ⟨_, hma, hf, hav', _, _, _, _, hf0, hav0, _⟩
  · exact Or.inl ⟨hma, hcnt⟩
  · exact Or.inr ⟨hf0, hav0, hma, hf.trans hf0, hav'⟩

public theorem AllocMetaStepOutcome.heapPhysUsed_eq {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (hgrps : st'.groups = st.groups)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.heapPhysUsed st' + physB' = Pure.heapPhysUsed st + physB := by
  unfold Pure.heapPhysUsed; rw [hgrps]
  rcases h with ⟨_, hma, _, hp, _⟩ | ⟨_, hma, _, _, _, _, _, _, _, _, hp⟩ <;> omega

public theorem AllocMetaStepOutcome.heapSlotsUsed_le {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (hgrps : st'.groups = st.groups)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.heapSlotsUsed st + slotsB ≤ Pure.heapSlotsUsed st' + slotsB' := by
  unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hgrps]
  rcases h with ⟨_, hma, _, _, hs⟩ | ⟨_, hma, _, _, _, _, hsl, _, _, _, _⟩ <;> omega

public theorem AllocMetaStepOutcome.poolStructInvWithInFlight {fastOnly : Bool}
    {st st' : Pure.MallocngState} {m : BitVec 64} {physB slotsB physB' slotsB' k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st k)
    (ham : Pure.AllocMetaPostPure st st' m)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.PoolStructInvWithInFlight st' (k + 1) ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  have hgrps : st'.groups = st.groups := ham.2.2.1
  have hrings : st'.activeRings = st.activeRings := ham.2.2.2.1
  have husg : st'.usageByClass = st.usageByClass := ham.2.2.2.2.1
  have hlen_g : st'.groups.length = st.groups.length := congrArg List.length hgrps
  have hp' : Pure.PoolStructInvWithInFlight st' (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [husg, hgrps]; exact hp.usage_sum sc hsc
    · intro g hg hall; rw [hgrps] at hg; rw [hrings, hgrps]; exact hp.all_free_ring g hg hall
    · intro g hg hmp0; rw [hgrps] at hg; exact hp.nested_sc_bound g hg hmp0
    · have hms := hp.meta_supply
      rcases h with ⟨_, hma, hcnt, _, _⟩ | ⟨_, hma, hf, hav', _, _, _, _, _, hav0, _⟩
      · omega
      · rw [hf]; omega
    · intro g hg pg hpg idx hpar; rw [hgrps] at hg hpg; exact hp.nested_gid_lt g hg pg hpg idx hpar
  refine ⟨hp', ?_, ?_, ?_⟩
  · unfold Pure.slottedUserAllocCount; rw [hgrps]
  · unfold Pure.mmap63UserAllocCount; rw [hgrps]
  · intro gidLo; unfold Pure.slottedUserAllocCountAfter; rw [hgrps]

/-- Granularity-parameterized open-step `ccSysv6` contract for `__malloc_alloc_meta()` tracking
    exact fast-vs-slow `AllocMetaStepOutcome` conservation and `metaShiftGuardAt vg st 0`. -/
@[expose] public def allocMetaOpenStepFnSpec (vg : VaGranularity) (fastOnly : Bool)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜(st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
         (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧
           metaShiftGuardAt vg st 0)⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
                maxHeapPhysInit vg ∧
              AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Unified verification mode for `alloc_slot(sc, req)`:
    - `.legacy fastMeta`: existing `Turnkey.lean` budget contract over `AllocMetaSlow.allocMetaExactFnSpec`;
    - `.openStep fastSmall`: full open-step `HeapP` contract (`AllocSlotFastSmallPre` /
      `metaShiftGuardAt` + `AllocSlotExtraPost`) over `allocMetaOpenStepFnSpec`. -/
public inductive AllocSlotMode where
  | legacy (fastMeta : Bool)
  | openStep (fastSmall : Bool)
  deriving DecidableEq

/-- Mode-indexed budget / granularity precondition for recursive `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotModePre (vg : VaGranularity) (mode : AllocSlotMode)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState) : Prop :=
  match mode with
  | .legacy fastMeta => AllocSlotBudgetPre fastMeta sc req physAvail slotsAvail st
  | .openStep true => AllocSlotFastSmallPre sc req st physAvail slotsAvail
  | .openStep false =>
      Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
      Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
      metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)

/-- Mode-indexed postcondition payload exported alongside `AllocSlotPostOk`. -/
@[expose] public def AllocSlotModePost (mode : AllocSlotMode)
    (sc req physAvail slotsAvail physRem slotsRem gPos : Nat)
    (st st' : Pure.MallocngState) : Prop :=
  match mode with
  | .legacy fastMeta => AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem
  | .openStep fastSmall =>
      AllocSlotExtraPost fastSmall sc req st st' gPos physAvail slotsAvail physRem slotsRem ∧
      physRem ≤ physAvail ∧ slotsRem ≤ slotsAvail

/-- Mode-indexed `__malloc_alloc_meta` callee specification used by `alloc_slot`. -/
@[expose] public def allocMetaFnSpecForMode (vg : VaGranularity) (mode : AllocSlotMode)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 128) : FnSpec :=
  match mode with
  | .legacy _ => AllocMetaSlow.allocMetaExactFnSpec vg pl physAvail slotsAvail st stackNeed
  | .openStep fastSmall => allocMetaOpenStepFnSpec vg fastSmall pl physAvail slotsAvail st stackNeed

/-- Unified inductive postcondition for `alloc_slot(sc, req)` across both legacy and open-step
    modes. Definitionally equal to `AllocSlotStrongPost` when `mode = .legacy fastMeta`. -/
@[expose] public def AllocSlotModeStrongPost (vg : VaGranularity) (pl : LinkPlacement)
    (mode : AllocSlotMode) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (rets : List Val) : X86.SepProp :=
  match rets with
  | [.int .w64 rIdx, _] =>
    ∃ₛ (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
      ∃ₛ (hgPos : gPos < st'.groups.length),
        let g := st'.groups[gPos]'hgPos
        let idx := Pure.ctz32Pure g.availMask
        ⌜rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
          Pure.AllocSlotPostOk sc req st' gPos ∧
          activeRingHead st' sc = g.metaAddr ∧
          st'.allocTable = st.allocTable ∧
          (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
          Pure.AllocSlotMetaMono st st' ∧
          AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st st'⌝ ∗
        PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
  | _ => ⌜False⌝

/-- Granularity- and `fastSmall`-parameterized open-step `ccSysv6Ret2` contract for
    `alloc_slot(sc, req)`, matching `HeapP.SlottedOpenStepAt` and ARM64 `allocSlotSpecAt`. -/
@[expose] public def allocSlotOpenStepFnSpec (vg : VaGranularity) (fastSmall : Bool)
    (pl : LinkPlacement) (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ProofLib.X86.Lowering.ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aSc :: .int .w64 aReq :: _ =>
          ⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req ∧
            sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
            req + 4 ≤ Pure.sizeClassStride sc ∧
            (if fastSmall then
              AllocSlotFastSmallPre sc req st physAvail slotsAvail
            else
              Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
              Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
              metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1))⌝ ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st
        | _ => ⌜False⌝
      post := fun _ rets =>
        AllocSlotModeStrongPost vg pl (.openStep fastSmall) sc req physAvail slotsAvail st rets }

public theorem allocSlotModeStrongPost_pack {vg : VaGranularity} {pl : LinkPlacement}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st st' : Pure.MallocngState} {rIdx vUnused : BitVec 64}
    (hgPos : gPos < st'.groups.length)
    (hIdx : rIdx.truncate 32 = BitVec.ofNat 32 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st st')
    (hPost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st st') :
    PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos ⊢
      AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st
        [.int .w64 rIdx, .int .w64 vUnused] := by
  dsimp only [AllocSlotModeStrongPost]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
  exact X86.pure_sepConj_intro_left ⟨hIdx, hOk, hHead, hTbl, hLow, hMono, hPost⟩ X86.Entails.rfl

/-- Pre-activation relation from `st0` to `st1` across active-ring transitions
    (`rotateActiveRingState`, `dequeueEmptyHeadState`, `activateHeadGroupState`, `bounces`)
    that preserve `PoolStructInvWithInFlight`, group layouts/slots, `metaAreas`, `freeMetaRing`,
    `availMetaCount`, and `nextGroupId`. -/
@[expose] public def AllocSlotPreActRel (st0 st1 : Pure.MallocngState) : Prop :=
  (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st1 k) ∧
  st1.groups.length = st0.groups.length ∧
  (∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    let g1 := st1.groups[i]'h1
    let g0 := st0.groups[i]'h0
    g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.lastIdx = g0.lastIdx ∧
    g1.mapPages = g0.mapPages ∧ g1.stride = g0.stride ∧ g1.slots = g0.slots) ∧
  st1.metaAreas.length = st0.metaAreas.length ∧
  st1.freeMetaRing.length + st1.availMetaCount = st0.freeMetaRing.length + st0.availMetaCount ∧
  st1.nextGroupId = st0.nextGroupId

public theorem AllocSlotPreActRel_refl (st : Pure.MallocngState) :
    AllocSlotPreActRel st st :=
  ⟨fun _ h => h, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

public theorem AllocSlotPreActRel_rotate {st0 st1 : Pure.MallocngState} {sc gid : Nat}
    {rest : List Nat} (hrel : AllocSlotPreActRel st0 st1)
    (hsc_len : sc < st1.activeRings.length)
    (hring : st1.activeRings[sc]? = some (gid :: rest)) :
    AllocSlotPreActRel st0 (Pure.rotateActiveRingState st1 sc gid rest) :=
  ⟨fun k hp => (Pure.PoolStructInvWithInFlight_rotateActiveRing (hrel.1 k hp) hsc_len hring).1,
    hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

public theorem AllocSlotPreActRel_activate {st0 st1 : Pure.MallocngState} {gPos newActive : Nat}
    (hinv1 : Pure.MallocngStateInv st1) (hrel : AllocSlotPreActRel st0 st1)
    (hgPos : gPos < st1.groups.length)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hact_le : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hne : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    AllocSlotPreActRel st0 (Pure.activateHeadGroupState st1 gPos newActive) := by
  let g := st1.groups[gPos]'hgPos
  let g' : Pure.GroupDesc :=
    { g with
      availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
      freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive))
      activeIdx := newActive }
  have hActEq : Pure.activateHeadGroupState st1 gPos newActive =
      { st1 with groups := st1.groups.set gPos g' } := by
    unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_activateHeadGroup hinv1 (hrel.1 k hp) hgPos hav0 hact_le hne).1,
    by rw [hActEq]; simp [hrel.2.1], ?_, by rw [hActEq]; exact hrel.2.2.2.1,
    by rw [hActEq]; exact hrel.2.2.2.2.1, by rw [hActEq]; exact hrel.2.2.2.2.2⟩
  intro i h1 h0
  have h1' : i < st1.groups.length := by rw [hActEq] at h1; simpa using h1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hrel.2.2.1 i h1' h0
  simp only [hActEq, List.getElem_set]
  split
  · rename_i hEq; subst hEq
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · exact ⟨e1, e2, e3, e4, e5, e6⟩

public theorem AllocSlotPreActRel_set_bounces {st0 st1 : Pure.MallocngState}
    (hrel : AllocSlotPreActRel st0 st1) (b' : List (BitVec 8)) :
    AllocSlotPreActRel st0 { st1 with bounces := b' } :=
  ⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_of_aux_eq (st' := { st1 with bounces := b' })
        (hrel.1 k hp) rfl rfl rfl rfl rfl rfl).1,
    hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

private theorem filter_map_eq_of_getElem_x86 {α : Type} {gs1 gs0 : List α}
    (p : α → Bool) (f : α → Nat) (hlen : gs1.length = gs0.length)
    (hpt : ∀ (i : Nat) (h1 : i < gs1.length) (h0 : i < gs0.length),
      p (gs1[i]'h1) = p (gs0[i]'h0) ∧ f (gs1[i]'h1) = f (gs0[i]'h0)) :
    (gs1.filter p).map f = (gs0.filter p).map f := by
  induction gs1 generalizing gs0 with
  | nil => cases gs0 <;> simp_all
  | cons x1 xs1 ih =>
    cases gs0 with
    | nil => simp at hlen
    | cons x0 xs0 =>
      obtain ⟨hp0, hf0⟩ := hpt 0 (by simp) (by simp)
      have htail := ih (Nat.succ.inj hlen) fun i h1 h0 =>
        hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h0)
      simp only [List.getElem_cons_zero] at hp0 hf0
      dsimp only [List.filter]; rw [hp0]
      cases p x0 <;> simp [hf0, htail]

public theorem AllocSlotExtraPost_of_no_mmap (fastSmall : Bool) (sc req : Nat)
    {st st' : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hpool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k)
    (hsl : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st)
    (hmm : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st)
    (hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo =
      Pure.slottedUserAllocCountAfter st gidLo)
    (hng : st.nextGroupId ≤ st'.nextGroupId)
    (hslot_rel : Pure.GroupsSlotRel st.groups st'.groups)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hcnt : st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
      st.groups.length + st.freeMetaRing.length + st.availMetaCount)
    (hphys_sum : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum) :
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget slotsBudget := by
  have hgrps : ∀ g' ∈ st'.groups, ∃ g0 ∈ st.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧ g'.slots = g0.slots := by
    intro g' hg'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hg'
    have hi : i < st.groups.length := by rw [← hslot_rel.1]; exact hi'
    exact ⟨st.groups[i]'hi, List.getElem_mem hi, hslot_rel.2 i hi' hi⟩
  have hgrps_rev : ∀ g0 ∈ st.groups, ∃ g' ∈ st'.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g0 hg0
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg0
    have hi' : i < st'.groups.length := by rw [hslot_rel.1]; exact hi
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hslot_rel.2 i hi' hi
    exact ⟨st'.groups[i]'hi', List.getElem_mem hi', e1, e2, e3, e4, e5⟩
  refine ⟨hpool, hsl, hmm, hsla, hng, ⟨fun g' hg' => Or.inl ?_, hgrps_rev⟩, ?_⟩
  · obtain ⟨g0, hg0, e1, e2, e3, e4, e5, e6⟩ := hgrps g' hg'
    exact ⟨g0, hg0, e1, e2, e3, e4, e5, by rw [e6]⟩
  · cases fastSmall
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
        Pure.AllocSlotOpenTrace_of_no_mmap sc req hslot_rel hma ?_⟩
      have := hslot_rel.1; omega
    · simp only [↓reduceIte]
      refine ⟨hma, hcnt, Or.inl ⟨fun g' hg' _ => ?_, hphys_sum, rfl, rfl⟩⟩
      obtain ⟨g0, hg0, hgid, _⟩ := hgrps g' hg'
      exact ⟨g0, hg0, hgid⟩

public theorem AllocSlotExtraPost_of_preActRel (fastSmall : Bool) (sc req : Nat)
    {st0 st1 : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hrel : AllocSlotPreActRel st0 st1) :
    AllocSlotExtraPost fastSmall sc req st0 st1 gPos physBudget slotsBudget physBudget slotsBudget := by
  rcases hrel with ⟨hpool, hlen, hpt, hma, hcnt, hng⟩
  have hsl : Pure.slottedUserAllocCount st1 = Pure.slottedUserAllocCount st0 := by
    unfold Pure.slottedUserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hmm : Pure.mmap63UserAllocCount st1 = Pure.mmap63UserAllocCount st0 := by
    unfold Pure.mmap63UserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st1 gidLo =
      Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
    unfold Pure.slottedUserAllocCountAfter
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨hgid_eq, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq, hgid_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hphys : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi0
    simp only [List.getElem_map]
    obtain ⟨_, _, _, hmp_eq, _, _⟩ := hpt i (by simpa using hi1) (by simpa using hi0)
    unfold Pure.GroupDesc.physBytes; rw [hmp_eq]
  exact AllocSlotExtraPost_of_no_mmap fastSmall sc req
    (fun k hp => (hpool k hp).toExceptAt gPos) hsl hmm hsla (by omega) ⟨hlen, hpt⟩ hma (by omega)
    (congrArg List.sum hphys)

public theorem AllocSlotModePost_of_preActRel (mode : AllocSlotMode) (sc req : Nat)
    {st0 st1 : Pure.MallocngState} {gPos physAvail slotsAvail : Nat}
    (hrel : AllocSlotPreActRel st0 st1) :
    AllocSlotModePost mode sc req physAvail slotsAvail physAvail slotsAvail gPos st0 st1 := by
  cases mode with
  | legacy fastMeta => exact allocSlotBudgetPost_refl fastMeta sc req physAvail slotsAvail
  | openStep fastSmall =>
    exact ⟨AllocSlotExtraPost_of_preActRel fastSmall sc req hrel, Nat.le_refl _, Nat.le_refl _⟩

/-- State relation between `alloc_slot` entry `st0` and empty-ring cut-point `st1` (`B20`). -/
@[expose] public def AllocSlotEmptyRingRel (st0 st1 : Pure.MallocngState) : Prop :=
  AllocSlotPreActRel st0 st1 ∧
  st1.usageByClass = st0.usageByClass ∧
  ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
    (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask

public theorem AllocSlotEmptyRingRel_refl (st : Pure.MallocngState) :
    AllocSlotEmptyRingRel st st :=
  ⟨AllocSlotPreActRel_refl st, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem dequeueGroupMap_same_core (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (g : Pure.GroupDesc) :
    let g' := Pure.dequeueGroupMap gid0 restAddrs rest g
    g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧ g'.slots = g.slots ∧
    g'.availMask = g.availMask ∧ g'.freedMask = g.freedMask := by
  unfold Pure.dequeueGroupMap
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem AllocSlotEmptyRingRel_dequeueEmptyHead {st0 : Pure.MallocngState}
    {sc g0Pos : Nat} {rest0 : List Nat}
    (hinv0 : Pure.MallocngStateInv st0) (hsc : sc < 48)
    (hg0Pos : g0Pos < st0.groups.length)
    (hring0 : st0.activeRings[sc]? = some ((st0.groups[g0Pos]'hg0Pos).groupId :: rest0))
    (hav0 : (st0.groups[g0Pos]'hg0Pos).availMask = 0#32)
    (hfm0 : (st0.groups[g0Pos]'hg0Pos).freedMask = 0#32) :
    AllocSlotEmptyRingRel st0
      (Pure.dequeueEmptyHeadState st0 sc (st0.groups[g0Pos]'hg0Pos).groupId rest0) := by
  have hg0_empty : ∀ g ∈ st0.groups,
      g.groupId = (st0.groups[g0Pos]'hg0Pos).groupId → g.availMask = 0#32 ∧ g.freedMask = 0#32 := by
    intro g hg hgid
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hnd := hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hj_eq : j = g0Pos := Pure.nodup_map_getElem_eq hnd hj hg0Pos hgid
    subst hj_eq; exact ⟨hav0, hfm0⟩
  refine ⟨⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_dequeueEmptyHead hinv0 hp hsc hring0 hg0_empty).1,
      by simp [Pure.dequeueEmptyHeadState], ?_, rfl, rfl, rfl⟩, rfl, ?_⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨_, _, _, _, _, _, e7, e8⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e7, e8⟩

/-- When `st1.activeRings[sc]? = some []` and `AllocSlotEmptyRingRel st0 st1`, every class-`sc`
    group in `st0` (and in `st1`) has `availMask = 0#32 ∧ freedMask = 0#32`. -/
public theorem AllocSlotEmptyRingRel.all_sc_empty {st0 st1 : Pure.MallocngState} {sc : Nat}
    (hinv1 : Pure.MallocngStateInv st1) (hsc : sc < 48)
    (hrel : AllocSlotEmptyRingRel st0 st1) (hring1 : st1.activeRings[sc]? = some []) :
    ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
  intro g0 hg0 hg0Sc
  obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
  have hi1 : i < st1.groups.length := by rw [hrel.1.2.1]; exact hi0
  have hg1Sc : (st1.groups[i]'hi1).sc = sc := (hrel.1.2.2.1 i hi1 hi0).2.1.trans hg0Sc
  have hMasks := hrel.2.2 i hi1 hi0
  have hOff := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    (st1.groups[i]'hi1) (List.getElem_mem hi1) (Or.inr fun hlt => by
      have hGet : st1.activeRings[(st1.groups[i]'hi1).sc]? =
          some (st1.activeRings[(st1.groups[i]'hi1).sc]'hlt) := List.getElem?_eq_getElem hlt
      have hring1' : st1.activeRings[(st1.groups[i]'hi1).sc]? = some [] := by
        rw [hg1Sc]; exact hring1
      rw [hring1'] at hGet
      have hNil : st1.activeRings[(st1.groups[i]'hi1).sc]'hlt = [] := Option.some.inj hGet.symm
      rw [hNil]; simp)
  have h1Empty := hOff.2.2 (by omega)
  exact ⟨hMasks.1.symm.trans h1Empty.1, hMasks.2.symm.trans h1Empty.2⟩

/-- Non-empty `freeMetaRing` or positive `availMetaCount` implies `initDone = 1` under
    `MallocngStateInv`. -/
public theorem initDone_eq_one_of_metaSupply {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hsup : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) :
    st.initDone = 1 := by
  have hle : st.initDone ≤ 1 := hinv.1
  by_cases h0 : st.initDone = 0
  · exfalso
    obtain ⟨hf, ha, _⟩ := Pure.initSecret_fields hinv h0
    rcases hsup with h1 | h2
    · exact h1 hf
    · omega
  · omega

/-! ## 3. Shared Carved-Meta Witness & `packMetaFlags` Helper -/

/-- Pure witness that `m` is a valid freshly carved `struct meta` address not currently in
    `st.freeMetaRing` or `st.groups`. -/
@[expose] public def CarvedMetaOk (st : Pure.MallocngState) (m : BitVec 64) : Prop :=
  m ≠ 0#64 ∧
  (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
    m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  m ∉ st.freeMetaRing ∧
  m ∉ st.groups.map Pure.GroupDesc.metaAddr

/-- `B82` + `B83` packing of `m + 32` (`flags` word) for a root `mmap` group:
    first `B82` writes `(pgLen &&& ~0xfff) ||| (oldFlags &&& 0xfff)`, then `B83` overwrites
    the low 16 bits with `(oldLo16 &&& 0xf000) ||| (sc << 6) ||| 0x20 ||| lastIdx`. -/
public theorem packMetaFlags_rootMmap_eq {lastIdx sc mapPages : Nat}
    (hLast : lastIdx < 32) (hsc : sc < 48) (hMp : mapPages < 2 ^ 20) (oldFlags : BitVec 64) :
    let pgLen64 := BitVec.ofNat 64 (mapPages * 4096)
    let w1 := (pgLen64 &&& 0xfffffffffffff000#64) ||| ((oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64)
    let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
        ((w1.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
    (w1 &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
      Pure.packMetaFlags lastIdx true sc mapPages := by
  intro pgLen64 w1 lo16
  have hPgShl : pgLen64 = BitVec.ofNat 64 mapPages <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [pgLen64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLo : ((((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32)).truncate 16).zeroExtend 64 =
      BitVec.ofNat 64 lastIdx ||| 0x20#64 ||| (BitVec.ofNat 64 sc <<< 6) := by
    have hsc32 : (BitVec.ofNat 32 sc &&& 0x3f#32) = BitVec.ofNat 32 sc := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide),
          Nat.and_two_pow_sub_one_eq_mod _ 6, Nat.mod_eq_of_lt (by omega)]
    have hl32 : (BitVec.ofNat 32 lastIdx &&& 0x1f#32) = BitVec.ofNat 32 lastIdx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide),
          Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.mod_eq_of_lt (by omega)]
    rw [hsc32, hl32]
    change (((BitVec.ofNat 32 sc <<< 6) |||
        (BitVec.ofNat 32 lastIdx ||| 0x20#32)).truncate 16).zeroExtend 64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · have h32 : i < 32 := by omega
      have h64 : i - 6 < 64 := by omega
      have h32' : i - 6 < 32 := by omega
      simp only [h16, h32, h64, h32', decide_true, Bool.true_and]
      cases Nat.testBit lastIdx i <;> cases Nat.testBit 32 i <;>
        cases decide (i < 6) <;> cases Nat.testBit sc (i - 6) <;> rfl
    · have hsc0 : sc.testBit (i - 6) = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 10 ≤ 2 ^ (i - 6) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have hl0 : lastIdx.testBit i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have h20 : Nat.testBit 32 i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [h16, hsc0, hl0, h20]
  have hHiMid :
      let w := ((BitVec.ofNat 64 mapPages <<< 12) &&& 0xfffffffffffff000#64) |||
        ((oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64)
      (w &&& 0xffffffffffff0000#64) |||
        (((w.truncate 16 &&& 0xf000#16).zeroExtend 32).truncate 16).zeroExtend 64 =
      BitVec.ofNat 64 mapPages <<< 12 := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [w, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    have hMask : ∀ j : Fin 64,
        (j.val < 12 → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = false ∧
                      (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = false ∧
                      (0xf000#16 : BitVec 16).getLsbD j.val = false) ∧
        (12 ≤ j.val → j.val < 16 → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = true ∧
                      (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = false ∧
                      (0xf000#16 : BitVec 16).getLsbD j.val = true ∧
                      (0xfff#32 : BitVec 32).getLsbD j.val = false) ∧
        (16 ≤ j.val → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = true ∧
                      (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = true ∧
                      (j.val < 32 → (0xfff#32 : BitVec 32).getLsbD j.val = false)) := by decide
    have hm := hMask ⟨i, hi⟩
    dsimp only at hm
    by_cases h12 : i < 12
    · obtain ⟨hm1, hm2, hm3⟩ := hm.1 h12
      rw [hm1, hm2, hm3]; simp [h12, show i < 16 by omega, show i < 32 by omega]
    · by_cases h16 : i < 16
      · obtain ⟨hm1, hm2, hm3, hm4⟩ := hm.2.1 (by omega) h16
        rw [hm1, hm2, hm3, hm4]; simp [h12, h16, show i < 32 by omega]
      · obtain ⟨hm1, hm2, hm3⟩ := hm.2.2 (by omega)
        by_cases h32 : i < 32
        · rw [hm1, hm2, hm3 h32]; simp [h12, h16, h32]
        · rw [hm1, hm2]; simp [h12, h16, h32]
  have hSplit : ∀ (a b c : BitVec 32),
      ((a ||| b ||| c).truncate 16).zeroExtend 64 =
      ((a ||| b).truncate 16).zeroExtend 64 ||| (c.truncate 16).zeroExtend 64 := by
    intro a b c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi]
  have hAssoc : ∀ (x y z : BitVec 64), x ||| (y ||| z) = (x ||| z) ||| y := fun x y z => by
    rw [BitVec.or_comm y z, ← BitVec.or_assoc, BitVec.or_comm]
  unfold Pure.packMetaFlags
  simp only [↓reduceIte, Nat.mod_eq_of_lt hLast, Nat.mod_eq_of_lt (show sc < 64 by omega)]
  dsimp only [lo16, w1]
  rw [hPgShl, hSplit, hAssoc, hHiMid, hLo, BitVec.or_comm]

end VerifiedLibraries.MallocngX86.AllocSlot
