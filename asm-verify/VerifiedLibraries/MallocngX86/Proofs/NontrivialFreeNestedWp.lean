/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeCertEnv
public import VerifiedLibraries.MallocngX86.Generated.X86.NontrivialFreeCert

import ProofLib.X86.ABI.Contract
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure
import VerifiedLibraries.MallocngX86.Proofs.Spec
import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers

/-!
# Nested-Group Recursive Unwind V5 WP Proofs (`NontrivialFreeNestedWp`)

Proves `nf_b74_nested_call_wp` and `nf_b47_nested_wp` (`B47..B74 -> call 5 10 -> B89`) in
parallel with `NontrivialFreeActivateWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.NontrivialFree

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.Generated.X86.NontrivialFreeCert
open scoped X86.SepNotation

/-! ## 4. Nested-Group Recursive Unwind Path (`B47..B74 -> call 5 10 -> B89`) -/

/-- Focus the 4-byte IB header `[gAddr - 4 .. gAddr)` (`[0, (pidx % 32) | 0xc0] ++ leBytes16 off16`)
    from `nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff` without
    losing ownership of the rest of the prefix. -/
private theorem nestedSlotPrefixSep_focus_hdr (pg : Pure.GroupDesc) (pidx poff : Nat) :
    let p := pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff)
    let off16 := pidx * (pg.stride / 16) + poff
    let b3 := BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8
    ∃ Fp : X86.SepProp,
      nestedSlotPrefixSep (pg.slotAddr pidx) pidx (pidx * (pg.stride / 16)) poff =
        (X86.ptsTo (p - 4#64) .full [0#8] ∗
         X86.ptsTo (p - 3#64) .full [b3] ∗
         X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗ Fp) := by
  intro p off16 b3
  have hHdrSplit :
      X86.ptsTo (p - 4#64) .full ([0#8, b3] ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16)) =
        (X86.ptsTo (p - 4#64) .full [0#8] ∗
         X86.ptsTo (p - 3#64) .full [b3] ∗
         X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16))) := by
    have hL : ([0#8, b3] ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16)) =
        ([0#8] ++ [b3]) ++ AsmCore.leBytes16 (BitVec.ofNat 16 off16) := rfl
    rw [hL, X86.ptsTo_append (by simp), X86.ptsTo_append (by simp)]
    have ha1 : (p - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = p - 3#64 := by
      simp only [List.length_singleton]; bv_omega
    have ha2 : (p - 4#64) + BitVec.ofNat 64 ([0#8] ++ [b3] : List (BitVec 8)).length = p - 2#64 := by
      simp only [List.length_append, List.length_singleton]; bv_omega
    rw [ha1, ha2]; sep_perm
  unfold nestedSlotPrefixSep
  by_cases h0 : poff = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    have hp0 : pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * 0) = pg.slotAddr pidx := by simp [Pure.UNIT]
    refine ⟨X86.emp, ?_⟩
    rw [X86.sepConj_emp]
    simpa [p, hp0, off16, b3] using hHdrSplit
  · have hne : (poff == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨X86.ptsTo (pg.slotAddr pidx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 poff)) ∗
            X86.ptsToUninit (pg.slotAddr pidx) (Pure.UNIT * poff - 4), ?_⟩
    dsimp only [p, off16, b3] at hHdrSplit ⊢
    rw [hHdrSplit]; sep_perm

private theorem slotAt_with_metaAddr (g : Pure.GroupDesc) (m : BitVec 64) (j : Nat)
    (s : Pure.SlotStatus) : SlotAt { g with metaAddr := m } j s = SlotAt g j s := by
  have hStr : ({ g with metaAddr := m } : Pure.GroupDesc).stride = g.stride := rfl
  have hSA : ({ g with metaAddr := m } : Pure.GroupDesc).slotAddr j = g.slotAddr j := by
    unfold Pure.GroupDesc.slotAddr; rw [hStr]
  have hSE : ({ g with metaAddr := m } : Pure.GroupDesc).slotEndAddr j = g.slotEndAddr j := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
  cases s <;> unfold SlotAt <;> dsimp only <;> rw [hStr, hSA, hSE]

private theorem slotAt_with_slots (g : Pure.GroupDesc) (sls : List Pure.SlotStatus) (j : Nat)
    (s : Pure.SlotStatus) : SlotAt { g with slots := sls } j s = SlotAt g j s := by
  have hStr : ({ g with slots := sls } : Pure.GroupDesc).stride = g.stride := rfl
  have hSA : ({ g with slots := sls } : Pure.GroupDesc).slotAddr j = g.slotAddr j := by
    unfold Pure.GroupDesc.slotAddr; rw [hStr]
  have hSE : ({ g with slots := sls } : Pure.GroupDesc).slotEndAddr j = g.slotEndAddr j := by
    unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
  cases s <;> unfold SlotAt <;> dsimp only <;> rw [hStr, hSA, hSE]

/-- `B74 -> call 5 10 [pg.metaAddr, pidx, ...] -> B89 -> B12`:
    tiny 5-atom leaf handling the recursive nested-group collapse and `free_meta` push. -/
private theorem nf_b74_nested_call_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 pPos' pidx poff : Nat}
    {g gM pg : Pure.GroupDesc} {v1 v4 v5 : Val} {FpgRest F : X86.SepProp}
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hvac1 : Pure.VacatedSlotState st1 pPos' pidx)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGMap0 : g.mapPages = 0)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGStride4 : 4 ≤ g.stride)
    (hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (hGNested64 : g.nestedBytes ≤ 2 ^ 64)
    (hGAddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff))
    (hPidx32 : pidx < 32)
    (hPFit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride)
    (hPStride64 : pg.stride ≤ 2 ^ 64)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hRepack :
      (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgRest) ⊢
        VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx)
    (hRecCall : x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args =>
          |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    (MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
     FpgRest ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 74
        [.int .w64 g.groupAddr, v1, .int .w64 g.metaAddr, .int .w64 pg.metaAddr, v4, v5] := by
  have vrf1 := extract_vacatedRingFacts hvac1
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hGmMeta, hGmGrp]
    have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
    rw [h16]; sep_perm
  obtain ⟨Fpref, hPrefOpen⟩ := nestedSlotPrefixSep_focus_hdr pg pidx poff
  have hSlotHdr3 : ∃ FslRest : X86.SepProp,
      SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) =
        (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ FslRest) := by
    refine ⟨X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
      X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))) ∗
      Fpref ∗
      activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
        (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes)), ?_⟩
    unfold SlotAt; dsimp only; rw [hPrefOpen, ← hGAddr]; sep_perm
  obtain ⟨FslRest, hSlotOpen3⟩ := hSlotHdr3
  have hGrpGOpen : GroupAt x86VmResources vg g =
      (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
       (GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) g.slots.zipIdx ∗
        (if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp))) := by
    unfold GroupAt X86.ptsToU64; dsimp only; simp only [show ¬(0 < g.mapPages) by omega, ↓reduceIte]
  rw [hGmOpen, hGrpGOpen, hSlotOpen3]
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg
    (L2.raiseFn .erased nontrivial_freeL1Fn nontrivial_freeL2Hints) ab _ _ onExit 74 _
  wp_erased_enter_l2; repeat wp_erased_pure1
  -- Load `g.groupAddr := [g.metaAddr + 16]`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
    rfl (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  -- Load `[g.groupAddr - 3]` (`= (pidx % 32) | 0xc0`)
  change (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := g.groupAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8])
    (by change g.groupAddr + 0xfffffffffffffffd#64 = g.groupAddr - 3#64; bv_omega)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure1
  -- Store `[g.groupAddr + 0] := 0#64`
  change (X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _) ⊢ _
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
    (a := g.groupAddr)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, 
    Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
  change (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 0#64) ∗ _) ⊢ _
  repeat wp_erased_pure1
  -- Collapse `GroupAt g` (`metaAddr = 0`) + `SlotAt pg pidx (.nestedGroup ...)` into `.free`
  have hPidxMask : BitVec.zeroExtend 32 (BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8) &&& 31#32 =
      BitVec.ofNat 32 pidx := by
    have hAll : ∀ i : Fin 32,
        BitVec.zeroExtend 32 (BitVec.ofNat 8 (i.1 % 32) ||| 0xc0#8) &&& 31#32 = BitVec.ofNat 32 i.1 := by decide
    exact hAll ⟨pidx, hPidx32⟩
  have hPidxZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pidx) = BitVec.ofNat 64 pidx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  let g0 : Pure.GroupDesc := { g with metaAddr := 0#64 }
  have hEqG0 : GroupAt x86VmResources vg g0 =
      (X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 0#64) ∗
       (GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) g.slots.zipIdx ∗
        (if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp))) := by
    have hStr : g0.stride = g.stride := rfl
    have hSE : g0.slotEndAddr g.lastIdx = g.slotEndAddr g.lastIdx := by
      unfold Pure.GroupDesc.slotEndAddr; rw [hStr]
    unfold GroupAt X86.ptsToU64; dsimp only [g0]
    simp only [show ¬(0 < g.mapPages) by omega, ↓reduceIte]
    have hFn : (fun p : Pure.SlotStatus × Nat => SlotAt { g with metaAddr := 0#64 } p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) :=
      funext fun p => slotAt_with_metaAddr g 0#64 p.2 p.1
    rw [hFn]
    have hStr' : ({ g with metaAddr := 0#64 } : Pure.GroupDesc).stride = g.stride := rfl
    have hSE' : ({ g with metaAddr := 0#64 } : Pure.GroupDesc).slotEndAddr g.lastIdx = g.slotEndAddr g.lastIdx := hSE
    rw [hStr', hSE']
    rfl
  have hCollapseG :
      GroupAt x86VmResources vg g0 ⊢ |==> X86.ptsToUninit g.groupAddr g.nestedBytes :=
    collapseAllFreeNestedGroup_sep g0 hGMap0 hGNestedFit hGStride4 hGNested64 hGSlotsLen hGAllFree
  have hCollapseSlot :
      (SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
       X86.ptsToUninit g.groupAddr g.nestedBytes) ⊢
      |==> SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) := by
    rw [hGAddr]
    exact nestedSlot_collapse_to_free pg pidx g.groupId g.nestedBytes poff hPFit hPStride64
  -- Invoke recursive `call 5 10 [pg.metaAddr, pidx, ...]` via `wpOps_call_erased_rule`
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hRecCall
    (F := MetaSlot gM ∗ F) ?_ ?_
  · change _ ⊢ (_ ∗ _)
    conv =>
      arg 2; arg 1
      simp only [envGetList, envGet, List.map, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, evalCorePureOp, evalBinOp, W.bits,
        hPidxMask, hPidxZ64]
    refine X86.Entails.trans (by
      rw [hEqG0, hSlotOpen3, hGmOpen]; sep_perm :
      _ ⊢ ((GroupAt x86VmResources vg g0 ∗
            (SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗ FpgRest)) ∗
           (MetaSlot gM ∗ F))) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapseG) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.Entails.trans (X86.bupd_mono ?_) (X86.bupd_idemp _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗
            X86.ptsToUninit g.groupAddr g.nestedBytes) ∗ FpgRest)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCollapseSlot) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
    refine X86.bupd_mono ?_
    refine X86.Entails.trans hRepack ?_
    exact X86.pure_sepConj_intro_left (by simp) X86.Entails.rfl
  · intro retsR
    rcases retsR with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)
    · cases r0 with
      | int w0 miBase =>
        cases w0 with
        | w64 =>
          cases r1 with
          | int w1 miLen =>
            cases w1 with
            | w64 =>
              refine ProofLib.V4.Tactics.wpOps_nil_erased ?_
              simp only [wpTerm, envGetList]
              dsimp only [nfPostStepStrong]
              change (_ ∗ _) ⊢ _
              rw [X86.sepExists_sepConj_left]
              refine X86.sepExists_elim fun st2 => ?_
              rw [X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun ⟨⟨unmapPages, hMiEq, hMiLt, hCall2⟩, hFresh2⟩ => ?_
              rw [X86.sepConj_assoc, X86.sepConj_assoc]
              refine X86.pure_sepConj_elim_left fun ⟨hInv2, hVa2⟩ => ?_
              have ⟨hGNotFmr2, hGNotGrps2⟩ := hFresh2 g.metaAddr hGNotFmr hGNotGrps
              have hInit2 : st2.initDone = 1 := by
                have hInit1 : st1.initDone = 1 := vrf1.hinit1
                by_cases h0 : st2.initDone = 0
                · exfalso
                  have hMaNil := (hInv2.2.2.2.2.2.2.2.2.1 h0).2.2.2.2.1
                  rw [hCall2.metaAreas_eq] at hMaNil
                  obtain ⟨ma', hma'M, _⟩ := hGMa
                  rw [hMaNil] at hma'M; simp at hma'M
                · have := hInv2.1; omega
              have hGMa2 : ∃ ma ∈ st2.metaAreas, ∃ k < ma.carvedSlots,
                  g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
                rw [hCall2.metaAreas_eq]; exact hGMa
              have hPushInv := Pure.pushFreeMeta_inv hInv2 hInit2 hGNe0 hGMa2 hGNotFmr2 hGNotGrps2
              have hNz2 : ∀ m ∈ st2.freeMetaRing, m ≠ 0#64 :=
                fun m hm => (hInv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm).1
              rw [← hGmMeta]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (MetaSlot gM ∗
                     AllocCtx (pl.atomAddr malloc_contextAtomId) st2 ∗
                     FreeMetaRingSep st2.freeMetaRing ∗ _)) ?_
              refine nf_b89_free_meta_wp hSym6 hNz2 ?_
              rw [hGmMeta]
              let st3 := Pure.pushFreeMetaState st2 g.metaAddr
              dsimp only [nfPostStepStrong]
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st3))
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
                ⟨⟨unmapPages, hMiEq, hMiLt,
                  nf_callPost_nested hgPos0 hgEq hvac1.1 hPushInv.1 (x86VaBounds_pushFreeMeta hVa2)
                    hGMap0 hSt0Rel hCall2⟩,
                 fun m hnf0 hng0 => by
                   have ⟨hnf1, hng1, hneG⟩ := hSt0Rel.fresh m hnf0 hng0
                   have ⟨hnf2, hng2⟩ := hFresh2 m hnf1 hng1
                   refine ⟨?_, by dsimp only [st3, Pure.pushFreeMetaState]; exact hng2⟩
                   dsimp only [st3, Pure.pushFreeMetaState]
                   cases hR2 : st2.freeMetaRing with
                   | nil => simpa using hneG
                   | cons a l =>
                     rw [hR2] at hnf2
                     simp only [List.mem_append, List.mem_singleton, not_or]
                     exact ⟨hnf2, hneG⟩⟩ X86.Entails.rfl))
              refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
                (X86.pure_sepConj_intro_left ⟨hPushInv.1, x86VaBounds_pushFreeMeta hVa2⟩ X86.Entails.rfl)))
              have hGrps3 : st3.groups = st2.groups := rfl
              have hMa3 : st3.metaAreas = st2.metaAreas := rfl
              have hSec3 : st3.secret = st2.secret := rfl
              have hBrk3 : X86.brkOwn st3.brkStart st3.brkCur = X86.brkOwn st2.brkStart st2.brkCur := rfl
              rw [hGrps3, hMa3, hSec3, hBrk3]; sep_perm
            | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                    (X86.pure_sepConj_elim_left False.elim)
          | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                  (X86.pure_sepConj_elim_left False.elim)
        | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
                (X86.pure_sepConj_elim_left False.elim)
      | _ => exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
              (X86.pure_sepConj_elim_left False.elim)
    · exact X86.Entails.trans (X86.sepConj_mono_left _ (by simp [nfPostStepStrong]; exact X86.Entails.rfl))
        (X86.pure_sepConj_elim_left False.elim)

private theorem nf_b47_to_b56_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {gMeta gAddr pgAddr pgMeta : BitVec 64} {pidx off16 : Nat} {v3 : Val} {F : X86.SepProp}
    (hPidx32 : pidx < 32)
    (hOff16Lt65536 : off16 < 65536)
    (hGAlign16 : gAddr.toNat % 16 = 0)
    (hPgBackAddr : gAddr - BitVec.signExtend 64 (BitVec.ofNat 32 off16 <<< 4) - 16#64 = pgAddr)
    (hToB56 :
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gAddr - 4#64) .full [0#8] ∗
       X86.ptsTo (gAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (gAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
       X86.ptsTo pgAddr .full (AsmCore.leBytes64 pgMeta) ∗
       X86.ptsTo (pgMeta + 16#64) .full (AsmCore.leBytes64 pgAddr) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 56
          [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gAddr, .int .w64 gMeta,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
           .int .w64 pgMeta, .int .w64 (BitVec.ofNat 64 pidx), v3]) :
    (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (gAddr - 4#64) .full [0#8] ∗
     X86.ptsTo (gAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
     X86.ptsTo (gAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
     X86.ptsTo pgAddr .full (AsmCore.leBytes64 pgMeta) ∗
     X86.ptsTo (pgMeta + 16#64) .full (AsmCore.leBytes64 pgAddr) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 47
        [.int .w64 gMeta, v3] := by
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg
    (L2.raiseFn .erased nontrivial_freeL1Fn nontrivial_freeL2Hints) ab post post onExit 47 _
  -- B47: load `gAddr` from `[gMeta + 16]`, check `(gAddr &&& 0x0f) == 0` -> B49
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := gMeta + 16#64) (dq := .full) (bs := AsmCore.leBytes64 gAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  have hAlign0 : ((BitVec.setWidth 8 gAddr &&& 15#8) == 0#8) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h15 : 15 % 256 = 15 := rfl
    rw [h15, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have : gAddr.toNat % 256 % 16 = gAddr.toNat % 16 := by omega
    rw [this, hGAlign16]
  wp_erased_term
  -- B49: load `[gAddr - 3]`, `[gAddr - 2]`, `[gAddr - 4]` (`= 0`) -> B54
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := gAddr - 3#64) (dq := .full) (bs := [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, W.bits]; exact (BitVec.sub_eq_add_neg gAddr 3#64).symm)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := gAddr - 2#64) (dq := .full) (bs := AsmCore.leBytes16 (BitVec.ofNat 16 off16))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, W.bits]; exact (BitVec.sub_eq_add_neg gAddr 2#64).symm)
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gAddr - 4#64) .full [0#8] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := gAddr - 4#64) (dq := .full) (bs := [0#8])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, W.bits]; exact (BitVec.sub_eq_add_neg gAddr 4#64).symm)
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure1
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  have hPidxMask : BitVec.zeroExtend 32 (BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8) &&& 31#32 =
      BitVec.ofNat 32 pidx := by
    have hAll : ∀ i : Fin 32,
        BitVec.zeroExtend 32 (BitVec.ofNat 8 (i.1 % 32) ||| 0xc0#8) &&& 31#32 = BitVec.ofNat 32 i.1 := by decide
    exact hAll ⟨pidx, hPidx32⟩
  have hPidxZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 pidx) = BitVec.ofNat 64 pidx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hOffTr32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) = BitVec.ofNat 32 off16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  -- B54: compute `pgAddr`, load `pgMeta := [pgAddr]`, load `[pgMeta + 16]` (`= pgAddr`) -> B56
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo pgAddr .full (AsmCore.leBytes64 pgMeta) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pgAddr) (dq := .full) (bs := AsmCore.leBytes64 pgMeta)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, Val.as64, W.bits, BitVec.truncate, hOffTr32]
      rw [← hPgBackAddr]; bv_omega)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pgMeta + 16#64) .full (AsmCore.leBytes64 pgAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pgMeta + 16#64) (dq := .full) (bs := AsmCore.leBytes64 pgAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  wp_erased_term
  have hPgBackEq : (gAddr - BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) <<< 4) - 16#64 == pgAddr) = true := by
    rw [beq_iff_eq, hOffTr32]; exact hPgBackAddr
  simp only [W.bits, BitVec.truncate, show (4#32).toNat % 32 = 4 from rfl,
    hPgBackEq, hPidxMask, hPidxZ64, ↓reduceIte]
  refine X86.Entails.trans ?_ hToB56
  sep_perm

private theorem nf_b56_to_b64_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {gAddr gMeta pgMeta maBase secret : BitVec 64}
    {availMask freedMask : BitVec 32}
    {pidx off16 lastIdx sc mapPages : Nat} {freeable : Bool} {v3 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hPidx32 : pidx < 32) (hLast32 : lastIdx < 32) (hPidxLe : pidx ≤ lastIdx)
    (hAvF : availMask.getLsbD pidx = false) (hFmF : freedMask.getLsbD pidx = false)
    (hMaCheckAddr : pgMeta &&& 0xfffffffffffff000#64 = maBase)
    (hToB64 :
      (X86.ptsTo (pgMeta + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗
       X86.ptsTo (pgMeta + 24#64) .full (AsmCore.leBytes32 availMask) ∗
       X86.ptsTo (pgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 secret) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secret) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 64
          [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gAddr, .int .w64 gMeta,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
           .int .w64 pgMeta, v3]) :
    (X86.ptsTo (pgMeta + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗
     X86.ptsTo (pgMeta + 24#64) .full (AsmCore.leBytes32 availMask) ∗
     X86.ptsTo (pgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 secret) ∗
     X86.ptsTo maBase .full (AsmCore.leBytes64 secret) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 56
        [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gAddr, .int .w64 gMeta,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
         .int .w64 pgMeta, .int .w64 (BitVec.ofNat 64 pidx), v3] := by
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg
    (L2.raiseFn .erased nontrivial_freeL1Fn nontrivial_freeL2Hints) ab post post onExit 56 _
  have hPidxTr32 : BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx := by
    apply BitVec.eq_of_toNat_eq; simp
  have hPidxMod32 : (BitVec.ofNat 32 pidx).toNat % 32 = (BitVec.ofNat 32 pidx).toNat := by
    simp; omega
  -- B56: load `lo8(flags)` at `pgMeta + 32`, verify `pidx <= lastIdx` -> B58
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine nf_load_u64_lo8 (base := pgMeta + 32#64) (dq := .full)
    (v := Pure.packMetaFlags lastIdx freeable sc mapPages)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure1
  wp_erased_term
  have hPgLastLo : BitVec.zeroExtend 32
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).truncate 8) &&& 31#32 =
      BitVec.ofNat 32 lastIdx := by
    have h8 := packMetaFlags_lastIdx (lastIdx := lastIdx) (freeable := freeable)
      (sc := sc) (mapPages := mapPages) hLast32
    have hEq (v : BitVec 8) : BitVec.zeroExtend 32 v &&& 31#32 = BitVec.zeroExtend 32 (v &&& 31#8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, decide_true, Bool.true_and]
      by_cases h8i : i < 8
      · simp [h8i]
      · have h31 : (31 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 8)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h8i, h31]
    rw [hEq, h8]; bv_omega
  have hSleLast : BitVec.sle (BitVec.ofNat 32 pidx) (BitVec.ofNat 32 lastIdx) = true := by
    have hAll : ∀ a b : Fin 32, a.1 ≤ b.1 → BitVec.sle (BitVec.ofNat 32 a.1) (BitVec.ofNat 32 b.1) = true := by decide
    exact hAll ⟨pidx, hPidx32⟩ ⟨lastIdx, hLast32⟩ hPidxLe
  simp only [BitVec.truncate, hPgLastLo, hPidxTr32, hSleLast, ↓reduceIte]
  -- B58: load `availMask` (`+24`), verify `(availMask >>> pidx) &&& 1 == 0` -> B60
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pgMeta + 24#64) .full (AsmCore.leBytes32 availMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pgMeta + 24#64) (dq := .full) (bs := AsmCore.leBytes32 availMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  wp_erased_term
  have hAvBit0 : (((availMask >>> (BitVec.ofNat 32 pidx).toNat) &&& 1#32) == 0#32) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pidx < 2 ^ 32), show (1 : Nat) % 4294967296 = 1 from rfl]
    have htb : availMask.toNat.testBit pidx = false := by simpa [BitVec.getLsbD] using hAvF
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (availMask.toNat / 2 ^ pidx) % 2 = 0 := by
      by_cases h0 : (availMask.toNat / 2 ^ pidx) % 2 = 1
      · simp [h0] at htb
      · omega
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hmod]
  simp only [W.bits, BitVec.truncate, hPidxTr32, hPidxMod32, hAvBit0, ↓reduceIte]
  -- B60: load `freedMask` (`+28`), verify `(freedMask >>> pidx) &&& 1 == 0` -> B62
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := pgMeta + 28#64) (dq := .full) (bs := AsmCore.leBytes32 freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  wp_erased_term
  have hFmBit0 : (((freedMask >>> (BitVec.ofNat 32 pidx).toNat) &&& 1#32) == 0#32) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pidx < 2 ^ 32), show (1 : Nat) % 4294967296 = 1 from rfl]
    have htb : freedMask.toNat.testBit pidx = false := by simpa [BitVec.getLsbD] using hFmF
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    have hmod : (freedMask.toNat / 2 ^ pidx) % 2 = 0 := by
      by_cases h0 : (freedMask.toNat / 2 ^ pidx) % 2 = 1
      · simp [h0] at htb
      · omega
    rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hmod]
  simp only [W.bits, BitVec.truncate, hPidxTr32, hPidxMod32, hFmBit0, ↓reduceIte]
  -- B62: load `ctx.secret` (`symAddr 1`) and `ma.check` (`pgMeta &&& -4096`), verify equal -> B64
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId) (dq := .full) (bs := AsmCore.leBytes64 secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym1])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo maBase .full (AsmCore.leBytes64 secret) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := maBase) (dq := .full) (bs := AsmCore.leBytes64 secret)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]; exact hMaCheckAddr)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  refine X86.Entails.trans ?_ hToB64
  sep_perm

private theorem nf_b64_to_b74_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {gAddr gMeta pgMeta : BitVec 64}
    {pidx off16 lastIdx sc mapPages : Nat} {freeable : Bool} {v3 : Val} {F : X86.SepProp}
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hPidx32 : pidx < 32) (hLast32 : lastIdx < 32) (hSc48 : sc < 48)
    (hOff16Lt65536 : off16 < 65536)
    (hOffGe : pidx * Pure.sizeClassUnits sc ≤ off16)
    (hOffLt : off16 < (pidx + 1) * Pure.sizeClassUnits sc)
    (hMpCheck : 0 < mapPages →
      mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧ 16 * off16 + 16 ≤ mapPages * 4096)
    (hToB74 : ∀ (v1 v4 v5 : Val),
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pgMeta + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 74
          [.int .w64 gAddr, v1, .int .w64 gMeta, .int .w64 pgMeta, v4, v5]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     X86.ptsTo (pgMeta + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 64
        [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gAddr, .int .w64 gMeta,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)),
         .int .w64 pgMeta, v3] := by
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg
    (L2.raiseFn .erased nontrivial_freeL1Fn nontrivial_freeL2Hints) ab post post onExit 64 _
  have hPidxTr32 : BitVec.setWidth 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx := by
    apply BitVec.eq_of_toNat_eq; simp
  have hOffTr32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) = BitVec.ofNat 32 off16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  -- B64: load `lo16(flags)` (`+32`), extract `sc < 48` -> B65
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pgMeta + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗ _)) ?_
  refine nf_load_u64_lo16 (base := pgMeta + 32#64) (dq := .full)
    (v := Pure.packMetaFlags lastIdx freeable sc mapPages)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64]) ?_
  repeat wp_erased_pure1
  wp_erased_term
  have hPgScIns := packMetaFlags_sc_insert16 (lastIdx := lastIdx) (freeable := freeable)
    (sc := sc) (mapPages := mapPages) hLast32 (by omega)
  dsimp only [W.bits] at hPgScIns
  have hNotUgt47 : (47#8).ult (BitVec.setWidth 8 (BitVec.ofNat 32 sc)) = false := by
    have hAll : ∀ s : Fin 48, (47#8).ult (BitVec.setWidth 8 (BitVec.ofNat 32 s.1)) = false := by decide
    exact hAll ⟨sc, hSc48⟩
  simp only [W.bits, BitVec.truncate, show (6#16).toNat % 16 = 6 from rfl] at hPgScIns ⊢
  simp only [hPgScIns, hNotUgt47, Bool.false_eq_true, ↓reduceIte]
  -- B65: load `size_classes[sc]` via `rodata_size_classes_u16`, verify `off16 >= pidx * units` -> B67
  have hDupSc : RODataAtomLoaded malloc_size_classesAtom pl ⊢
      (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
         (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
       RODataAtomLoaded malloc_size_classesAtom pl) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (RODataAtomLoaded malloc_size_classesAtom pl)))
      (X86.sepConj_mono_left _ (rodata_size_classes_u16 pl hSc48))
  refine X86.Entails.trans (by sep_perm : _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hDupSc) ?_
  have hScAddr : pl.atomAddr malloc_size_classesAtomId +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc)) &&& 63#32) <<< 1) =
      pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc) := by
    have hAll : ∀ s : Fin 48,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 s.1)) &&& 63#32) <<< 1 =
          BitVec.ofNat 64 (2 * s.1) := by decide
    rw [hAll ⟨sc, hSc48⟩]
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w16)
    (a := pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) (dq := .discarded)
    (bs := AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.as64, W.bits, show x86V4Arch.symAddr envCtx 2 = pl.atomAddr malloc_size_classesAtomId from hSym2,
        show BitVec.ofInt 64 (Int.ofNat 0) = 0#64 from rfl, BitVec.add_zero,
        show (1#64).toNat % 64 = 1 from rfl, hScAddr])
    (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w16]
  repeat wp_erased_pure1
  wp_erased_term
  have hUnitsLt : Pure.sizeClassUnits sc < 65536 := by
    have hAll : ∀ s : Fin 48, Pure.sizeClassUnits s.1 < 65536 := by decide
    exact hAll ⟨sc, hSc48⟩
  have hUnitsZ32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) =
      BitVec.ofNat 32 (Pure.sizeClassUnits sc) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hSgeLow : BitVec.sle (BitVec.ofNat 32 pidx * BitVec.ofNat 32 (Pure.sizeClassUnits sc))
      (BitVec.ofNat 32 off16) = true := by
    rw [BitVec.sle, decide_eq_true_eq]
    have hProdLt : pidx * Pure.sizeClassUnits sc < 2 ^ 31 := by
      have : pidx * Pure.sizeClassUnits sc ≤ 32 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hMulEq : (BitVec.ofNat 32 pidx * BitVec.ofNat 32 (Pure.sizeClassUnits sc)).toNat =
        pidx * Pure.sizeClassUnits sc := by
      simp [BitVec.toNat_mul]; omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [hMulEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 32),
      show 2 * (pidx * Pure.sizeClassUnits sc) < 2 ^ 32 by omega,
      show 2 * off16 < 2 ^ 32 by omega, ↓reduceIte]
    omega
  simp only [W.bits, BitVec.truncate, hOffTr32, hUnitsZ32, hPidxTr32, hSgeLow, ↓reduceIte]
  -- B67: verify `off16 < (pidx + 1) * units` -> B71
  wp_erased_enter_l2
  repeat wp_erased_pure1
  wp_erased_term
  have hSltHi : BitVec.slt (BitVec.ofNat 32 off16)
      ((BitVec.ofNat 32 pidx + 1#32) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)) = true := by
    rw [BitVec.slt, decide_eq_true_eq]
    have hProdLt : (pidx + 1) * Pure.sizeClassUnits sc < 2 ^ 31 := by
      have : (pidx + 1) * Pure.sizeClassUnits sc ≤ 32 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hMulEq : ((BitVec.ofNat 32 pidx + 1#32) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)).toNat =
        (pidx + 1) * Pure.sizeClassUnits sc := by
      have hA : BitVec.ofNat 32 pidx + 1#32 = BitVec.ofNat 32 (pidx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hA]; simp [BitVec.toNat_mul]; omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [hMulEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 32),
      show 2 * ((pidx + 1) * Pure.sizeClassUnits sc) < 2 ^ 32 by omega,
      show 2 * off16 < 2 ^ 32 by omega, ↓reduceIte]
    omega
  have hUnitsTr32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) =
      BitVec.ofNat 32 (Pure.sizeClassUnits sc) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [W.bits, BitVec.truncate, hOffTr32, hUnitsTr32, hPidxTr32, hSltHi, ↓reduceIte]
  -- B71: load `flags` (`+32`), drop duplicated rodata slice, dispatch `mapPages = 0` vs `> 0`
  wp_erased_enter_l2; repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pgMeta + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pgMeta + 32#64) (dq := .full)
    (bs := AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  wp_erased_term
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
         (RODataAtomLoaded malloc_size_classesAtom pl ∗
          X86.ptsTo (pgMeta + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags lastIdx freeable sc mapPages)) ∗ F))) ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  by_cases hMp0 : mapPages = 0
  · have hHi0 : (Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64) = 0#64 := by
      rw [packMetaFlags_mapBytes, hMp0]
    simp only [hHi0, beq_self_eq_true, ↓reduceIte]
    exact hToB74 _ _ _
  · have hMpPos : 0 < mapPages := by omega
    obtain ⟨hMpLim, hMpFit⟩ := hMpCheck hMpPos
    have hHiEq : (Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64) =
        BitVec.ofNat 64 (mapPages * 4096) := packMetaFlags_mapBytes
    have hHiNe : (Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64 == 0#64) = false := by
      rw [hHiEq]; exact beq_false_of_ne fun h => by
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by unfold Pure.PURE_USER_VA_LIMIT at hMpLim; omega)] at ht; omega
    simp only [hHiNe, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    repeat wp_erased_pure1
    wp_erased_term
    have hUleMp : BitVec.ule (BitVec.signExtend 64 (BitVec.ofNat 32 off16))
        ((BitVec.ofNat 64 (mapPages * 4096) >>> 4) - 1#64) = true := by
      rw [BitVec.ule, decide_eq_true_eq]
      have hSextOff : (BitVec.signExtend 64 (BitVec.ofNat 32 off16)).toNat = off16 := by
        have hmsb : (BitVec.ofNat 32 off16).msb = false := by
          rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
        rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
        simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hRhs : ((BitVec.ofNat 64 (mapPages * 4096) >>> 4) - 1#64).toNat = mapPages * 256 - 1 := by
        have hSh : (BitVec.ofNat 64 (mapPages * 4096) >>> 4).toNat = mapPages * 256 := by
          simp [BitVec.toNat_ushiftRight]
          rw [Nat.mod_eq_of_lt (by unfold Pure.PURE_USER_VA_LIMIT at hMpLim; omega), Nat.shiftRight_eq_div_pow]; omega
        rw [BitVec.toNat_sub, hSh]; simp; omega
      rw [hSextOff, hRhs]; omega
    simp only [W.bits, BitVec.truncate, ↓reduceIte,
      show (4#64).toNat % 64 = 4 from rfl,
      hOffTr32, hHiEq, hUleMp]
    exact hToB74 _ _ _

/-- `B47..B74 -> call 5 10 [pg.metaAddr, pidx, ...] -> B89 -> B12`:
    walks inlined `get_meta(g.groupAddr)` on the parent slot `(pg, pidx, poff)`, zeroes
    `g->meta` (`[g.groupAddr + 0] := 0`), collapses the all-free nested group `g` into
    `SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff)))`, recursively invokes
    `nontrivial_free(pg.metaAddr, pidx)` via `hRecCall`, and pushes `g.metaAddr` onto
    `freeMetaRing` in `B89`. -/
public theorem nf_b47_nested_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat}
    {st0 st1 : Pure.MallocngState} {gPos0 pPos' pidx poff : Nat}
    {g gM pg : Pure.GroupDesc} {v3 : Val} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr malloc_size_classesAtomId)
    (hSym6 : envCtx.symAddr 6 = pl.atomAddr malloc_contextAtomId + 16#64)
    (hgPos0 : gPos0 < st0.groups.length) (hgEq : g = st0.groups[gPos0]'hgPos0)
    (hvac1 : Pure.VacatedSlotState st1 pPos' pidx)
    (hVa1 : X86VaBounds st1)
    (hGmMeta : gM.metaAddr = g.metaAddr)
    (hGmGrp : gM.groupAddr = g.groupAddr)
    (hGMap0 : g.mapPages = 0)
    (hGAlign16 : g.groupAddr.toNat % 16 = 0)
    (hGAllFree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (_hGLast32 : g.lastIdx < 32)
    (hGSlotsLen : g.slots.length = g.lastIdx + 1)
    (hGStride4 : 4 ≤ g.stride)
    (hGNestedFit : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes)
    (hGNested64 : g.nestedBytes ≤ 2 ^ 64)
    (hGAddr : g.groupAddr = pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff))
    (hpidx_lt : pidx < pg.slots.length)
    (hPgEq : st1.groups[pPos']'hvac1.1 =
      { pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) })
    (hPgSl : pg.slots[pidx]'hpidx_lt = .nestedGroup g.groupId g.nestedBytes poff)
    (hPgSc48 : pg.sc < 48)
    (hPoff255 : poff ≤ 255)
    (hPFit : 16 * poff + g.nestedBytes + 4 ≤ pg.stride)
    (hPStride64 : pg.stride ≤ 2 ^ 64)
    (hGNotFmr : g.metaAddr ∉ st1.freeMetaRing)
    (hGNotGrps : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hGMa : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hGNe0 : g.metaAddr ≠ 0#64)
    (hSt0Rel : NfNestedSt0Rel st0 st1 g)
    (hRecCall : x86V4Arch.hasCall envCtx 5 ccSysv6Ret2
      { cc := ccSysv6Ret2
        pre := fun args =>
          |==> (match args with
          | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
            ⌜aMeta = pg.metaAddr ∧ aIdx = BitVec.ofNat 64 pidx⌝ ∗
            VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx
          | _ => ⌜False⌝)
        post := fun _ rets => nfPostStepStrong vg pl physAvail slotsAvail st1 pPos' hvac1.1 rets }) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
     MetaSlot gM ∗
     GroupAt x86VmResources vg g ∗
     sepList MetaSlot st1.groups ∗
     GroupAt x86VmResources vg pg ∗
     sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        (fun rets => |==> (nfPostStepStrong vg pl physAvail slotsAvail st0 gPos0 hgPos0 rets ∗ F))
        onExit 47 [.int .w64 g.metaAddr, v3] := by
  have vrf1 := extract_vacatedRingFacts hvac1
  have hPgMetaEq : (st1.groups[pPos']'hvac1.1).metaAddr = pg.metaAddr := by rw [hPgEq]
  have hPgGrpEq : (st1.groups[pPos']'hvac1.1).groupAddr = pg.groupAddr := by rw [hPgEq]
  have hPgLast32 : pg.lastIdx < 32 := by have := vrf1.hlast32; rw [hPgEq] at this; exact this
  have hPidxLe : pidx ≤ pg.lastIdx := by have := vrf1.hidx_le; rw [hPgEq] at this; exact this
  have hPidx32 : pidx < 32 := by omega
  have hPgAvF : pg.availMask.getLsbD pidx = false := by have := vrf1.hav_false; rw [hPgEq] at this; exact this
  have hPgFmF : pg.freedMask.getLsbD pidx = false := by have := vrf1.hfm_false; rw [hPgEq] at this; exact this
  have hPgSlLen : pg.slots.length = pg.lastIdx + 1 := by
    have := vrf1.hslots_len; rw [hPgEq] at this; simpa using this
  -- Extract `pg`'s GroupWf / MetaArea / stride facts from `hvac1`
  have hPgFacts :
      (∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots, pg.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
        ma.base.toNat % 4096 = 0 ∧ ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
      pg.stride % 16 = 0 ∧
      (0 < pg.mapPages → pg.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧ 16 + (pg.lastIdx + 1) * pg.stride ≤ pg.mapPages * 4096) ∧
      (pg.lastIdx = 0 → 0 < pg.mapPages → 28 ≤ pg.sc ∨ (pg.sc = 27 ∧ pg.mapPages = 1)) ∧
      ((pg.lastIdx + 1) * pg.stride ≤ 0xfffff ∨ pg.lastIdx = 0) := by
    obtain ⟨hp1, _, _, req1, off1, _, hinv1⟩ := hvac1
    let pg1 := st1.groups[pPos']'hp1
    let pgw : Pure.GroupDesc := { pg1 with slots := pg1.slots.set pidx (.userAlloc st1.nextAllocId req1 off1) }
    have hwd : Pure.withDummyUserAlloc st1 pPos' pidx req1 off1 =
        { st1 with groups := st1.groups.set pPos' pgw, nextAllocId := st1.nextAllocId + 1 } := by
      simp [Pure.withDummyUserAlloc, hp1, pg1, pgw]
    rw [hwd] at hinv1
    have h21 := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h27 := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h32c := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmem : pgw ∈ st1.groups.set pPos' pgw := List.mem_of_getElem (i := pPos') (h := by simp [hp1]) (by simp)
    have hwf := h27 pgw hmem
    obtain ⟨_, _, ⟨ma, hma, k, hk, hmaEq⟩, _, _, _, _, _, _, _, _, hmpPos, _, _, hlimF, _⟩ := hwf
    have hmaInv := h21 ma hma
    have hsc_or : pg.sc < 48 ∨ 0 < pg.mapPages := Or.inl hPgSc48
    have hStrEq : pgw.stride = pg.stride := by dsimp only [pgw, pg1]; rw [hPgEq]; rfl
    have hSng := h32c pgw hmem
    refine ⟨⟨ma, hma, k, hk, ?_, hmaInv.2.1, hmaInv.2.2.2.2⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only [pgw, pg1] at hmaEq; rw [hPgEq] at hmaEq; exact hmaEq
    · exact Pure.groupStride_mod16 hsc_or
    · intro hpos
      have hmp := hmpPos (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hpos)
      have hmpLim : pg.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
        have h := hmp.2.2.2.2; dsimp only [pgw, pg1] at h; rw [hPgEq] at h; dsimp only at h; omega
      have hmpFit : 16 + (pg.lastIdx + 1) * pg.stride ≤ pg.mapPages * 4096 := by
        have h := hmp.2.2.2.1; rw [hStrEq] at h; dsimp only [pgw, pg1] at h; rw [hPgEq] at h; exact h
      exact ⟨hmpLim, hmpFit⟩
    · intro hl0 hpos
      have := hSng (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hPgSc48)
        (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hl0)
        (by dsimp only [pgw, pg1]; rw [hPgEq]; exact hpos)
      dsimp only [pgw, pg1] at this; rw [hPgEq] at this; exact this
    · dsimp only [pgw, pg1] at hlimF; rw [hPgEq] at hlimF; exact hlimF
  obtain ⟨⟨ma, hmaMem, kMa, hkMa, hPgMaAddr, hMaAlign, hMaLim⟩, hPgStrMod16, hPgMpBounds, hPgSng28, hPgLimF⟩ := hPgFacts
  have hPoffLtU : poff < Pure.sizeClassUnits pg.sc :=
    Pure.userAlloc_off_lt_units_of_le258 hPgSc48 hPgSng28 (by omega) hPFit
  let off16 := pidx * (pg.stride / 16) + poff
  have hOff16Eq : off16 = pidx * Pure.sizeClassUnits pg.sc + poff := by
    dsimp only [off16]
    by_cases hSingle : pg.lastIdx = 0 ∧ 0 < pg.mapPages
    · have hp0 : pidx = 0 := by omega
      simp [hp0]
    · have hOr : pg.lastIdx ≠ 0 ∨ pg.mapPages = 0 := by omega
      have hStr := Pure.groupStride_multi_slot hPgSc48 hOr
      have hDiv : pg.stride / 16 = Pure.sizeClassUnits pg.sc := by
        dsimp only [Pure.GroupDesc.stride]; rw [hStr]; unfold Pure.sizeClassStride Pure.UNIT; omega
      rw [hDiv]
  have hMulOff16 : 16 * off16 = pidx * pg.stride + 16 * poff := by
    dsimp only [off16]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 pidx, Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hPgStrMod16)]
  have hOff16Lt65536 : off16 < 65536 := by
    by_cases hl0 : pg.lastIdx = 0
    · have hp0 : pidx = 0 := by omega
      have hU : Pure.sizeClassUnits pg.sc ≤ 8191 := Pure.sizeClassUnits_le hPgSc48
      simp [off16, hp0]; omega
    · have hF : (pg.lastIdx + 1) * pg.stride ≤ 0xfffff := by rcases hPgLimF with h | h; exact h; omega
      have hPoffStride : 16 * poff ≤ pg.stride := by omega
      have h2 : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  have hPgBackAddr :
      g.groupAddr - BitVec.signExtend 64 (BitVec.ofNat 32 off16 <<< 4) - 16#64 = pg.groupAddr := by
    rw [hGAddr]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
    have hSext : BitVec.signExtend 64 (BitVec.ofNat 32 off16 <<< 4) = BitVec.ofNat 64 (16 * off16) := by
      have hsh : BitVec.ofNat 32 off16 <<< 4 = BitVec.ofNat 32 (16 * off16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      rw [hsh]
      have hmsb : (BitVec.ofNat 32 (16 * off16)).msb = false := by
        rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hSext, hMulOff16]; bv_omega
  -- Open `MetaSlot gM` (+16 for `g.groupAddr`), `MetaSlot pg`, `GroupAt pg`, `MetaAreaAt ma`, `AllocCtx` secret
  have hGmOpen : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
        X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
          (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages))) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    rw [hGmMeta, hGmGrp]
    have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
    rw [h16]; sep_perm
  have hPgGrpSplit := groupAt_extract_slot (vm := x86VmResources) (vg := vg) hpidx_lt
  rw [hPgSl] at hPgGrpSplit
  obtain ⟨Fpref, hPrefOpen⟩ := nestedSlotPrefixSep_focus_hdr pg pidx poff
  have hPgMetaSplit := sepList_extract MetaSlot st1.groups pPos' hvac1.1
  have hPgMetaEqSlot : MetaSlot (st1.groups[pPos']'hvac1.1) = MetaSlot pg := by
    rw [hPgEq]; unfold MetaSlot; rfl
  rw [hPgMetaEqSlot] at hPgMetaSplit
  have hPgMOpen : MetaSlot pg =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
       X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
       X86.ptsTo (pg.metaAddr + 32#64) .full
         (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
       X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg.prevMeta ∗
       X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg.nextMeta) := by
    unfold MetaSlot X86.ptsToU64 X86.ptsToU32
    have h16 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = pg.metaAddr + 16#64 := rfl
    have h24 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = pg.metaAddr + 24#64 := rfl
    have h28 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = pg.metaAddr + 28#64 := rfl
    have h32 : pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = pg.metaAddr + 32#64 := rfl
    rw [h16, h24, h28, h32]; sep_perm
  obtain ⟨maPos, hmaPos, rfl⟩ := List.mem_iff_getElem.mp hmaMem
  have hMaSplit := sepList_extract (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas maPos hmaPos
  have hMaCheckAddr : pg.metaAddr &&& 0xfffffffffffff000#64 = (st1.metaAreas[maPos]'hmaPos).base := by
    rw [hPgMaAddr]
    have hOffLt : 24 + 40 * kMa < 4096 := by unfold Pure.META_AREA_NSLOTS at hMaLim; omega
    have hMaskBits : ∀ i : Fin 64, (0xfffffffffffff000#64 : BitVec 64).getLsbD i.val = decide (12 ≤ i.val) := by decide
    have hMaskEq : ∀ x : BitVec 64, x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
      intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi64
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        hMaskBits ⟨i, hi64⟩, hi64, decide_true, Bool.true_and]
      by_cases hi : i < 12
      · simp [hi, show ¬(12 ≤ i) by omega]
      · simp [hi, show 12 ≤ i by omega, Nat.add_sub_cancel' (by omega : 12 ≤ i)]
    rw [hMaskEq]
    apply BitVec.eq_of_toNat_eq
    have hBaseLt := (st1.metaAreas[maPos]'hmaPos).base.isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have h212 : (2 : Nat) ^ 12 = 4096 := rfl
    have hOmod : (24 + 40 * kMa) % 2 ^ 64 = 24 + 40 * kMa := Nat.mod_eq_of_lt (by omega)
    have hNoOv : (st1.metaAreas[maPos]'hmaPos).base.toNat + (24 + 40 * kMa) < 2 ^ 64 := by omega
    rw [h212, hOmod, Nat.mod_eq_of_lt hNoOv]
    have hDiv : ((st1.metaAreas[maPos]'hmaPos).base.toNat + (24 + 40 * kMa)) / 4096 * 4096 =
        (st1.metaAreas[maPos]'hmaPos).base.toNat := by omega
    rw [hDiv, Nat.mod_eq_of_lt hBaseLt]
  have hCtxSecret : ∃ Fsec : X86.SepProp,
      AllocCtx (pl.atomAddr malloc_contextAtomId) st1 =
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ Fsec) := by
    unfold AllocCtx X86.ptsToU64
    have h0 : pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_SECRET =
        pl.atomAddr malloc_contextAtomId := by simp [Pure.CTX_OFF_SECRET]
    rw [h0]; exact ⟨_, rfl⟩
  obtain ⟨Fsec, hCtxSecO⟩ := hCtxSecret
  have hMaOpen : ∃ Fma : X86.SepProp,
      MetaAreaAt x86VmResources vg st1.secret (st1.metaAreas[maPos]'hmaPos) =
        (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ Fma) := by
    unfold MetaAreaAt X86.ptsToU64; exact ⟨_, rfl⟩
  obtain ⟨Fma, hMaOpenEq⟩ := hMaOpen
  have hSlotOpen : SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) =
      (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
       Fpref ∗
       activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
         (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes))) := by
    unfold SlotAt; dsimp only; rw [hPrefOpen, ← hGAddr]; sep_perm
  let FgMRest : X86.SepProp :=
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full gM.prevMeta ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full gM.nextMeta ∗
    X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full gM.availMask ∗
    X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full gM.freedMask ∗
    X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
      (Pure.packMetaFlags gM.lastIdx gM.freeable gM.sc gM.mapPages)
  let FslotRest : X86.SepProp :=
    Fpref ∗
    activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (Pure.UNIT * poff + g.nestedBytes))
      (pg.slotEndAddr pidx) ((pg.stride - Pure.IB) - (Pure.UNIT * poff + g.nestedBytes))
  let FpgGrpTail : X86.SepProp :=
    GroupActiveIdxAt pg ∗
    X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
    sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
      (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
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
     else X86.emp)
  let FpgMetaTail : X86.SepProp :=
    X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full pg.prevMeta ∗
    X86.ptsToU64 (pg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full pg.nextMeta
  let Frest1 : X86.SepProp :=
    FgMRest ∗ GroupAt x86VmResources vg g ∗ FslotRest ∗ FpgGrpTail ∗ FpgMetaTail ∗
    sepList MetaSlot (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
    sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))
  let Frest2 : X86.SepProp :=
    Fsec ∗ Fma ∗
    sepList (MetaAreaAt x86VmResources vg st1.secret)
      (st1.metaAreas.take maPos ++ st1.metaAreas.drop (maPos + 1)) ∗
    FreeMetaRingSep st1.freeMetaRing ∗
    X86.brkOwn st1.brkStart st1.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail ∗ F
  let FrestAll : X86.SepProp := Frest1 ∗ Frest2
  have hPgGrpOpen2 : GroupAt x86VmResources vg pg =
      (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
       X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
       FslotRest ∗ FpgGrpTail) := by
    rw [hPgGrpSplit, hSlotOpen]; dsimp only [FslotRest, FpgGrpTail, X86.ptsToU64]; sep_perm
  have hPgMOpen2 : sepList MetaSlot st1.groups =
      (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
       X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
       X86.ptsTo (pg.metaAddr + 32#64) .full
         (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
       FpgMetaTail ∗ sepList MetaSlot (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) := by
    rw [hPgMetaSplit, hPgMOpen]; dsimp only [FpgMetaTail]; sep_perm
  have hMaOpen2 : sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas =
      (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗
       Fma ∗ sepList (MetaAreaAt x86VmResources vg st1.secret)
         (st1.metaAreas.take maPos ++ st1.metaAreas.drop (maPos + 1))) := by
    rw [hMaSplit, hMaOpenEq]; sep_perm
  have hGmOpen2 : MetaSlot gM =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ FgMRest) := hGmOpen
  have hOpenAll :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
       MetaSlot gM ∗
       GroupAt x86VmResources vg g ∗
       sepList MetaSlot st1.groups ∗
       GroupAt x86VmResources vg pg ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
       sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
       FreeMetaRingSep st1.freeMetaRing ∗
       X86.brkOwn st1.brkStart st1.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗ F) =
      (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
       X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
       X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
       (X86.ptsTo (pg.metaAddr + 32#64) .full
          (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
        X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
        X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
        X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗
        X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗ FrestAll)) := by
    rw [hGmOpen2, hPgGrpOpen2, hPgMOpen2, hMaOpen2, hCtxSecO]
    have h1 : (FgMRest ∗ GroupAt x86VmResources vg g ∗ FslotRest ∗ FpgGrpTail ∗ FpgMetaTail ∗
        sepList MetaSlot (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
        sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) = Frest1 := rfl
    have h2 : (Fsec ∗ Fma ∗
        sepList (MetaAreaAt x86VmResources vg st1.secret)
          (st1.metaAreas.take maPos ++ st1.metaAreas.drop (maPos + 1)) ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physAvail slotsAvail ∗ F) = Frest2 := rfl
    have hA : (RODataAtomLoaded malloc_size_classesAtom pl ∗
        (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗ Fsec) ∗
        (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ FgMRest) ∗
        GroupAt x86VmResources vg g ∗
        (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
         X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
         X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
         X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
         FpgMetaTail ∗ sepList MetaSlot (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) ∗
        (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
         X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
         X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
         X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
         FslotRest ∗ FpgGrpTail) ∗
        sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
        (X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗
         Fma ∗ sepList (MetaAreaAt x86VmResources vg st1.secret)
           (st1.metaAreas.take maPos ++ st1.metaAreas.drop (maPos + 1))) ∗
        FreeMetaRingSep st1.freeMetaRing ∗
        X86.brkOwn st1.brkStart st1.brkCur ∗
        SlabPool x86VmResources vg physAvail slotsAvail ∗ F) =
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗
       X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
       (X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
        X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
        X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
        X86.ptsTo (pg.metaAddr + 32#64) .full
          (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages))) ∗
       (X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
        X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
        X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
        X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr)) ∗
       X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗
       Frest1 ∗ Frest2) := by
      rw [← h1, ← h2]; sep_perm
    rw [hA]; dsimp only [FrestAll]; sep_perm
  rw [hOpenAll]
  refine nf_b47_to_b56_wp hPidx32 hOff16Lt65536 hGAlign16 hPgBackAddr ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
         X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
         X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
         X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗
         X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗ _)) ?_
  refine nf_b56_to_b64_wp hSym1 hPidx32 hPgLast32 hPidxLe hPgAvF hPgFmF hMaCheckAddr ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (RODataAtomLoaded malloc_size_classesAtom pl ∗
         X86.ptsTo (pg.metaAddr + 32#64) .full
           (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗ _)) ?_
  have hOffGe : pidx * Pure.sizeClassUnits pg.sc ≤ off16 := by omega
  have hOffLt : off16 < (pidx + 1) * Pure.sizeClassUnits pg.sc := by
    rw [hOff16Eq, Nat.add_mul, Nat.one_mul]; omega
  have hMpCheck : 0 < pg.mapPages →
      pg.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧ 16 * off16 + 16 ≤ pg.mapPages * 4096 := by
    intro hMpPos
    obtain ⟨hMpLim, hMpFit⟩ := hPgMpBounds hMpPos
    refine ⟨hMpLim, ?_⟩
    have hPoffStride : 16 * poff ≤ pg.stride := by omega
    have h2 : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  refine nf_b64_to_b74_wp hSym2 hPidx32 hPgLast32 hPgSc48 hOff16Lt65536 hOffGe hOffLt hMpCheck (fun _ _ _ => ?_)
  -- Close all pieces back in ONE rewrite via `hOpenAll`!
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
         X86.ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
         X86.ptsTo (g.groupAddr - 3#64) .full [BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8] ∗
         X86.ptsTo (g.groupAddr - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 off16)) ∗
         X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
         X86.ptsTo (pg.metaAddr + 16#64) .full (AsmCore.leBytes64 pg.groupAddr) ∗
         (X86.ptsTo (pg.metaAddr + 32#64) .full
            (AsmCore.leBytes64 (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages)) ∗
          X86.ptsTo (pg.metaAddr + 24#64) .full (AsmCore.leBytes32 pg.availMask) ∗
          X86.ptsTo (pg.metaAddr + 28#64) .full (AsmCore.leBytes32 pg.freedMask) ∗
          X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st1.secret) ∗
          X86.ptsTo (st1.metaAreas[maPos]'hmaPos).base .full (AsmCore.leBytes64 st1.secret) ∗
          RODataAtomLoaded malloc_size_classesAtom pl ∗ FrestAll))) ?_
  rw [← hOpenAll]
  -- Drop `RODataAtomLoaded`, extract `SlotAt pg pidx` for `nf_b74_nested_call_wp`
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) }
  have hPg'Grp : GroupAt x86VmResources vg pg' =
      (X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
       SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗
       GroupActiveIdxAt pg ∗
       X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
       sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
         (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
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
        else X86.emp)) := by
    have hp' : pidx < pg'.slots.length := by simpa [pg'] using hpidx_lt
    have hEx := groupAt_extract_slot (vm := x86VmResources) (vg := vg) hp'
    have hSlEq : pg'.slots[pidx]'hp' = .free (some (nestedCollapsedHdr3 pg pidx poff)) := by
      simp [pg', List.getElem_set_self]
    have hZip : pg'.slots.zipIdx.take pidx ++ pg'.slots.zipIdx.drop (pidx + 1) =
        pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1) := by
      dsimp only [pg']
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        by_cases hlt : k < pidx
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp [List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (by omega : pidx ≠ k)]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          have h1 : ((pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff)))).zipIdx.take pidx).length = pidx := by simp; omega
          have h2 : (pg.slots.zipIdx.take pidx).length = pidx := by simp; omega
          simp [h1, h2, List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne (by omega : pidx ≠ pidx + 1 + (k - pidx))]
    rw [hEx, hSlEq, hZip]
    have hFn : (fun p : Pure.SlotStatus × Nat => SlotAt pg' p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1) :=
      funext fun p => slotAt_with_slots pg _ p.2 p.1
    rw [hFn, slotAt_with_slots]
    have hStr' : pg'.stride = pg.stride := rfl
    have hSE' : pg'.slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx := by
      unfold Pure.GroupDesc.slotEndAddr; rw [hStr']
    have hPB' : pg'.physBytes = pg.physBytes := rfl
    unfold X86.ptsToU64; dsimp only [pg']
    have hStr'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).stride = pg.stride := rfl
    have hSE'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx := hSE'
    have hPB'' : ({ pg with slots := pg.slots.set pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) } : Pure.GroupDesc).physBytes = pg.physBytes := rfl
    rw [hStr'', hSE'', hPB'']; sep_perm
  have hSt1Grps : sepList (GroupAt x86VmResources vg) st1.groups =
      (GroupAt x86VmResources vg pg' ∗
       sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1))) := by
    have := sepList_extract (GroupAt x86VmResources vg) st1.groups pPos' hvac1.1
    rw [hPgEq] at this; exact this
  let FpgBody : X86.SepProp :=
    X86.ptsTo pg.groupAddr .full (AsmCore.leBytes64 pg.metaAddr) ∗
    GroupActiveIdxAt pg ∗
    X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
    sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
      (pg.slots.zipIdx.take pidx ++ pg.slots.zipIdx.drop (pidx + 1)) ∗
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
     else X86.emp)
  let FpgRest : X86.SepProp :=
    AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
    sepList MetaSlot st1.groups ∗
    FpgBody ∗
    sepList (GroupAt x86VmResources vg) (st1.groups.take pPos' ++ st1.groups.drop (pPos' + 1)) ∗
    sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
    FreeMetaRingSep st1.freeMetaRing ∗
    X86.brkOwn st1.brkStart st1.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail
  have hRepack :
      (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgRest) ⊢
        VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 pPos' pidx := by
    unfold VacatedHeapInv
    refine X86.Entails.trans ?_ (X86.pure_sepConj_intro_left ⟨hvac1, hVa1⟩ X86.Entails.rfl)
    have hGrpPack : (SlotAt pg pidx (.free (some (nestedCollapsedHdr3 pg pidx poff))) ∗ FpgBody) =
        GroupAt x86VmResources vg pg' := by
      dsimp only [FpgBody]; rw [hPg'Grp]; sep_perm
    dsimp only [FpgRest]
    rw [hSt1Grps, ← hGrpPack]; sep_perm
  rw [hPgGrpSplit]
  refine X86.Entails.trans (by
    dsimp only [FpgRest, FpgBody, X86.ptsToU64]; sep_perm :
    _ ⊢ (MetaSlot gM ∗ GroupAt x86VmResources vg g ∗
         SlotAt pg pidx (.nestedGroup g.groupId g.nestedBytes poff) ∗ FpgRest ∗ F)) ?_
  exact nf_b74_nested_call_wp hSym6 hgPos0 hgEq hvac1 hGmMeta hGmGrp hGMap0 hGAllFree
    hGSlotsLen hGStride4 hGNestedFit hGNested64 hGAddr hPidx32 hPFit hPStride64 hGNotFmr hGNotGrps
    hGMa hGNe0 hSt0Rel hRepack hRecCall



end VerifiedLibraries.MallocngX86.NontrivialFree
