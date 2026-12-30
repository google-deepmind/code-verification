/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing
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
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeCertEnv
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers

/-!
# Activate, Unmap-Seq, & Non-All-Free Enqueue V5 WP Proofs (`NontrivialFreeActivateWp`)

Proves `nf_b45_zero_unmapSeq_loop`, `nf_b84_mmap_wp`, `nf_b37_activate_wp`, and
`nf_b1_enqueue_wp` in parallel with `NontrivialFreeNestedWp`.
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

private theorem nf_b46_set_seq_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc64 gMeta : BitVec 64} {curSeq : BitVec 8} {F : X86.SepProp}
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hCont : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [1#8] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 86
        [.int .w64 sc64, .int .w64 gMeta]) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 46
        [.int .w64 sc64, .int .w64 gMeta] := by
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 912#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
    (by simp [MemW.bytes]) ?_
  wp_erased_steps
  wp_erased_term
  exact hCont

private theorem nf_b45_iter_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc64 endAddr curAddr gMeta : BitVec 64} {b : BitVec 8} {F : X86.SepProp}
    (hLoop : endAddr ≠ curAddr + 1#64 →
      (X86.ptsTo curAddr .full [0#8] ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 45
          [.int .w64 sc64, .int .w64 endAddr, .int .w64 (curAddr + 1#64), .int .w64 gMeta])
    (hDone : endAddr = curAddr + 1#64 →
      (X86.ptsTo curAddr .full [0#8] ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 46
          [.int .w64 sc64, .int .w64 gMeta]) :
    (X86.ptsTo curAddr .full [b] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 45
        [.int .w64 sc64, .int .w64 endAddr, .int .w64 curAddr, .int .w64 gMeta] := by
  wp_erased_enter_l2
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
    (a := curAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  repeat wp_erased_pure
  by_cases hEq : endAddr = curAddr + 1#64
  · have hCond : (endAddr != curAddr + 1#64) = false := by rw [hEq]; exact bne_self_eq_false _
    wp_erased_term
    exact hDone hEq
  · have hCond : (endAddr != curAddr + 1#64) = true := bne_iff_ne.mpr hEq
    wp_erased_term
    exact hLoop hEq

/-- `B45` 32-byte zeroing loop (`unmap_seq[k..31] := 0`) -> `B46` (`seq := 1`) -> `B86`. -/
public theorem nf_b45_zero_unmapSeq_loop {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc64 gMeta : BitVec 64} {F : X86.SepProp}
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (k : Nat) (hk : k < 32) (rem : List (BitVec 8)) (hrem : rem.length = 32 - k)
    (curSeq : BitVec 8)
    (hToB86 : (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full
                 (List.replicate (32 - k) 0#8) ∗
               X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [1#8] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 86
        [.int .w64 sc64, .int .w64 gMeta]) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full rem ∗
     X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 45
        [.int .w64 sc64, .int .w64 (pl.atomAddr malloc_contextAtomId + 848#64 + 32#64),
         .int .w64 (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k),
         .int .w64 gMeta] := by
  generalize hn : 32 - k = n
  induction n generalizing k rem F with
  | zero => omega
  | succ m ih =>
    cases rem with
    | nil => simp at hrem; omega
    | cons b tl =>
      have htlLen : tl.length = m := by simp at hrem; omega
      have hNextAddr : (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) + 1#64 =
          pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]]
      have hSplit : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full (b :: tl) =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full [b] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1)) .full tl) := by
        have hCons : b :: tl = [b] ++ tl := rfl
        conv => lhs; rw [hCons]
        rw [X86.ptsTo_append (by simp; omega)]
        simpa only [List.length_singleton] using congrArg (fun a => X86.ptsTo _ .full [b] ∗ X86.ptsTo a .full tl) hNextAddr
      rw [hSplit]
      simp only [X86.sepConj_assoc]
      refine nf_b45_iter_wp (fun hNe => ?_) (fun hEq => ?_)
      · rw [hNextAddr] at hNe ⊢
        cases m with
        | zero =>
          have hk31 : k = 31 := by omega
          subst hk31; exact absurd rfl hNe
        | succ m' =>
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (k + 1)) .full tl ∗
                 X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗
                 (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 k) .full [0#8] ∗ F))) ?_
          refine ih (k + 1) (by omega) tl (by omega) ?_ (by omega)
          refine X86.Entails.trans ?_ hToB86
          have hRep : List.replicate (32 - k) 0#8 = [0#8] ++ List.replicate (32 - (k + 1)) 0#8 := by
            rw [show 32 - k = (32 - (k + 1)) + 1 by omega, List.replicate_succ]; rfl
          rw [hRep, X86.ptsTo_append (by simp; omega)]
          simp only [List.length_singleton, hNextAddr]; sep_perm
      · rw [hNextAddr] at hEq
        have hk31 : k = 31 := by
          have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 (k + 1) := by bv_omega
          have htn := congrArg BitVec.toNat h32
          simp only [BitVec.toNat_ofNat] at htn
          rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at htn
          omega
        subst hk31
        cases tl with
        | nil =>
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [curSeq] ∗ _)) ?_
          refine nf_b46_set_seq_wp hSym4 ?_
          refine X86.Entails.trans ?_ hToB86
          simp only [show 32 - 31 = 1 from rfl, List.replicate_one, X86.ptsTo_nil]; sep_perm
        | cons _ _ => simp at htlLen; omega

/-- `B84 -> {B44..B46 | B85} -> B86 -> {B88 | B87 -> B88} -> B89`: updates `ctx.seq` and
    `ctx.unmap_seq`, loads `(g.groupAddr, g.physBytes)` from `MetaSlot g`, and enters `B89`. -/
public theorem nf_b84_mmap_wp {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {g : Pure.GroupDesc} {st : Pure.MallocngState} {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr malloc_contextAtomId + 848#64)
    (hSym4 : envCtx.symAddr 4 = pl.atomAddr malloc_contextAtomId + 912#64)
    (hSc64 : g.sc < 64) (_hLast32 : g.lastIdx < 32)
    (_hMpPos : 0 < g.mapPages) (_hMpLim : g.mapPages * 4096 < 2 ^ 64)
    (hUnmapLen : st.unmapSeq.length = 32)
    (hToB89 : ∀ (unmapSeq' : List (BitVec 8)) (seq' : BitVec 8),
      unmapSeq'.length = 32 →
      (MetaSlot g ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) { st with unmapSeq := unmapSeq', seq := seq' } ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 89
        [.int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 g.physBytes), .int .w64 g.metaAddr]) :
    (MetaSlot g ∗ AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 84
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
  obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_unmapSeq_seq (pl.atomAddr malloc_contextAtomId) st
  rw [hCtxOpen]
  -- Shared `B88 -> B89` continuation
  have hB88 : ∀ (unmapSeq' : List (BitVec 8)) (seq' : BitVec 8),
      unmapSeq'.length = 32 →
      (MetaSlot g ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq' ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq'] ∗ Fctx ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 88
        [.int .w64 g.metaAddr] := by
    intro unmapSeq' seq' hLen'
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    have hMetaOpen : MetaSlot g =
        (X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
         X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
         (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
          X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK) .full g.freedMask)) := by
      unfold MetaSlot X86.ptsToU64
      have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
      have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
      rw [h16, h32]; sep_perm
    rw [hMetaOpen]
    simp only [X86.sepConj_assoc]
    wp_erased_enter
    repeat wp_erased_pure
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 32#64) (dq := .full) (bs := AsmCore.leBytes64 flags)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := g.metaAddr + 16#64) (dq := .full) (bs := AsmCore.leBytes64 g.groupAddr)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    wp_erased_steps
    wp_erased_term
    have hMapMask : (flags &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 g.physBytes := by
      unfold Pure.GroupDesc.physBytes
      have h : Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64 =
          BitVec.ofNat 64 (g.mapPages * 4096) := packMetaFlags_mapBytes
      simpa [flags] using h
    rw [hMapMask]
    refine X86.Entails.trans ?_ (hToB89 unmapSeq' seq' hLen')
    rw [hMetaOpen, ← hCtxClose unmapSeq' seq']; sep_perm
  -- Shared `B86 -> {B88 | B87 -> B88}` continuation
  have hB86 : ∀ (unmapSeq1 : List (BitVec 8)) (seq1 : BitVec 8),
      unmapSeq1.length = 32 →
      (MetaSlot g ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq1 ∗
       X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq1] ∗ Fctx ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 86
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
    intro unmapSeq1 seq1 hLen1
    wp_erased_steps
    wp_erased_term
    by_cases hRng : 7 ≤ g.sc ∧ g.sc ≤ 38
    · have hNotUgt : BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc) - 7#32) = false := by
        have hAll : ∀ s : Fin 64, 7 ≤ s.1 → s.1 ≤ 38 →
            BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 s.1) - 7#32) = false := by decide
        exact hAll ⟨g.sc, hSc64⟩ hRng.1 hRng.2
      simp only [W.bits, BitVec.truncate, hNotUgt, Bool.false_eq_true, ↓reduceIte]
      -- B87: `ctx.unmap_seq[sc - 7] := ctx.seq` -> B88
      let idxU := g.sc - 7
      have hIdxU : idxU < unmapSeq1.length := by omega
      have hSplitU : unmapSeq1 = unmapSeq1.take idxU ++ [unmapSeq1[idxU]'hIdxU] ++ unmapSeq1.drop (idxU + 1) := by
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hIdxU,
            List.take_append_drop]
      have hPtsU : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq1 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full (unmapSeq1.take idxU) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full [unmapSeq1[idxU]'hIdxU] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (idxU + 1)) .full (unmapSeq1.drop (idxU + 1))) := by
        conv => lhs; rw [hSplitU]
        rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega)]
        have hl1 : (unmapSeq1.take idxU).length = idxU := by simp; omega
        have hl2 : (unmapSeq1.take idxU ++ [unmapSeq1[idxU]'hIdxU]).length = idxU + 1 := by simp; omega
        rw [hl1, hl2]; sep_perm
      rw [hPtsU]
      wp_erased_enter
      repeat wp_erased_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [seq1] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 912#64) (dq := .full) (bs := [seq1])
        (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
        (by simp [MemW.bytes]) ?_
      simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
      repeat wp_erased_pure
      have hOffAddr : pl.atomAddr malloc_contextAtomId +
          BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) + 848#64 =
          pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU := by
        have hSext : BitVec.signExtend 64 (BitVec.ofNat 32 g.sc - 7#32) = BitVec.ofNat 64 idxU := by
          have hAll : ∀ s : Fin 64, 7 ≤ s.1 → s.1 ≤ 38 →
              BitVec.signExtend 64 (BitVec.ofNat 32 s.1 - 7#32) = BitVec.ofNat 64 (s.1 - 7) := by decide
          exact hAll ⟨g.sc, hSc64⟩ hRng.1 hRng.2
        rw [hSext]; bv_omega
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full
               [unmapSeq1[idxU]'hIdxU] ∗ _)) ?_
      refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
        (a := pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU)
        (by simp [envGet, List.getD, Option.getD_some,
            Val.as64, x86V4Arch, x86V4ArchWith, hSym1, hOffAddr])
        (by simp [MemW.bytes]) ?_
      wp_erased_steps
      wp_erased_term
      let unmapSeq2 := unmapSeq1.set idxU seq1
      have hSplitU2 : unmapSeq2 = unmapSeq1.take idxU ++ [seq1] ++ unmapSeq1.drop (idxU + 1) := by
        simp only [unmapSeq2, List.append_assoc, List.singleton_append]
        rw [List.set_eq_take_append_cons_drop]; simp only [hIdxU, ↓reduceIte]
      have hPtsU2 : X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full unmapSeq2 =
          (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64) .full (unmapSeq1.take idxU) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 idxU) .full [seq1] ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 (idxU + 1)) .full (unmapSeq1.drop (idxU + 1))) := by
        conv => lhs; rw [hSplitU2]
        rw [X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega)]
        have hl1 : (unmapSeq1.take idxU).length = idxU := by simp; omega
        have hl2 : (unmapSeq1.take idxU ++ [seq1]).length = idxU + 1 := by simp; omega
        rw [hl1, hl2]; sep_perm
      refine X86.Entails.trans ?_ (hB88 unmapSeq2 seq1 (by simp [unmapSeq2, hLen1]))
      rw [hPtsU2]; sep_perm
    · have hUgt : BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc) - 7#32) = true := by
        have hAll : ∀ s : Fin 64, ¬(7 ≤ s.1 ∧ s.1 ≤ 38) →
            BitVec.ult (BitVec.setWidth 32 31#64) (BitVec.setWidth 32 (BitVec.ofNat 64 s.1) - 7#32) = true := by decide
        exact hAll ⟨g.sc, hSc64⟩ hRng
      simp only [W.bits, BitVec.truncate, hUgt, ↓reduceIte]
      exact hB88 unmapSeq1 seq1 hLen1
  -- Step B84: load `ctx.seq`, branch on `seq == 0xff`
  wp_erased_enter
  repeat wp_erased_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st.seq] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := pl.atomAddr malloc_contextAtomId + 912#64) (dq := .full) (bs := [st.seq])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  wp_erased_steps
  wp_erased_term
  by_cases hSeqFF : st.seq = 0xff#8
  · simp only [hSeqFF, beq_self_eq_true, ↓reduceIte]
    -- B44 -> B45 loop -> B46 -> B86
    wp_erased_enter
    repeat wp_erased_pure
    wp_erased_term
    simp only [x86V4Arch, x86V4ArchWith, hSym3]
    have hZ0 : pl.atomAddr malloc_contextAtomId + 848#64 + BitVec.ofNat 64 0 =
        pl.atomAddr malloc_contextAtomId + 848#64 := by simp
    have hLoop := nf_b45_zero_unmapSeq_loop (pl := pl) (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (onExit := onExit) (sc64 := BitVec.ofNat 64 g.sc) (gMeta := g.metaAddr)
      (F := MetaSlot g ∗ Fctx ∗ F) hSym4 0 (by omega) st.unmapSeq (by omega) 0xff#8
      (by rw [hZ0]; exact X86.Entails.trans (by sep_perm) (hB86 (List.replicate 32 0#8) 1#8 (by simp)))
    rw [hZ0] at hLoop
    exact X86.Entails.trans (by sep_perm) hLoop
  · have hSeqNe : (st.seq == 0xff#8) = false := beq_false_of_ne hSeqFF
    simp only [hSeqNe, Bool.false_eq_true, ↓reduceIte]
    -- B85: `[symAddr 4] := st.seq + 1` -> B86
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 912#64) .full [st.seq] ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w8)
      (a := pl.atomAddr malloc_contextAtomId + 912#64)
      (by simp [envGet, List.getD, Option.getD_some, Val.as64, x86V4Arch, x86V4ArchWith, hSym4])
      (by simp [MemW.bytes]) ?_
    wp_erased_steps
    wp_erased_term
    refine X86.Entails.trans ?_ (hB86 st.unmapSeq (BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 st.seq) + 1#32)) hUnmapLen)
    sep_perm

private theorem nf_b41_b42_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctxAddr hgMeta gMeta : BitVec 64} {freedMask negMask posMask : BitVec 32} {F : X86.SepProp}
    (hToB82 : ∀ (v3' : Val),
      (X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 (freedMask &&& posMask)) ∗
       X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 (freedMask &&& negMask)) ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
          [.int .w64 gMeta, .int .w64 ctxAddr, v3']) :
    (X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 41
        [.int .w64 gMeta, .int .w64 hgMeta, .int .w64 (BitVec.zeroExtend 64 negMask),
         .int .w64 ctxAddr, .int .w64 (hgMeta + 28#64), .int .w64 (BitVec.zeroExtend 64 posMask)] := by
  -- B41: load `freed_mask` (`+28`), CAS `(freed_mask, freed_mask &&& negMask)` succeeds -> B42
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg
    (L2.raiseFn .erased nontrivial_freeL1Fn nontrivial_freeL2Hints) ab post post onExit 41 _
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := hgMeta + 28#64) (dq := .full) (bs := AsmCore.leBytes32 freedMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  have hTrNeg : BitVec.setWidth 32 (BitVec.zeroExtend 64 negMask) = negMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hTrPos : BitVec.setWidth 32 (BitVec.zeroExtend 64 posMask) = posMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hTrFm : BitVec.setWidth 32 (BitVec.zeroExtend 64 freedMask) = freedMask := by
    apply BitVec.eq_of_toNat_eq; simp
  refine nf_cas32_eq (a := hgMeta + 28#64) (oldV := freedMask)
    (desV := freedMask &&& negMask)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [envGet, List.getD, Option.getD_some])
    (by simp [envGet, List.getD, Option.getD_some, W.bits, BitVec.truncate, hTrNeg]) ?_
  repeat wp_erased_pure1
  have hCasDone : (freedMask != BitVec.setWidth 32 (BitVec.zeroExtend 64 freedMask)) = false := by
    rw [hTrFm]; exact bne_self_eq_false _
  wp_erased_term
  simp only [W.bits, BitVec.truncate, beq_self_eq_true, ↓reduceDIte, ↓reduceIte, hCasDone, Bool.false_eq_true]
  -- B42: store `avail_mask := freed_mask &&& posMask` at `hgMeta + 24` -> B82
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w32)
    (a := hgMeta + 24#64)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w32, W.bits, BitVec.truncate, hTrPos, hTrFm]
  wp_erased_steps
  refine X86.Entails.trans ?_ (hToB82 _)
  sep_perm

private theorem nf_b38_activate_head_wp
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ctxAddr hgMeta hgAddr gMeta : BitVec 64} {freedMask : BitVec 32}
    {actByte : BitVec 8} {activeIdx : Nat} {F : X86.SepProp}
    (hAct32 : activeIdx < 32)
    (hActMask : actByte &&& 31#8 = BitVec.ofNat 8 (activeIdx % 32))
    (hNegEq :
      (freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx)))) =
        (freedMask &&& ~~~Pure.fullSlotMask32 activeIdx))
    (hPosEq :
      (freedMask &&& ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx)) - 1#32)) =
        (freedMask &&& Pure.fullSlotMask32 activeIdx))
    (hToB82 : ∀ (v3' : Val),
      (X86.ptsTo (hgMeta + 16#64) .full (AsmCore.leBytes64 hgAddr) ∗
       X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 (freedMask &&& Pure.fullSlotMask32 activeIdx)) ∗
       X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 (freedMask &&& ~~~Pure.fullSlotMask32 activeIdx)) ∗
       X86.ptsTo (hgAddr + 8#64) .full [actByte] ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
          [.int .w64 gMeta, .int .w64 ctxAddr, v3']) :
    (X86.ptsTo (hgMeta + 16#64) .full (AsmCore.leBytes64 hgAddr) ∗
     X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 0#32) ∗
     X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗
     X86.ptsTo (hgAddr + 8#64) .full [actByte] ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 38
        [.int .w64 gMeta, .int .w64 hgMeta, .int .w64 ctxAddr] := by
  have hShlAct : ((2#32 : BitVec 32) <<< ((actByte.zeroExtend 32).toNat % 32)) =
      (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx)) := by
    have h1 := (shl2_activeByte_eq hAct32 hActMask).1
    have h2 : BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx) = BitVec.ofNat 32 activeIdx := by
      have hfin : ∀ a : Fin 32, BitVec.zeroExtend 32 (BitVec.ofNat 8 a.val) = BitVec.ofNat 32 a.val := by decide
      exact hfin ⟨activeIdx, hAct32⟩
    rw [h2]; exact h1
  -- B38: load `avail_mask` at `hgMeta + 24`, verify `== 0` -> B40
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w32)
    (a := hgMeta + 24#64) (dq := .full) (bs := AsmCore.leBytes32 0#32)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w32]
  repeat wp_erased_pure1
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B40: load `hgAddr` (`+16`), load `activeIdx` (`hgAddr + 8`), compute masks -> B41
  wp_erased_enter_l2
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgMeta + 16#64) .full (AsmCore.leBytes64 hgAddr) ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := hgMeta + 16#64) (dq := .full) (bs := AsmCore.leBytes64 hgAddr)
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  repeat wp_erased_pure1
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgAddr + 8#64) .full [actByte] ∗ _)) ?_
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w8)
    (a := hgAddr + 8#64) (dq := .full) (bs := [actByte])
    (by simp [envGet, List.getD, Option.getD_some, Val.as64])
    (by simp [MemW.bytes]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w8]
  repeat wp_erased_pure1
  wp_erased_term
  have hPosSimpl : BitVec.truncate W.w32.bits
      (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits 2#64 <<< ((BitVec.zeroExtend W.w32.bits actByte).toNat % W.w32.bits)) +
        18446744073709551615#64) =
      (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx)) - 1#32 := by
    change BitVec.setWidth 32 (BitVec.zeroExtend 64 ((2#32 : BitVec 32) <<< ((actByte.zeroExtend 32).toNat % 32)) +
      18446744073709551615#64) = _
    rw [hShlAct]
    have hAll : ∀ a : Fin 32,
        BitVec.setWidth 32 (BitVec.zeroExtend 64 (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1)) +
          18446744073709551615#64) =
        (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 a.1)) - 1#32 := by decide
    exact hAll ⟨activeIdx, hAct32⟩
  have hNegSimpl : BitVec.truncate W.w32.bits 2#64 <<< ((BitVec.zeroExtend W.w32.bits actByte).toNat % W.w32.bits) =
      2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 activeIdx) := hShlAct
  rw [hPosSimpl, hNegSimpl]
  dsimp only [W.bits]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (hgMeta + 24#64) .full (AsmCore.leBytes32 0#32) ∗
         X86.ptsTo (hgMeta + 28#64) .full (AsmCore.leBytes32 freedMask) ∗ _)) ?_
  refine nf_b41_b42_wp (fun _ => ?_)
  rw [hNegEq, hPosEq]
  refine X86.Entails.trans ?_ (hToB82 _)
  sep_perm

/-- `B37 -> {B82 | B38..B42 -> B82}`: activates the new head of `ctx.active[sc]` (if non-null)
    by transferring its `freed_mask &&& ((2 <<< active_idx) - 1)` bits into `avail_mask`. -/
public theorem nf_b37_activate_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sc : Nat} {gMeta : BitVec 64} {v3 : Val} {st : Pure.MallocngState} {F : X86.SepProp}
    (hSc48 : sc < 48)
    (hHeadInfo : ∀ (hAddr : BitVec 64), activeRingHead st sc = hAddr → hAddr ≠ 0#64 →
      ∃ (hPos : Nat) (hhPos : hPos < st.groups.length),
        let hg := st.groups[hPos]'hhPos
        hg.metaAddr = hAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
        ((hg.freedMask &&& (0#32 - (2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)))) =
          (hg.freedMask &&& ~~~Pure.fullSlotMask32 hg.activeIdx)) ∧
        ((hg.freedMask &&& ((2#32 <<< BitVec.zeroExtend 32 (BitVec.ofNat 8 hg.activeIdx)) - 1#32)) =
          (hg.freedMask &&& Pure.fullSlotMask32 hg.activeIdx)))
    (hToB82Empty : activeRingHead st sc = 0#64 →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 gMeta, .int .w64 (pl.atomAddr malloc_contextAtomId), v3])
    (hToB82Act : ∀ (hPos : Nat) (hhPos : hPos < st.groups.length) (v3' : Val),
      let hg := st.groups[hPos]'hhPos
      let mask := Pure.fullSlotMask32 hg.activeIdx
      let hg' : Pure.GroupDesc := { hg with
        availMask := hg.freedMask &&& mask
        freedMask := hg.freedMask &&& ~~~mask }
      let st' : Pure.MallocngState := { st with groups := st.groups.set hPos hg' }
      activeRingHead st sc = hg.metaAddr → hg.metaAddr ≠ 0#64 →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
       sepList MetaSlot st'.groups ∗
       sepList (GroupAt x86VmResources vg) st'.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 82
        [.int .w64 gMeta, .int .w64 (pl.atomAddr malloc_contextAtomId), v3']) :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab post post onExit 37
        [.int .w64 (BitVec.ofNat 64 sc), .int .w64 gMeta,
         .int .w64 (pl.atomAddr malloc_contextAtomId), v3] := by
  obtain ⟨Fctx, hCtxOpen, _⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId) st st
    (sc := sc) hSc48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ => rfl)
  rw [hCtxOpen]
  simp only [X86.sepConj_assoc]
  have hActAddr : pl.atomAddr malloc_contextAtomId + (BitVec.ofNat 64 sc <<< 3) + 0x50#64 =
      pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 3 = BitVec.ofNat 64 (8 * s.1) := by decide
    rw [hAll ⟨sc, hSc48⟩]; bv_omega
  wp_erased_enter
  repeat wp_erased_pure
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
    (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * sc)) (dq := .full)
    (bs := AsmCore.leBytes64 (activeRingHead st sc))
    (by simp [envGet, List.getD, Option.getD_some, Val.as64, hActAddr])
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
  wp_erased_steps
  wp_erased_term
  by_cases hHd0 : activeRingHead st sc = 0#64
  · simp only [hHd0, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ (hToB82Empty hHd0)
    rw [hCtxOpen, hHd0]; sep_perm
  · have hHdF : (activeRingHead st sc == 0#64) = false := beq_false_of_ne hHd0
    simp only [hHdF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hPos, hhPos, hMetaEq, hAv0, hAct32, hNegEq, hPosEq⟩ := hHeadInfo _ rfl hHd0
    let hg := st.groups[hPos]'hhPos
    have hMetaEq' : activeRingHead st sc = hg.metaAddr := hMetaEq.symm
    have hMetaSplit := sepList_extract MetaSlot st.groups hPos hhPos
    have hGrpSplit := sepList_extract (GroupAt x86VmResources vg) st.groups hPos hhPos
    have hGrpFocus : ∃ Fg : X86.SepProp,
        GroupAt x86VmResources vg hg = (GroupActiveIdxAt hg ∗ Fg) ∧
        ∀ (a' f' : BitVec 32),
          GroupAt x86VmResources vg { hg with availMask := a', freedMask := f' } =
            (GroupActiveIdxAt hg ∗ Fg) := by
      unfold GroupAt; dsimp only
      refine ⟨_, by sep_perm, fun a' f' => by
        dsimp only [Pure.GroupDesc.slotEndAddr, Pure.GroupDesc.physBytes]; sep_perm⟩
    obtain ⟨Fg, hGOpen, hGClose⟩ := hGrpFocus
    have hMOpen : MetaSlot hg =
        (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗
         X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 hg.availMask) ∗
         X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 hg.freedMask) ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full hg.prevMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full hg.nextMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
           (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages)) := by
      unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      have h16 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = hg.metaAddr + 16#64 := rfl
      have h24 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = hg.metaAddr + 24#64 := rfl
      have h28 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = hg.metaAddr + 28#64 := rfl
      rw [h16, h24, h28]; sep_perm
    rw [hMetaSplit, hGrpSplit, hMOpen, hGOpen]
    -- Unpack `GroupActiveIdxAt hg` into concrete byte `actByte` (preserving `GroupActiveIdxAt hg` on close)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (GroupActiveIdxAt hg ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (groupActiveIdxAt_open hg hAct32)) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
      (X86.sepExists_elim fun actByte => ?_)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun ⟨hActMask, hActMp⟩ => ?_)
    have hActBack : X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ⊢ GroupActiveIdxAt hg := by
      unfold GroupActiveIdxAt X86.ptsToU8
      by_cases hMp : 0 < hg.mapPages
      · simp only [hMp, ↓reduceIte, hActMp hMp]; exact X86.Entails.rfl
      · simp only [hMp, ↓reduceIte]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ actByte)
        exact X86.pure_sepConj_intro_left hActMask X86.Entails.rfl
    have hAv0' : hg.availMask = 0#32 := hAv0
    rw [hMetaEq', hAv0']
    refine X86.Entails.trans (by unfold X86.ptsToU8; sep_perm :
      _ ⊢ (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗
           X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 0#32) ∗
           X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 hg.freedMask) ∗
           X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
    refine nf_b38_activate_head_wp hAct32 hActMask hNegEq hPosEq (fun _ => ?_)
    let mask := Pure.fullSlotMask32 hg.activeIdx
    let hg' : Pure.GroupDesc := { hg with
      availMask := hg.freedMask &&& mask
      freedMask := hg.freedMask &&& ~~~mask }
    let st' : Pure.MallocngState := { st with groups := st.groups.set hPos hg' }
    have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
      have hHead : ∀ k, activeRingHead st' k = activeRingHead st k := by
        intro k; unfold activeRingHead; dsimp only [st']
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid =>
          have := Pure.find_set_metaAddr_pub st.groups hPos hhPos hg' rfl rfl gid
          exact this
      unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES; dsimp only [st']
      rw [List.map_congr_left fun k _ => hHead k]
    have hMSet : sepList MetaSlot st'.groups =
        (MetaSlot hg' ∗ sepList MetaSlot (st.groups.take hPos ++ st.groups.drop (hPos + 1))) := by
      dsimp only [st']
      have := sepList_extract MetaSlot (st.groups.set hPos hg') hPos (by simp [hhPos])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hGSet : sepList (GroupAt x86VmResources vg) st'.groups =
        (GroupAt x86VmResources vg hg' ∗
         sepList (GroupAt x86VmResources vg) (st.groups.take hPos ++ st.groups.drop (hPos + 1))) := by
      dsimp only [st']
      have := sepList_extract (GroupAt x86VmResources vg) (st.groups.set hPos hg') hPos (by simp [hhPos])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hMClose' : MetaSlot hg' =
        (X86.ptsTo (hg.metaAddr + 16#64) .full (AsmCore.leBytes64 hg.groupAddr) ∗
         X86.ptsTo (hg.metaAddr + 24#64) .full (AsmCore.leBytes32 (hg.freedMask &&& mask)) ∗
         X86.ptsTo (hg.metaAddr + 28#64) .full (AsmCore.leBytes32 (hg.freedMask &&& ~~~mask)) ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full hg.prevMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full hg.nextMeta ∗
         X86.ptsToU64 (hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
           (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages)) := by
      unfold MetaSlot X86.ptsToU64 X86.ptsToU32
      have h16 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = hg.metaAddr + 16#64 := rfl
      have h24 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = hg.metaAddr + 24#64 := rfl
      have h28 : hg.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = hg.metaAddr + 28#64 := rfl
      dsimp only [hg']; rw [h16, h24, h28]; sep_perm
    refine X86.Entails.trans ?_ (hToB82Act hPos hhPos _ hMetaEq.symm (by rw [hMetaEq]; exact hHd0))
    rw [hCtxEq, hCtxOpen, hMetaEq', hMSet, hGSet, hMClose', hGClose]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (hg.groupAddr + 8#64) .full [actByte] ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hActBack) ?_
    sep_perm


private theorem find_map_enqueue_metaAddr (gs : List Pure.GroupDesc) (gidNew idx : Nat)
    (ring' : List Nat) (ringAddrs' : List (BitVec 64)) (a : Nat) :
    (match (gs.map (Pure.enqueueGroupMap gidNew idx ring' ringAddrs')).find? (fun x => x.groupId == a) with
     | some x => x.metaAddr | none => 0#64) =
    (match gs.find? (fun x => x.groupId == a) with | some x => x.metaAddr | none => 0#64) :=
  Pure.find_map_upd_metaAddr gs _ (fun x => by
    unfold Pure.enqueueGroupMap; split; exact ⟨rfl, rfl⟩; split <;> exact ⟨rfl, rfl⟩) a

/-- `B1 -> {B11 | B2 -> B4 -> {B11 | B5 -> B7 -> B9 -> {B76 | B10} -> B11}}`:
    marks vacated slot `idx` freed in `g.freedMask`, enqueuing `g` into `activeRings[g.sc]` if
    `g` was previously full and not the active ring head, and returns `(0, 0)` with `nfPostStepStrong`. -/
public theorem nf_b1_enqueue_wp {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : x86V4Arch.EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState} {gPos idx : Nat}
    {F : X86.SepProp}
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr malloc_contextAtomId)
    (hvac : Pure.VacatedSlotState st gPos idx) (hVa : X86VaBounds st)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hnall : (1#32 <<< idx) +
      ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     sepList MetaSlot st.groups ∗
     sepList (GroupAt x86VmResources vg) st.groups ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
        (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
        (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
        onExit 1
        [.int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)),
         .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx))] := by
  intro g
  have vrf := extract_vacatedRingFacts hvac
  have hsc48' : g.sc < 48 := hsc48
  have hScLen : g.sc < st.activeRings.length := by
    have := vrf.hrings_len; have : g.sc < 48 := hsc48; omega
  have hMaskTr : BitVec.setWidth 32 (BitVec.zeroExtend 64 (g.freedMask ||| g.availMask)) =
      g.freedMask ||| g.availMask := by
    apply BitVec.eq_of_toNat_eq; simp
  have hSelfTr : BitVec.setWidth 32 (BitVec.zeroExtend 64 (1#32 <<< idx)) = 1#32 <<< idx := by
    apply BitVec.eq_of_toNat_eq; simp
  -- Shared closure for entering `B11` when `g` is already in `activeRings[g.sc]` (`markVacatedSlotFreed_inv`)
  have hMarkB11 : (∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc) →
      (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗ F) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg nontrivial_freeCert.l2Fn ab
          (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
          (fun rets => nfPostStepStrong vg pl physAvail slotsAvail st gPos hvac.1 rets ∗ F)
          onExit 11 [.int .w64 g.metaAddr, .int .w64 (BitVec.zeroExtend 64 (1#32 <<< idx))] := by
    intro hInRing
    have hMark := Pure.markVacatedSlotFreed_inv hvac ⟨hsc48, hstride, hInRing⟩
    obtain ⟨hInv', hTbl', hMa', hFmr', hMetaMap', hPhys'⟩ := hMark
    let st' := Pure.markVacatedSlotFreedState st gPos idx
    let g' : Pure.GroupDesc := { g with freedMask := g.freedMask ||| (1#32 <<< idx) }
    have hSt'Eq : st' = { st with groups := st.groups.set gPos g' } := by
      unfold st' Pure.markVacatedSlotFreedState
      rw [List.getElem?_eq_getElem hvac.1]
    have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st' =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
      have hHead : ∀ k, activeRingHead st' k = activeRingHead st k := by
        intro k; unfold activeRingHead; rw [hSt'Eq]; dsimp only
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid => exact Pure.find_set_metaAddr_pub st.groups gPos hvac.1 g' rfl rfl gid
      unfold AllocCtx freeMetaHead Pure.NUM_SIZE_CLASSES
      have hM : (List.range 48).map (activeRingHead st') = (List.range 48).map (activeRingHead st) :=
        List.map_congr_left fun k _ => hHead k
      rw [hM, hSt'Eq]
    have hMetaSplit := sepList_extract MetaSlot st.groups gPos hvac.1
    obtain ⟨Fm, hMOpen, hMClose⟩ := metaSlot_focus_masks g
    have hMetaSet : sepList MetaSlot st'.groups =
        (MetaSlot g' ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [hSt'Eq]; dsimp only
      have := sepList_extract MetaSlot (st.groups.set gPos g') gPos (by simp [hvac.1])
      simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
    have hGrpEq : sepList (GroupAt x86VmResources vg) st'.groups =
        sepList (GroupAt x86VmResources vg) st.groups := by
      rw [hSt'Eq]; dsimp only
      refine sepList_congr (by simp) fun k hk1 hk2 => ?_
      by_cases hkg : k = gPos
      · subst k; rw [List.getElem_set_self]; unfold GroupAt; rfl
      · rw [List.getElem_set_ne (Ne.symm hkg)]
    have hMOpen2 : MetaSlot g = (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
        (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗ Fm)) := by
      rw [hMOpen]; sep_perm
    rw [hMetaSplit, hMOpen2]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗ _)) ?_
    refine nf_b11_wp (oldFreed := g.freedMask) (selfMask := 1#32 <<< idx) ?_
    dsimp only [nfPostStepStrong]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
      ⟨⟨0, rfl, by decide, nf_callPost_markVacated_notAllFree hvac hVa hsc48 hstride hInRing hnall⟩,
       fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
      (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_markVacatedSlotFreed hVa⟩ X86.Entails.rfl)))
    have hMClose' := hMClose g.availMask (g.freedMask ||| (1#32 <<< idx))
    have hGEq' : { g with availMask := g.availMask, freedMask := g.freedMask ||| (1#32 <<< idx) } = g' := rfl
    rw [hGEq'] at hMClose'
    have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by rw [hSt'Eq]
    have hSecEq : st'.secret = st.secret := by rw [hSt'Eq]
    rw [hCtxEq, hMetaSet, hGrpEq, ← hMClose', hMa', hFmr', hBrkEq, hSecEq]
    simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
    sep_perm
  -- Enter `B1`: check `(freed_mask ||| avail_mask) != 0`
  wp_erased_enter
  repeat wp_erased_pure
  wp_erased_term
  simp only [W.bits, BitVec.truncate, hMaskTr, BitVec.and_self]
  by_cases hOr0 : (g.freedMask ||| g.availMask) = 0#32
  · simp only [hOr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hav0 : g.availMask = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x : BitVec 32 => x.getLsbD i) hOr0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.2
    have hfm0 : g.freedMask = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have := congrArg (fun x : BitVec 32 => x.getLsbD i) hOr0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.1
    -- B2: `sc <= 47` (`sle 0x2f`) -> B4
    wp_erased_enter
    repeat wp_erased_pure
    wp_erased_term
    have hSle47 : BitVec.sle (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc)) (BitVec.setWidth 32 47#64) = true := by
      have hAll : ∀ s : Fin 48, BitVec.sle (BitVec.setWidth 32 (BitVec.ofNat 64 s.1)) (BitVec.setWidth 32 47#64) = true := by decide
      exact hAll ⟨g.sc, hsc48⟩
    simp only [W.bits, BitVec.truncate, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceDIte, hSle47, ↓reduceIte]
    -- B4: load `ctx.active[g.sc]` and compare `== g.metaAddr`
    have hSextSc : BitVec.signExtend 64 (BitVec.ofNat 32 g.sc) = BitVec.ofNat 64 g.sc := by
      have hAll : ∀ s : Fin 48, BitVec.signExtend 64 (BitVec.ofNat 32 s.1) = BitVec.ofNat 64 s.1 := by decide
      exact hAll ⟨g.sc, hsc48⟩
    have hSextScTr : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.sc)) = BitVec.ofNat 64 g.sc := by
      simpa using hSextSc
    have hActAddr : pl.atomAddr malloc_contextAtomId +
        (BitVec.signExtend 64 (BitVec.ofNat 32 g.sc) <<< 3) + 80#64 =
        pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
      rw [hSextSc]
      have hShift : BitVec.ofNat 64 g.sc <<< 3 = BitVec.ofNat 64 (8 * g.sc) := by
        have hAll : ∀ s : Fin 48, BitVec.ofNat 64 s.1 <<< 3 = BitVec.ofNat 64 (8 * s.1) := by decide
        exact hAll ⟨g.sc, hsc48⟩
      rw [hShift]; bv_omega
    obtain ⟨Fctx, hCtxOpen, hCtxClose⟩ := allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId)
      st (Pure.enqueueVacatedGroupState st gPos idx) (sc := g.sc) hsc48
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by unfold Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1])
      (by
        intro k hk hne
        unfold activeRingHead Pure.enqueueVacatedGroupState
        rw [List.getElem?_eq_getElem hvac.1]; dsimp only
        have hget : (st.activeRings.set g.sc (st.activeRings.getD g.sc [] ++ [g.groupId])).getD k [] =
            st.activeRings.getD k [] := by
          simp only [List.getD_eq_getElem?_getD]
          by_cases hkl : k < st.activeRings.length
          · rw [List.getElem?_eq_getElem (by simp [hkl]), List.getElem_set_ne (Ne.symm hne),
                List.getElem?_eq_getElem hkl]
          · have hge : st.activeRings.length ≤ k := by omega
            have hge' : (st.activeRings.set g.sc (st.activeRings[g.sc]?.getD [] ++ [g.groupId])).length ≤ k := by
              simp [hge]
            rw [List.getElem?_eq_none hge', List.getElem?_eq_none hge]
        rw [hget]
        cases (st.activeRings.getD k []).head? with
        | none => rfl
        | some gid =>
          exact Pure.find_map_upd_metaAddr st.groups _ (fun x => by
            unfold Pure.enqueueGroupMap; split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩) gid)
    rw [hCtxOpen]
    wp_erased_enter
    repeat wp_erased_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
             (AsmCore.leBytes64 (activeRingHead st g.sc)) ∗ _)) ?_
    refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
      (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
      (dq := .full) (bs := AsmCore.leBytes64 (activeRingHead st g.sc))
      (by simp [envGet, List.getD, Option.getD_some,
          Val.as64, x86V4Arch, x86V4ArchWith, hSym1, BitVec.truncate, hActAddr])
      (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
    simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
    repeat wp_erased_pure
    wp_erased_term
    by_cases hIsHead : activeRingHead st g.sc = g.metaAddr
    · simp only [hIsHead, beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans ?_ (hMarkB11 (vrf.hhead_in_ring hsc48 hIsHead))
      rw [hCtxOpen, hIsHead]; sep_perm
    · simp only [beq_false_of_ne hIsHead, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hPrev0, hNext0, hNotInRing⟩ := vrf.hzero_not_head_not_in_ring hsc48 hav0 hfm0 hIsHead
      have hEnqInv := Pure.enqueueVacatedGroup_inv hvac hsc48 hstride hav0 hfm0 hNotInRing
      obtain ⟨hInv', hTbl', hMa', hFmr', hMetaMap', hPhys'⟩ := hEnqInv
      let st' := Pure.enqueueVacatedGroupState st gPos idx
      have hGrpEq' : sepList (GroupAt x86VmResources vg) st'.groups =
          sepList (GroupAt x86VmResources vg) st.groups := by
        unfold st' Pure.enqueueVacatedGroupState
        rw [List.getElem?_eq_getElem hvac.1]; dsimp only
        exact sepList_groupAt_enqueue_eq vg st.groups g.groupId idx _ _
      have hB9Addr : pl.atomAddr malloc_contextAtomId +
          ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) + 10#64) <<< 3) =
          pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc) := by
        have hSe : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = BitVec.ofNat 64 g.sc := hSextScTr
        rw [hSe]
        have hAll : ∀ s : Fin 48, (BitVec.ofNat 64 s.1 + 10#64) <<< 3 = 80#64 + BitVec.ofNat 64 (8 * s.1) := by decide
        rw [hAll ⟨g.sc, hsc48⟩]; bv_omega
      by_cases hEmpty : activeRingHead st g.sc = 0#64
      · -- Empty ring (`B5 -> B7 -> B9 -> B76 -> B11`)
        have hMetaSplit := sepList_extract MetaSlot st.groups gPos hvac.1
        obtain ⟨FmL, hMlO, hMlC⟩ := metaSlot_focus_links g
        have hMOpen3 : MetaSlot g =
            (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          rw [hPrev0, hNext0, hfm0]
          have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
          rw [h0, h8, h28]; sep_perm
        rw [hMetaSplit, hMOpen3, hEmpty]
        -- B5: `[g.metaAddr + 8] == 0` -> B7
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B7: `[g.metaAddr + 0] == 0` -> B9
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B9: load `ctx.active[g.sc]` (`= 0`) -> B76
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B76: `[m + 8] := m`, `[m + 0] := m`, `ctx.active[g.sc] := m` -> B11
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        wp_erased_steps; wp_erased_term
        -- B11: `rmwAtm or [m + 28] (1 <<< idx)` -> B12
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
        refine nf_b11_wp (oldFreed := 0#32) (selfMask := 1#32 <<< idx) ?_
        have hOrZero : (0#32 ||| (1#32 <<< idx)) = 1#32 <<< idx := BitVec.zero_or
        rw [hOrZero]
        obtain ⟨hGroupsEq, hRingNil⟩ := sepList_metaSlot_enqueue_empty hvac hsc48 hEmpty
        have hHeadNew : activeRingHead st' g.sc = g.metaAddr := by
          unfold activeRingHead st' Pure.enqueueVacatedGroupState
          rw [List.getElem?_eq_getElem hvac.1]; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hScLen]), List.getElem_set_self]
          have hgetD0 : st.activeRings.getD g.sc [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hScLen, hRingNil hScLen]; rfl
          rw [hgetD0]; simp only [Option.getD_some, List.nil_append, List.head?_cons]
          refine (find_map_enqueue_metaAddr st.groups _ _ _ _ _).trans ?_
          have hfg : st.groups.find? (fun x => x.groupId == g.groupId) = some g := by
            cases hff : st.groups.find? (fun x => x.groupId == g.groupId) with
            | none => exfalso; have := List.find?_eq_none.mp hff g (List.getElem_mem hvac.1); simp at this
            | some x =>
              have hxM := List.mem_of_find?_eq_some hff
              have hxE : x.groupId = g.groupId := by have hs := List.find?_some hff; exact beq_iff_eq.mp hs
              rcases List.mem_iff_getElem.mp hxM with ⟨k, hk, rfl⟩
              have hkg : k = gPos := Classical.byContradiction fun hne => by
                have hpw := List.pairwise_iff_getElem.mp vrf.hgid_nd
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · exact hpw k gPos (by simp [hk]) (by simp [hvac.1]) hlt (by simpa [g] using hxE)
                · exact hpw gPos k (by simp [hvac.1]) (by simp [hk]) hgt (by simpa [g] using hxE.symm)
              subst k; rfl
          rw [hfg]
        dsimp only [nfPostStepStrong]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
          ⟨⟨0, rfl, by decide, nf_callPost_enqueue hvac hVa hsc48 hstride hav0 hfm0 hNotInRing hnall⟩,
           fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_enqueueVacatedGroup hVa⟩ X86.Entails.rfl)))
        have hMetaSet : sepList MetaSlot st'.groups =
            (MetaSlot { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx } ∗
             sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
          rw [← hGroupsEq]
          have := sepList_extract MetaSlot
            (st.groups.set gPos { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx })
            gPos (by simp [hvac.1])
          simpa [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)] using this
        have hMClose3 : MetaSlot { g with prevMeta := g.metaAddr, nextMeta := g.metaAddr, freedMask := 1#32 <<< idx } =
            (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 g.metaAddr) ∗
             X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 (1#32 <<< idx)) ∗
             (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM) .full g.groupAddr ∗
              X86.ptsToU32 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK) .full g.availMask ∗
              X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS) .full
                (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages))) := by
          unfold MetaSlot X86.ptsToU64 X86.ptsToU32
          have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by simp [Pure.META_OFF_PREV]
          have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
          have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
          rw [h0, h8, h28]; sep_perm
        have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        have hSecEq : st'.secret = st.secret := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        rw [← hCtxClose, hHeadNew, hMetaSet, hMClose3, hGrpEq', hMa', hFmr', hBrkEq, hSecEq]
        simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
        sep_perm
      · -- Non-empty ring (`B5 -> B7 -> B9 -> B10 -> B11`)
        obtain ⟨tail, FmR, hMetaO, hMetaC⟩ := sepList_metaSlot_enqueue_nonempty hvac hsc48 hav0 hfm0 hEmpty hIsHead
        let hd := activeRingHead st g.sc
        rw [hMetaO]
        -- B5: `[g.metaAddr + 8] == 0` -> B7
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B7: `[g.metaAddr + 0] == 0` -> B9
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr) (dq := .full) (bs := AsmCore.leBytes64 0#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        simp only [beq_self_eq_true, ↓reduceIte]
        -- B9: load `ctx.active[g.sc]` (`= hd ≠ 0`) -> B10
        wp_erased_enter; repeat wp_erased_pure
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc)) .full
                 (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := pl.atomAddr malloc_contextAtomId + 80#64 + BitVec.ofNat 64 (8 * g.sc))
          (dq := .full) (bs := AsmCore.leBytes64 hd)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, x86V4Arch, x86V4ArchWith, hSym1]; exact hB9Addr)
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure; wp_erased_term
        have hHdNe : (hd == 0#64) = false := beq_false_of_ne hEmpty
        simp only [hHdNe, Bool.false_eq_true, ↓reduceIte]
        -- B10: link `g` between `tail` and `hd` -> B11
        wp_erased_enter; repeat wp_erased_pure
        -- `[g + 8] := hd`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        -- `tail := [hd + 0]`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := hd) (dq := .full) (bs := AsmCore.leBytes64 tail)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        -- `[g + 0] := tail`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo g.metaAddr .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        -- `[tail + 8] := g`
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (tail + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := tail + 8#64)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        repeat wp_erased_pure
        -- `hd' := [g + 8]` (`= hd`)
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := x86V4Arch) (w := .w64)
          (a := g.metaAddr + 8#64) (dq := .full) (bs := AsmCore.leBytes64 hd)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [ProofLib.V4.Tactics.val_decodeLE_w64]
        repeat wp_erased_pure
        -- `[hd + 0] := g`
        change (X86.ptsTo (g.metaAddr + 8#64) .full (AsmCore.leBytes64 hd) ∗ _) ⊢ _
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo hd .full (AsmCore.leBytes64 tail) ∗ _)) ?_
        refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := x86V4Arch) (w := .w64)
          (a := hd)
          (by simp [envGet, List.getD, Option.getD_some, Val.as64])
          (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Tactics.val_encodeLE_w64]
        wp_erased_steps; wp_erased_term
        -- B11: `rmwAtm or [g + 28] (1 <<< idx)` -> B12
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 0#32) ∗ _)) ?_
        refine nf_b11_wp (oldFreed := 0#32) (selfMask := 1#32 <<< idx) ?_
        have hOrZero : (0#32 ||| (1#32 <<< idx)) = 1#32 <<< idx := BitVec.zero_or
        rw [hOrZero]
        have hHeadPres : activeRingHead st' g.sc = hd := by
          unfold activeRingHead hd st' Pure.enqueueVacatedGroupState
          rw [List.getElem?_eq_getElem hvac.1]; dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hScLen]), List.getElem_set_self]
          simp only [Option.getD_some]
          cases hR : st.activeRings.getD g.sc [] with
          | nil =>
            exfalso; apply hEmpty; unfold activeRingHead; rw [hR]; rfl
          | cons a l =>
            simp only [List.cons_append, List.head?_cons]
            refine (find_map_enqueue_metaAddr st.groups _ _ _ _ _).trans ?_
            unfold activeRingHead; rw [hR]; rfl
        dsimp only [nfPostStepStrong]
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepExists_intro _ st'))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
          ⟨⟨0, rfl, by decide, nf_callPost_enqueue hvac hVa hsc48 hstride hav0 hfm0 hNotInRing hnall⟩,
           fun m hnf hng => ⟨by rwa [hFmr'], by rwa [hMetaMap']⟩⟩ X86.Entails.rfl))
        refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨hInv', x86VaBounds_enqueueVacatedGroup hVa⟩ X86.Entails.rfl)))
        have hBrkEq : X86.brkOwn st'.brkStart st'.brkCur = X86.brkOwn st.brkStart st.brkCur := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        have hSecEq : st'.secret = st.secret := by
          unfold st' Pure.enqueueVacatedGroupState; rw [List.getElem?_eq_getElem hvac.1]
        rw [← hCtxClose, hHeadPres, ← hMetaC, hGrpEq', hMa', hFmr', hBrkEq, hSecEq]
        simp only [beq_self_eq_true, ↓reduceIte, X86.sepConj_emp]
        sep_perm
  · have hOrNe : (g.freedMask ||| g.availMask != 0#32) = true := bne_iff_ne.mpr hOr0
    simp only [hOrNe, ↓reduceIte]
    have hOrComm : (g.availMask ||| g.freedMask) ≠ 0#32 := by rw [BitVec.or_comm]; exact hOr0
    exact hMarkB11 (vrf.hmask_ne0_in_ring hsc48 hOrComm)



end VerifiedLibraries.MallocngX86.NontrivialFree
