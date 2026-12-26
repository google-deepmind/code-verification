/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Placement
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps

/-!
# Verified x86-64 Machine Proof for `__malloc_alloc_meta`

Completes the machine-code proof of musl `mallocng`'s `__malloc_alloc_meta` (`malloc_alloc_metaAtom`,
765 bytes, inline `SYS_brk` syscalls + `getauxval(AT_RANDOM)` secret initialization + `free_meta_head`
ring pop + `avail_meta` bump carve + `avail_meta_areas` / `brk` / anonymous `PROT_NONE` `mmap`
slow paths) on top of `AllocMetaSlow`, exporting `malloc_alloc_meta_open_fnSpecAt`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.MallocngX86.AllocMeta

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps hiding step_bind
open VerifiedLibraries.MallocngX86.AllocMetaSlow
open scoped X86.SepNotation

/-! ## 1. Pure & Separation Helpers -/

private theorem reaches_or_elim {cfg : RunCfg} {pc : BitVec 64} {P Q : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hp : X86.Reaches cfg pc P post) (hq : X86.Reaches cfg pc Q post) :
    X86.Reaches cfg pc (P ∨ₛ Q) post := by
  rw [X86.Reaches.iff_execAt] at hp hq ⊢
  rw [X86.sepOr_sepConj_left]
  exact X86.sepOr_elim hp hq

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by
  cases sz <;> rfl

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by
  cases sz <;> rfl

private theorem allocMetaRegsWf_setRFlags {rb0 rb : X86Regs} {rf : RFlags}
    (hwf : AllocMetaRegsWf rb0 rb) (hdf : rf.df = false) :
    AllocMetaRegsWf rb0 (rb.setRFlags rf) :=
  ⟨by rw [readReg64_setRFlags]; exact hwf.1,
   by rw [readReg64_setRFlags]; exact hwf.2.1,
   by rw [readReg64_setRFlags]; exact hwf.2.2.1,
   by rw [readReg64_setRFlags]; exact hwf.2.2.2.1,
   hdf, hwf.2.2.2.2.2⟩

private theorem allocMeta_reloc_libc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    {off relocOff len : Nat} {addend : Int} {pfx sfx : List (BitVec 8)}
    (hrel : ({ offset := relocOff, kind := .pc32, target := .sym "__libc" false, addend := addend } : RelocSite) ∈
      malloc_alloc_metaAtom.relocs)
    (hlo : off ≤ relocOff) (hhi : relocOff + 4 ≤ off + len)
    (hbound : off + len ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoPfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs off (relocOff - off) = true)
    (hnoSfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs (relocOff + 4) (off + len - (relocOff + 4)) = true)
    (hpfx : (malloc_alloc_metaAtom.bytes.drop off).take (relocOff - off) = pfx)
    (hsfx : (malloc_alloc_metaAtom.bytes.drop (relocOff + 4)).take (off + len - (relocOff + 4)) = sfx) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
        X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off)
          (pfx ++ [b0, b1, b2, b3] ++ sfx)) ∧
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 (off + len)) +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.symAddr "__libc" +
          BitVec.ofInt 64 (addend + (((off + len : Nat) : Int) - (relocOff : Int))) := by
  have h := extract_pc32_plt32_insn hreal hrel rfl (Or.inl rfl)
    (malloc_alloc_metaAtom_notTlsPaired _) hLh.ndef_libc
    hlo hhi hbound hnoPfx hnoSfx hpfx hsfx
  rcases h with ⟨b0, b1, b2, b3, hcode, haddr⟩
  rw [malloc_alloc_metaAtom_id_eq] at hcode haddr
  exact ⟨b0, b1, b2, b3, hcode, by simpa [LinkPlacement.targetBase] using haddr⟩

private theorem sepList_split_idx {α : Type} (P : α → X86.SepProp) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      ∃ R : X86.SepProp,
        sepList P l = (P (l[i]'hi) ∗ R) ∧
        ∀ x : α, sepList P (l.set i x) = (P x ∗ R)
  | [], _, hi => nomatch hi
  | a :: as, 0, _ =>
    ⟨sepList P as, rfl, fun _ => rfl⟩
  | a :: as, i + 1, hi => by
    have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨R, hOld, hNew⟩ := sepList_split_idx P as i hi'
    refine ⟨P a ∗ R, ?_, fun x => ?_⟩
    · simp only [sepList_cons, List.getElem_cons_succ, hOld]; sep_perm
    · simp only [List.set_cons_succ, sepList_cons, hNew x]; sep_perm

private theorem freeMetaRingSep_pop_singleton (m : BitVec 64) :
    FreeMetaRingSep [m] =
      (X86.ptsToU64 m .full m ∗ X86.ptsToU64 (m + 8#64) .full m ∗ X86.ptsToUninit (m + 16#64) 24) := by
  unfold FreeMetaRingSep FreeMetaNode
  simp only [List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil, X86.sepConj_emp,
    Pure.ringPrev_singleton, Pure.ringNext_singleton,
    Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM, BitVec.add_zero]

private theorem freeMetaRingSep_pop_pair (m m1 : BitVec 64) :
    FreeMetaRingSep [m, m1] =
      (X86.ptsToU64 m .full m1 ∗ X86.ptsToU64 (m + 8#64) .full m1 ∗ X86.ptsToUninit (m + 16#64) 24 ∗
       X86.ptsToU64 m1 .full m ∗ X86.ptsToU64 (m1 + 8#64) .full m ∗ X86.ptsToUninit (m1 + 16#64) 24) := by
  unfold FreeMetaRingSep FreeMetaNode
  simp only [List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil, X86.sepConj_emp,
    Nat.zero_add, Pure.ringPrev_pair_0, Pure.ringNext_pair_0, Pure.ringPrev_pair_1, Pure.ringNext_pair_1,
    Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM, BitVec.add_zero]
  sep_perm

private theorem sepList_zipIdx_mid_eq {m m1 mLast : BitVec 64} (mid : List (BitVec 64)) :
    ∀ (k : Nat) (l : List (BitVec 64)),
      (∀ (j : Nat), j < l.length →
        Pure.ringPrev (m :: m1 :: (mid ++ [mLast])) (k + j + 2) =
          Pure.ringPrev (m1 :: (mid ++ [mLast])) (k + j + 1) ∧
        Pure.ringNext (m :: m1 :: (mid ++ [mLast])) (k + j + 2) =
          Pure.ringNext (m1 :: (mid ++ [mLast])) (k + j + 1)) →
      sepList (fun p : BitVec 64 × Nat =>
        FreeMetaNode p.1 (Pure.ringPrev (m :: m1 :: (mid ++ [mLast])) p.2)
          (Pure.ringNext (m :: m1 :: (mid ++ [mLast])) p.2)) (l.zipIdx (k + 2)) =
      sepList (fun p : BitVec 64 × Nat =>
        FreeMetaNode p.1 (Pure.ringPrev (m1 :: (mid ++ [mLast])) p.2)
          (Pure.ringNext (m1 :: (mid ++ [mLast])) p.2)) (l.zipIdx (k + 1))
  | _, [], _ => rfl
  | k, x :: xs, h => by
    simp only [List.zipIdx_cons, sepList_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    rw [h0.1, h0.2]
    have htl := sepList_zipIdx_mid_eq mid (k + 1) xs (fun j hj => by
      have h' := h (j + 1) (by simp; omega)
      have ha1 : k + 1 + j + 2 = k + (j + 1) + 2 := by omega
      have ha2 : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
      rw [ha1, ha2]; exact h')
    rw [show k + 2 + 1 = k + 1 + 2 by omega, show k + 1 + 1 = (k + 1) + 1 by omega, htl]

private theorem freeMetaRingSep_pop_three (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ∃ R : X86.SepProp,
      FreeMetaRingSep (m :: m1 :: (mid ++ [mLast])) =
        (X86.ptsToU64 m .full mLast ∗ X86.ptsToU64 (m + 8#64) .full m1 ∗ X86.ptsToUninit (m + 16#64) 24 ∗
         X86.ptsToU64 m1 .full m ∗ X86.ptsToU64 (mLast + 8#64) .full m ∗ R) ∧
      FreeMetaRingSep (m1 :: (mid ++ [mLast])) =
        (X86.ptsToU64 m1 .full mLast ∗ X86.ptsToU64 (mLast + 8#64) .full m1 ∗ R) := by
  let oldR := m :: m1 :: (mid ++ [mLast])
  let newR := m1 :: (mid ++ [mLast])
  let Rmid :=
    X86.ptsToU64 (m1 + 8#64) .full (Pure.ringNext newR 0) ∗
    X86.ptsToUninit (m1 + 16#64) 24 ∗
    sepList (fun p : BitVec 64 × Nat =>
      FreeMetaNode p.1 (Pure.ringPrev newR p.2) (Pure.ringNext newR p.2)) (mid.zipIdx 1) ∗
    X86.ptsToU64 mLast .full (Pure.ringPrev newR (mid.length + 1)) ∗
    X86.ptsToUninit (mLast + 16#64) 24
  have hMidEq :
      sepList (fun p : BitVec 64 × Nat =>
        FreeMetaNode p.1 (Pure.ringPrev oldR p.2) (Pure.ringNext oldR p.2)) (mid.zipIdx 2) =
      sepList (fun p : BitVec 64 × Nat =>
        FreeMetaNode p.1 (Pure.ringPrev newR p.2) (Pure.ringNext newR p.2)) (mid.zipIdx 1) :=
    sepList_zipIdx_mid_eq mid 0 mid (fun j hj => by
      simp only [Nat.zero_add]
      exact ⟨Pure.ringPrev_three_mid m m1 mid mLast hj, Pure.ringNext_three_mid m m1 mid mLast hj⟩)
  refine ⟨Rmid, ?_, ?_⟩
  · unfold FreeMetaRingSep
    simp only [List.zipIdx_cons, List.zipIdx_append, List.zipIdx_nil, sepList_cons,
      sepList_append, sepList_nil, X86.sepConj_emp, Nat.zero_add, Nat.add_comm 2 mid.length]
    dsimp only [Rmid, newR]
    rw [show mid.zipIdx (1 + 1) = mid.zipIdx 2 from rfl, hMidEq,
        Pure.ringPrev_three_0, Pure.ringNext_three_0, Pure.ringPrev_three_1, Pure.ringNext_three_1,
        Pure.ringPrev_three_last, Pure.ringNext_three_last_old]
    unfold FreeMetaNode
    simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM, BitVec.add_zero]
    sep_perm
  · unfold FreeMetaRingSep
    simp only [List.zipIdx_cons, List.zipIdx_append, List.zipIdx_nil, sepList_cons,
      sepList_append, sepList_nil, X86.sepConj_emp, Nat.zero_add, Nat.add_comm 1 mid.length]
    dsimp only [Rmid, newR]
    rw [Pure.ringPrev_three_head_rest, Pure.ringNext_three_last_new]
    unfold FreeMetaNode
    simp only [Pure.META_OFF_PREV, Pure.META_OFF_NEXT, Pure.META_OFF_MEM, BitVec.add_zero]
    sep_perm

private theorem inv_set_ctxBrk_neg1 {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) :
    Pure.MallocngStateInv { st with ctxBrk := -1#64 } := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    _, _, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  unfold Pure.MallocngStateInv; dsimp only
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd rfl h,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

private theorem inv_extra_facts {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st) :
    st.initDone ≤ 1 ∧ st.availMetaCount ≤ Pure.META_AREA_NSLOTS ∧
    (∀ ma ∈ st.metaAreas, ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
    st.freeMetaRing.Nodup ∧
    (0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas) := by
  rcases hInv with ⟨hinit, _, havc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma_wf, hfm_nd, _, _, _, _, _, _, _, _, _, hsh_lb⟩
  exact ⟨hinit, havc, fun ma h => (hma_wf ma h).2.2.2.2, hfm_nd, hsh_lb.1⟩

private theorem allocMetaPostPure_of_set_ctxBrk_neg1 {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : Pure.AllocMetaPostPure { st with ctxBrk := -1#64 } st' m) :
    Pure.AllocMetaPostPure st st' m := h

private theorem exists_leBytes64_eq {bs : List (BitVec 8)} (hlen : bs.length = 8) :
    ∃ v : BitVec 64, AsmCore.leBytes64 v = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hLo : ∀ {n m : Nat} (a : BitVec n) (b : BitVec m) (k : Nat),
        k + 8 ≤ m → (a ++ b).extractLsb' k 8 = b.extractLsb' k 8 := by
      intro n m a b k h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, show k + i < m by omega]
    have hHi : ∀ {n m : Nat} (a : BitVec n) (b : BitVec m) (k : Nat),
        m ≤ k → (a ++ b).extractLsb' k 8 = a.extractLsb' (k - m) 8 := by
      intro n m a b k h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : ¬ (k + i < m) := by omega
      have h2 : k + i - m = (k - m) + i := by omega
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, h1, h2]
    have hSelf : ∀ (b : BitVec 8), b.extractLsb' 0 8 = b := by
      intro b; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    unfold AsmCore.leBytes64
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 24 (by decide), hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 32 (by decide), hHi _ _ 24 (by decide), hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 40 (by decide), hHi _ _ 32 (by decide), hHi _ _ 24 (by decide), hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 48 (by decide), hHi _ _ 40 (by decide), hHi _ _ 32 (by decide), hHi _ _ 24 (by decide), hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hLo _ _ 0 (by decide), hSelf]
    · rw [hHi _ _ 56 (by decide), hHi _ _ 48 (by decide), hHi _ _ 40 (by decide), hHi _ _ 32 (by decide), hHi _ _ 24 (by decide), hHi _ _ 16 (by decide), hHi _ _ 8 (by decide), hSelf]
  · omega

private theorem readReg64_afterSyscall_rax (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rax = ret := rfl

private theorem auxvLookup_some_of_mem {pairs : List (BitVec 64 × BitVec 64)} {v : BitVec 64}
    (hmem : (25#64, v) ∈ pairs) : ∃ p, auxvLookup 25#64 pairs = some p := by
  induction pairs with
  | nil => nomatch hmem
  | cons kv tl ih =>
    rcases kv with ⟨k, v0⟩
    unfold auxvLookup
    by_cases hk : k = 25#64
    · exact ⟨v0, by simp [hk]⟩
    · simp only [hk, ↓reduceIte]
      rcases List.mem_cons.mp hmem with heq | htl
      · exact absurd (Prod.mk.inj heq).1.symm hk
      · exact ih htl

/-! ## 2. Fast Path 2: Carve From `avail_meta` (`0x23c..0x257 -> allocMeta_tail_257`) -/

private theorem allocMeta_avail_23c {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (hav : 0 < st.availMetaCount)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x23c#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hInvF := inv_allocMeta_facts hInv
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas →
            st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  -- `0x23c`: `mov AVAIL_META_COUNT(%rip), %rax` (7B, reloc `0x23f`, addend `0x1c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x23c) (relocOff := 0x23f) (len := 7) (addend := 0x1c)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨a0, a1, a2, a3, hc23c, ha23c⟩
  have hdec23c : X86.decode [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr a0 a1 a2 a3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs23c := step_mov_load64 (cfg := cfg) (pc := base + 0x23c#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
    (bs := [0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb)
    (q := .full) (v := BitVec.ofNat 64 st.availMetaCount) rfl (by simp) (by simp) hdec23c
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x23c#64 + 7#64 = base + BitVec.ofNat 64 (0x23c + 7) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha23c]; rfl)
  refine step_bind (by simpa using hc23c) hs23c (by dsimp only [ctxAddr]; sep_perm) ?_
  have hpc243 : base + 0x23c#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length =
      base + 0x243#64 := by
    rw [show ([0x48#8, 0x8b#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc]; rfl
  rw [hpc243]
  let rb1 := rb.writeReg64 .rax (BitVec.ofNat 64 st.availMetaCount)
  -- `0x243`: `test %rax, %rax` (3B: `48 85 c0`)
  have hc243 := allocMeta_noReloc (off := 0x243) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc243 (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb1)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc246 : base + 0x243#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = base + 0x246#64 := by
    rw [show [0x48#8, 0x85#8, 0xc0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
  rw [hpc246]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hAvNe0 : BitVec.ofNat 64 st.availMetaCount ≠ 0#64 := by
    intro heq
    have h := congrArg BitVec.toNat heq
    have hle := (inv_extra_facts hInv).2.1
    have hns : Pure.META_AREA_NSLOTS = 101 := rfl
    simp only [BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hzf2_false : rb2.rflags.zf = false := by
    rw [hzf2]; change (computeLogicFlags .Q64 (rb1.readReg64 .rax) rb1.rflags.df).1.zf = false
    rw [computeLogicFlags_Q64_zf]; dsimp only [rb1]; rw [readReg64_writeReg64_self, beq_false_of_ne hAvNe0]
  -- `0x246`: `je 0xd7` (6B: `0f 84 8b fe ff ff`, NOT taken)
  have hc246 := allocMeta_noReloc (off := 0x246) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8]) hreal (by decide) (by decide) (by decide)
  refine step_bind hc246 (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8])
    (cc := .e) (disp := BitVec.ofInt 64 (-373)) (rb := rb2)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc24c : (if evalCond .e rb2.rflags = true then
      base + 0x246#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length +
        BitVec.ofInt 64 (-373)
    else base + 0x246#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length) =
    base + 0x24c#64 := by
    dsimp only [evalCond]; simp only [hzf2_false, Bool.false_eq_true, ↓reduceIte]
    rw [show [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length = 6 from rfl,
        BitVec.add_assoc]; rfl
  rw [hpc24c]
  -- `0x24c`: `mov AVAIL_META(%rip), %r12` (7B, reloc `0x24f`, addend `0x14`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x24c) (relocOff := 0x24f) (len := 7) (addend := 0x14)
    (pfx := [0x4c#8, 0x8b#8, 0x25#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc24c, ha24c⟩
  have hdec24c : X86.decode [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r12) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs24c := step_mov_load64 (cfg := cfg) (pc := base + 0x24c#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META)
    (bs := [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3]) (dst := .r12) (rb := rb2)
    (q := .full) (v := st.availMeta) rfl (by simp) (by simp) hdec24c
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x24c#64 + 7#64 = base + BitVec.ofNat 64 (0x24c + 7) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha24c]; rfl)
  refine step_bind (by simpa using hc24c) hs24c (by sep_perm) ?_
  have hpc253 : base + 0x24c#64 + BitVec.ofNat 64 ([0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x253#64 := by
    rw [show ([0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
        BitVec.add_assoc]; rfl
  rw [hpc253]
  let rb3 := rb2.writeReg64 .r12 st.availMeta
  -- `0x253`: `sub $1, %rax` (4B: `48 83 e8 01`)
  have hc253 := allocMeta_noReloc (off := 0x253) (len := 4) (bs := [0x48#8, 0x83#8, 0xe8#8, 0x01#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc253 (step_addsub_r64_imm (bs := [0x48#8, 0x83#8, 0xe8#8, 0x01#8])
    (op := .sub) (r := .rax) (imm := 1#64) (rb := rb3) (Or.inr rfl)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc257 : base + 0x253#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xe8#8, 0x01#8].length = base + 0x257#64 := by
    rw [show [0x48#8, 0x83#8, 0xe8#8, 0x01#8].length = 4 from rfl, BitVec.add_assoc]; rfl
  rw [hpc257]
  have hRax3 : rb3.readReg64 .rax = BitVec.ofNat 64 st.availMetaCount := by
    dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rb2.regs.get .rax = _; rw [hregs2, regs_setRFlags]
    exact readReg64_writeReg64_self rb .rax _
  have hSubIf : (if AluOp.sub = AluOp.add then rb3.readReg64 .rax + 1#64 else rb3.readReg64 .rax - 1#64) =
      BitVec.ofNat 64 (st.availMetaCount - 1) := by
    simp only [reduceCtorEq, ↓reduceIte, hRax3]
    rw [show BitVec.ofNat 64 st.availMetaCount = BitVec.ofNat 64 (st.availMetaCount - 1) + 1#64 by
      have : st.availMetaCount = (st.availMetaCount - 1) + 1 := by omega
      rw [this]; bv_omega]
    bv_omega
  rw [hSubIf]
  have hdf3 : rb3.rflags.df = false := by
    dsimp only [rb3]; change rb2.rflags.df = false; rw [hdf2]; exact hwf.2.2.2.2.1
  have hdf4 : (match AluOp.sub with
      | .add => computeAdd .Q64 (rb3.readReg64 .rax) 1#64 false rb3.rflags.df
      | _ => computeSub .Q64 (rb3.readReg64 .rax) 1#64 false rb3.rflags.df).2.df = false := hdf3
  generalize (match AluOp.sub with
      | .add => computeAdd .Q64 (rb3.readReg64 .rax) 1#64 false rb3.rflags.df
      | _ => computeSub .Q64 (rb3.readReg64 .rax) 1#64 false rb3.rflags.df).2 = rf4 at hdf4 ⊢
  let rb4 := (rb3.writeReg64 .rax (BitVec.ofNat 64 (st.availMetaCount - 1))).setRFlags rf4
  -- Apply `Pure.carveAvailMeta_exists` and split the uncarved tail of `st.metaAreas[idx]`
  obtain ⟨idx, hidx, hAvEq, hkLt, hRemSplit, hPostPure⟩ :=
    Pure.carveAvailMeta_exists hInv hinit hring hav
  let ma := st.metaAreas[idx]'hidx
  let ma' : Pure.MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
  let st' := Pure.carveAvailMetaState st idx ma'
  obtain ⟨Rma, hMaOld, hMaNew⟩ := sepList_split_idx (MetaAreaAt x86VmResources vg st.secret) st.metaAreas idx hidx
  have hMaSplit : MetaAreaAt x86VmResources vg st.secret ma =
      (X86.ptsToUninit st.availMeta 40 ∗
       MetaAreaAt x86VmResources vg st.secret ma') := by
    unfold MetaAreaAt
    have hnextEq : ma'.next = ma.next := rfl
    have hbaseEq : ma'.base = ma.base := rfl
    rw [hnextEq, hbaseEq]
    have hHdr : Pure.META_AREA_HDR_BYTES = 24 := rfl
    have hStr : Pure.META_STRIDE_BYTES = 40 := rfl
    have hns : Pure.META_AREA_NSLOTS = 101 := rfl
    have hkLt' : ma.carvedSlots < 101 := by rw [← hns]; exact hkLt
    have h1 : 40 * (101 - ma.carvedSlots) = 40 + 40 * (101 - (ma.carvedSlots + 1)) := by omega
    have h2 : 40 + 40 * (101 - (ma.carvedSlots + 1)) ≤ 2 ^ 64 := by omega
    have hEq1 : ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * ma.carvedSlots) =
        st.availMeta := hAvEq.symm
    have hEq2 : st.availMeta + 40#64 =
        ma.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * ma'.carvedSlots) := by
      rw [hAvEq]; dsimp only [ma']; rw [hHdr, hStr, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 24 + 40 * ma.carvedSlots + 40 = 24 + 40 * (ma.carvedSlots + 1) by omega]
    rw [hEq1, hStr, hns, h1, X86.ptsToUninit_add h2, hEq2]
    sep_perm
  have hVa' : X86VaBounds st' := by
    refine ⟨fun a ha => ?_, hVa.2.1, hVa.2.2⟩
    have hBases : st'.metaAreas.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base := by
      dsimp only [st', Pure.carveAvailMetaState]; rw [List.map_set]
      have hsame : ma'.base = (st.metaAreas.map Pure.MetaAreaDesc.base)[idx]'(by simp [hidx]) := by
        simp [ma', ma]
      rw [hsame, List.set_getElem_self]
    have hMem : a.base ∈ st.metaAreas.map Pure.MetaAreaDesc.base := by
      rw [← hBases]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hMem with ⟨b, hb, hbeq⟩
    rw [← hbeq]; exact hVa.1 b hb
  have hmVa : st.availMeta.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat := by
    have hma_va : ma.base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat := hVa.1 ma (List.getElem_mem hidx)
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hns : Pure.META_AREA_NSLOTS = 101 := rfl
    have hstr : Pure.META_STRIDE_BYTES = 40 := rfl
    have hkLt' : ma.carvedSlots < 101 := by rw [← hns]; exact hkLt
    have hOffLt : 24 + 40 * ma.carvedSlots < 2 ^ 64 := by omega
    have hnat : st.availMeta.toNat = ma.base.toNat + (24 + 40 * ma.carvedSlots) := by
      dsimp only [ma] at hma_va hkLt' hOffLt ⊢
      rw [hAvEq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt (by omega)]
    omega
  have hwf4 : AllocMetaRegsWf rb0 rb4 := by
    have hreg : ∀ r, r ≠ .rax → r ≠ .r12 → rb4.readReg64 r = rb.readReg64 r := by
      intro r h1 h2
      dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm,
        readReg64_writeReg64_of_ne _ h2.symm]
      change rb2.regs.get r = _; rw [hregs2, regs_setRFlags]
      exact readReg64_writeReg64_of_ne rb h1.symm _
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · rw [hreg .rsp (by decide) (by decide)]; exact hwf.1
    · rw [hreg .r13 (by decide) (by decide)]; exact hwf.2.1
    · rw [hreg .r14 (by decide) (by decide)]; exact hwf.2.2.1
    · rw [hreg .r15 (by decide) (by decide)]; exact hwf.2.2.2.1
    · exact hdf4
  have hr12_4 : rb4.readReg64 .r12 = st.availMeta := by
    dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]
  have hrax4 : rb4.readReg64 .rax = BitVec.ofNat 64 st'.availMetaCount := by
    dsimp only [rb4]; rw [readReg64_setRFlags, readReg64_writeReg64_self]; rfl
  have hLenEq : st'.metaAreas.length = st.metaAreas.length := by
    dsimp only [st', Pure.carveAvailMetaState]; exact List.length_set
  let Rtail : X86.SepProp :=
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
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
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    (MetaAreaAt x86VmResources vg st.secret ma' ∗ Rma) ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart st.brkCur ∗
    SlabPool x86VmResources vg physAvail slotsAvail ∗
    (if 0 < st.availMetaAreas then X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) else X86.emp)
  refine X86.Reaches.mono_pre ?_
    (allocMeta_tail_257 (fastOnly := fastOnly) (physRem := physAvail) (slotsRem := slotsAvail)
      (oldAv := st.availMeta) (oldCnt := BitVec.ofNat 64 st.availMetaCount)
      (R := Rtail) hPl hLh hreal hcap40 hcap264 hwf4 hr12_4 hrax4 rfl hPostPure hmVa
      (by rw [maxHeapPhysInit_eq, hLenEq]; change 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ _; omega)
      (Or.inl ⟨Or.inr hav, hLenEq, by dsimp only [st', Pure.carveAvailMetaState]; omega, rfl, rfl⟩)
      (Nat.le_refl _)
      ?_)
  · rw [hMaOld, hMaSplit]; dsimp only [Rtail, base, ctxAddr]; sep_perm
  · dsimp only [Rtail]
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    have hMaEq' : sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas =
        (MetaAreaAt x86VmResources vg st.secret ma' ∗ Rma) := hMaNew ma'
    rw [hMaEq']
    have hCap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail ≤ X86_MAX_HEAP_PHYS_INIT := by
      rw [hLenEq]; change 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤ _; omega
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨hPostPure.1, hVa'⟩ X86.Entails.rfl)
      (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
        (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap', hAvLim0, hBrkLim0⟩))))
    dsimp only [st', Pure.carveAvailMetaState, ctxAddr, freeMetaHead, activeRingHead]
    sep_perm

/-! ## 3. Slow Path `SYS_brk` & Fallback Dispatch (`0xd7..0x12d`, `0x194..0x209`) -/

set_option maxHeartbeats 800000 in
private theorem allocMeta_slow_d7 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys8 : 8192 ≤ physAvail) (hSlots2 : 2 ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0xd7#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hInvF := inv_allocMeta_facts hInv
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas →
            st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  -- `0xd7`: `cmpq $0, AVAIL_META_AREAS(%rip)` (8B, reloc `0xda`, addend `0x23`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xd7) (relocOff := 0xda) (len := 8) (addend := 0x23)
    (pfx := [0x48#8, 0x83#8, 0x3d#8]) (sfx := [0x00#8])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨a0, a1, a2, a3, hc0d7, ha0d7⟩
  have hdec0d7 : X86.decode [0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] =
      some (.alu .cmp .Q64 (.mem (ripRelAddr a0 a1 a2 a3)) (.imm 0#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs0d7 := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0xd7#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (imm := 0#64) (bs := [0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8]) (rb := rb)
    (q := .full) (v := BitVec.ofNat 64 st.availMetaAreas) rfl (by simp) (by simp) hdec0d7
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0xd7#64 + 8#64 = base + BitVec.ofNat 64 (0xd7 + 8) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha0d7]; rfl)
  refine step_bind (by simpa using hc0d7) hs0d7 (by dsimp only [ctxAddr]; sep_perm) ?_
  have hpc0df : base + 0xd7#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] : List (BitVec 8)).length =
      base + 0xdf#64 := by
    rw [show ([0x48#8, 0x83#8, 0x3d#8, a0, a1, a2, a3, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
        BitVec.add_assoc]; rfl
  rw [hpc0df]
  have hzf0df : (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rb.rflags.df).2.zf =
      (BitVec.ofNat 64 st.availMetaAreas == 0#64) := computeSub_Q64_zf _ _ _
  have hdf0df : (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rb.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rb.rflags.df).2 = rf0df at hzf0df hdf0df ⊢
  let rb0df := rb.setRFlags rf0df
  -- `0xdf`: `jne 0x287` (6B: `0f 85 a2 01 00 00`)
  have hc0df := allocMeta_noReloc (off := 0xdf) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
  refine step_bind hc0df (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8])
    (cc := .ne) (disp := 0x1a2#64) (rb := rb0df)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hwf0df : AllocMetaRegsWf rb0 rb0df :=
    ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hdf0df, hwf.2.2.2.2.2⟩
  by_cases hAvPos : 0 < st.availMetaAreas
  · -- Cached `avail_meta_areas > 0` -> jump to `0x287` (`allocMeta_cached_287`)
    have hAvNe0 : BitVec.ofNat 64 st.availMetaAreas ≠ 0#64 := by
      intro heq
      have h := congrArg BitVec.toNat heq
      have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      have hlim := hAvLim0 hAvPos
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hpc287 : (if evalCond .ne rb0df.rflags = true then
        base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length + 0x1a2#64
      else base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length) =
      base + 0x287#64 := by
      rw [show evalCond .ne rb0df.rflags = !rf0df.zf from rfl, hzf0df, beq_false_of_ne hAvNe0]
      simp only [Bool.not_false, ↓reduceIte]
      rw [show [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length = 6 from rfl,
          BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc287]
    refine X86.Reaches.mono_pre ?_
      (allocMeta_cached_287 hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 (by omega)
        hInv hVa hCap0 hAvLim0 hBrkLim0 hinit hring havc0 hAvPos hwf0df)
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
          (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
            (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap0, hAvLim0, hBrkLim0⟩))))))))
    dsimp only [ctxAddr]; sep_perm
  · -- `st.availMetaAreas = 0` -> fall through to `0xe5`
    have hav0 : st.availMetaAreas = 0 := by omega
    have hpc0e5 : (if evalCond .ne rb0df.rflags = true then
        base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length + 0x1a2#64
      else base + 0xdf#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length) =
      base + 0xe5#64 := by
      rw [show evalCond .ne rb0df.rflags = !rf0df.zf from rfl, hzf0df, hav0]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show [0x0f#8, 0x85#8, 0xa2#8, 0x01#8, 0x00#8, 0x00#8].length = 6 from rfl,
          BitVec.add_assoc]; rfl
    rw [hpc0e5]
    -- Shared `0x115` brk-failure handler: set `ctx.brk := -1` and fall through to `allocMeta_mmap_12e`
    have hFail115 : ∀ (rbF : X86Regs) (curCtxBrk : BitVec 64),
        AllocMetaRegsWf rb0 rbF →
        X86.Reaches cfg (base + 0x115#64)
          (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rbF ∗
           AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
             (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
           u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
           X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
           X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
           X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
           X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗
           sepList MetaSlot st.groups ∗
           sepList (GroupAt x86VmResources vg) st.groups ∗
           sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
           FreeMetaRingSep st.freeMetaRing ∗
           X86.brkOwn st.brkStart st.brkCur ∗
           SlabPool x86VmResources vg physAvail slotsAvail)
          (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
      intro rbF curCtxBrk hwfF
      -- `0x115`: `cmpq $0, AVAIL_META_AREAS(%rip)` (8B, reloc `0x118`, addend `0x23`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x115) (relocOff := 0x118) (len := 8) (addend := 0x23)
        (pfx := [0x48#8, 0x83#8, 0x3d#8]) (sfx := [0x00#8])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨f0, f1, f2, f3, hc115, ha115⟩
      have hdec115 : X86.decode [0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] =
          some (.alu .cmp .Q64 (.mem (ripRelAddr f0 f1 f2 f3)) (.imm 0#64), 8) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs115 := step_cmp_mem64_imm (cfg := cfg) (pc := base + 0x115#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) (imm := 0#64)
        (bs := [0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8]) (rb := rbF)
        (q := .full) (v := BitVec.ofNat 64 st.availMetaAreas) rfl (by simp) (by simp) hdec115
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x115#64 + 8#64 = base + BitVec.ofNat 64 (0x115 + 8) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha115]; rfl)
      refine step_bind (by simpa using hc115) hs115 (by sep_perm) ?_
      have hpc11d : base + 0x115#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] : List (BitVec 8)).length =
          base + 0x11d#64 := by
        rw [show ([0x48#8, 0x83#8, 0x3d#8, f0, f1, f2, f3, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc11d]
      have hzf11d : (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rbF.rflags.df).2.zf = true := by
        rw [computeSub_Q64_zf, hav0]; rfl
      have hdf11d : (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rbF.rflags.df).2.df = false :=
        hwfF.2.2.2.2.1
      generalize (computeSub .Q64 (BitVec.ofNat 64 st.availMetaAreas) 0#64 false rbF.rflags.df).2 = rf11d at hzf11d hdf11d ⊢
      let rbF1 := rbF.setRFlags rf11d
      -- `0x11d`: `movq $-1, BRK(%rip)` (11B, reloc `0x120`, addend `0x390`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x11d) (relocOff := 0x120) (len := 11) (addend := 0x390)
        (pfx := [0x48#8, 0xc7#8, 0x05#8]) (sfx := [0xff#8, 0xff#8, 0xff#8, 0xff#8])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨g0, g1, g2, g3, hc11d, ha11d⟩
      have hdec11d : X86.decode [0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] =
          some (.mov .Q64 (.mem (ripRelAddr g0 g1 g2 g3)) (.imm 0xffffffffffffffff#64), 11) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs11d := step_mov_store64_full (cfg := cfg) (pc := base + 0x11d#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
        (bs := [0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbF1)
        (oldVal := curCtxBrk) (newVal := -1#64) rfl (by simp) (by simp) hdec11d
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x11d#64 + 11#64 = base + BitVec.ofNat 64 (0x11d + 11) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 11#64 from rfl, hpc, ha11d]; rfl)
        rfl (Or.inr ⟨0xffffffffffffffff#64, rfl⟩)
      refine step_bind (by simpa using hc11d) hs11d (by sep_perm) ?_
      have hpc128 : base + 0x11d#64 + BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] : List (BitVec 8)).length =
          base + 0x128#64 := by
        rw [show ([0x48#8, 0xc7#8, 0x05#8, g0, g1, g2, g3, 0xff#8, 0xff#8, 0xff#8, 0xff#8] : List (BitVec 8)).length = 11 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc128]
      -- `0x128`: `jne 0x287` (6B: `0f 85 59 01 00 00`, NOT taken)
      have hc128 := allocMeta_noReloc (off := 0x128) (len := 6)
        (bs := [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc128 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8])
        (cc := .ne) (disp := 0x159#64) (rb := rbF1)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc12e : (if evalCond .ne rbF1.rflags = true then
          base + 0x128#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8].length + 0x159#64
        else base + 0x128#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8].length) =
        base + 0x12e#64 := by
        rw [show evalCond .ne rbF1.rflags = !rf11d.zf from rfl, hzf11d]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show [0x0f#8, 0x85#8, 0x59#8, 0x01#8, 0x00#8, 0x00#8].length = 6 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc12e]
      let stM : Pure.MallocngState := { st with ctxBrk := -1#64 }
      have hInvM : Pure.MallocngStateInv stM := inv_set_ctxBrk_neg1 hInv
      have hwfF1 : AllocMetaRegsWf rb0 rbF1 :=
        ⟨hwfF.1, hwfF.2.1, hwfF.2.2.1, hwfF.2.2.2.1, hdf11d, hwfF.2.2.2.2.2⟩
      have hMmap := allocMeta_mmap_12e (retAddr := retAddr) (st := stM) hPl hLh hMetaVma hSpecs hreal
        hcap128 hcap264 hspAlign0 (by omega) hSlots2 hInvM hVa hCap0 hBrkLim0 hinit hring havc0 hav0 hwfF1
      refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) hMmap
      dsimp only [stM, ctxAddr, freeMetaHead, activeRingHead]
      rw [hav0]; sep_perm
    -- Shared `0x1f7` brk-success handler: `mov %rbp, BRK(%rip); movq $1, AVAIL_META_AREAS(%rip); jmp 0x29f`
    have hSucc1f7 : ∀ (rbS : X86Regs) (p curCtxBrk newBrk : BitVec 64) (physRem slotsRem : Nat),
        AllocMetaRegsWf rb0 rbS →
        rbS.readReg64 .rbx = p →
        rbS.readReg64 .rbp = newBrk →
        physRem = physAvail - 4096 →
        slotsAvail - 2 ≤ slotsRem →
        slotsRem ≤ slotsAvail →
        p.toNat % 4096 = 0 →
        Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat →
        p.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat →
        st.brkStart.toNat ≤ newBrk.toNat →
        newBrk.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1) →
        newBrk.toNat ≤ X86_USER_VA_LIMIT.toNat →
        newBrk ≠ 0#64 →
        newBrk ≠ -1#64 →
        newBrk.toNat % 4096 = 0 →
        X86.Reaches cfg (base + 0x1f7#64)
          (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rbS ∗
           AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
             (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
           X86.ptsToUninit p 4096 ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
           u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
           X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
           X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
           X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
           X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
           X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full curCtxBrk ∗
           sepList MetaSlot st.groups ∗
           sepList (GroupAt x86VmResources vg) st.groups ∗
           sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
           FreeMetaRingSep st.freeMetaRing ∗
           X86.brkOwn st.brkStart newBrk ∗
           SlabPool x86VmResources vg physRem slotsRem)
          (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
      intro rbS p curCtxBrk newBrk physRem slotsRem hwfS hrbxS hrbpS hPhysRemEq hSlotsRemLo hSlotsRemHi
        hpPg hpMin hpLim hBrkGe hBrkLe hBrkX86 hBrkNe0 hBrkNeM1 hBrkPg
      -- `0x1f7`: `mov %rbp, BRK(%rip)` (7B, reloc `0x1fa`, addend `0x394`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1f7) (relocOff := 0x1fa) (len := 7) (addend := 0x394)
        (pfx := [0x48#8, 0x89#8, 0x2d#8]) (sfx := [])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨s0, s1, s2, s3, hc1f7, ha1f7⟩
      have hdec1f7 : X86.decode [0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3] =
          some (.mov .Q64 (.mem (ripRelAddr s0 s1 s2 s3)) (.reg .rbp), 7) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs1f7 := step_mov_store64_full (cfg := cfg) (pc := base + 0x1f7#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
        (bs := [0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3]) (rb := rbS)
        (oldVal := curCtxBrk) (newVal := newBrk) rfl (by simp) (by simp) hdec1f7
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x1f7#64 + 7#64 = base + BitVec.ofNat 64 (0x1f7 + 7) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1f7]; rfl)
        hrbpS (Or.inl ⟨.rbp, rfl⟩)
      refine step_bind (by simpa using hc1f7) hs1f7 (by sep_perm) ?_
      have hpc1fe : base + 0x1f7#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3] : List (BitVec 8)).length =
          base + 0x1fe#64 := by
        rw [show ([0x48#8, 0x89#8, 0x2d#8, s0, s1, s2, s3] : List (BitVec 8)).length = 7 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc1fe]
      -- `0x1fe`: `movq $1, AVAIL_META_AREAS(%rip)` (11B, reloc `0x201`, addend `0x20`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1fe) (relocOff := 0x201) (len := 11) (addend := 0x20)
        (pfx := [0x48#8, 0xc7#8, 0x05#8]) (sfx := [0x01#8, 0x00#8, 0x00#8, 0x00#8])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨t0, t1, t2, t3, hc1fe, ha1fe⟩
      have hdec1fe : X86.decode [0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
          some (.mov .Q64 (.mem (ripRelAddr t0 t1 t2 t3)) (.imm 1#64), 11) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs1fe := step_mov_store64_full (cfg := cfg) (pc := base + 0x1fe#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
        (bs := [0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbS)
        (oldVal := BitVec.ofNat 64 st.availMetaAreas) (newVal := BitVec.ofNat 64 (0 + 1)) rfl (by simp) (by simp) hdec1fe
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x1fe#64 + 11#64 = base + BitVec.ofNat 64 (0x1fe + 11) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 11#64 from rfl, hpc, ha1fe]; rfl)
        rfl (Or.inr ⟨1#64, rfl⟩)
      refine step_bind (by simpa using hc1fe) hs1fe (by sep_perm) ?_
      have hpc209 : base + 0x1fe#64 + BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length =
          base + 0x209#64 := by
        rw [show ([0x48#8, 0xc7#8, 0x05#8, t0, t1, t2, t3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 11 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc209]
      -- `0x209`: `jmp 0x29f` (5B: `e9 91 00 00 00`)
      have hc209 := allocMeta_noReloc (off := 0x209) (len := 5)
        (bs := [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc209 (step_jmp_rel (bs := [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8])
        (disp := 0x91#64) (rb := rbS) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc29f : base + 0x209#64 + BitVec.ofNat 64 [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8].length + 0x91#64 =
          base + 0x29f#64 := by
        rw [show [0xe9#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8].length = 5 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc29f]
      have hShLb : 0 < st.metaAllocShift →
          2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤ Pure.mprotectMetaCount st.metaAreas + 0 := by
        intro hpos; have := (inv_extra_facts hInv).2.2.2.2 hpos; rw [hav0] at this; exact this
      refine X86.Reaches.mono_pre ?_
        (allocMeta_link_29f (fromMmap := false) (physRem := physRem) (slotsRem := slotsRem)
          (newAvailAreas := 0) (newShift := st.metaAllocShift)
          (newCtxBrk := newBrk) (newBrkCur := newBrk) (p := p) (oldAvailBrk := st.availMetaAreaBrk)
          hPl hLh hreal (by omega) hcap264 (by omega) hPhysRemEq hSlotsRemLo hSlotsRemHi
          hInv hVa hCap0 hBrkLim0 hinit hring havc0 hpPg hpMin (by omega) hInvF.2.1
          hBrkGe hBrkLe hBrkX86 (fun h0 => absurd h0 hBrkNe0)
          (fun _ => ⟨rfl, hBrkPg⟩) hShLb hwfS hrbxS)
      simp only [Nat.lt_irrefl, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _)
    -- `0xe5`: `mov BRK(%rip), %rbx` (7B, reloc `0xe8`, addend `0x394`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xe5) (relocOff := 0xe8) (len := 7) (addend := 0x394)
      (pfx := [0x48#8, 0x8b#8, 0x1d#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨b0, b1, b2, b3, hc0e5, ha0e5⟩
    have hdec0e5 : X86.decode [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] =
        some (.mov .Q64 (.reg .rbx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs0e5 := step_mov_load64 (cfg := cfg) (pc := base + 0xe5#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
      (bs := [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3]) (dst := .rbx) (rb := rb0df)
      (q := .full) (v := st.ctxBrk) rfl (by simp) (by simp) hdec0e5
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0xe5#64 + 7#64 = base + BitVec.ofNat 64 (0xe5 + 7) := by
          rw [BitVec.add_assoc]; rfl
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha0e5]; rfl)
    refine step_bind (by simpa using hc0e5) hs0e5 (by sep_perm) ?_
    have hpc0ec : base + 0xe5#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
        base + 0xec#64 := by
      rw [show ([0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl,
          BitVec.add_assoc]; rfl
    rw [hpc0ec]
    let rbE1 := rb0df.writeReg64 .rbx st.ctxBrk
    -- `0xec`: `cmp $-1, %rbx` (4B: `48 83 fb ff`)
    have hc0ec := allocMeta_noReloc (off := 0xec) (len := 4) (bs := [0x48#8, 0x83#8, 0xfb#8, 0xff#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc0ec (step_cmp_r64_imm (bs := [0x48#8, 0x83#8, 0xfb#8, 0xff#8])
      (lhs := .rbx) (imm := 0xffffffffffffffff#64) (rb := rbE1)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc0f0 : base + 0xec#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xfb#8, 0xff#8].length = base + 0xf0#64 := by
      rw [show [0x48#8, 0x83#8, 0xfb#8, 0xff#8].length = 4 from rfl, BitVec.add_assoc]; rfl
    rw [hpc0f0]
    have hzf0f0 : (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2.zf =
        (st.ctxBrk == -1#64) := by
      rw [computeSub_Q64_zf]; dsimp only [rbE1]; rw [readReg64_writeReg64_self]; rfl
    have hdf0f0 : (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2.df = false :=
      hdf0df
    generalize (computeSub .Q64 (rbE1.readReg64 .rbx) 0xffffffffffffffff#64 false rbE1.rflags.df).2 = rf0f0 at hzf0f0 hdf0f0 ⊢
    let rbE2 := rbE1.setRFlags rf0f0
    have hwfE2 : AllocMetaRegsWf rb0 rbE2 := by
      refine ⟨?_, ?_, ?_, ?_, hdf0f0, hwf.2.2.2.2.2⟩
      · dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.1
      · dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.1
      · dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.2.1
      · dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf0df.2.2.2.1
    -- `0xf0`: `je 0x12e` (2B: `74 3c`)
    have hc0f0 := allocMeta_noReloc (off := 0xf0) (len := 2) (bs := [0x74#8, 0x3c#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc0f0 (step_jcc_rel (bs := [0x74#8, 0x3c#8]) (cc := .e) (disp := 0x3c#64) (rb := rbE2)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    by_cases hBrkM1 : st.ctxBrk = -1#64
    · have hpc12e : (if evalCond .e rbE2.rflags = true then
          base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length + 0x3c#64
        else base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length) = base + 0x12e#64 := by
        rw [show evalCond .e rbE2.rflags = rf0f0.zf from rfl, hzf0f0, hBrkM1]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [show [0x74#8, 0x3c#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc12e]
      refine X86.Reaches.mono_pre ?_
        (allocMeta_mmap_12e hPl hLh hMetaVma hSpecs hreal hcap128 hcap264 hspAlign0 (by omega) hSlots2
          hInv hVa hCap0 hBrkLim0 hinit hring havc0 hav0 hwfE2)
      simp only [show ¬(0 < st.availMetaAreas) by omega, ↓reduceIte]
      rw [hav0, hBrkM1]
      dsimp only [ctxAddr]; sep_perm
    · have hpc0f2 : (if evalCond .e rbE2.rflags = true then
          base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length + 0x3c#64
        else base + 0xf0#64 + BitVec.ofNat 64 [0x74#8, 0x3c#8].length) = base + 0xf2#64 := by
        rw [show evalCond .e rbE2.rflags = rf0f0.zf from rfl, hzf0f0, beq_false_of_ne hBrkM1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show [0x74#8, 0x3c#8].length = 2 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0f2]
      -- `0xf2`: `test %rbx, %rbx` (3B: `48 85 db`)
      have hc0f2 := allocMeta_noReloc (off := 0xf2) (len := 3) (bs := [0x48#8, 0x85#8, 0xdb#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0f2 (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rbE2)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0f5 : base + 0xf2#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xdb#8].length = base + 0xf5#64 := by
        rw [show [0x48#8, 0x85#8, 0xdb#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0f5]
      refine reaches_step_exists_elim fun rbE3 => reaches_step_pure_elim fun hagE3 => ?_
      obtain ⟨hregsE3, _, _, hdfE3, hzfE3, _, _, _⟩ := agreeExcept_af_preserves hagE3
      have hrbxE2 : rbE2.readReg64 .rbx = st.ctxBrk := by
        dsimp only [rbE2, rbE1]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
      have hzfE3_eq : rbE3.rflags.zf = (st.ctxBrk == 0#64) := by
        rw [hzfE3]; change (computeLogicFlags .Q64 (rbE2.readReg64 .rbx) rbE2.rflags.df).1.zf = _
        rw [computeLogicFlags_Q64_zf, hrbxE2]
      have hrbxE3 : rbE3.readReg64 .rbx = st.ctxBrk := by
        change rbE3.regs.get .rbx = _; rw [hregsE3, regs_setRFlags]; exact hrbxE2
      have hwfE3 : AllocMetaRegsWf rb0 rbE3 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
        · change rbE3.regs.get .rsp = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.1
        · change rbE3.regs.get .r13 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.1
        · change rbE3.regs.get .r14 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.2.1
        · change rbE3.regs.get .r15 = _; rw [hregsE3, regs_setRFlags]; exact hwfE2.2.2.2.1
        · rw [hdfE3]; exact hdf0f0
      -- `0xf5`: `je 0x194` (6B: `0f 84 99 00 00 00`)
      have hc0f5 := allocMeta_noReloc (off := 0xf5) (len := 6)
        (bs := [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc0f5 (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8])
        (cc := .e) (disp := 0x99#64) (rb := rbE3)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      simp only [show ¬(0 < st.availMetaAreas) by omega, ↓reduceIte]
      by_cases hBrk0 : st.ctxBrk = 0#64
      · -- Subcase B: initial `ctx.brk = 0` (`0x194..0x1f7`)
        have hpc194 : (if evalCond .e rbE3.rflags = true then
            base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length + 0x99#64
          else base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length) =
          base + 0x194#64 := by
          dsimp only [evalCond]; simp only [hzfE3_eq, hBrk0, beq_self_eq_true, ↓reduceIte]
          rw [show [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl,
              BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hpc194]
        obtain ⟨hMaNil, _, hBrkEqStart⟩ := hInvF.2.2.2.2.2.2.1 hBrk0
        -- `0x194`: `mov $0xc, %edx` (5B: `ba 0c 00 00 00`)
        have hc194 := allocMeta_noReloc (off := 0x194) (len := 5) (bs := [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc194 (step_mov_r32_imm (bs := [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
          (dst := .rdx) (imm := 0xc#64) (rb := rbE3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc199 : base + 0x194#64 + BitVec.ofNat 64 [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length =
            base + 0x199#64 := by
          rw [show [0xba#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length = 5 from rfl, BitVec.add_assoc]; rfl
        rw [hpc199]
        let rbB1 := rbE3.writeReg64 .rdx (((0xc#64 : BitVec 64).truncate 32).zeroExtend 64)
        -- `0x199`: `mov %rbx, %rdi` (3B: `48 89 df`)
        have hc199 := allocMeta_noReloc (off := 0x199) (len := 3) (bs := [0x48#8, 0x89#8, 0xdf#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc199 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xdf#8])
          (dst := .rdi) (src := .rbx) (rb := rbB1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc19c : base + 0x199#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = base + 0x19c#64 := by
          rw [show [0x48#8, 0x89#8, 0xdf#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc19c]
        let rbB2 := rbB1.writeReg64 .rdi (rbB1.readReg64 .rbx)
        -- `0x19c`: `mov %rdx, %rax` (3B: `48 89 d0`)
        have hc19c := allocMeta_noReloc (off := 0x19c) (len := 3) (bs := [0x48#8, 0x89#8, 0xd0#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc19c (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xd0#8])
          (dst := .rax) (src := .rdx) (rb := rbB2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc19f : base + 0x19c#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd0#8].length = base + 0x19f#64 := by
          rw [show [0x48#8, 0x89#8, 0xd0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc19f]
        let rbB3 := rbB2.writeReg64 .rax (rbB2.readReg64 .rdx)
        -- `0x19f`: `syscall` (`SYS_brk(0)` query)
        have hc19f := allocMeta_noReloc (off := 0x19f) (len := 2) (bs := [0x0f#8, 0x05#8])
          hreal (by decide) (by decide) (by decide)
        have hs19f := X86.Reaches.step_syscall_brk_query (onExit := onExit) (oom := oom) (onFault := onFault)
          (pc := base + 0x19f#64) (rb := rbB3) (brkStart := st.brkStart) (curBrk := st.brkCur)
          (by
            change rbB3.readReg64 .rax = _
            dsimp only [rbB3, rbB2, rbB1]
            rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_self]; rfl)
          (Or.inl (by
            change rbB3.readReg64 .rdi = 0#64
            dsimp only [rbB3, rbB2, rbB1]
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
                readReg64_writeReg64_of_ne _ (by decide), hrbxE3, hBrk0]))
        refine step_bind hc19f hs19f (by sep_perm) ?_
        have hpc1a1 : base + 0x19f#64 + 2#64 = base + 0x1a1#64 := by rw [BitVec.add_assoc]; rfl
        rw [hpc1a1]
        have hwfB3 : AllocMetaRegsWf rb0 rbB3 := by
          refine ⟨?_, ?_, ?_, ?_, hwfE3.2.2.2.2.1, hwf.2.2.2.2.2⟩
          · dsimp only [rbB3, rbB2, rbB1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.1
          · dsimp only [rbB3, rbB2, rbB1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.1
          · dsimp only [rbB3, rbB2, rbB1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.2.1
          · dsimp only [rbB3, rbB2, rbB1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.2.2.1
        refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB3 st.brkCur ∗ _)) ?_
        refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
        let rbB4 := X86.Reaches.afterSyscallRegs rbB3 rcx' r11' st.brkCur
        obtain ⟨hwfB4, hraxB4, _, _, _, hrdxB4⟩ := allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := st.brkCur) hwfB3
        have hrdxB4_val : rbB4.readReg64 .rdx = 12#64 := by
          rw [hrdxB4]; dsimp only [rbB3, rbB2, rbB1]
          rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_self]; rfl
        -- `0x1a1`: `mov %rax, %rbx` (3B: `48 89 c3`)
        have hc1a1 := allocMeta_noReloc (off := 0x1a1) (len := 3) (bs := [0x48#8, 0x89#8, 0xc3#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc1a1 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xc3#8])
          (dst := .rbx) (src := .rax) (rb := rbB4) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1a4 : base + 0x1a1#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xc3#8].length = base + 0x1a4#64 := by
          rw [show [0x48#8, 0x89#8, 0xc3#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1a4]
        let rbB5 := rbB4.writeReg64 .rbx (rbB4.readReg64 .rax)
        -- `0x1a4`: `neg %rbx` (3B: `48 f7 db`)
        have hc1a4 := allocMeta_noReloc (off := 0x1a4) (len := 3) (bs := [0x48#8, 0xf7#8, 0xdb#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc1a4 (step_neg_r64 (bs := [0x48#8, 0xf7#8, 0xdb#8]) (r := .rbx) (rb := rbB5)
          rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1a7 : base + 0x1a4#64 + BitVec.ofNat 64 [0x48#8, 0xf7#8, 0xdb#8].length = base + 0x1a7#64 := by
          rw [show [0x48#8, 0xf7#8, 0xdb#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1a7]
        have hdfB6 : (computeSub .Q64 0#64 (rbB5.readReg64 .rbx) false rbB5.rflags.df).2.df = false :=
          hwfB4.2.2.2.2.1
        generalize (computeSub .Q64 0#64 (rbB5.readReg64 .rbx) false rbB5.rflags.df).2 = rfB6 at hdfB6 ⊢
        let rbB6 := (rbB5.writeReg64 .rbx (0#64 - rbB5.readReg64 .rbx)).setRFlags rfB6
        -- `0x1a7`: `and $0xfff, %ebx` (6B: `81 e3 ff 0f 00 00`)
        have hc1a7 := allocMeta_noReloc (off := 0x1a7) (len := 6)
          (bs := [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
        refine step_bind hc1a7 (step_and_r32_imm (bs := [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
          (r := .rbx) (imm := 0xfff#64) (rb := rbB6) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1ad : base + 0x1a7#64 + BitVec.ofNat 64 [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
            base + 0x1ad#64 := by
          rw [show [0x81#8, 0xe3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1ad]
        refine reaches_step_exists_elim fun rbB7 => reaches_step_pure_elim fun hagB7 => ?_
        obtain ⟨hregsB7, _, _, hdfB7, _, _, _, _⟩ := agreeExcept_af_preserves hagB7
        -- `0x1ad`: `add %rax, %rbx` (3B: `48 01 c3`)
        have hc1ad := allocMeta_noReloc (off := 0x1ad) (len := 3) (bs := [0x48#8, 0x01#8, 0xc3#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc1ad (step_add_r64_r64 (bs := [0x48#8, 0x01#8, 0xc3#8])
          (dst := .rbx) (src := .rax) (rb := rbB7) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1b0 : base + 0x1ad#64 + BitVec.ofNat 64 [0x48#8, 0x01#8, 0xc3#8].length = base + 0x1b0#64 := by
          rw [show [0x48#8, 0x01#8, 0xc3#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1b0]
        have hdfB8 : (computeAdd .Q64 (rbB7.readReg64 .rbx) (rbB7.readReg64 .rax) false rbB7.rflags.df).2.df = false := by
          rw [hdfB7]; exact hdfB6
        generalize (computeAdd .Q64 (rbB7.readReg64 .rbx) (rbB7.readReg64 .rax) false rbB7.rflags.df).2 = rfB8 at hdfB8 ⊢
        let rbB8 := (rbB7.writeReg64 .rbx (rbB7.readReg64 .rbx + rbB7.readReg64 .rax)).setRFlags rfB8
        have hBrkCurPureLim : st.brkCur.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
          have := hInvF.2.2.2.2.2.1; rw [hBrkEqStart]; have h1 := hBrkLim0
          have h2 : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
          omega
        have hAlignBv := Pure.brk_alignUp4096_bv hBrkCurPureLim
        let aligned := BitVec.ofNat 64 (AsmCore.pageAlignUp st.brkCur.toNat)
        have hAlignedEq : aligned = BitVec.ofNat 64 ((st.brkCur.toNat + 4095) / 4096 * 4096) := by
          dsimp only [aligned]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; rfl
        have hrbxB8 : rbB8.readReg64 .rbx = aligned := by
          dsimp only [rbB8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
          have h7rbx : rbB7.readReg64 .rbx = (-st.brkCur) &&& 4095#64 := by
            change rbB7.regs.get .rbx = _; rw [hregsB7, regs_setRFlags]
            change (rbB6.writeReg64 .rbx _).readReg64 .rbx = _; rw [readReg64_writeReg64_self]
            have h6 : rbB6.readReg32 .rbx = (-st.brkCur).truncate 32 := by
              change (rbB6.readReg64 .rbx).truncate 32 = _
              dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_self,
                readReg64_writeReg64_self, hraxB4]; bv_omega
            rw [h6]
            have hAnd : ∀ x : BitVec 64, (x.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64 =
                x &&& 4095#64 := fun x => by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
              by_cases h12 : i < 12
              · have h32 : i < 32 := by omega
                have hm2 : (4095#64 : BitVec 64).getLsbD i = true := by revert i h12; decide
                simp [h32, hm2]
              · have hm2 : (4095#64 : BitVec 64).getLsbD i = false := by revert i hi h12; decide
                by_cases h32 : i < 32
                · simp [h32, hm2]
                · simp [h32, hm2]
            exact hAnd (-st.brkCur)
          have h7rax : rbB7.readReg64 .rax = st.brkCur := by
            change rbB7.regs.get .rax = _; rw [hregsB7, regs_setRFlags]
            change (rbB6.writeReg64 .rbx _).readReg64 .rax = _
            rw [readReg64_writeReg64_of_ne _ (by decide)]
            dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), hraxB4]
          rw [h7rbx, h7rax, hAlignedEq]; exact hAlignBv.1
        -- `0x1b0`: `mov %rdx, %rax` (3B: `48 89 d0`)
        have hc1b0 := allocMeta_noReloc (off := 0x1b0) (len := 3) (bs := [0x48#8, 0x89#8, 0xd0#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc1b0 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xd0#8])
          (dst := .rax) (src := .rdx) (rb := rbB8) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1b3 : base + 0x1b0#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd0#8].length = base + 0x1b3#64 := by
          rw [show [0x48#8, 0x89#8, 0xd0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1b3]
        let rbB9 := rbB8.writeReg64 .rax (rbB8.readReg64 .rdx)
        -- `0x1b3`: `lea 0x2000(%rbx), %rbp` (7B: `48 8d ab 00 20 00 00`)
        have hc1b3 := allocMeta_noReloc (off := 0x1b3) (len := 7)
          (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
        refine step_bind hc1b3 (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8])
          (dst := .rbp) (ma := { seg := .none, base := some .rbx, index := none, disp := 0x2000#64, ripRel := false, addr32 := false })
          (rb := rbB9) rfl (by decide) (by decide) (by decide) rfl) (by sep_perm) ?_
        have hpc1ba : base + 0x1b3#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8].length =
            base + 0x1ba#64 := by
          rw [show [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8].length = 7 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1ba]
        let rbB10 := rbB9.writeReg64 .rbp (evalAddrRegs (base + 0x1b3#64) 7 rbB9
          { seg := .none, base := some .rbx, index := none, disp := 0x2000#64, ripRel := false, addr32 := false })
        have hrbxB10 : rbB10.readReg64 .rbx = aligned := by
          dsimp only [rbB10, rbB9]; rw [readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), hrbxB8]
        have hrbpB10 : rbB10.readReg64 .rbp = aligned + 8192#64 := by
          dsimp only [rbB10]; rw [readReg64_writeReg64_self]
          simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
          dsimp only [rbB9]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxB8]
        -- `0x1ba`: `mov %rbx, BRK(%rip)` (7B, reloc `0x1bd`, addend `0x394`)
        rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1ba) (relocOff := 0x1bd) (len := 7) (addend := 0x394)
          (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
          ⟨c0, c1, c2, c3, hc1ba, ha1ba⟩
        have hdec1ba : X86.decode [0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3] =
            some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rbx), 7) := by
          dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
        have hs1ba := step_mov_store64_full (cfg := cfg) (pc := base + 0x1ba#64)
          (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
          (bs := [0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3]) (rb := rbB10)
          (oldVal := st.ctxBrk) (newVal := aligned) rfl (by simp) (by simp) hdec1ba
          (by
            dsimp only [evalAddrRegs, List.length]
            have hpc : base + 0x1ba#64 + 7#64 = base + BitVec.ofNat 64 (0x1ba + 7) := by
              rw [BitVec.add_assoc]; rfl
            rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1ba]; rfl)
          hrbxB10 (Or.inl ⟨.rbx, rfl⟩)
        refine step_bind (by simpa using hc1ba) hs1ba (by sep_perm) ?_
        have hpc1c1 : base + 0x1ba#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3] : List (BitVec 8)).length =
            base + 0x1c1#64 := by
          rw [show ([0x48#8, 0x89#8, 0x1d#8, c0, c1, c2, c3] : List (BitVec 8)).length = 7 from rfl,
              BitVec.add_assoc]; rfl
        rw [hpc1c1]
        -- `0x1c1`: `mov %rbp, %rdi` (3B: `48 89 ef`)
        have hc1c1 := allocMeta_noReloc (off := 0x1c1) (len := 3) (bs := [0x48#8, 0x89#8, 0xef#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc1c1 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xef#8])
          (dst := .rdi) (src := .rbp) (rb := rbB10) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc1c4 : base + 0x1c1#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xef#8].length = base + 0x1c4#64 := by
          rw [show [0x48#8, 0x89#8, 0xef#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc1c4]
        let rbB11 := rbB10.writeReg64 .rdi (rbB10.readReg64 .rbp)
        have hregB11 : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rbp → r ≠ .rdi → rbB11.readReg64 r = rbB4.readReg64 r := by
          intro r h1 h2 h3 h4
          dsimp only [rbB11, rbB10, rbB9, rbB8]
          rw [readReg64_writeReg64_of_ne _ h4.symm, readReg64_writeReg64_of_ne _ h3.symm,
              readReg64_writeReg64_of_ne _ h1.symm, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm]
          change rbB7.regs.get r = _; rw [hregsB7, regs_setRFlags]
          change (rbB6.writeReg64 .rbx _).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h2.symm]
          dsimp only [rbB6, rbB5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h2.symm,
            readReg64_writeReg64_of_ne _ h2.symm]
        have hwfB11 : AllocMetaRegsWf rb0 rbB11 := by
          refine ⟨?_, ?_, ?_, ?_, hdfB8, hwf.2.2.2.2.2⟩
          · rw [hregB11 .rsp (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.1
          · rw [hregB11 .r13 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.1
          · rw [hregB11 .r14 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.2.1
          · rw [hregB11 .r15 (by decide) (by decide) (by decide) (by decide)]; exact hwfB4.2.2.2.1
        have hraxB11 : rbB11.readReg64 .rax = 12#64 := by
          dsimp only [rbB11, rbB10, rbB9]
          rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_self]
          have h8rdx : rbB8.readReg64 .rdx = rbB4.readReg64 .rdx := by
            have := hregB11 .rdx (by decide) (by decide) (by decide) (by decide)
            dsimp only [rbB11, rbB10, rbB9] at this
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide)] at this
            exact this
          rw [h8rdx, hrdxB4_val]
        have hrdiB11 : rbB11.readReg64 .rdi = aligned + 8192#64 := by
          dsimp only [rbB11]; rw [readReg64_writeReg64_self, hrbpB10]
        -- Arithmetic facts for `aligned` and `aligned + 8192#64`
        have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        have hAlToNat : aligned.toNat = AsmCore.pageAlignUp st.brkCur.toNat := by
          have : AsmCore.pageAlignUp st.brkCur.toNat ≤ st.brkCur.toNat + 4095 := by
            unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
          have := hBrkLim0; rw [← hBrkEqStart] at this
          dsimp only [aligned]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hAlPg : aligned.toNat % 4096 = 0 := by
          rw [hAlToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hAlGe : st.brkCur.toNat ≤ aligned.toNat := by
          rw [hAlToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hAlLe : aligned.toNat ≤ st.brkStart.toNat + 4095 := by
          rw [hAlToNat, hBrkEqStart]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hNewToNat : (aligned + 8192#64).toNat = aligned.toNat + 8192 := by
          have h8k : (8192#64 : BitVec 64).toNat = 8192 := rfl
          rw [BitVec.toNat_add, h8k, Nat.mod_eq_of_lt (by omega)]
        have hNewPg : AsmCore.pageAlignUp (aligned + 8192#64).toNat = aligned.toNat + 8192 := by
          rw [hNewToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hGrowEq : AsmCore.pageAlignUp (aligned + 8192#64).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 8192 := by
          rw [hNewPg, ← hAlToNat]; omega
        have hNewNe0 : aligned + 8192#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0
          rw [hNewToNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
        have hNewNeM1 : aligned + 8192#64 ≠ -1#64 := by
          intro h0; have := congrArg BitVec.toNat h0
          have hff : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
          rw [hNewToNat, hff] at this; omega
        have hNewNeCur : aligned + 8192#64 ≠ st.brkCur := by
          intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; omega
        -- Split `8192` phys + `2` VA slots from `SlabPool` for `SYS_brk(aligned + 8192)`
        have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
            (X86.physMemOwn 8192 ∗ X86.vaSlotsAt vg 2 ∗
             SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) := by
          unfold SlabPool VaSlots x86VmResources; dsimp only
          refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepExists_intro _ pe)))
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepExists_intro _ se)))
          have hp : physAvail + pe = 8192 + (physAvail - 8192 + pe) := by omega
          have hs : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
          rw [hp, hs]
          simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]
          sep_perm
        have hPoolJoin : (X86.physMemOwn 8192 ∗ X86.vaSlotsAt vg 2 ∗
            SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ⊢
            SlabPool x86VmResources vg physAvail slotsAvail := by
          unfold SlabPool VaSlots x86VmResources; dsimp only
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((∃ₛ pe se : Nat, X86.physMemOwn (physAvail - 8192 + pe) ∗ X86.vaSlotsAt vg (slotsAvail - 2 + se)) ∗
                 X86.physMemOwn 8192 ∗ X86.vaSlotsAt vg 2)) ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun pe => ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun se => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
          have hp : physAvail + pe = 8192 + (physAvail - 8192 + pe) := by omega
          have hs : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
          rw [hp, hs]
          simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]
          sep_perm
        -- `0x1c4`: `syscall` (`SYS_brk(aligned + 8192)`)
        have hrdiB11' : rbB11.regs.get .rdi = aligned + 8192#64 := hrdiB11
        have hc1c4 := allocMeta_noReloc (off := 0x1c4) (len := 2) (bs := [0x0f#8, 0x05#8])
          hreal (by decide) (by decide) (by decide)
        have hs1c4 := X86.Reaches.step_syscall_brk_grow_at vg (onExit := onExit) (oom := oom) (onFault := onFault)
          (pc := base + 0x1c4#64) (rb := rbB11) (brkStart := st.brkStart) (curBrk := st.brkCur)
          hraxB11 (by rw [hrdiB11']; exact hNewNe0)
          (by rw [hrdiB11', BitVec.ult, decide_eq_false_iff_not]; omega)
          (by rw [hrdiB11', hNewPg, ← hAlToNat]; omega)
          (by rw [hrdiB11', hGrowEq]; have : 8192 ≤ vg.maxVmaBytes := (by cases vg <;> decide); omega)
        dsimp only at hs1c4
        have hGrowBytes : AsmCore.pageAlignUp (rbB11.regs.get .rdi).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 8192 := by
          rw [hrdiB11']; exact hGrowEq
        rw [hGrowBytes] at hs1c4
        refine step_bind hc1c4 hs1c4
          (X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) (by sep_perm))) ?_
        have hpc1c6 : base + 0x1c4#64 + 2#64 = base + 0x1c6#64 := by rw [BitVec.add_assoc]; rfl
        rw [hpc1c6]
        -- Case split on `SYS_brk` success vs failure
        rw [X86.sepOr_sepConj_left, X86.sepOr_sepConj_right]
        refine reaches_or_elim ?_ ?_
        · -- `SYS_brk` SUCCEEDED (`rax = aligned + 8192`)
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB11 (rbB11.regs.get .rdi) ∗ _)) ?_
          refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
          let rbS0 := X86.Reaches.afterSyscallRegs rbB11 rcx' r11' (rbB11.regs.get .rdi)
          obtain ⟨hwfS0, hraxS0, hrbxS0, hrbpS0, _, _⟩ :=
            allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := rbB11.regs.get .rdi) hwfB11
          have hraxS0' : rbS0.readReg64 .rax = aligned + 8192#64 := by rw [hraxS0]; exact hrdiB11
          have hrbpS0' : rbS0.readReg64 .rbp = aligned + 8192#64 := by
            rw [hrbpS0]; dsimp only [rbB11]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbpB10]
          have hrbxS0' : rbS0.readReg64 .rbx = aligned := by
            rw [hrbxS0]; dsimp only [rbB11]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxB10]
          -- `0x1c6`: `cmp %rax, %rbp` (3B: `48 39 c5`)
          have hc1c6 := allocMeta_noReloc (off := 0x1c6) (len := 3) (bs := [0x48#8, 0x39#8, 0xc5#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1c6 (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xc5#8])
            (lhs := .rbp) (rhs := .rax) (rb := rbS0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1c9 : base + 0x1c6#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xc5#8].length = base + 0x1c9#64 := by
            rw [show [0x48#8, 0x39#8, 0xc5#8].length = 3 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1c9]
          have hzfS1 : (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2.zf = true := by
            rw [computeSub_Q64_zf, hrbpS0', hraxS0']; exact beq_self_eq_true _
          have hdfS1 : (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2.df = false := by
            rw [computeSub_df]; exact hwfS0.2.2.2.2.1
          generalize (computeSub .Q64 (rbS0.readReg64 .rbp) (rbS0.readReg64 .rax) false rbS0.rflags.df).2 = rfS1 at hzfS1 hdfS1 ⊢
          let rbS1 := rbS0.setRFlags rfS1
          -- `0x1c9`: `jne 0x115` (6B: `0f 85 46 ff ff ff`, NOT taken)
          have hc1c9 := allocMeta_noReloc (off := 0x1c9) (len := 6)
            (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc1c9 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
            (cc := .ne) (disp := BitVec.ofInt 64 (-186)) (rb := rbS1)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1cf : (if evalCond .ne rbS1.rflags = true then
              base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length + BitVec.ofInt 64 (-186)
            else base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length) =
            base + 0x1cf#64 := by
            rw [show evalCond .ne rbS1.rflags = !rfS1.zf from rfl, hzfS1]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length = 6 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1cf]
          -- `0x1cf`: `xor %r9d, %r9d` (3B: `45 31 c9`)
          have hc1cf := allocMeta_noReloc (off := 0x1cf) (len := 3) (bs := [0x45#8, 0x31#8, 0xc9#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1cf (step_xor_r32_self (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rbS1)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1d2 : base + 0x1cf#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xc9#8].length = base + 0x1d2#64 := by
            rw [show [0x45#8, 0x31#8, 0xc9#8].length = 3 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1d2]
          refine reaches_step_exists_elim fun rbS2 => reaches_step_pure_elim fun hagS2 => ?_
          obtain ⟨hregsS2, _, _, hdfS2, _, _, _, _⟩ := agreeExcept_af_preserves hagS2
          -- `0x1d2`: `mov $0xffffffff, %r8d` (6B: `41 b8 ff ff ff ff`)
          have hc1d2 := allocMeta_noReloc (off := 0x1d2) (len := 6)
            (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc1d2 (step_mov_r32_imm (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
            (dst := .r8) (imm := 0xffffffff#64) (rb := rbS2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1d8 : base + 0x1d2#64 + BitVec.ofNat 64 [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8].length =
              base + 0x1d8#64 := by
            rw [show [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8].length = 6 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1d8]
          let rbS3 := rbS2.writeReg64 .r8 (((0xffffffff#64 : BitVec 64).truncate 32).zeroExtend 64)
          -- `0x1d8`: `mov $0x32, %ecx` (5B: `b9 32 00 00 00`)
          have hc1d8 := allocMeta_noReloc (off := 0x1d8) (len := 5) (bs := [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1d8 (step_mov_r32_imm (bs := [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8])
            (dst := .rcx) (imm := 0x32#64) (rb := rbS3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1dd : base + 0x1d8#64 + BitVec.ofNat 64 [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8].length =
              base + 0x1dd#64 := by
            rw [show [0xb9#8, 0x32#8, 0x00#8, 0x00#8, 0x00#8].length = 5 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1dd]
          let rbS4 := rbS3.writeReg64 .rcx (((0x32#64 : BitVec 64).truncate 32).zeroExtend 64)
          -- `0x1dd`: `xor %edx, %edx` (2B: `31 d2`)
          have hc1dd := allocMeta_noReloc (off := 0x1dd) (len := 2) (bs := [0x31#8, 0xd2#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1dd (step_xor_r32_self (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rbS4)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1df : base + 0x1dd#64 + BitVec.ofNat 64 [0x31#8, 0xd2#8].length = base + 0x1df#64 := by
            rw [show [0x31#8, 0xd2#8].length = 2 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1df]
          refine reaches_step_exists_elim fun rbS5 => reaches_step_pure_elim fun hagS5 => ?_
          obtain ⟨hregsS5, _, _, hdfS5, _, _, _, _⟩ := agreeExcept_af_preserves hagS5
          -- `0x1df`: `mov BRK(%rip), %rdi` (7B, reloc `0x1e2`, addend `0x394`)
          rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x1df) (relocOff := 0x1e2) (len := 7) (addend := 0x394)
            (pfx := [0x48#8, 0x8b#8, 0x3d#8]) (sfx := [])
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
            ⟨d0, d1, d2, d3, hc1df, ha1df⟩
          have hdec1df : X86.decode [0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3] =
              some (.mov .Q64 (.reg .rdi) (.mem (ripRelAddr d0 d1 d2 d3)), 7) := by
            dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
          have hs1df := step_mov_load64 (cfg := cfg) (pc := base + 0x1df#64)
            (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK)
            (bs := [0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3]) (dst := .rdi) (rb := rbS5)
            (q := .full) (v := aligned) rfl (by simp) (by simp) hdec1df
            (by
              dsimp only [evalAddrRegs, List.length]
              have hpc : base + 0x1df#64 + 7#64 = base + BitVec.ofNat 64 (0x1df + 7) := by
                rw [BitVec.add_assoc]; rfl
              rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha1df]; rfl)
          refine step_bind (by simpa using hc1df) hs1df (by sep_perm) ?_
          have hpc1e6 : base + 0x1df#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3] : List (BitVec 8)).length =
              base + 0x1e6#64 := by
            rw [show ([0x48#8, 0x8b#8, 0x3d#8, d0, d1, d2, d3] : List (BitVec 8)).length = 7 from rfl,
                BitVec.add_assoc]; rfl
          rw [hpc1e6]
          let rbS6 := rbS5.writeReg64 .rdi aligned
          -- `0x1e6`: `mov $0x1000, %esi` (5B: `be 00 10 00 00`)
          have hc1e6 := allocMeta_noReloc (off := 0x1e6) (len := 5) (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1e6 (step_mov_r32_imm (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
            (dst := .rsi) (imm := 0x1000#64) (rb := rbS6) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1eb : base + 0x1e6#64 + BitVec.ofNat 64 [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
              base + 0x1eb#64 := by
            rw [show [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length = 5 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1eb]
          let rbS7 := rbS6.writeReg64 .rsi (((0x1000#64 : BitVec 64).truncate 32).zeroExtend 64)
          -- `0x1eb`: `add $0x1000, %rbx` (7B: `48 81 c3 00 10 00 00`)
          have hc1eb := allocMeta_noReloc (off := 0x1eb) (len := 7)
            (bs := [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc1eb (step_addsub_r64_imm (bs := [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
            (op := .add) (r := .rbx) (imm := 0x1000#64) (rb := rbS7) (Or.inl rfl)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1f2 : base + 0x1eb#64 + BitVec.ofNat 64 [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
              base + 0x1f2#64 := by
            rw [show [0x48#8, 0x81#8, 0xc3#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length = 7 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1f2]
          have hregS7 : ∀ r, r ≠ .r9 → r ≠ .r8 → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi →
              rbS7.readReg64 r = rbS0.readReg64 r := by
            intro r h1 h2 h3 h4 h5 h6
            dsimp only [rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ h6.symm, readReg64_writeReg64_of_ne _ h5.symm]
            change rbS5.regs.get r = _; rw [hregsS5, regs_setRFlags]
            change (rbS4.writeReg64 .rdx 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h4.symm]
            dsimp only [rbS4, rbS3]; rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm]
            change rbS2.regs.get r = _; rw [hregsS2, regs_setRFlags]
            change (rbS1.writeReg64 .r9 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h1.symm]
            dsimp only [rbS1]; exact readReg64_setRFlags _ _ _
          have hAddRbx : (if AluOp.add = AluOp.add then rbS7.readReg64 .rbx + 0x1000#64 else rbS7.readReg64 .rbx - 0x1000#64) =
              aligned + 4096#64 := by
            simp only [↓reduceIte]
            rw [hregS7 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrbxS0']
          rw [hAddRbx]
          have hdfS8 : (match AluOp.add with
              | .add => computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df
              | _ => computeSub .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2.df = false := by
            change (computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2.df = false
            rw [computeAdd_df]
            dsimp only [rbS7, rbS6]; change rbS5.rflags.df = false; rw [hdfS5]
            dsimp only [rbS4, rbS3]; change rbS2.rflags.df = false; rw [hdfS2]; exact hdfS1
          generalize (match AluOp.add with
              | .add => computeAdd .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df
              | _ => computeSub .Q64 (rbS7.readReg64 .rbx) 0x1000#64 false rbS7.rflags.df).2 = rfS8 at hdfS8 ⊢
          let rbS8 := (rbS7.writeReg64 .rbx (aligned + 4096#64)).setRFlags rfS8
          have hwfS8 : AllocMetaRegsWf rb0 rbS8 := by
            refine ⟨?_, ?_, ?_, ?_, hdfS8, hwf.2.2.2.2.2⟩
            · dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                hregS7 .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.1
            · dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                hregS7 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.1
            · dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                hregS7 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.2.1
            · dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                hregS7 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwfS0.2.2.2.1
          -- `0x1f2`: `call __mmap(aligned, 4096, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED, -1, 0)`
          rcases allocMeta_reloc_call hreal (off := 0x1f2) (relocOff := 0x1f3) (symName := "__mmap")
            hLh.ndef_mmap (by decide) rfl (by decide) (by decide) (by decide) (by decide) with
            ⟨m0, m1, m2, m3, hc1f2, htgt1f2⟩
          rw [hPl.sym_mmap_alias] at htgt1f2
          -- Split `[aligned, aligned + 8192)` into guard `[aligned, aligned + 4096)` + meta_area `[aligned + 4096, aligned + 8192)`
          have hSplit8k : (X86.ptsToUninit aligned 8192 ∗ X86.anonRange aligned 8192) =
              ((X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096) ∗
               X86.ptsToUninit (aligned + 4096#64) 4096 ∗ X86.anonRange (aligned + 4096#64) 4096) := by
            rw [show (8192 : Nat) = 4096 + 4096 from rfl,
                X86.ptsToUninit_add (by decide), X86.anonRange_add (by decide)]
            sep_perm
          have hspAlignCall : rspAlignedEntry (rbS8.readReg64 .rsp - 8#64) := by
            unfold rspAlignedEntry at hspAlign0 ⊢; rw [hwfS8.1]; bv_omega
          let rbCall := rbS8.writeReg64 .rsp (rbS8.readReg64 .rsp - 8#64)
          have hArgsFixed :
              (mmapFixedProtNoneFnSpec aligned 4096 (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096) 4096).spec.pre
                (readCallConvArgs sysv6Cc rbCall) =
              (⌜aligned = aligned ∧ (4096#64 : BitVec 64).toNat = 4096 ∧ 0 < 4096 ∧
                aligned.toNat % AsmCore.PAGE_SIZE = 0 ∧ AsmCore.MMAP_MIN_ADDR ≤ aligned.toNat ∧
                aligned.toNat + AsmCore.pageAlignUp 4096 ≤ X86_USER_VA_LIMIT.toNat ∧
                (0#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
                (0x32#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED.truncate 32 ∧
                (0#64 : BitVec 64) = 0#64⌝ ∗
                (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096)) := by
            dsimp only [mmapFixedProtNoneFnSpec, sysv6Cc]
            rw [readCallConvArgs_sysv6]
            have hrdi : rbCall.readReg64 .rdi = aligned := by
              dsimp only [rbCall, rbS8, rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
            have hrsi : rbCall.readReg64 .rsi = 4096#64 := by
              dsimp only [rbCall, rbS8, rbS7]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
            have hrdx : rbCall.readReg64 .rdx = 0#64 := by
              dsimp only [rbCall, rbS8, rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
              change rbS5.regs.get .rdx = 0#64; rw [hregsS5, regs_setRFlags]
              exact readReg64_writeReg64_self rbS4 .rdx 0#64
            have hrcx : rbCall.readReg64 .rcx = 0x32#64 := by
              dsimp only [rbCall, rbS8, rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
              change rbS5.regs.get .rcx = _; rw [hregsS5, regs_setRFlags]
              change (rbS4.writeReg64 .rdx 0#64).readReg64 .rcx = _
              rw [readReg64_writeReg64_of_ne _ (by decide)]
              dsimp only [rbS4]; rw [readReg64_writeReg64_self]; rfl
            have hr9 : rbCall.readReg64 .r9 = 0#64 := by
              dsimp only [rbCall, rbS8, rbS7, rbS6]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
              change rbS5.regs.get .r9 = 0#64; rw [hregsS5, regs_setRFlags]
              change (rbS4.writeReg64 .rdx 0#64).readReg64 .r9 = _
              rw [readReg64_writeReg64_of_ne _ (by decide)]
              dsimp only [rbS4, rbS3]; rw [readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide)]
              change rbS2.regs.get .r9 = 0#64; rw [hregsS2, regs_setRFlags]
              exact readReg64_writeReg64_self rbS1 .r9 0#64
            rw [hrdi, hrsi, hrdx, hrcx, hr9]
          let Fmfix : X86.SepProp :=
            X86.codeAt base slice ∗
            X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
            X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
            X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
            X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
            X86.ptsToUninit (aligned + 4096#64) 4096 ∗
            X86.anonRange (aligned + 4096#64) 4096 ∗
            X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
            u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
            X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
            X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
            X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
            X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
            X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full aligned ∗
            sepList MetaSlot st.groups ∗
            sepList (GroupAt x86VmResources vg) st.groups ∗
            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
            FreeMetaRingSep st.freeMetaRing ∗
            X86.brkOwn st.brkStart (aligned + 8192#64) ∗
            SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)
          have hBrkOwnEq : X86.brkOwn st.brkStart (rbB11.regs.get .rdi) =
              X86.brkOwn st.brkStart (aligned + 8192#64) := by
            change X86.brkOwn st.brkStart (rbB11.readReg64 .rdi) = _; rw [hrdiB11]
          refine X86.Reaches.mono_pre (by
              have hcode := X86.extract_pers hc1f2
              refine X86.Entails.trans (X86.sepConj_mono_left _ hcode) ?_
              unfold AllocMetaSavedFrame
              have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
                  X86.stackBytes (rbS8.readReg64 .rsp) (cap - 40) := by rw [hwfS8.1]
              dsimp only [rbCall] at hArgsFixed
              rw [hsb, hBrkOwnEq, hArgsFixed]
              have hP8k : X86.ptsToUninit aligned 8192 =
                  (X86.ptsToUninit aligned 4096 ∗ X86.ptsToUninit (aligned + 4096#64) 4096) :=
                X86.ptsToUninit_add (addr := aligned) (n := 4096) (m := 4096) (by decide)
              have hA8k : X86.anonRange aligned 8192 =
                  (X86.anonRange aligned 4096 ∗ X86.anonRange (aligned + 4096#64) 4096) :=
                X86.anonRange_add (addr := aligned) (n := 4096) (m := 4096) (by decide)
              dsimp only [aligned] at hP8k hA8k
              rw [hP8k, hA8k]
              have hAlign4096 : AsmCore.pageAlignUp 4096 = 4096 := by decide
              have hMmapMin : AsmCore.MMAP_MIN_ADDR ≤ aligned.toNat := by
                have := hInvF.2.2.2.1; unfold AsmCore.MMAP_MIN_ADDR; unfold Pure.PURE_MMAP_MIN_ADDR at this; omega
              refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
                  (X86.pure_sepConj_intro_left
                    ⟨rfl, by decide, by decide, hAlPg, hMmapMin, by rw [hAlign4096]; omega,
                     by decide, by decide, rfl⟩ X86.Entails.rfl))))))
              dsimp only [Fmfix, rbCall]; sep_perm)
            (step_call_sysv6 (cfg := cfg) (pc := base + 0x1f2#64) (target := pl.symAddr "mmap")
              (b0 := m0) (b1 := m1) (b2 := m2) (b3 := m3) (ctx := ctxCallee) (F := Fmfix)
              (rb := rbS8) (cap := cap - 40)
              (spec := mmapFixedProtNoneFnSpec aligned 4096 (X86.ptsToUninit aligned 4096 ∗ X86.anonRange aligned 4096) 4096)
              rfl rfl rfl rfl htgt1f2 (by omega) (by omega) hspAlignCall hwfS8.2.2.2.2.1
              (by dsimp only [mmapFixedProtNoneFnSpec]; omega) (hSpecs.hMmapFixed aligned)
              fun rbOut hPres => ?_)
          have hpc1f7 : base + 0x1f2#64 + 5#64 = base + 0x1f7#64 := by rw [BitVec.add_assoc]; rfl
          rw [hpc1f7]
          obtain ⟨hwfOut, hrbxOut, hrbpOut, _⟩ := allocMetaRegsWf_after_sysv6 hwfS8 hPres
          have hrbxOut' : rbOut.readReg64 .rbx = aligned + 4096#64 := by
            rw [hrbxOut]; dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
          have hrbpOut' : rbOut.readReg64 .rbp = aligned + 8192#64 := by
            rw [hrbpOut]; dsimp only [rbS8]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
              hregS7 .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hrbpS0']
          have hpToNat : (aligned + 4096#64).toNat = aligned.toNat + 4096 := by
            have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
            rw [BitVec.toNat_add, h4k, Nat.mod_eq_of_lt (by omega)]
          have hPoolRefund4k :
              (X86.physMemOwn 4096 ∗
                SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ⊢
              SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2) := by
            unfold SlabPool VaSlots x86VmResources; dsimp only
            rw [X86.sepExists_sepConj_right]
            refine X86.sepExists_elim fun pe => ?_
            rw [X86.sepExists_sepConj_right]
            refine X86.sepExists_elim fun se => ?_
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
            have hp : physAvail - 4096 + pe = 4096 + (physAvail - 8192 + pe) := by omega
            rw [hp]
            simp only [X86.physMemOwn_add]
            sep_perm
          refine X86.Reaches.mono_pre ?_
            (hSucc1f7 rbOut (aligned + 4096#64) aligned (aligned + 8192#64) (physAvail - 4096) (slotsAvail - 2)
              hwfOut hrbxOut' hrbpOut' rfl (Nat.le_refl _) (by omega)
              (by rw [hpToNat]; omega)
              (by have := hInvF.2.2.2.1; rw [hpToNat]; omega)
              (by rw [hpToNat]; omega)
              (by rw [hNewToNat]; omega)
              (by rw [hNewToNat]; omega)
              (by rw [hNewToNat]; omega)
              hNewNe0 hNewNeM1 (by rw [hNewToNat]; omega))
          dsimp only [Fmfix, mmapFixedProtNoneFnSpec]
          unfold AllocMetaSavedFrame
          rw [hwfS8.1]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((⌜readCallConvRets sysv6Cc rbOut = [.int .w64 aligned]⌝ ∗
                  X86.protNoneRange aligned (AsmCore.pageAlignUp 4096) ∗
                  X86.anonRange aligned (AsmCore.pageAlignUp 4096) ∗
                  X86.anonRange (aligned + 4096#64) 4096) ∗
                 ((X86.physMemOwn 4096 ∗
                   SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ∗ _))) ?_
          refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
          exact X86.Entails.trans (X86.sepConj_mono_left _ hPoolRefund4k) (by sep_perm)
        · -- `SYS_brk` FAILED (`rax = st.brkCur ≠ aligned + 8192`) -> `0x1c6` -> `jne 0x115` -> `hFail115`
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbB11 st.brkCur ∗ _)) ?_
          refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
          let rbF0 := X86.Reaches.afterSyscallRegs rbB11 rcx' r11' st.brkCur
          obtain ⟨hwfF0, hraxF0, _, hrbpF0, _, _⟩ :=
            allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := st.brkCur) hwfB11
          have hrbpF0' : rbF0.readReg64 .rbp = aligned + 8192#64 := by
            rw [hrbpF0]; dsimp only [rbB11]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbpB10]
          have hc1c6 := allocMeta_noReloc (off := 0x1c6) (len := 3) (bs := [0x48#8, 0x39#8, 0xc5#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc1c6 (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xc5#8])
            (lhs := .rbp) (rhs := .rax) (rb := rbF0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1c9 : base + 0x1c6#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xc5#8].length = base + 0x1c9#64 := by
            rw [show [0x48#8, 0x39#8, 0xc5#8].length = 3 from rfl, BitVec.add_assoc]; rfl
          rw [hpc1c9]
          have hzfF1 : (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2.zf = false := by
            rw [computeSub_Q64_zf, hrbpF0', hraxF0, beq_false_of_ne hNewNeCur]
          have hdfF1 : (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2.df = false := by
            rw [computeSub_df]; exact hwfF0.2.2.2.2.1
          generalize (computeSub .Q64 (rbF0.readReg64 .rbp) (rbF0.readReg64 .rax) false rbF0.rflags.df).2 = rfF1 at hzfF1 hdfF1 ⊢
          let rbF1 := rbF0.setRFlags rfF1
          have hc1c9 := allocMeta_noReloc (off := 0x1c9) (len := 6)
            (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc1c9 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8])
            (cc := .ne) (disp := BitVec.ofInt 64 (-186)) (rb := rbF1)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc115 : (if evalCond .ne rbF1.rflags = true then
              base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length + BitVec.ofInt 64 (-186)
            else base + 0x1c9#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length) =
            base + 0x115#64 := by
            rw [show evalCond .ne rbF1.rflags = !rfF1.zf from rfl, hzfF1]
            simp only [Bool.not_false, ↓reduceIte]
            rw [show [0x0f#8, 0x85#8, 0x46#8, 0xff#8, 0xff#8, 0xff#8].length = 6 from rfl,
                BitVec.add_assoc, BitVec.add_assoc]; rfl
          rw [hpc115]
          have hwfF1 : AllocMetaRegsWf rb0 rbF1 := allocMetaRegsWf_setRFlags hwfF0 hdfF1
          refine X86.Reaches.mono_pre ?_ (hFail115 rbF1 aligned hwfF1)
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.physMemOwn 8192 ∗ X86.vaSlotsAt vg 2 ∗
                  SlabPool x86VmResources vg (physAvail - 8192) (slotsAvail - 2)) ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ hPoolJoin) (by sep_perm))
      · -- Subcase A: steady-state `ctx.brk ≠ 0 ∧ ≠ -1` (`0xfb..0x115`)
        have hpc0fb : (if evalCond .e rbE3.rflags = true then
            base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length + 0x99#64
          else base + 0xf5#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length) =
          base + 0xfb#64 := by
          dsimp only [evalCond]; simp only [hzfE3_eq, beq_false_of_ne hBrk0, Bool.false_eq_true, ↓reduceIte]
          rw [show [0x0f#8, 0x84#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
        rw [hpc0fb]
        obtain ⟨hBrkEqCur, hBrkPg⟩ := hInvF.2.2.2.2.2.2.2.1 ⟨hBrk0, hBrkM1⟩
        -- `0xfb`: `lea 0x1000(%rbx), %rbp` (7B: `48 8d ab 00 10 00 00`)
        have hc0fb := allocMeta_noReloc (off := 0xfb) (len := 7)
          (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
        refine step_bind hc0fb (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
          (dst := .rbp) (ma := { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
          (rb := rbE3) rfl (by decide) (by decide) (by decide) rfl) (by sep_perm) ?_
        have hpc102 : base + 0xfb#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
            base + 0x102#64 := by
          rw [show [0x48#8, 0x8d#8, 0xab#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length = 7 from rfl, BitVec.add_assoc]; rfl
        rw [hpc102]
        let rbA1 := rbE3.writeReg64 .rbp (evalAddrRegs (base + 0xfb#64) 7 rbE3
          { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
        have hrbpA1 : rbA1.readReg64 .rbp = st.brkCur + 4096#64 := by
          dsimp only [rbA1]; rw [readReg64_writeReg64_self]
          simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrbxE3, hBrkEqCur]
        -- `0x102`: `mov $0xc, %eax` (5B: `b8 0c 00 00 00`)
        have hc102 := allocMeta_noReloc (off := 0x102) (len := 5) (bs := [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc102 (step_mov_r32_imm (bs := [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8])
          (dst := .rax) (imm := 0xc#64) (rb := rbA1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc107 : base + 0x102#64 + BitVec.ofNat 64 [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length =
            base + 0x107#64 := by
          rw [show [0xb8#8, 0x0c#8, 0x00#8, 0x00#8, 0x00#8].length = 5 from rfl, BitVec.add_assoc]; rfl
        rw [hpc107]
        let rbA2 := rbA1.writeReg64 .rax (((0xc#64 : BitVec 64).truncate 32).zeroExtend 64)
        -- `0x107`: `mov %rbp, %rdi` (3B: `48 89 ef`)
        have hc107 := allocMeta_noReloc (off := 0x107) (len := 3) (bs := [0x48#8, 0x89#8, 0xef#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc107 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xef#8])
          (dst := .rdi) (src := .rbp) (rb := rbA2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc10a : base + 0x107#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xef#8].length = base + 0x10a#64 := by
          rw [show [0x48#8, 0x89#8, 0xef#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc10a]
        let rbA3 := rbA2.writeReg64 .rdi (rbA2.readReg64 .rbp)
        have hwfA3 : AllocMetaRegsWf rb0 rbA3 := by
          refine ⟨?_, ?_, ?_, ?_, hwfE3.2.2.2.2.1, hwf.2.2.2.2.2⟩
          · dsimp only [rbA3, rbA2, rbA1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.1
          · dsimp only [rbA3, rbA2, rbA1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.1
          · dsimp only [rbA3, rbA2, rbA1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.2.1
          · dsimp only [rbA3, rbA2, rbA1]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE3.2.2.2.1
        have hrdiA3 : rbA3.readReg64 .rdi = st.brkCur + 4096#64 := by
          dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hrbpA1]
        have hraxA3 : rbA3.readReg64 .rax = 12#64 := by
          dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
        have hBrkPg' : st.brkCur.toNat % 4096 = 0 := by rw [← hBrkEqCur]; exact hBrkPg
        have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        have hBrkBound : st.brkCur.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat := by
          have := hInvF.2.2.2.2.2.1; omega
        have hNewToNat : (st.brkCur + 4096#64).toNat = st.brkCur.toNat + 4096 := by
          have h4k : (4096#64 : BitVec 64).toNat = 4096 := rfl
          rw [BitVec.toNat_add, h4k, Nat.mod_eq_of_lt (by omega)]
        have hOldPg : AsmCore.pageAlignUp st.brkCur.toNat = st.brkCur.toNat := by
          unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hNewPg : AsmCore.pageAlignUp (st.brkCur + 4096#64).toNat = st.brkCur.toNat + 4096 := by
          rw [hNewToNat]; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hNewNe0 : st.brkCur + 4096#64 ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0
          rw [hNewToNat] at this; simp only [BitVec.toNat_ofNat] at this; omega
        have hNewNeM1 : st.brkCur + 4096#64 ≠ -1#64 := by
          intro h0; have := congrArg BitVec.toNat h0
          have hff : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
          rw [hNewToNat, hff] at this; omega
        have hNewNeCur : st.brkCur ≠ st.brkCur + 4096#64 := by
          intro h0; have := congrArg BitVec.toNat h0; rw [hNewToNat] at this; omega
        have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
            (X86.physMemOwn 4096 ∗ X86.vaSlotsAt vg 2 ∗
             SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) := by
          unfold SlabPool VaSlots x86VmResources; dsimp only
          refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepExists_intro _ pe)))
          refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepExists_intro _ se)))
          have hp : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
          have hs : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
          rw [hp, hs]
          simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]
          sep_perm
        have hPoolJoin : (X86.physMemOwn 4096 ∗ X86.vaSlotsAt vg 2 ∗
            SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) ⊢
            SlabPool x86VmResources vg physAvail slotsAvail := by
          unfold SlabPool VaSlots x86VmResources; dsimp only
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((∃ₛ pe se : Nat, X86.physMemOwn (physAvail - 4096 + pe) ∗ X86.vaSlotsAt vg (slotsAvail - 2 + se)) ∗
                 X86.physMemOwn 4096 ∗ X86.vaSlotsAt vg 2)) ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun pe => ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun se => ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
          have hp : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
          have hs : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
          rw [hp, hs]
          simp only [X86.physMemOwn_add, X86.vaSlotsAt_add]
          sep_perm
        -- `0x10a`: `syscall` (`SYS_brk(st.brkCur + 4096)`)
        have hrdiA3' : rbA3.regs.get .rdi = st.brkCur + 4096#64 := hrdiA3
        have hc10a := allocMeta_noReloc (off := 0x10a) (len := 2) (bs := [0x0f#8, 0x05#8])
          hreal (by decide) (by decide) (by decide)
        have hs10a := X86.Reaches.step_syscall_brk_grow_at vg (onExit := onExit) (oom := oom) (onFault := onFault)
          (pc := base + 0x10a#64) (rb := rbA3) (brkStart := st.brkStart) (curBrk := st.brkCur)
          hraxA3 (by rw [hrdiA3']; exact hNewNe0)
          (by rw [hrdiA3', BitVec.ult, decide_eq_false_iff_not]; have := hInvF.2.2.2.2.1; omega)
          (by rw [hrdiA3', hOldPg, hNewPg]; omega)
          (by rw [hrdiA3', hOldPg, hNewPg]; have : 4096 ≤ vg.maxVmaBytes := (by cases vg <;> decide); omega)
        dsimp only at hs10a
        have hGrow4k : AsmCore.pageAlignUp (rbA3.regs.get .rdi).toNat - AsmCore.pageAlignUp st.brkCur.toNat = 4096 := by
          rw [hrdiA3', hOldPg, hNewPg]; omega
        rw [hGrow4k, hOldPg, BitVec.ofNat_toNat] at hs10a
        refine step_bind hc10a hs10a
          (X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) (by sep_perm))) ?_
        have hpc10c : base + 0x10a#64 + 2#64 = base + 0x10c#64 := by rw [BitVec.add_assoc]; rfl
        rw [hpc10c]
        rw [X86.sepOr_sepConj_left, X86.sepOr_sepConj_right]
        refine reaches_or_elim ?_ ?_
        · -- `SYS_brk` SUCCEEDED -> `0x10c`: `cmp %rbp, %rax`, `0x10f`: `je 0x1f7` TAKEN -> `hSucc1f7`
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbA3 (rbA3.regs.get .rdi) ∗ _)) ?_
          refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
          let rbS0 := X86.Reaches.afterSyscallRegs rbA3 rcx' r11' (rbA3.regs.get .rdi)
          obtain ⟨hwfS0, hraxS0, hrbxS0, hrbpS0, _, _⟩ :=
            allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := rbA3.regs.get .rdi) hwfA3
          have hraxS0' : rbS0.readReg64 .rax = st.brkCur + 4096#64 := by rw [hraxS0]; exact hrdiA3
          have hrbpS0' : rbS0.readReg64 .rbp = st.brkCur + 4096#64 := by
            rw [hrbpS0]; dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), hrbpA1]
          have hrbxS0' : rbS0.readReg64 .rbx = st.brkCur := by
            rw [hrbxS0]; dsimp only [rbA3, rbA2, rbA1]
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_of_ne _ (by decide), hrbxE3, hBrkEqCur]
          have hc10c := allocMeta_noReloc (off := 0x10c) (len := 3) (bs := [0x48#8, 0x39#8, 0xe8#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc10c (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xe8#8])
            (lhs := .rax) (rhs := .rbp) (rb := rbS0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc10f : base + 0x10c#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xe8#8].length = base + 0x10f#64 := by
            rw [show [0x48#8, 0x39#8, 0xe8#8].length = 3 from rfl, BitVec.add_assoc]; rfl
          rw [hpc10f]
          have hzfS1 : (computeSub .Q64 (rbS0.readReg64 .rax) (rbS0.readReg64 .rbp) false rbS0.rflags.df).2.zf = true := by
            rw [computeSub_Q64_zf, hraxS0', hrbpS0']; exact beq_self_eq_true _
          have hdfS1 : (computeSub .Q64 (rbS0.readReg64 .rax) (rbS0.readReg64 .rbp) false rbS0.rflags.df).2.df = false := by
            rw [computeSub_df]; exact hwfS0.2.2.2.2.1
          generalize (computeSub .Q64 (rbS0.readReg64 .rax) (rbS0.readReg64 .rbp) false rbS0.rflags.df).2 = rfS1 at hzfS1 hdfS1 ⊢
          let rbS1 := rbS0.setRFlags rfS1
          have hc10f := allocMeta_noReloc (off := 0x10f) (len := 6)
            (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc10f (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8])
            (cc := .e) (disp := 0xe2#64) (rb := rbS1)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc1f7 : (if evalCond .e rbS1.rflags = true then
              base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length + 0xe2#64
            else base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length) =
            base + 0x1f7#64 := by
            rw [show evalCond .e rbS1.rflags = rfS1.zf from rfl, hzfS1]
            simp only [↓reduceIte]
            rw [show [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl,
                BitVec.add_assoc, BitVec.add_assoc]; rfl
          rw [hpc1f7]
          have hwfS1 : AllocMetaRegsWf rb0 rbS1 := allocMetaRegsWf_setRFlags hwfS0 hdfS1
          have hBrkOwnEq : X86.brkOwn st.brkStart (rbA3.regs.get .rdi) =
              X86.brkOwn st.brkStart (st.brkCur + 4096#64) := by
            change X86.brkOwn st.brkStart (rbA3.readReg64 .rdi) = _; rw [hrdiA3]
          refine X86.Reaches.mono_pre ?_
            (hSucc1f7 rbS1 st.brkCur st.ctxBrk (st.brkCur + 4096#64) (physAvail - 4096) (slotsAvail - 2)
              hwfS1
              (by dsimp only [rbS1]; rw [readReg64_setRFlags]; exact hrbxS0')
              (by dsimp only [rbS1]; rw [readReg64_setRFlags]; exact hrbpS0')
              rfl (Nat.le_refl _) (by omega) hBrkPg'
              (by have := hInvF.2.2.2.1; have := hInvF.2.2.2.2.1; omega)
              hBrkBound
              (by rw [hNewToNat]; have := hInvF.2.2.2.2.1; omega)
              (by rw [hNewToNat]; have := hInvF.2.2.2.2.2.1; omega)
              (by rw [hNewToNat]; omega)
              hNewNe0 hNewNeM1 (by rw [hNewToNat]; omega))
          rw [hBrkOwnEq]
          simp only [BitVec.setWidth_eq]
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.anonRange st.brkCur 4096 ∗ _))
            (X86.sepConj_elim_right _ _)
        · -- `SYS_brk` FAILED -> `0x10c`: `cmp %rbp, %rax`, `0x10f`: `je 0x1f7` NOT taken -> `0x115` (`hFail115`)
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ X86.Reaches.afterSyscallRegsOwn rbA3 st.brkCur ∗ _)) ?_
          refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
          let rbF0 := X86.Reaches.afterSyscallRegs rbA3 rcx' r11' st.brkCur
          obtain ⟨hwfF0, hraxF0, _, hrbpF0, _, _⟩ :=
            allocMetaRegsWf_after_syscall (rcx' := rcx') (r11' := r11') (ret := st.brkCur) hwfA3
          have hrbpF0' : rbF0.readReg64 .rbp = st.brkCur + 4096#64 := by
            rw [hrbpF0]; dsimp only [rbA3, rbA2]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), hrbpA1]
          have hc10c := allocMeta_noReloc (off := 0x10c) (len := 3) (bs := [0x48#8, 0x39#8, 0xe8#8])
            hreal (by decide) (by decide) (by decide)
          refine step_bind hc10c (step_cmp_r64_r64 (bs := [0x48#8, 0x39#8, 0xe8#8])
            (lhs := .rax) (rhs := .rbp) (rb := rbF0) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc10f : base + 0x10c#64 + BitVec.ofNat 64 [0x48#8, 0x39#8, 0xe8#8].length = base + 0x10f#64 := by
            rw [show [0x48#8, 0x39#8, 0xe8#8].length = 3 from rfl, BitVec.add_assoc]; rfl
          rw [hpc10f]
          have hzfF1 : (computeSub .Q64 (rbF0.readReg64 .rax) (rbF0.readReg64 .rbp) false rbF0.rflags.df).2.zf = false := by
            rw [computeSub_Q64_zf, hraxF0, hrbpF0', beq_false_of_ne hNewNeCur]
          have hdfF1 : (computeSub .Q64 (rbF0.readReg64 .rax) (rbF0.readReg64 .rbp) false rbF0.rflags.df).2.df = false := by
            rw [computeSub_df]; exact hwfF0.2.2.2.2.1
          generalize (computeSub .Q64 (rbF0.readReg64 .rax) (rbF0.readReg64 .rbp) false rbF0.rflags.df).2 = rfF1 at hzfF1 hdfF1 ⊢
          let rbF1 := rbF0.setRFlags rfF1
          have hc10f := allocMeta_noReloc (off := 0x10f) (len := 6)
            (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
          refine step_bind hc10f (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8])
            (cc := .e) (disp := 0xe2#64) (rb := rbF1)
            rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
          have hpc115 : (if evalCond .e rbF1.rflags = true then
              base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length + 0xe2#64
            else base + 0x10f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length) =
            base + 0x115#64 := by
            rw [show evalCond .e rbF1.rflags = rfF1.zf from rfl, hzfF1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show [0x0f#8, 0x84#8, 0xe2#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
          rw [hpc115]
          have hwfF1 : AllocMetaRegsWf rb0 rbF1 := allocMetaRegsWf_setRFlags hwfF0 hdfF1
          refine X86.Reaches.mono_pre ?_ (hFail115 rbF1 st.ctxBrk hwfF1)
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.physMemOwn 4096 ∗ X86.vaSlotsAt vg 2 ∗
                  SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ hPoolJoin) (by sep_perm))

/-! ## 4. Post-Init Dispatch (`0x12..0x58`, `0xc7..0xd2`, `0x23c..0x246`) -/

set_option maxHeartbeats 800000 in
private theorem allocMeta_dispatch_12 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : fastOnly = false → st.freeMetaRing = [] → st.availMetaCount = 0 →
      st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hBudget : (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
      (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail))
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x12#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
          (0 < st.availMetaAreas →
            st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
          st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun _ => ?_
  -- `0x12`: `mov FREE_META_HEAD(%rip), %r12` (7B, reloc `0x15`, addend `0xc`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x12) (relocOff := 0x15) (len := 7) (addend := 0xc)
    (pfx := [0x4c#8, 0x8b#8, 0x25#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨a0, a1, a2, a3, hc012, ha012⟩
  have hdec012 : X86.decode [0x4c#8, 0x8b#8, 0x25#8, a0, a1, a2, a3] =
      some (.mov .Q64 (.reg .r12) (.mem (ripRelAddr a0 a1 a2 a3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs012 := step_mov_load64 (cfg := cfg) (pc := base + 0x12#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD)
    (bs := [0x4c#8, 0x8b#8, 0x25#8, a0, a1, a2, a3]) (dst := .r12) (rb := rb)
    (q := .full) (v := freeMetaHead st) rfl (by simp) (by simp) hdec012
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x12#64 + 7#64 = base + BitVec.ofNat 64 (0x12 + 7) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha012]; rfl)
  refine step_bind (by simpa using hc012) hs012 (by dsimp only [ctxAddr]; sep_perm) ?_
  have hpc019 : base + 0x12#64 + BitVec.ofNat 64 ([0x4c#8, 0x8b#8, 0x25#8, a0, a1, a2, a3] : List (BitVec 8)).length =
      base + 0x19#64 := by
    rw [show ([0x4c#8, 0x8b#8, 0x25#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
  rw [hpc019]
  let rb1 := rb.writeReg64 .r12 (freeMetaHead st)
  -- `0x19`: `test %r12, %r12` (3B: `4d 85 e4`)
  have hc019 := allocMeta_noReloc (off := 0x19) (len := 3) (bs := [0x4d#8, 0x85#8, 0xe4#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc019 (step_test_r64_self (bs := [0x4d#8, 0x85#8, 0xe4#8]) (r := .r12) (rb := rb1)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc01c : base + 0x19#64 + BitVec.ofNat 64 [0x4d#8, 0x85#8, 0xe4#8].length = base + 0x1c#64 := by
    rw [show [0x4d#8, 0x85#8, 0xe4#8].length = 3 from rfl, BitVec.add_assoc]; rfl
  rw [hpc01c]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hr12_2 : rb2.readReg64 .r12 = freeMetaHead st := by
    change rb2.regs.get .r12 = _; rw [hregs2, regs_setRFlags]
    exact readReg64_writeReg64_self rb .r12 _
  have hzf2_eq : rb2.rflags.zf = (freeMetaHead st == 0#64) := by
    rw [hzf2]; change (computeLogicFlags .Q64 (rb1.readReg64 .r12) rb1.rflags.df).1.zf = _
    rw [computeLogicFlags_Q64_zf]; dsimp only [rb1]; rw [readReg64_writeReg64_self]
  have hwf2 : AllocMetaRegsWf rb0 rb2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · change rb2.regs.get .rsp = _; rw [hregs2, regs_setRFlags]; change rb1.readReg64 .rsp = _; dsimp only [rb1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.1
    · change rb2.regs.get .r13 = _; rw [hregs2, regs_setRFlags]; change rb1.readReg64 .r13 = _; dsimp only [rb1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.1
    · change rb2.regs.get .r14 = _; rw [hregs2, regs_setRFlags]; change rb1.readReg64 .r14 = _; dsimp only [rb1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.1
    · change rb2.regs.get .r15 = _; rw [hregs2, regs_setRFlags]; change rb1.readReg64 .r15 = _; dsimp only [rb1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.2.1
    · rw [hdf2]; exact hwf.2.2.2.2.1
  -- `0x1c`: `je 0x23c` (6B: `0f 84 1a 02 00 00`)
  have hc01c := allocMeta_noReloc (off := 0x1c) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
  refine step_bind hc01c (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8])
    (cc := .e) (disp := 0x21a#64) (rb := rb2)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  cases hring : st.freeMetaRing with
  | nil =>
    have hHead0 : freeMetaHead st = 0#64 := by unfold freeMetaHead; rw [hring]; rfl
    have hpc23c : (if evalCond .e rb2.rflags = true then
        base + 0x1c#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length + 0x21a#64
      else base + 0x1c#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length) =
      base + 0x23c#64 := by
      dsimp only [evalCond]; simp only [hzf2_eq, hHead0, beq_self_eq_true, ↓reduceIte]
      rw [show [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length = 6 from rfl,
          BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc23c]
    by_cases hAvPos : 0 < st.availMetaCount
    · refine X86.Reaches.mono_pre ?_
        (allocMeta_avail_23c hPl hLh hreal (by omega) hcap264
          hInv hVa hCap0 hAvLim0 hBrkLim0 hinit hring hAvPos hwf2)
      unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _
          (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
            (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
              (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap0, hAvLim0, hBrkLim0⟩)))))))
      rw [hring]; dsimp only [ctxAddr]; sep_perm
    · have havc0 : st.availMetaCount = 0 := by omega
      -- Step `0x23c..0x246`: `mov AVAIL_META_COUNT(%rip), %rax; test %rax, %rax; je 0xd7` TAKEN
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x23c) (relocOff := 0x23f) (len := 7) (addend := 0x1c)
        (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨b0, b1, b2, b3, hc23c, ha23c⟩
      have hdec23c : X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
          some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs23c := step_mov_load64 (cfg := cfg) (pc := base + 0x23c#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
        (bs := [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb2)
        (q := .full) (v := BitVec.ofNat 64 st.availMetaCount) rfl (by simp) (by simp) hdec23c
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x23c#64 + 7#64 = base + BitVec.ofNat 64 (0x23c + 7) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha23c]; rfl)
      refine step_bind (by simpa using hc23c) hs23c (by sep_perm) ?_
      have hpc243 : base + 0x23c#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length =
          base + 0x243#64 := by
        rw [show ([0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
      rw [hpc243]
      let rb3 := rb2.writeReg64 .rax (BitVec.ofNat 64 st.availMetaCount)
      have hc243 := allocMeta_noReloc (off := 0x243) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc243 (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb3)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc246 : base + 0x243#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = base + 0x246#64 := by
        rw [show [0x48#8, 0x85#8, 0xc0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc246]
      refine reaches_step_exists_elim fun rb4 => reaches_step_pure_elim fun hag4 => ?_
      obtain ⟨hregs4, _, _, hdf4, hzf4, _, _, _⟩ := agreeExcept_af_preserves hag4
      have hzf4_true : rb4.rflags.zf = true := by
        rw [hzf4]; change (computeLogicFlags .Q64 (rb3.readReg64 .rax) rb3.rflags.df).1.zf = true
        rw [computeLogicFlags_Q64_zf]; dsimp only [rb3]; rw [readReg64_writeReg64_self, havc0]; rfl
      have hwf4 : AllocMetaRegsWf rb0 rb4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
        · change rb4.regs.get .rsp = _; rw [hregs4, regs_setRFlags]; change rb3.readReg64 .rsp = _; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.1
        · change rb4.regs.get .r13 = _; rw [hregs4, regs_setRFlags]; change rb3.readReg64 .r13 = _; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.1
        · change rb4.regs.get .r14 = _; rw [hregs4, regs_setRFlags]; change rb3.readReg64 .r14 = _; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.2.1
        · change rb4.regs.get .r15 = _; rw [hregs4, regs_setRFlags]; change rb3.readReg64 .r15 = _; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.2.2.1
        · rw [hdf4]; exact hwf2.2.2.2.2.1
      have hc246 := allocMeta_noReloc (off := 0x246) (len := 6)
        (bs := [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc246 (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8])
        (cc := .e) (disp := BitVec.ofInt 64 (-373)) (rb := rb4)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0d7 : (if evalCond .e rb4.rflags = true then
          base + 0x246#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length +
            BitVec.ofInt 64 (-373)
        else base + 0x246#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length) =
        base + 0xd7#64 := by
        dsimp only [evalCond]; simp only [hzf4_true, ↓reduceIte]
        rw [show [0x0f#8, 0x84#8, 0x8b#8, 0xfe#8, 0xff#8, 0xff#8].length = 6 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc0d7]
      have ⟨hfo, hPhys8, hSlots2⟩ : fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail := by
        rcases hBudget with (hNe | hPos) | hOk
        · exact absurd hring hNe
        · omega
        · exact hOk
      subst hfo
      refine X86.Reaches.mono_pre ?_
        (allocMeta_slow_d7 hPl hLh (hMetaVma rfl hring havc0) hSpecs hreal hcap128 hcap264 hspAlign0 hPhys8 hSlots2
          hInv hVa hCap0 hAvLim0 hBrkLim0 hinit hring havc0 hwf4)
      unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
            (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
              (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap0, hAvLim0, hBrkLim0⟩))))))))
      rw [hring]; dsimp only [ctxAddr]; sep_perm
  | cons m rest =>
    -- Fast Path 1: `st.freeMetaRing = m :: rest` -> pop head `m`
    have hHeadM : freeMetaHead st = m := by unfold freeMetaHead; rw [hring]; rfl
    have hPostPure := Pure.popFreeMeta_post hInv hinit hring
    have hmNe0 : m ≠ 0#64 := hPostPure.2.2.2.2.2.2.2.2.2.2.2.1
    have hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat := by
      obtain ⟨ma, hmaMem, k, hkLt, hmEq⟩ := hPostPure.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hmaVa : ma.base.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat := hVa.1 ma hmaMem
      have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      have hmaCs : ma.carvedSlots ≤ Pure.META_AREA_NSLOTS := (inv_extra_facts hInv).2.2.1 ma hmaMem
      have hns : Pure.META_AREA_NSLOTS = 101 := rfl
      have hstr : Pure.META_STRIDE_BYTES = 40 := rfl
      rw [hns] at hmaCs
      have hOffLt : 24 + 40 * k < 2 ^ 64 := by omega
      have hmNat : m.toNat = ma.base.toNat + (24 + 40 * k) := by
        rw [hmEq, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt (by omega)]
      omega
    have hpc022 : (if evalCond .e rb2.rflags = true then
        base + 0x1c#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length + 0x21a#64
      else base + 0x1c#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length) =
      base + 0x22#64 := by
      dsimp only [evalCond]; simp only [hzf2_eq, hHeadM, beq_false_of_ne hmNe0, Bool.false_eq_true, ↓reduceIte]
      rw [show [0x0f#8, 0x84#8, 0x1a#8, 0x02#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
    rw [hpc022]
    rw [hHeadM] at hr12_2
    let st' : Pure.MallocngState := { st with freeMetaRing := rest }
    have hHeadEq : X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) =
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full m := by rw [hHeadM]
    rw [hHeadEq]
    cases rest with
    | nil =>
      -- Singleton ring `[m]`: `0x22 -> 0x27 -> 0x2a (je 0xc7 TAKEN) -> 0xc7 -> 0xd2 (jmp 0x26a)`
      rw [freeMetaRingSep_pop_singleton]
      -- `0x22`: `mov 8(%r12), %rax` (5B: `49 8b 44 24 08`)
      have hc022 := allocMeta_noReloc (off := 0x22) (len := 5) (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc022 (step_mov_load64 (addr := m + 8#64)
        (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
        (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8]) (dst := .rax) (rb := rb2) (q := .full) (v := m)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hr12_2]))
        (by sep_perm) ?_
      have hpc027 : base + 0x22#64 + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0x27#64 := by
        rw [show [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
      rw [hpc027]
      let rb3 := rb2.writeReg64 .rax m
      -- `0x27`: `cmp %rax, %r12` (3B: `49 39 c4`)
      have hc027 := allocMeta_noReloc (off := 0x27) (len := 3) (bs := [0x49#8, 0x39#8, 0xc4#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc027 (step_cmp_r64_r64 (bs := [0x49#8, 0x39#8, 0xc4#8])
        (lhs := .r12) (rhs := .rax) (rb := rb3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc02a : base + 0x27#64 + BitVec.ofNat 64 [0x49#8, 0x39#8, 0xc4#8].length = base + 0x2a#64 := by
        rw [show [0x49#8, 0x39#8, 0xc4#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc02a]
      have hzf4 : (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2.zf = true := by
        rw [computeSub_Q64_zf]; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self, hr12_2]; exact beq_self_eq_true m
      have hdf4 : (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2.df = false :=
        hwf2.2.2.2.2.1
      generalize (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2 = rf4 at hzf4 hdf4 ⊢
      let rb4 := rb3.setRFlags rf4
      -- `0x2a`: `je 0xc7` (6B: `0f 84 97 00 00 00`, TAKEN)
      have hc02a := allocMeta_noReloc (off := 0x2a) (len := 6)
        (bs := [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc02a (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8])
        (cc := .e) (disp := 0x97#64) (rb := rb4) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0c7 : (if evalCond .e rb4.rflags = true then
          base + 0x2a#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length + 0x97#64
        else base + 0x2a#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length) =
        base + 0xc7#64 := by
        rw [show evalCond .e rb4.rflags = rf4.zf from rfl, hzf4]; simp only [↓reduceIte]
        rw [show [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc0c7]
      -- `0xc7`: `movq $0, FREE_META_HEAD(%rip)` (11B, reloc `0xca`, addend `0x8`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xc7) (relocOff := 0xca) (len := 11) (addend := 0x8)
        (pfx := [0x48#8, 0xc7#8, 0x05#8]) (sfx := [0x00#8, 0x00#8, 0x00#8, 0x00#8])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨c0, c1, c2, c3, hc0c7, ha0c7⟩
      have hdec0c7 : X86.decode [0x48#8, 0xc7#8, 0x05#8, c0, c1, c2, c3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] =
          some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.imm 0#64), 11) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs0c7 := step_mov_store64_full (cfg := cfg) (pc := base + 0xc7#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD)
        (bs := [0x48#8, 0xc7#8, 0x05#8, c0, c1, c2, c3, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb4)
        (oldVal := m) (newVal := 0#64) rfl (by simp) (by simp) hdec0c7
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0xc7#64 + 11#64 = base + BitVec.ofNat 64 (0xc7 + 11) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 11#64 from rfl, hpc, ha0c7]; rfl)
        rfl (Or.inr ⟨0#64, rfl⟩)
      refine step_bind (by simpa using hc0c7) hs0c7 (by sep_perm) ?_
      have hpc0d2 : base + 0xc7#64 + BitVec.ofNat 64 ([0x48#8, 0xc7#8, 0x05#8, c0, c1, c2, c3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length =
          base + 0xd2#64 := by
        rw [show ([0x48#8, 0xc7#8, 0x05#8, c0, c1, c2, c3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 11 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc0d2]
      -- `0xd2`: `jmp 0x26a` (5B: `e9 93 01 00 00`)
      have hc0d2 := allocMeta_noReloc (off := 0xd2) (len := 5) (bs := [0xe9#8, 0x93#8, 0x01#8, 0x00#8, 0x00#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0d2 (step_jmp_rel (bs := [0xe9#8, 0x93#8, 0x01#8, 0x00#8, 0x00#8])
        (disp := 0x193#64) (rb := rb4) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc26a : base + 0xd2#64 + BitVec.ofNat 64 [0xe9#8, 0x93#8, 0x01#8, 0x00#8, 0x00#8].length + 0x193#64 =
          base + 0x26a#64 := by
        rw [show [0xe9#8, 0x93#8, 0x01#8, 0x00#8, 0x00#8].length = 5 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc26a]
      have hwf4 : AllocMetaRegsWf rb0 rb4 := by
        refine ⟨?_, ?_, ?_, ?_, hdf4, hwf.2.2.2.2.2⟩
        · dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.1
        · dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.1
        · dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.2.1
        · dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwf2.2.2.2.1
      have hr12_4 : rb4.readReg64 .r12 = m := by
        dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hr12_2]
      refine X86.Reaches.mono_pre ?_
        (allocMeta_epilogue_full_26a (fastOnly := fastOnly) (physRem := physAvail) (slotsRem := slotsAvail)
          (st' := st') (oldPrev := m) (oldNext := m)
          hreal (by omega) hcap264 hwf4 hr12_4 hPostPure hmVa (by rw [maxHeapPhysInit_eq]; dsimp only [st']; omega)
          (Or.inl ⟨Or.inl (by simp [hring]), rfl, by dsimp only [st']; rw [hring]; simp; omega, rfl, rfl⟩)
          (Nat.sub_le _ _))
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _) |>
        fun hDrop => X86.Entails.trans hDrop ?_
      unfold UnlockedHeapInv AllocCtx AllocatorExtraInv FreeMetaRingSep
      dsimp only [st', freeMetaHead, activeRingHead]
      simp only [List.zipIdx_nil, sepList_nil]
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _
            (X86.sepConj_mono
              (X86.pure_sepConj_intro_left ⟨hPostPure.1, hVa⟩ X86.Entails.rfl)
              (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
                (X86.sepConj_mono_right _ (X86.pure_intro ⟨by omega, hAvLim0, hBrkLim0⟩))))))))))
      dsimp only [ctxAddr]; sep_perm
    | cons m1 rest2 =>
      -- `2+` node ring `m :: m1 :: rest2`: unified unlink `0x22..0x58 -> 0x26a`
      have hmNeM1 : m ≠ m1 := by
        have hnd := (inv_extra_facts hInv).2.2.2.1
        rw [hring] at hnd
        exact fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self)
      -- Split `FreeMetaRingSep (m :: m1 :: rest2)` uniformly across `[m, m1]` and `m :: m1 :: mid ++ [mLast]`
      have hRingSplit : ∃ (prev : BitVec 64) (Rring : X86.SepProp),
          FreeMetaRingSep (m :: m1 :: rest2) =
            (X86.ptsToU64 m .full prev ∗ X86.ptsToU64 (m + 8#64) .full m1 ∗ X86.ptsToUninit (m + 16#64) 24 ∗
             X86.ptsToU64 m1 .full m ∗ X86.ptsToU64 (prev + 8#64) .full m ∗ Rring) ∧
          FreeMetaRingSep (m1 :: rest2) =
            (X86.ptsToU64 m1 .full prev ∗ X86.ptsToU64 (prev + 8#64) .full m1 ∗ Rring) := by
        rcases List.eq_nil_or_concat rest2 with rfl | ⟨mid, mLast, rfl⟩
        · refine ⟨m1, X86.ptsToUninit (m1 + 16#64) 24, freeMetaRingSep_pop_pair m m1, ?_⟩
          rw [freeMetaRingSep_pop_singleton]
        · rw [List.concat_eq_append]
          obtain ⟨Rring, hOld, hNew⟩ := freeMetaRingSep_pop_three m m1 mid mLast
          exact ⟨mLast, Rring, hOld, hNew⟩
      rcases hRingSplit with ⟨prev, Rring, hRingOld, hRingNew⟩
      rw [hRingOld]
      -- `0x22`: `mov 8(%r12), %rax` (`rax := m1`)
      have hc022 := allocMeta_noReloc (off := 0x22) (len := 5) (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc022 (step_mov_load64 (addr := m + 8#64)
        (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
        (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8]) (dst := .rax) (rb := rb2) (q := .full) (v := m1)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hr12_2]))
        (by sep_perm) ?_
      have hpc027 : base + 0x22#64 + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0x27#64 := by
        rw [show [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
      rw [hpc027]
      let rb3 := rb2.writeReg64 .rax m1
      -- `0x27`: `cmp %rax, %r12` (`m ≠ m1` -> `zf = false`)
      have hc027 := allocMeta_noReloc (off := 0x27) (len := 3) (bs := [0x49#8, 0x39#8, 0xc4#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc027 (step_cmp_r64_r64 (bs := [0x49#8, 0x39#8, 0xc4#8])
        (lhs := .r12) (rhs := .rax) (rb := rb3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc02a : base + 0x27#64 + BitVec.ofNat 64 [0x49#8, 0x39#8, 0xc4#8].length = base + 0x2a#64 := by
        rw [show [0x49#8, 0x39#8, 0xc4#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc02a]
      have hzf4 : (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2.zf = false := by
        rw [computeSub_Q64_zf]; dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self, hr12_2, beq_false_of_ne hmNeM1]
      have hdf4 : (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2.df = false :=
        hwf2.2.2.2.2.1
      generalize (computeSub .Q64 (rb3.readReg64 .r12) (rb3.readReg64 .rax) false rb3.rflags.df).2 = rf4 at hzf4 hdf4 ⊢
      let rb4 := rb3.setRFlags rf4
      -- `0x2a`: `je 0xc7` (NOT taken -> `0x30`)
      have hc02a := allocMeta_noReloc (off := 0x2a) (len := 6)
        (bs := [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc02a (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8])
        (cc := .e) (disp := 0x97#64) (rb := rb4) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc030 : (if evalCond .e rb4.rflags = true then
          base + 0x2a#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length + 0x97#64
        else base + 0x2a#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length) =
        base + 0x30#64 := by
        rw [show evalCond .e rb4.rflags = rf4.zf from rfl, hzf4]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show [0x0f#8, 0x84#8, 0x97#8, 0x00#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
      rw [hpc030]
      have hr12_4 : rb4.readReg64 .r12 = m := by
        dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hr12_2]
      have hrax4 : rb4.readReg64 .rax = m1 := by
        dsimp only [rb4, rb3]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
      -- `0x30`: `mov (%r12), %rdx` (4B: `49 8b 14 24`, `rdx := prev`)
      have hc030 := allocMeta_noReloc (off := 0x30) (len := 4) (bs := [0x49#8, 0x8b#8, 0x14#8, 0x24#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc030 (step_mov_load64 (addr := m)
        (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
        (bs := [0x49#8, 0x8b#8, 0x14#8, 0x24#8]) (dst := .rdx) (rb := rb4) (q := .full) (v := prev)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hr12_4]))
        (by sep_perm) ?_
      have hpc034 : base + 0x30#64 + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x14#8, 0x24#8].length = base + 0x34#64 := by
        rw [show [0x49#8, 0x8b#8, 0x14#8, 0x24#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc034]
      let rb5 := rb4.writeReg64 .rdx prev
      -- `0x34`: `mov %rax, 8(%rdx)` (4B: `48 89 42 08`, `prev->next := m1`)
      have hc034 := allocMeta_noReloc (off := 0x34) (len := 4) (bs := [0x48#8, 0x89#8, 0x42#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc034 (step_mov_store64_full (addr := prev + 8#64)
        (ma := { seg := .none, base := some .rdx, index := none, disp := 8#64, ripRel := false, addr32 := false })
        (src := .reg .rax) (bs := [0x48#8, 0x89#8, 0x42#8, 0x08#8]) (rb := rb5) (oldVal := m) (newVal := m1)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            dsimp only [rb5]; rw [readReg64_writeReg64_self])
        (by dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide), hrax4])
        (Or.inl ⟨.rax, rfl⟩)) (by sep_perm) ?_
      have hpc038 : base + 0x34#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x42#8, 0x08#8].length = base + 0x38#64 := by
        rw [show [0x48#8, 0x89#8, 0x42#8, 0x08#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc038]
      -- `0x38`: `mov (%r12), %rdx` (4B: `49 8b 14 24`, `rdx := prev`)
      have hc038 := allocMeta_noReloc (off := 0x38) (len := 4) (bs := [0x49#8, 0x8b#8, 0x14#8, 0x24#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc038 (step_mov_load64 (addr := m)
        (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
        (bs := [0x49#8, 0x8b#8, 0x14#8, 0x24#8]) (dst := .rdx) (rb := rb5) (q := .full) (v := prev)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide), hr12_4]))
        (by sep_perm) ?_
      have hpc03c : base + 0x38#64 + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x14#8, 0x24#8].length = base + 0x3c#64 := by
        rw [show [0x49#8, 0x8b#8, 0x14#8, 0x24#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc03c]
      let rb6 := rb5.writeReg64 .rdx prev
      -- `0x3c`: `mov %rdx, (%rax)` (3B: `48 89 10`, `m1->prev := prev`)
      have hc03c := allocMeta_noReloc (off := 0x3c) (len := 3) (bs := [0x48#8, 0x89#8, 0x10#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc03c (step_mov_store64_full (addr := m1)
        (ma := { seg := .none, base := some .rax, index := none, disp := 0#64, ripRel := false, addr32 := false })
        (src := .reg .rdx) (bs := [0x48#8, 0x89#8, 0x10#8]) (rb := rb6) (oldVal := m) (newVal := prev)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            dsimp only [rb6, rb5]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_writeReg64_of_ne _ (by decide), hrax4])
        (by dsimp only [rb6]; rw [readReg64_writeReg64_self])
        (Or.inl ⟨.rdx, rfl⟩)) (by sep_perm) ?_
      have hpc03f : base + 0x3c#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x10#8].length = base + 0x3f#64 := by
        rw [show [0x48#8, 0x89#8, 0x10#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc03f]
      -- `0x3f`: `cmp FREE_META_HEAD(%rip), %r12` (7B, reloc `0x42`, addend `0xc`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x3f) (relocOff := 0x42) (len := 7) (addend := 0xc)
        (pfx := [0x4c#8, 0x3b#8, 0x25#8]) (sfx := [])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨d0, d1, d2, d3, hc03f, ha03f⟩
      have hdec03f : X86.decode [0x4c#8, 0x3b#8, 0x25#8, d0, d1, d2, d3] =
          some (.alu .cmp .Q64 (.reg .r12) (.mem (ripRelAddr d0 d1 d2 d3)), 7) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs03f := step_cmp_reg64_mem64 (cfg := cfg) (pc := base + 0x3f#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD)
        (bs := [0x4c#8, 0x3b#8, 0x25#8, d0, d1, d2, d3]) (lhs := .r12) (rb := rb6)
        (q := .full) (v := m) rfl (by simp) (by simp) hdec03f
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x3f#64 + 7#64 = base + BitVec.ofNat 64 (0x3f + 7) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha03f]; rfl)
      refine step_bind (by simpa using hc03f) hs03f (by sep_perm) ?_
      have hpc046 : base + 0x3f#64 + BitVec.ofNat 64 ([0x4c#8, 0x3b#8, 0x25#8, d0, d1, d2, d3] : List (BitVec 8)).length =
          base + 0x46#64 := by
        rw [show ([0x4c#8, 0x3b#8, 0x25#8, d0, d1, d2, d3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
      rw [hpc046]
      have hr12_6 : rb6.readReg64 .r12 = m := by
        dsimp only [rb6, rb5]; rw [readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide), hr12_4]
      have hzf7 : (computeSub .Q64 (rb6.readReg64 .r12) m false rb6.rflags.df).2.zf = true := by
        rw [computeSub_Q64_zf, hr12_6]; exact beq_self_eq_true m
      have hdf7 : (computeSub .Q64 (rb6.readReg64 .r12) m false rb6.rflags.df).2.df = false := hdf4
      generalize (computeSub .Q64 (rb6.readReg64 .r12) m false rb6.rflags.df).2 = rf7 at hzf7 hdf7 ⊢
      let rb7 := rb6.setRFlags rf7
      -- `0x46`: `jne 0x26a` (6B: `0f 85 1e 02 00 00`, NOT taken -> `0x4c`)
      have hc046 := allocMeta_noReloc (off := 0x46) (len := 6)
        (bs := [0x0f#8, 0x85#8, 0x1e#8, 0x02#8, 0x00#8, 0x00#8]) hreal (by decide) (by decide) (by decide)
      refine step_bind hc046 (step_jcc_rel (bs := [0x0f#8, 0x85#8, 0x1e#8, 0x02#8, 0x00#8, 0x00#8])
        (cc := .ne) (disp := 0x21e#64) (rb := rb7) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc04c : (if evalCond .ne rb7.rflags = true then
          base + 0x46#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x1e#8, 0x02#8, 0x00#8, 0x00#8].length + 0x21e#64
        else base + 0x46#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x1e#8, 0x02#8, 0x00#8, 0x00#8].length) =
        base + 0x4c#64 := by
        rw [show evalCond .ne rb7.rflags = !rf7.zf from rfl, hzf7]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show [0x0f#8, 0x85#8, 0x1e#8, 0x02#8, 0x00#8, 0x00#8].length = 6 from rfl, BitVec.add_assoc]; rfl
      rw [hpc04c]
      -- `0x4c`: `mov 8(%r12), %rax` (`rax := m1`)
      have hc04c := allocMeta_noReloc (off := 0x4c) (len := 5) (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc04c (step_mov_load64 (addr := m + 8#64)
        (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
        (bs := [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8]) (dst := .rax) (rb := rb7) (q := .full) (v := m1)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            dsimp only [rb7]; rw [readReg64_setRFlags, hr12_6]))
        (by sep_perm) ?_
      have hpc051 : base + 0x4c#64 + BitVec.ofNat 64 [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0x51#64 := by
        rw [show [0x49#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
      rw [hpc051]
      let rb8 := rb7.writeReg64 .rax m1
      -- `0x51`: `mov %rax, FREE_META_HEAD(%rip)` (7B, reloc `0x54`, addend `0xc`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x51) (relocOff := 0x54) (len := 7) (addend := 0xc)
        (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨e0, e1, e2, e3, hc051, ha051⟩
      have hdec051 : X86.decode [0x48#8, 0x89#8, 0x05#8, e0, e1, e2, e3] =
          some (.mov .Q64 (.mem (ripRelAddr e0 e1 e2 e3)) (.reg .rax), 7) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs051 := step_mov_store64_full (cfg := cfg) (pc := base + 0x51#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD)
        (bs := [0x48#8, 0x89#8, 0x05#8, e0, e1, e2, e3]) (rb := rb8)
        (oldVal := m) (newVal := m1) rfl (by simp) (by simp) hdec051
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0x51#64 + 7#64 = base + BitVec.ofNat 64 (0x51 + 7) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha051]; rfl)
        (by dsimp only [rb8]; exact readReg64_writeReg64_self _ _ _) (Or.inl ⟨.rax, rfl⟩)
      refine step_bind (by simpa using hc051) hs051 (by sep_perm) ?_
      have hpc058 : base + 0x51#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, e0, e1, e2, e3] : List (BitVec 8)).length =
          base + 0x58#64 := by
        rw [show ([0x48#8, 0x89#8, 0x05#8, e0, e1, e2, e3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
      rw [hpc058]
      -- `0x58`: `jmp 0x26a` (5B: `e9 0d 02 00 00`)
      have hc058 := allocMeta_noReloc (off := 0x58) (len := 5) (bs := [0xe9#8, 0x0d#8, 0x02#8, 0x00#8, 0x00#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc058 (step_jmp_rel (bs := [0xe9#8, 0x0d#8, 0x02#8, 0x00#8, 0x00#8])
        (disp := 0x20d#64) (rb := rb8) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc26a : base + 0x58#64 + BitVec.ofNat 64 [0xe9#8, 0x0d#8, 0x02#8, 0x00#8, 0x00#8].length + 0x20d#64 =
          base + 0x26a#64 := by
        rw [show [0xe9#8, 0x0d#8, 0x02#8, 0x00#8, 0x00#8].length = 5 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc26a]
      have hwf8 : AllocMetaRegsWf rb0 rb8 := by
        have hreg : ∀ r, r ≠ .rax → r ≠ .rdx → rb8.readReg64 r = rb2.readReg64 r := by
          intro r h1 h2
          dsimp only [rb8, rb7, rb6, rb5, rb4, rb3]
          rw [readReg64_writeReg64_of_ne _ h1.symm, readReg64_setRFlags,
              readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h2.symm,
              readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm]
        refine ⟨?_, ?_, ?_, ?_, hdf7, hwf.2.2.2.2.2⟩
        · rw [hreg .rsp (by decide) (by decide)]; exact hwf2.1
        · rw [hreg .r13 (by decide) (by decide)]; exact hwf2.2.1
        · rw [hreg .r14 (by decide) (by decide)]; exact hwf2.2.2.1
        · rw [hreg .r15 (by decide) (by decide)]; exact hwf2.2.2.2.1
      have hr12_8 : rb8.readReg64 .r12 = m := by
        dsimp only [rb8, rb7]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags, hr12_6]
      refine X86.Reaches.mono_pre ?_
        (allocMeta_epilogue_full_26a (fastOnly := fastOnly) (physRem := physAvail) (slotsRem := slotsAvail)
          (st' := st') (oldPrev := prev) (oldNext := m1)
          hreal (by omega) hcap264 hwf8 hr12_8 hPostPure hmVa (by rw [maxHeapPhysInit_eq]; dsimp only [st']; omega)
          (Or.inl ⟨Or.inl (by simp [hring]), rfl, by dsimp only [st']; rw [hring]; simp; omega, rfl, rfl⟩)
          (Nat.sub_le _ _))
      refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _) |>
        fun hDrop => X86.Entails.trans hDrop ?_
      unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
      dsimp only [st', freeMetaHead, activeRingHead]
      rw [hRingNew]
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _
            (X86.sepConj_mono
              (X86.pure_sepConj_intro_left ⟨hPostPure.1, hVa⟩ X86.Entails.rfl)
              (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
                (X86.sepConj_mono_right _ (X86.pure_intro ⟨by omega, hAvLim0, hBrkLim0⟩))))))))))
      dsimp only [ctxAddr]; sep_perm

/-! ## 5. Secret Initialization & `auxv` Scan (`0x5d..0xc2 -> allocMeta_dispatch_12`) -/

set_option maxHeartbeats 800000 in
private theorem allocMeta_init_5d {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys8 : 8192 ≤ physAvail) (hSlots2 : 2 ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit0 : st.initDone = 0)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x5d#64)
      (X86.codeAt base slice ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
       X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let rsp0 := rb0.readReg64 .rsp
  -- Split `ptsToUninit (rsp0 - 40) 16` into `ptsToUninit (rsp0 - 40) 8 ∗ ptsToUninit (rsp0 - 32) 8`
  -- and extract `(rsp0 - 32).toNat + 8 ≤ 2 ^ 64` from VA bound.
  have hSplit16 : X86.ptsToUninit (rsp0 - 40#64) 16 =
      (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 8) (by decide)
    have ha : rsp0 - 40#64 + 8#64 = rsp0 - 32#64 := by bv_omega
    rw [ha] at h1; exact h1
  unfold AllocMetaSavedFrame
  rw [hSplit16]
  refine X86.Reaches.mono_pre
    (P' := ⌜(rsp0 - 32#64).toNat + 8 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      (X86.codeAt base slice ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
       X86.regsOwn rb ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
       X86.retSlot rsp0 retAddr ∗
       X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st))
    (by
      have hvb := X86.extract_pers (X86.ptsToUninit_va_bound (addr := rsp0 - 32#64) (n := 8) (by decide))
      refine X86.Entails.trans (by dsimp only [rsp0]; sep_perm :
        _ ⊢ (X86.ptsToUninit (rsp0 - 32#64) 8 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hvb) (by sep_perm)) ?_
  refine X86.reaches_pure_elim fun hSlotVa => ?_
  -- `0x5d`: `lea 8(%rsp), %rbx` (5B: `48 8d 5c 24 08`)
  have hc05d := allocMeta_noReloc (off := 0x5d) (len := 5) (bs := [0x48#8, 0x8d#8, 0x5c#8, 0x24#8, 0x08#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc05d (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0x5c#8, 0x24#8, 0x08#8])
    (dst := .rbx) (ma := { seg := .none, base := some .rsp, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (rb := rb) rfl (by decide) (by decide) (by decide) rfl) (by sep_perm) ?_
  have hpc062 : base + 0x5d#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x5c#8, 0x24#8, 0x08#8].length = base + 0x62#64 := by
    rw [show [0x48#8, 0x8d#8, 0x5c#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
  rw [hpc062]
  let rb1 := rb.writeReg64 .rbx (evalAddrRegs (base + 0x5d#64) [0x48#8, 0x8d#8, 0x5c#8, 0x24#8, 0x08#8].length rb
    { seg := .none, base := some .rsp, index := none, disp := 8#64, ripRel := false, addr32 := false })
  have hrbx1 : rb1.readReg64 .rbx = rsp0 - 32#64 := by
    dsimp only [rb1]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [hwf.1]; dsimp only [rsp0]; bv_omega
  -- `0x62`: `mov __libc+8(%rip), %rdx` (7B, reloc `0x65`, addend `4`)
  rcases allocMeta_reloc_libc hLh hreal (off := 0x62) (relocOff := 0x65) (len := 7) (addend := 4)
    (pfx := [0x48#8, 0x8b#8, 0x15#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨a0, a1, a2, a3, hc062, ha062⟩
  have hdec062 : X86.decode [0x48#8, 0x8b#8, 0x15#8, a0, a1, a2, a3] =
      some (.mov .Q64 (.reg .rdx) (.mem (ripRelAddr a0 a1 a2 a3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hLibcAuxvPtr : MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ⊢
      X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr := by
    unfold MallocngX86LibcAuxvCtx LibcPostInitCtx
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗ _))
      (X86.sepConj_elim_left _ _)
  have hs062 := step_mov_load64 (cfg := cfg) (pc := base + 0x62#64)
    (addr := pl.symAddr "__libc" + 8#64)
    (bs := [0x48#8, 0x8b#8, 0x15#8, a0, a1, a2, a3]) (dst := .rdx) (rb := rb1)
    (q := .discarded) (v := auxvPtr) rfl (by simp) (by simp) hdec062
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x62#64 + 7#64 = base + BitVec.ofNat 64 (0x62 + 7) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha062]; rfl)
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗
      X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
      ctxCallee ∗ X86.regsOwn rb1 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
      X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
      UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
      AllocatorExtraInv physAvail st)
    (by
      have hdup := X86.extract_pers hLibcAuxvPtr
      refine X86.Entails.trans (by dsimp only [rb1]; sep_perm :
        _ ⊢ (MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
             (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb1 ∗
              X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToUninit (rsp0 - 32#64) 8 ∗
              X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
              X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
              UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
              AllocatorExtraInv physAvail st))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine step_bind (by simpa using hc062) hs062 (by sep_perm) ?_
  have hpc069 : base + 0x62#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x15#8, a0, a1, a2, a3] : List (BitVec 8)).length =
      base + 0x69#64 := by
    rw [show ([0x48#8, 0x8b#8, 0x15#8, a0, a1, a2, a3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
  rw [hpc069]
  let rb2 := rb1.writeReg64 .rdx auxvPtr
  -- `0x69`: `xor %r12d, %r12d` (3B: `45 31 e4`)
  have hc069 := allocMeta_noReloc (off := 0x69) (len := 3) (bs := [0x45#8, 0x31#8, 0xe4#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc069 (step_xor_r32_self (bs := [0x45#8, 0x31#8, 0xe4#8]) (r := .r12) (rb := rb2)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc06c : base + 0x69#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xe4#8].length = base + 0x6c#64 := by
    rw [show [0x45#8, 0x31#8, 0xe4#8].length = 3 from rfl, BitVec.add_assoc]; rfl
  rw [hpc06c]
  refine reaches_step_exists_elim fun rb3 => reaches_step_pure_elim fun hag3 => ?_
  obtain ⟨hregs3, _, _, hdf3, _, _, _, _⟩ := agreeExcept_af_preserves hag3
  -- `0x6c`: `imul $0x41c64e6d, %rbx, %rax` (7B: `48 69 c3 6d 4e c6 41`)
  have hc06c := allocMeta_noReloc (off := 0x6c) (len := 7)
    (bs := [0x48#8, 0x69#8, 0xc3#8, 0x6d#8, 0x4e#8, 0xc6#8, 0x41#8]) hreal (by decide) (by decide) (by decide)
  refine step_bind hc06c (step_imul3_r64_imm (bs := [0x48#8, 0x69#8, 0xc3#8, 0x6d#8, 0x4e#8, 0xc6#8, 0x41#8])
    (dst := .rax) (src := .rbx) (imm := 0x41c64e6d#64) (rb := rb3)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc073 : base + 0x6c#64 + BitVec.ofNat 64 [0x48#8, 0x69#8, 0xc3#8, 0x6d#8, 0x4e#8, 0xc6#8, 0x41#8].length =
      base + 0x73#64 := by
    rw [show [0x48#8, 0x69#8, 0xc3#8, 0x6d#8, 0x4e#8, 0xc6#8, 0x41#8].length = 7 from rfl, BitVec.add_assoc]; rfl
  rw [hpc073]
  refine reaches_step_exists_elim fun rb4 => reaches_step_pure_elim fun ⟨hregs4, hdf4⟩ => ?_
  let seed0 := rb4.readReg64 .rax
  have hwf4 : AllocMetaRegsWf rb0 rb4 := by
    have hreg : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rdx → r ≠ .r12 → rb4.readReg64 r = rb.readReg64 r := by
      intro r h1 h2 h3 h4
      change rb4.regs.get r = _; rw [hregs4]
      change (rb3.writeReg64 .rax _).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h1.symm]
      change rb3.regs.get r = _; rw [hregs3, regs_setRFlags]
      change (rb2.writeReg64 .r12 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h4.symm]
      dsimp only [rb2, rb1]; rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm]
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · rw [hreg .rsp (by decide) (by decide) (by decide) (by decide)]; exact hwf.1
    · rw [hreg .r13 (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.1
    · rw [hreg .r14 (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.1
    · rw [hreg .r15 (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.2.1
    · rw [hdf4, hdf3]; exact hwf.2.2.2.2.1
  have hrbx4 : rb4.readReg64 .rbx = rsp0 - 32#64 := by
    change rb4.regs.get .rbx = _; rw [hregs4]
    change (rb3.writeReg64 .rax _).readReg64 .rbx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rb3.regs.get .rbx = _; rw [hregs3, regs_setRFlags]
    change (rb2.writeReg64 .r12 0#64).readReg64 .rbx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbx1]
  have hrdx4 : rb4.readReg64 .rdx = auxvPtr := by
    change rb4.regs.get .rdx = _; rw [hregs4]
    change (rb3.writeReg64 .rax _).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rb3.regs.get .rdx = _; rw [hregs3, regs_setRFlags]
    change (rb2.writeReg64 .r12 0#64).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    dsimp only [rb2]; exact readReg64_writeReg64_self _ _ _
  have hr12_4 : rb4.readReg64 .r12 = 0#64 := by
    change rb4.regs.get .r12 = _; rw [hregs4]
    change (rb3.writeReg64 .rax _).readReg64 .r12 = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rb3.regs.get .r12 = _; rw [hregs3, regs_setRFlags]
    exact readReg64_writeReg64_self rb2 .r12 0#64
  -- `0x73`: `mov %rax, 8(%rsp)` (5B: `48 89 44 24 08`)
  have hc073 := allocMeta_noReloc (off := 0x73) (len := 5) (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc073 (step_mov_store64_uninit (addr := rsp0 - 32#64)
    (ma := { seg := .none, base := some .rsp, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (src := .reg .rax) (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8]) (rb := rb4) (newVal := seed0)
    rfl (by decide) (by decide) (by decide)
    (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        rw [hwf4.1]; dsimp only [rsp0]; bv_omega)
    rfl (Or.inl ⟨.rax, rfl⟩)) (by sep_perm) ?_
  have hpc078 : base + 0x73#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0x78#64 := by
    rw [show [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
  rw [hpc078]
  -- `0x78`: `jmp 0x9b` (2B: `eb 21`)
  have hc078 := allocMeta_noReloc (off := 0x78) (len := 2) (bs := [0xeb#8, 0x21#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc078 (step_jmp_rel (bs := [0xeb#8, 0x21#8]) (disp := 0x21#64) (rb := rb4)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc09b : base + 0x78#64 + BitVec.ofNat 64 [0xeb#8, 0x21#8].length + 0x21#64 = base + 0x9b#64 := by
    rw [show [0xeb#8, 0x21#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [hpc09b]
  -- Loop induction over remaining `auxv` suffix `rem` at `0x9b`
  have hLoop : ∀ (rem : List (BitVec 64 × BitVec 64)) (off curSec : BitVec 64) (rbL : X86Regs),
      (∀ kv ∈ rem, kv ∈ auxvPairs) →
      AllocMetaRegsWf rb0 rbL →
      rbL.readReg64 .rbx = rsp0 - 32#64 →
      rbL.readReg64 .rdx = auxvPtr →
      rbL.readReg64 .r12 = off →
      X86.Reaches cfg (base + 0x9b#64)
        (X86.codeAt base slice ∗ ctxCallee ∗
         MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
         AuxvMem (auxvPtr + off) rem ∗
         X86.regsOwn rbL ∗
         X86.ptsToUninit (rsp0 - 40#64) 8 ∗
         X86.ptsToU64 (rsp0 - 32#64) .full curSec ∗
         X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
         X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
         X86.retSlot rsp0 retAddr ∗
         X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
         UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
         AllocatorExtraInv physAvail st)
        (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro rem
    induction rem with
    | nil =>
      intro off curSec rbL _ hwfL _ hrdxL hr12L
      unfold AuxvMem
      -- `0x9b`: `mov (%rdx,%r12,1), %rax` (`rax := 0`)
      have hc09b := allocMeta_noReloc (off := 0x9b) (len := 4) (bs := [0x4a#8, 0x8b#8, 0x04#8, 0x22#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc09b (step_mov_load64 (addr := auxvPtr + off)
        (ma := { seg := .none, base := some .rdx, index := some (.r12, .s1), disp := 0#64, ripRel := false, addr32 := false })
        (bs := [0x4a#8, 0x8b#8, 0x04#8, 0x22#8]) (dst := .rax) (rb := rbL) (q := .discarded) (v := 0#64)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Scale.shift, BitVec.shiftLeft_zero,
              Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrdxL, hr12L]))
        (by sep_perm) ?_
      have hpc09f : base + 0x9b#64 + BitVec.ofNat 64 [0x4a#8, 0x8b#8, 0x04#8, 0x22#8].length = base + 0x9f#64 := by
        rw [show [0x4a#8, 0x8b#8, 0x04#8, 0x22#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc09f]
      let rbL1 := rbL.writeReg64 .rax 0#64
      -- `0x9f`: `test %rax, %rax` (3B: `48 85 c0`)
      have hc09f := allocMeta_noReloc (off := 0x9f) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc09f (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rbL1)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0a2 : base + 0x9f#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = base + 0xa2#64 := by
        rw [show [0x48#8, 0x85#8, 0xc0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0a2]
      refine reaches_step_exists_elim fun rbL2 => reaches_step_pure_elim fun hagL2 => ?_
      obtain ⟨hregsL2, _, _, hdfL2, hzfL2, _, _, _⟩ := agreeExcept_af_preserves hagL2
      have hzfL2_true : rbL2.rflags.zf = true := by
        rw [hzfL2]; change (computeLogicFlags .Q64 (rbL1.readReg64 .rax) rbL1.rflags.df).1.zf = true
        rw [computeLogicFlags_Q64_zf]; dsimp only [rbL1]; rw [readReg64_writeReg64_self]; rfl
      -- `0xa2`: `je 0xac` (2B: `74 08`, TAKEN)
      have hc0a2 := allocMeta_noReloc (off := 0xa2) (len := 2) (bs := [0x74#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0a2 (step_jcc_rel (bs := [0x74#8, 0x08#8]) (cc := .e) (disp := 0x8#64) (rb := rbL2)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0ac : (if evalCond .e rbL2.rflags = true then
          base + 0xa2#64 + BitVec.ofNat 64 [0x74#8, 0x08#8].length + 0x8#64
        else base + 0xa2#64 + BitVec.ofNat 64 [0x74#8, 0x08#8].length) = base + 0xac#64 := by
        dsimp only [evalCond]; simp only [hzfL2_true, ↓reduceIte]
        rw [show [0x74#8, 0x08#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc0ac]
      have hwfL2 : AllocMetaRegsWf rb0 rbL2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
        · change rbL2.regs.get .rsp = _; rw [hregsL2, regs_setRFlags]; change rbL1.readReg64 .rsp = _; dsimp only [rbL1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL.1
        · change rbL2.regs.get .r13 = _; rw [hregsL2, regs_setRFlags]; change rbL1.readReg64 .r13 = _; dsimp only [rbL1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL.2.1
        · change rbL2.regs.get .r14 = _; rw [hregsL2, regs_setRFlags]; change rbL1.readReg64 .r14 = _; dsimp only [rbL1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL.2.2.1
        · change rbL2.regs.get .r15 = _; rw [hregsL2, regs_setRFlags]; change rbL1.readReg64 .r15 = _; dsimp only [rbL1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL.2.2.2.1
        · rw [hdfL2]; exact hwfL.2.2.2.2.1
      -- Unpack `UnlockedHeapInv` to write `INIT_DONE := 1` and `SECRET := curSec`
      unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun _ => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
                X86_MAX_HEAP_PHYS_INIT ∧
              (0 < st.availMetaAreas →
                st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
              st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun _ => ?_
      -- `0xac`: `movl $1, INIT_DONE(%rip)` (10B, reloc `0xae`, addend `0`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xac) (relocOff := 0xae) (len := 10) (addend := 0)
        (pfx := [0xc7#8, 0x05#8]) (sfx := [0x01#8, 0x00#8, 0x00#8, 0x00#8])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨c0, c1, c2, c3, hc0ac, ha0ac⟩
      have hdec0ac : X86.decode [0xc7#8, 0x05#8, c0, c1, c2, c3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] =
          some (.mov .D32 (.mem (ripRelAddr c0 c1 c2 c3)) (.imm 1#64), 10) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs0ac := step_mov_store32_imm_full (cfg := cfg) (pc := base + 0xac#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) (imm := 1#64)
        (bs := [0xc7#8, 0x05#8, c0, c1, c2, c3, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbL2)
        (oldVal := BitVec.ofNat 32 st.initDone) rfl (by simp) (by simp) hdec0ac
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0xac#64 + 10#64 = base + BitVec.ofNat 64 (0xac + 10) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 10#64 from rfl, hpc, ha0ac]; rfl)
      refine step_bind (by simpa using hc0ac) hs0ac (by dsimp only [ctxAddr]; sep_perm) ?_
      have hpc0b6 : base + 0xac#64 + BitVec.ofNat 64 ([0xc7#8, 0x05#8, c0, c1, c2, c3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length =
          base + 0xb6#64 := by
        rw [show ([0xc7#8, 0x05#8, c0, c1, c2, c3, 0x01#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 10 from rfl,
            BitVec.add_assoc]; rfl
      rw [hpc0b6]
      -- `0xb6`: `mov 8(%rsp), %rax` (5B: `48 8b 44 24 08`)
      have hc0b6 := allocMeta_noReloc (off := 0xb6) (len := 5) (bs := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0b6 (step_mov_load64 (addr := rsp0 - 32#64)
        (ma := { seg := .none, base := some .rsp, index := none, disp := 8#64, ripRel := false, addr32 := false })
        (bs := [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8]) (dst := .rax) (rb := rbL2) (q := .full) (v := curSec)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
            rw [hwfL2.1]; dsimp only [rsp0]; bv_omega))
        (by sep_perm) ?_
      have hpc0bb : base + 0xb6#64 + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0xbb#64 := by
        rw [show [0x48#8, 0x8b#8, 0x44#8, 0x24#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0bb]
      let rbL3 := rbL2.writeReg64 .rax curSec
      -- `0xbb`: `mov %rax, SECRET(%rip)` (7B, reloc `0xbe`, addend `-4`)
      rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0xbb) (relocOff := 0xbe) (len := 7) (addend := -4)
        (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
        ⟨d0, d1, d2, d3, hc0bb, ha0bb⟩
      have hdec0bb : X86.decode [0x48#8, 0x89#8, 0x05#8, d0, d1, d2, d3] =
          some (.mov .Q64 (.mem (ripRelAddr d0 d1 d2 d3)) (.reg .rax), 7) := by
        dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
      have hs0bb := step_mov_store64_full (cfg := cfg) (pc := base + 0xbb#64)
        (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET)
        (bs := [0x48#8, 0x89#8, 0x05#8, d0, d1, d2, d3]) (rb := rbL3)
        (oldVal := st.secret) (newVal := curSec) rfl (by simp) (by simp) hdec0bb
        (by
          dsimp only [evalAddrRegs, List.length]
          have hpc : base + 0xbb#64 + 7#64 = base + BitVec.ofNat 64 (0xbb + 7) := by
            rw [BitVec.add_assoc]; rfl
          rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha0bb]; rfl)
        (by dsimp only [rbL3]; exact readReg64_writeReg64_self _ _ _) (Or.inl ⟨.rax, rfl⟩)
      refine step_bind (by simpa using hc0bb) hs0bb (by sep_perm) ?_
      have hpc0c2 : base + 0xbb#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, d0, d1, d2, d3] : List (BitVec 8)).length =
          base + 0xc2#64 := by
        rw [show ([0x48#8, 0x89#8, 0x05#8, d0, d1, d2, d3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0c2]
      -- `0xc2`: `jmp 0x12` (5B: `e9 4b ff ff ff`)
      have hc0c2 := allocMeta_noReloc (off := 0xc2) (len := 5) (bs := [0xe9#8, 0x4b#8, 0xff#8, 0xff#8, 0xff#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0c2 (step_jmp_rel (bs := [0xe9#8, 0x4b#8, 0xff#8, 0xff#8, 0xff#8])
        (disp := BitVec.ofInt 64 (-181)) (rb := rbL3) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc012 : base + 0xc2#64 + BitVec.ofNat 64 [0xe9#8, 0x4b#8, 0xff#8, 0xff#8, 0xff#8].length + BitVec.ofInt 64 (-181) =
          base + 0x12#64 := by
        rw [show [0xe9#8, 0x4b#8, 0xff#8, 0xff#8, 0xff#8].length = 5 from rfl,
            BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [hpc012]
      -- Reclaim `ptsToU64 (rsp0 - 32) .full curSec` back into `ptsToUninit (rsp0 - 40) 16` via `bupd_elim`
      let st1 := Pure.initSecret st curSec
      have hInv1 := Pure.initSecret_inv hInv hinit0 curSec
      have hMaEmpty : st.metaAreas = [] := (Pure.initSecret_fields hInv hinit0).2.2.2.2.1
      have hwfL3 : AllocMetaRegsWf rb0 rbL3 := by
        refine ⟨?_, ?_, ?_, ?_, hwfL2.2.2.2.2.1, hwf.2.2.2.2.2⟩
        · dsimp only [rbL3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL2.1
        · dsimp only [rbL3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL2.2.1
        · dsimp only [rbL3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL2.2.2.1
        · dsimp only [rbL3]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfL2.2.2.2.1
      refine X86.Reaches.bupd_left
        (Q := X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rbL3 ∗
          AllocMetaSavedFrame rsp0 retAddr cap
            (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st1 ∗
          AllocatorExtraInv physAvail st1) ?_ ?_
      · have hRecl : (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToU64 (rsp0 - 32#64) .full curSec) ⊢
            |==> X86.ptsToUninit (rsp0 - 40#64) 16 := by
          have hU64 : X86.ptsToU64 (rsp0 - 32#64) .full curSec ⊢ |==> X86.ptsToUninit (rsp0 - 32#64) 8 := by
            unfold X86.ptsToU64
            exact X86.ptsTo_to_uninit (rsp0 - 32#64) (AsmCore.leBytes64 curSec)
          refine X86.Entails.trans (X86.sepConj_mono_right _ hU64) ?_
          refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          rw [hSplit16, X86.sepConj_comm]; exact X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
                X86.ptsToU64 (auxvPtr + off) .discarded 0#64) ∗
               (X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToU64 (rsp0 - 32#64) .full curSec) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hRecl) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        unfold AllocMetaSavedFrame UnlockedHeapInv AllocCtx AllocatorExtraInv
        have h1 : X86.emp ⊢ ⌜Pure.MallocngStateInv st1 ∧ X86VaBounds st1⌝ := X86.pure_intro ⟨hInv1, hVa⟩
        have h2 : X86.emp ⊢
            ⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
                X86_MAX_HEAP_PHYS_INIT ∧
              (0 < st1.availMetaAreas →
                st1.availMetaAreaBrk.toNat + 4096 * st1.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
              st1.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ :=
          X86.pure_intro ⟨by dsimp only [st1, Pure.initSecret]; exact hCap0, hAvLim0, hBrkLim0⟩
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
        dsimp only [st1, Pure.initSecret, freeMetaHead, activeRingHead, ctxAddr]
        rw [hMaEmpty, show (BitVec.ofNat 32 1) = 1#32 from rfl]
        simp only [sepList_nil]
        sep_perm
      · refine X86.Reaches.conseq X86.Entails.rfl (fun _ => X86.Entails.rfl)
          (allocMeta_dispatch_12 (fastOnly := false) (st := st1) hPl hLh
            (fun _ _ _ hav0 => hMetaVma hav0) hSpecs hreal hcap128 hcap264 hspAlign0
            (Or.inr ⟨rfl, hPhys8, hSlots2⟩) hInv1 hVa hCap0 hAvLim0 hBrkLim0 rfl hwfL3)
    | cons kv tl ih =>
      rcases kv with ⟨k, v⟩
      intro off curSec rbL hSub hwfL hrbxL hrdxL hr12L
      unfold AuxvMem
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜k ≠ 0#64⌝ ∗ _)) ?_
      refine X86.reaches_pure_elim fun hkNe0 => ?_
      -- `0x9b`: `mov (%rdx,%r12,1), %rax` (`rax := k`)
      have hc09b := allocMeta_noReloc (off := 0x9b) (len := 4) (bs := [0x4a#8, 0x8b#8, 0x04#8, 0x22#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc09b (step_mov_load64 (addr := auxvPtr + off)
        (ma := { seg := .none, base := some .rdx, index := some (.r12, .s1), disp := 0#64, ripRel := false, addr32 := false })
        (bs := [0x4a#8, 0x8b#8, 0x04#8, 0x22#8]) (dst := .rax) (rb := rbL) (q := .discarded) (v := k)
        rfl (by decide) (by decide) (by decide)
        (by dsimp only [evalAddrRegs]; simp only [Scale.shift, BitVec.shiftLeft_zero,
              Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrdxL, hr12L]))
        (by sep_perm) ?_
      have hpc09f : base + 0x9b#64 + BitVec.ofNat 64 [0x4a#8, 0x8b#8, 0x04#8, 0x22#8].length = base + 0x9f#64 := by
        rw [show [0x4a#8, 0x8b#8, 0x04#8, 0x22#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc09f]
      let rbL1 := rbL.writeReg64 .rax k
      -- `0x9f`: `test %rax, %rax` (3B: `48 85 c0`)
      have hc09f := allocMeta_noReloc (off := 0x9f) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc09f (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rbL1)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0a2 : base + 0x9f#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = base + 0xa2#64 := by
        rw [show [0x48#8, 0x85#8, 0xc0#8].length = 3 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0a2]
      refine reaches_step_exists_elim fun rbL2 => reaches_step_pure_elim fun hagL2 => ?_
      obtain ⟨hregsL2, _, _, hdfL2, hzfL2, _, _, _⟩ := agreeExcept_af_preserves hagL2
      have hzfL2_false : rbL2.rflags.zf = false := by
        rw [hzfL2]; change (computeLogicFlags .Q64 (rbL1.readReg64 .rax) rbL1.rflags.df).1.zf = false
        rw [computeLogicFlags_Q64_zf]; dsimp only [rbL1]; rw [readReg64_writeReg64_self, beq_false_of_ne hkNe0]
      -- `0xa2`: `je 0xac` (NOT taken -> `0xa4`)
      have hc0a2 := allocMeta_noReloc (off := 0xa2) (len := 2) (bs := [0x74#8, 0x08#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0a2 (step_jcc_rel (bs := [0x74#8, 0x08#8]) (cc := .e) (disp := 0x8#64) (rb := rbL2)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0a4 : (if evalCond .e rbL2.rflags = true then
          base + 0xa2#64 + BitVec.ofNat 64 [0x74#8, 0x08#8].length + 0x8#64
        else base + 0xa2#64 + BitVec.ofNat 64 [0x74#8, 0x08#8].length) = base + 0xa4#64 := by
        dsimp only [evalCond]; simp only [hzfL2_false, Bool.false_eq_true, ↓reduceIte]
        rw [show [0x74#8, 0x08#8].length = 2 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0a4]
      -- `0xa4`: `cmp $0x19, %rax` (4B: `48 83 f8 19`)
      have hc0a4 := allocMeta_noReloc (off := 0xa4) (len := 4) (bs := [0x48#8, 0x83#8, 0xf8#8, 0x19#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0a4 (step_cmp_r64_imm (bs := [0x48#8, 0x83#8, 0xf8#8, 0x19#8])
        (lhs := .rax) (imm := 25#64) (rb := rbL2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      have hpc0a8 : base + 0xa4#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xf8#8, 0x19#8].length = base + 0xa8#64 := by
        rw [show [0x48#8, 0x83#8, 0xf8#8, 0x19#8].length = 4 from rfl, BitVec.add_assoc]; rfl
      rw [hpc0a8]
      have hraxL2 : rbL2.readReg64 .rax = k := by
        change rbL2.regs.get .rax = k; rw [hregsL2, regs_setRFlags]; exact readReg64_writeReg64_self rbL .rax k
      have hzfL3 : (computeSub .Q64 (rbL2.readReg64 .rax) 25#64 false rbL2.rflags.df).2.zf = (k == 25#64) := by
        rw [computeSub_Q64_zf, hraxL2]
      have hdfL3 : (computeSub .Q64 (rbL2.readReg64 .rax) 25#64 false rbL2.rflags.df).2.df = false := by
        rw [computeSub_df, hdfL2]; exact hwfL.2.2.2.2.1
      generalize (computeSub .Q64 (rbL2.readReg64 .rax) 25#64 false rbL2.rflags.df).2 = rfL3 at hzfL3 hdfL3 ⊢
      let rbL3 := rbL2.setRFlags rfL3
      have hregL3 : ∀ r, r ≠ .rax → rbL3.readReg64 r = rbL.readReg64 r := by
        intro r h1; dsimp only [rbL3]; rw [readReg64_setRFlags]
        change rbL2.regs.get r = _; rw [hregsL2, regs_setRFlags]
        exact readReg64_writeReg64_of_ne rbL h1.symm k
      have hwfL3 : AllocMetaRegsWf rb0 rbL3 :=
        ⟨by rw [hregL3 .rsp (by decide)]; exact hwfL.1,
         by rw [hregL3 .r13 (by decide)]; exact hwfL.2.1,
         by rw [hregL3 .r14 (by decide)]; exact hwfL.2.2.1,
         by rw [hregL3 .r15 (by decide)]; exact hwfL.2.2.2.1,
         hdfL3, hwf.2.2.2.2.2⟩
      -- Shared tail at `0x97`: `add $0x10, %r12` -> `ih`
      have hTail97 : ∀ (rbT : X86Regs) (nextSec : BitVec 64),
          AllocMetaRegsWf rb0 rbT →
          rbT.readReg64 .rbx = rsp0 - 32#64 →
          rbT.readReg64 .rdx = auxvPtr →
          rbT.readReg64 .r12 = off →
          X86.Reaches cfg (base + 0x97#64)
            (X86.codeAt base slice ∗ ctxCallee ∗
             MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
             AuxvMem (auxvPtr + off + 16#64) tl ∗
             X86.regsOwn rbT ∗
             X86.ptsToUninit (rsp0 - 40#64) 8 ∗
             X86.ptsToU64 (rsp0 - 32#64) .full nextSec ∗
             X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
             X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
             X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
             X86.retSlot rsp0 retAddr ∗
             X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
             UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
             AllocatorExtraInv physAvail st)
            (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
        intro rbT nextSec hwfT hrbxT hrdxT hr12T
        have hc097 := allocMeta_noReloc (off := 0x97) (len := 4) (bs := [0x49#8, 0x83#8, 0xc4#8, 0x10#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc097 (step_addsub_r64_imm (bs := [0x49#8, 0x83#8, 0xc4#8, 0x10#8])
          (op := .add) (r := .r12) (imm := 16#64) (rb := rbT) (Or.inl rfl)
          rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc09b' : base + 0x97#64 + BitVec.ofNat 64 [0x49#8, 0x83#8, 0xc4#8, 0x10#8].length = base + 0x9b#64 := by
          rw [show [0x49#8, 0x83#8, 0xc4#8, 0x10#8].length = 4 from rfl, BitVec.add_assoc]; rfl
        rw [hpc09b']
        have hAdd16 : (if AluOp.add = AluOp.add then rbT.readReg64 .r12 + 16#64 else rbT.readReg64 .r12 - 16#64) =
            off + 16#64 := by simp only [↓reduceIte, hr12T]
        rw [hAdd16]
        have hdfT1 : (match AluOp.add with
            | .add => computeAdd .Q64 (rbT.readReg64 .r12) 16#64 false rbT.rflags.df
            | _ => computeSub .Q64 (rbT.readReg64 .r12) 16#64 false rbT.rflags.df).2.df = false :=
          hwfT.2.2.2.2.1
        generalize (match AluOp.add with
            | .add => computeAdd .Q64 (rbT.readReg64 .r12) 16#64 false rbT.rflags.df
            | _ => computeSub .Q64 (rbT.readReg64 .r12) 16#64 false rbT.rflags.df).2 = rfT1 at hdfT1 ⊢
        let rbT1 := (rbT.writeReg64 .r12 (off + 16#64)).setRFlags rfT1
        have hwfT1 : AllocMetaRegsWf rb0 rbT1 := by
          refine ⟨?_, ?_, ?_, ?_, hdfT1, hwf.2.2.2.2.2⟩
          · dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfT.1
          · dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfT.2.1
          · dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfT.2.2.1
          · dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfT.2.2.2.1
        have hAssoc : auxvPtr + off + 16#64 = auxvPtr + (off + 16#64) := BitVec.add_assoc _ _ _
        rw [hAssoc]
        exact X86.Reaches.mono_pre (by sep_perm)
          (ih (off + 16#64) nextSec rbT1 (fun kv hkv => hSub kv (List.mem_cons_of_mem _ hkv))
            hwfT1
            (by dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrbxT])
            (by dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrdxT])
            (by dsimp only [rbT1]; rw [readReg64_setRFlags, readReg64_writeReg64_self]))
      -- `0xa8`: `jne 0x97` (2B: `75 ed`)
      have hc0a8 := allocMeta_noReloc (off := 0xa8) (len := 2) (bs := [0x75#8, 0xed#8])
        hreal (by decide) (by decide) (by decide)
      refine step_bind hc0a8 (step_jcc_rel (bs := [0x75#8, 0xed#8]) (cc := .ne) (disp := BitVec.ofInt 64 (-19)) (rb := rbL3)
        rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
      by_cases hk25 : k = 25#64
      · -- `k = AT_RANDOM (25)` -> `jne 0x97` NOT taken -> `0xaa (jmp 0x7a)` -> `memcpy(rsp+8, randPtr+8, 8)` -> `0x90` -> `0x97`
        have hpc0aa : (if evalCond .ne rbL3.rflags = true then
            base + 0xa8#64 + BitVec.ofNat 64 [0x75#8, 0xed#8].length + BitVec.ofInt 64 (-19)
          else base + 0xa8#64 + BitVec.ofNat 64 [0x75#8, 0xed#8].length) = base + 0xaa#64 := by
          rw [show evalCond .ne rbL3.rflags = !rfL3.zf from rfl, hzfL3, hk25]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [show [0x75#8, 0xed#8].length = 2 from rfl, BitVec.add_assoc]; rfl
        rw [hpc0aa]
        have hvRand : v = randPtr := hRandUnique v (hk25 ▸ hSub (k, v) List.mem_cons_self)
        obtain ⟨pLook, hLook⟩ := auxvLookup_some_of_mem (hk25 ▸ hSub (k, v) List.mem_cons_self)
        have hRandMem : MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ⊢
            (⌜rand16.length = 16 ∧ randPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             X86.ptsTo (randPtr + 8#64) .discarded (rand16.drop 8)) := by
          unfold MallocngX86LibcAuxvCtx; rw [hLook]; dsimp only
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (⌜pLook = randPtr ∧ rand16.length = 16 ∧ randPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 X86.ptsTo randPtr .discarded rand16 ∗ _)) ?_
          refine X86.pure_sepConj_elim_left fun ⟨_, hlen16, hlim16⟩ => ?_
          have hSplitR : rand16 = rand16.take 8 ++ rand16.drop 8 := (List.take_append_drop 8 rand16).symm
          have htk8 : (rand16.take 8).length = 8 := by simp [hlen16]
          have hPtsSplit : X86.ptsTo randPtr .discarded rand16 =
              (X86.ptsTo randPtr .discarded (rand16.take 8) ∗
               X86.ptsTo (randPtr + 8#64) .discarded (rand16.drop 8)) := by
            conv => lhs; rw [hSplitR]
            rw [X86.ptsTo_append (by simp [hlen16]), htk8]
          rw [hPtsSplit]
          refine X86.pure_sepConj_intro_left ⟨hlen16, hlim16⟩ ?_
          refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (randPtr + 8#64) .discarded (rand16.drop 8) ∗ _))
            (X86.sepConj_elim_left _ _)
        refine X86.Reaches.mono_pre
          (P' := ⌜rand16.length = 16 ∧ randPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            (X86.codeAt base slice ∗ X86.regsOwn rbL3 ∗
             X86.ptsTo (randPtr + 8#64) .discarded (rand16.drop 8) ∗
             MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
             ctxCallee ∗ X86.ptsToU64 (auxvPtr + off) .discarded k ∗
             X86.ptsToU64 (auxvPtr + off + 8#64) .discarded v ∗
             AuxvMem (auxvPtr + off + 16#64) tl ∗
             X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToU64 (rsp0 - 32#64) .full curSec ∗
             X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
             X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
             X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
             X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
             UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
             AllocatorExtraInv physAvail st))
          (by
            have hdup := X86.extract_pers hRandMem
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
                   (X86.codeAt base slice ∗ X86.regsOwn rbL3 ∗ ctxCallee ∗
                    X86.ptsToU64 (auxvPtr + off) .discarded k ∗
                    X86.ptsToU64 (auxvPtr + off + 8#64) .discarded v ∗
                    AuxvMem (auxvPtr + off + 16#64) tl ∗
                    X86.ptsToUninit (rsp0 - 40#64) 8 ∗ X86.ptsToU64 (rsp0 - 32#64) .full curSec ∗
                    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
                    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
                    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
                    X86.retSlot rsp0 retAddr ∗ X86.stackBytes (rsp0 - 40#64) (cap - 40) ∗
                    UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                    AllocatorExtraInv physAvail st))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
        refine X86.reaches_pure_elim fun ⟨hlen16, hlim16⟩ => ?_
        -- `0xaa`: `jmp 0x7a` (2B: `eb ce`)
        have hc0aa := allocMeta_noReloc (off := 0xaa) (len := 2) (bs := [0xeb#8, 0xce#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc0aa (step_jmp_rel (bs := [0xeb#8, 0xce#8]) (disp := BitVec.ofInt 64 (-50)) (rb := rbL3)
          rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc07a : base + 0xaa#64 + BitVec.ofNat 64 [0xeb#8, 0xce#8].length + BitVec.ofInt 64 (-50) = base + 0x7a#64 := by
          rw [show [0xeb#8, 0xce#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hpc07a]
        -- `0x7a`: `mov 8(%rdx,%r12,1), %rsi` (5B: `4a 8b 74 22 08`, `rsi := v = randPtr`)
        have hc07a := allocMeta_noReloc (off := 0x7a) (len := 5) (bs := [0x4a#8, 0x8b#8, 0x74#8, 0x22#8, 0x08#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc07a (step_mov_load64 (addr := auxvPtr + off + 8#64)
          (ma := { seg := .none, base := some .rdx, index := some (.r12, .s1), disp := 8#64, ripRel := false, addr32 := false })
          (bs := [0x4a#8, 0x8b#8, 0x74#8, 0x22#8, 0x08#8]) (dst := .rsi) (rb := rbL3) (q := .discarded) (v := v)
          rfl (by decide) (by decide) (by decide)
          (by dsimp only [evalAddrRegs]; simp only [Scale.shift, BitVec.shiftLeft_zero,
                Bool.false_eq_true, ↓reduceIte]
              rw [hregL3 .rdx (by decide), hregL3 .r12 (by decide), hrdxL, hr12L]))
          (by sep_perm) ?_
        have hpc07f : base + 0x7a#64 + BitVec.ofNat 64 [0x4a#8, 0x8b#8, 0x74#8, 0x22#8, 0x08#8].length = base + 0x7f#64 := by
          rw [show [0x4a#8, 0x8b#8, 0x74#8, 0x22#8, 0x08#8].length = 5 from rfl, BitVec.add_assoc]; rfl
        rw [hpc07f]
        let rbC1 := rbL3.writeReg64 .rsi v
        -- `0x7f`: `mov %rbx, %rdi` (3B: `48 89 df`)
        have hc07f := allocMeta_noReloc (off := 0x7f) (len := 3) (bs := [0x48#8, 0x89#8, 0xdf#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc07f (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xdf#8])
          (dst := .rdi) (src := .rbx) (rb := rbC1) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc082 : base + 0x7f#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = base + 0x82#64 := by
          rw [show [0x48#8, 0x89#8, 0xdf#8].length = 3 from rfl, BitVec.add_assoc]; rfl
        rw [hpc082]
        let rbC2 := rbC1.writeReg64 .rdi (rbC1.readReg64 .rbx)
        -- `0x82`: `mov $8, %edx` (5B: `ba 08 00 00 00`)
        have hc082 := allocMeta_noReloc (off := 0x82) (len := 5) (bs := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc082 (step_mov_r32_imm (bs := [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
          (dst := .rdx) (imm := 8#64) (rb := rbC2) rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc087 : base + 0x82#64 + BitVec.ofNat 64 [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8].length = base + 0x87#64 := by
          rw [show [0xba#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8].length = 5 from rfl, BitVec.add_assoc]; rfl
        rw [hpc087]
        let rbC3 := rbC2.writeReg64 .rdx (((8#64 : BitVec 64).truncate 32).zeroExtend 64)
        -- `0x87`: `add $8, %rsi` (4B: `48 83 c6 08`)
        have hc087 := allocMeta_noReloc (off := 0x87) (len := 4) (bs := [0x48#8, 0x83#8, 0xc6#8, 0x08#8])
          hreal (by decide) (by decide) (by decide)
        refine step_bind hc087 (step_addsub_r64_imm (bs := [0x48#8, 0x83#8, 0xc6#8, 0x08#8])
          (op := .add) (r := .rsi) (imm := 8#64) (rb := rbC3) (Or.inl rfl)
          rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
        have hpc08b : base + 0x87#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc6#8, 0x08#8].length = base + 0x8b#64 := by
          rw [show [0x48#8, 0x83#8, 0xc6#8, 0x08#8].length = 4 from rfl, BitVec.add_assoc]; rfl
        rw [hpc08b]
        have hAddRsi : (if AluOp.add = AluOp.add then rbC3.readReg64 .rsi + 8#64 else rbC3.readReg64 .rsi - 8#64) =
            randPtr + 8#64 := by
          simp only [↓reduceIte]
          dsimp only [rbC3, rbC2, rbC1]; rw [readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self, hvRand]
        rw [hAddRsi]
        have hdfC4 : (match AluOp.add with
            | .add => computeAdd .Q64 (rbC3.readReg64 .rsi) 8#64 false rbC3.rflags.df
            | _ => computeSub .Q64 (rbC3.readReg64 .rsi) 8#64 false rbC3.rflags.df).2.df = false :=
          hdfL3
        generalize (match AluOp.add with
            | .add => computeAdd .Q64 (rbC3.readReg64 .rsi) 8#64 false rbC3.rflags.df
            | _ => computeSub .Q64 (rbC3.readReg64 .rsi) 8#64 false rbC3.rflags.df).2 = rfC4 at hdfC4 ⊢
        let rbC4 := (rbC3.writeReg64 .rsi (randPtr + 8#64)).setRFlags rfC4
        have hregC4 : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rdx → rbC4.readReg64 r = rbL3.readReg64 r := by
          intro r h1 h2 h3
          dsimp only [rbC4, rbC3, rbC2, rbC1]
          rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ h1.symm,
              readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
              readReg64_writeReg64_of_ne _ h1.symm]
        have hwfC4 : AllocMetaRegsWf rb0 rbC4 :=
          ⟨by rw [hregC4 .rsp (by decide) (by decide) (by decide)]; exact hwfL3.1,
           by rw [hregC4 .r13 (by decide) (by decide) (by decide)]; exact hwfL3.2.1,
           by rw [hregC4 .r14 (by decide) (by decide) (by decide)]; exact hwfL3.2.2.1,
           by rw [hregC4 .r15 (by decide) (by decide) (by decide)]; exact hwfL3.2.2.2.1,
           hdfC4, hwf.2.2.2.2.2⟩
        -- `0x8b`: `call memcpy(rsp0 - 32, randPtr + 8, 8)`
        rcases allocMeta_reloc_call hreal (off := 0x8b) (relocOff := 0x8c) (symName := "memcpy")
          hLh.ndef_memcpy (by decide) rfl (by decide) (by decide) (by decide) (by decide) with
          ⟨m0, m1, m2, m3, hc08b, htgt08b⟩
        have hDropLen : (rand16.drop 8).length = 8 := by simp [hlen16]
        have hspAlignCall : rspAlignedEntry (rbC4.readReg64 .rsp - 8#64) := by
          unfold rspAlignedEntry at hspAlign0 ⊢; rw [hwfC4.1]; bv_omega
        let rbCall := rbC4.writeReg64 .rsp (rbC4.readReg64 .rsp - 8#64)
        have hArgsMemcpy :
            (memcpyFnSpec (rsp0 - 32#64) (randPtr + 8#64) .discarded (rand16.drop 8) (AsmCore.leBytes64 curSec)).spec.pre
              (readCallConvArgs sysv6Cc rbCall) =
            (⌜rsp0 - 32#64 = rsp0 - 32#64 ∧ randPtr + 8#64 = randPtr + 8#64 ∧
              (8#64 : BitVec 64).toNat = (rand16.drop 8).length ∧
              (AsmCore.leBytes64 curSec).length = (rand16.drop 8).length ∧
              (rsp0 - 32#64).toNat + (rand16.drop 8).length ≤ 2 ^ 64 ∧
              (randPtr + 8#64).toNat + (rand16.drop 8).length ≤ 2 ^ 64⌝ ∗
              X86.ptsTo (rsp0 - 32#64) .full (AsmCore.leBytes64 curSec) ∗
              X86.ptsTo (randPtr + 8#64) .discarded (rand16.drop 8)) := by
          dsimp only [memcpyFnSpec, sysv6Cc]
          rw [readCallConvArgs_sysv6]
          have hrdi : rbCall.readReg64 .rdi = rsp0 - 32#64 := by
            dsimp only [rbCall, rbC4, rbC3, rbC2, rbC1]
            rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
                readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
                readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
                hregL3 .rbx (by decide), hrbxL]
          have hrsi : rbCall.readReg64 .rsi = randPtr + 8#64 := by
            dsimp only [rbCall, rbC4]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_setRFlags, readReg64_writeReg64_self]
          have hrdx : rbCall.readReg64 .rdx = 8#64 := by
            dsimp only [rbCall, rbC4, rbC3]; rw [readReg64_writeReg64_of_ne _ (by decide),
              readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
          rw [hrdi, hrsi, hrdx]
        let Fmc : X86.SepProp :=
          X86.codeAt base slice ∗
          ctxCallee ∗
          MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
          AuxvMem (auxvPtr + off + 16#64) tl ∗
          X86.ptsToUninit (rsp0 - 40#64) 8 ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
          X86.retSlot rsp0 retAddr ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st
        refine X86.Reaches.mono_pre (by
            have hcode := X86.extract_pers hc08b
            have hctxDup := X86.extract_pers (X86.Entails.rfl : ctxCallee ⊢ ctxCallee)
            refine X86.Entails.trans (X86.sepConj_mono_left _ hcode) ?_
            have hsb : X86.stackBytes (rsp0 - 40#64) (cap - 40) =
                X86.stackBytes (rbC4.readReg64 .rsp) (cap - 40) := by rw [hwfC4.1]
            rw [hsb, hArgsMemcpy]
            have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
            have hRp8 : (randPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToU64 (auxvPtr + off) .discarded k ∗ X86.ptsToU64 (auxvPtr + off + 8#64) .discarded v) ∗ ctxCallee ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hctxDup) ?_
            refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
                (X86.pure_sepConj_intro_left
                  ⟨rfl, rfl, by rw [hDropLen]; decide, by rw [hDropLen]; rfl,
                   by rw [hDropLen]; omega, by rw [hDropLen]; exact hRp8⟩ X86.Entails.rfl))))))
            dsimp only [Fmc, rbCall]; unfold X86.ptsToU64; sep_perm)
          (step_call_sysv6 (cfg := cfg) (pc := base + 0x8b#64) (target := pl.symAddr "memcpy")
            (b0 := m0) (b1 := m1) (b2 := m2) (b3 := m3) (ctx := ctxCallee) (F := Fmc)
            (rb := rbC4) (cap := cap - 40)
            (spec := memcpyFnSpec (rsp0 - 32#64) (randPtr + 8#64) .discarded (rand16.drop 8) (AsmCore.leBytes64 curSec))
            rfl rfl rfl rfl htgt08b (by omega) (by omega) hspAlignCall hwfC4.2.2.2.2.1
            (by dsimp only [memcpyFnSpec]; omega)
            (hSpecs.hMemcpy (rsp0 - 32#64) (randPtr + 8#64) .discarded (rand16.drop 8) (AsmCore.leBytes64 curSec) hDropLen)
            fun rbOut hPres => ?_)
        have hpc090 : base + 0x8b#64 + 5#64 = base + 0x90#64 := by rw [BitVec.add_assoc]; rfl
        rw [hpc090]
        obtain ⟨hwfOut, hrbxOut, _, hr12Out⟩ := allocMetaRegsWf_after_sysv6 hwfC4 hPres
        have hrbxOut' : rbOut.readReg64 .rbx = rsp0 - 32#64 := by
          rw [hrbxOut, hregC4 .rbx (by decide) (by decide) (by decide), hregL3 .rbx (by decide), hrbxL]
        have hr12Out' : rbOut.readReg64 .r12 = off := by
          rw [hr12Out, hregC4 .r12 (by decide) (by decide) (by decide), hregL3 .r12 (by decide), hr12L]
        obtain ⟨nextSec, hNextSec⟩ := exists_leBytes64_eq hDropLen
        dsimp only [Fmc, memcpyFnSpec]
        rw [hwfC4.1, ← hNextSec]
        -- `0x90`: `mov __libc+8(%rip), %rdx` (7B, reloc `0x93`, addend `4`)
        rcases allocMeta_reloc_libc hLh hreal (off := 0x90) (relocOff := 0x93) (len := 7) (addend := 4)
          (pfx := [0x48#8, 0x8b#8, 0x15#8]) (sfx := [])
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
          ⟨n0, n1, n2, n3, hc090, ha090⟩
        have hdec090 : X86.decode [0x48#8, 0x8b#8, 0x15#8, n0, n1, n2, n3] =
            some (.mov .Q64 (.reg .rdx) (.mem (ripRelAddr n0 n1 n2 n3)), 7) := by
          dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
        have hs090 := step_mov_load64 (cfg := cfg) (pc := base + 0x90#64)
          (addr := pl.symAddr "__libc" + 8#64)
          (bs := [0x48#8, 0x8b#8, 0x15#8, n0, n1, n2, n3]) (dst := .rdx) (rb := rbOut)
          (q := .discarded) (v := auxvPtr) rfl (by simp) (by simp) hdec090
          (by
            dsimp only [evalAddrRegs, List.length]
            have hpc : base + 0x90#64 + 7#64 = base + BitVec.ofNat 64 (0x90 + 7) := by
              rw [BitVec.add_assoc]; rfl
            rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha090]; rfl)
        refine X86.Reaches.mono_pre
          (P' := X86.codeAt base slice ∗
            ctxCallee ∗
            X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
            MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
            X86.regsOwn rbOut ∗ X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) ∗
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (rsp0 - 32#64)]⌝ ∗
            X86.ptsTo (rsp0 - 32#64) .full (AsmCore.leBytes64 nextSec) ∗
            X86.ptsTo (randPtr + 8#64) .discarded (AsmCore.leBytes64 nextSec) ∗
            AuxvMem (auxvPtr + off + 16#64) tl ∗
            X86.ptsToUninit (rsp0 - 40#64) 8 ∗
            X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
            X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
            X86.retSlot rsp0 retAddr ∗
            UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
            AllocatorExtraInv physAvail st)
          (by
            have hdup := X86.extract_pers hLibcAuxvPtr
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
                   (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rbOut ∗
                    X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) ∗
                    ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (rsp0 - 32#64)]⌝ ∗
                    X86.ptsTo (rsp0 - 32#64) .full (AsmCore.leBytes64 nextSec) ∗
                    X86.ptsTo (randPtr + 8#64) .discarded (AsmCore.leBytes64 nextSec) ∗
                    AuxvMem (auxvPtr + off + 16#64) tl ∗
                    X86.ptsToUninit (rsp0 - 40#64) 8 ∗
                    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
                    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
                    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
                    X86.retSlot rsp0 retAddr ∗
                    UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                    AllocatorExtraInv physAvail st))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
        refine step_bind (by simpa using hc090) hs090 (by sep_perm) ?_
        have hpc097 : base + 0x90#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x15#8, n0, n1, n2, n3] : List (BitVec 8)).length =
            base + 0x97#64 := by
          rw [show ([0x48#8, 0x8b#8, 0x15#8, n0, n1, n2, n3] : List (BitVec 8)).length = 7 from rfl, BitVec.add_assoc]; rfl
        rw [hpc097]
        let rbT := rbOut.writeReg64 .rdx auxvPtr
        have hwfT : AllocMetaRegsWf rb0 rbT :=
          ⟨by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfOut.1,
           by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfOut.2.1,
           by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfOut.2.2.1,
           by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwfOut.2.2.2.1,
           hwfOut.2.2.2.2.1, hwf.2.2.2.2.2⟩
        refine X86.Reaches.mono_pre ?_
          (hTail97 rbT nextSec hwfT
            (by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxOut'])
            (by dsimp only [rbT]; exact readReg64_writeReg64_self _ _ _)
            (by dsimp only [rbT]; rw [readReg64_writeReg64_of_ne _ (by decide), hr12Out']))
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((⌜readCallConvRets sysv6Cc rbOut = [.int .w64 (rsp0 - 32#64)]⌝ ∗
                X86.ptsTo (randPtr + 8#64) .discarded (AsmCore.leBytes64 nextSec) ∗
                X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) ∗ _))
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (by unfold X86.ptsToU64; sep_perm))
      · -- `k ≠ 25` -> `jne 0x97` TAKEN -> `hTail97`
        have hpc097 : (if evalCond .ne rbL3.rflags = true then
            base + 0xa8#64 + BitVec.ofNat 64 [0x75#8, 0xed#8].length + BitVec.ofInt 64 (-19)
          else base + 0xa8#64 + BitVec.ofNat 64 [0x75#8, 0xed#8].length) = base + 0x97#64 := by
          rw [show evalCond .ne rbL3.rflags = !rfL3.zf from rfl, hzfL3, beq_false_of_ne hk25]
          simp only [Bool.not_false, ↓reduceIte]
          rw [show [0x75#8, 0xed#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [hpc097]
        refine X86.Reaches.mono_pre ?_
          (hTail97 rbL3 curSec hwfL3
            (by rw [hregL3 .rbx (by decide), hrbxL])
            (by rw [hregL3 .rdx (by decide), hrdxL])
            (by rw [hregL3 .r12 (by decide), hr12L]))
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToU64 (auxvPtr + off) .discarded k ∗ X86.ptsToU64 (auxvPtr + off + 8#64) .discarded v) ∗ _))
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm))
  -- Launch `hLoop` on `auxvPairs` at offset `0#64`
  have hExtractAuxv : MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ⊢
      AuxvMem (auxvPtr + 0#64) auxvPairs := by
    rw [BitVec.add_zero]
    unfold MallocngX86LibcAuxvCtx
    refine X86.Entails.trans (by sep_perm : _ ⊢ (AuxvMem auxvPtr auxvPairs ∗ _)) (X86.sepConj_elim_left _ _)
  refine X86.Reaches.mono_pre (by
      have hdup := X86.extract_pers hExtractAuxv
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr) ∗
             MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (hLoop auxvPairs 0#64 seed0 rb4 (fun _ h => h) hwf4 hrbx4 hrdx4 hr12_4)

/-! ## 6. Entry Prologue (`0x0..0x12`) & Public `FnSpecAt` Theorems -/

/-- Unified entry prologue + dispatch core theorem producing `AllocMetaCoreReturnPost` for both
    open-step (`fastOnly = true/false`, `8192` phys / `2` slots) and legacy exact contracts. -/
private theorem allocMeta_core_reaches {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : fastOnly = false → st.freeMetaRing = [] → st.availMetaCount = 0 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
        X86_MAX_HEAP_PHYS_INIT →
      st.availMetaAreas = 0 →
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hdf0 : rb0.rflags.df = false) (hcap128 : 128 ≤ cap)
    (hBudgetAll : (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
      (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail)) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    X86.Reaches cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
       X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
       X86.regsOwn rb0 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb0.readReg64 .rsp) cap)
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hlen) (by sep_perm)) ?_
  refine X86.reaches_pure_elim fun hcap264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  rw [malloc_alloc_metaAtom_id_eq]
  let base := pl.atomAddr malloc_alloc_metaAtomId
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let rsp0 := rb0.readReg64 .rsp
  -- Extract pure invariants from `UnlockedHeapInv` and `AllocatorExtraInv`
  have hExtractInv : UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ⊢
      (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st) := by
    unfold UnlockedHeapInv
    refine X86.pure_sepConj_elim_left fun h =>
      X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
  have hExtractExtra : AllocatorExtraInv physAvail st ⊢
      (⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        (0 < st.availMetaAreas →
          st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
        st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       AllocatorExtraInv physAvail st) := by
    unfold AllocatorExtraInv
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
    refine X86.pure_sepConj_elim_left fun h =>
      X86.pure_sepConj_intro_left h (X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ X86.emp))
        (X86.sepConj_mono_right _ (X86.pure_intro h)))
  refine X86.Reaches.mono_pre
    (P' := ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
      ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
          X86_MAX_HEAP_PHYS_INIT ∧
        (0 < st.availMetaAreas →
          st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
        st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      (X86.codeAt base slice ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
       X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st))
    (by
      refine X86.Entails.trans (by dsimp only [base, rsp0]; sep_perm :
        _ ⊢ (UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
             AllocatorExtraInv physAvail st ∗
             (X86.codeAt base slice ∗ ctxCallee ∗
              MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
              X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap))) ?_
      refine X86.Entails.trans (X86.sepConj_mono hExtractInv (X86.sepConj_mono_left _ hExtractExtra))
        (by sep_perm)) ?_
  refine X86.reaches_pure_elim fun ⟨hInv, hVa⟩ => ?_
  refine X86.reaches_pure_elim fun ⟨hCap0, hAvLim0, hBrkLim0⟩ => ?_
  -- Split `stackBytes rsp0 cap` into 40-byte prologue frame + `stackBytes (rsp0 - 40) (cap - 40)`
  have hStackSplit : X86.stackBytes rsp0 cap =
      (X86.ptsToUninit (rsp0 - 40#64) 16 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8 ∗
       X86.stackBytes (rsp0 - 40#64) (cap - 40)) := by
    rw [X86.stackBytes_split_eq (frame := 40) (by omega) hcap264]
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 16) (m := 24) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    have ha1 : rsp0 - 40#64 + 16#64 = rsp0 - 24#64 := by bv_omega
    have ha2 : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by bv_omega
    have ha3 : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    rw [show (40 : Nat) = 16 + 24 from rfl, h1, show (24 : Nat) = 8 + 16 from rfl, h2,
        show (16 : Nat) = 8 + 8 from rfl, h3]
    sep_perm
  have hsbEq : X86.stackBytes (rb0.readReg64 .rsp) cap = X86.stackBytes rsp0 cap := rfl
  refine X86.Reaches.mono_pre (P' := X86.codeAt base slice ∗ ctxCallee ∗
      MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
      X86.regsOwn rb0 ∗ X86.retSlot rsp0 retAddr ∗
      (X86.ptsToUninit (rsp0 - 40#64) 16 ∗ X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗ X86.ptsToUninit (rsp0 - 8#64) 8 ∗
       X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗
      UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
      AllocatorExtraInv physAvail st)
    (by rw [← hStackSplit]; exact X86.Entails.rfl) ?_
  -- `0x0`: `push %r12` (2B: `41 54`)
  have hc000 := allocMeta_noReloc (off := 0x0) (len := 2) (bs := [0x41#8, 0x54#8])
    hreal (by decide) (by decide) (by decide)
  have hs000 := X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x54#8])
    (src := .r12) (rb := rb0) rfl (by decide) (by decide) (by decide)
  refine step_bind (by simpa using hc000) hs000 (by dsimp only [rsp0]; sep_perm) ?_
  have hpc002 : base + BitVec.ofNat 64 [0x41#8, 0x54#8].length = base + 0x2#64 := rfl
  rw [hpc002]
  let rb1 := rb0.writeReg64 .rsp (rsp0 - 8#64)
  -- `0x2`: `push %rbp` (1B: `55`)
  have hc002 := allocMeta_noReloc (off := 0x2) (len := 1) (bs := [0x55#8])
    hreal (by decide) (by decide) (by decide)
  have hs002 := X86.step_push_reg64 (cfg := cfg) (pc := base + 0x2#64) (bs := [0x55#8])
    (src := .rbp) (rb := rb1) rfl (by decide) (by decide) (by decide)
  have hrsp1_sub : rb1.readReg64 .rsp - 8#64 = rsp0 - 16#64 := by
    dsimp only [rb1]; rw [readReg64_writeReg64_self]; bv_omega
  have hrbp1 : rb1.readReg64 .rbp = rb0.readReg64 .rbp := by
    dsimp only [rb1]; exact readReg64_writeReg64_of_ne _ (by decide) _
  rw [hrsp1_sub, hrbp1] at hs002
  refine step_bind hc002 hs002 (by sep_perm) ?_
  have hpc003 : base + 0x2#64 + BitVec.ofNat 64 [0x55#8].length = base + 0x3#64 := by
    rw [show [0x55#8].length = 1 from rfl, BitVec.add_assoc]; rfl
  rw [hpc003]
  let rb2 := rb1.writeReg64 .rsp (rsp0 - 16#64)
  -- `0x3`: `push %rbx` (1B: `53`)
  have hc003 := allocMeta_noReloc (off := 0x3) (len := 1) (bs := [0x53#8])
    hreal (by decide) (by decide) (by decide)
  have hs003 := X86.step_push_reg64 (cfg := cfg) (pc := base + 0x3#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb2) rfl (by decide) (by decide) (by decide)
  have hrsp2_sub : rb2.readReg64 .rsp - 8#64 = rsp0 - 24#64 := by
    dsimp only [rb2]; rw [readReg64_writeReg64_self]; bv_omega
  have hrbx2 : rb2.readReg64 .rbx = rb0.readReg64 .rbx := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hrsp2_sub, hrbx2] at hs003
  refine step_bind hc003 hs003 (by sep_perm) ?_
  have hpc004 : base + 0x3#64 + BitVec.ofNat 64 [0x53#8].length = base + 0x4#64 := by
    rw [show [0x53#8].length = 1 from rfl, BitVec.add_assoc]; rfl
  rw [hpc004]
  let rb3 := rb2.writeReg64 .rsp (rsp0 - 24#64)
  -- `0x4`: `sub $0x10, %rsp` (4B: `48 83 ec 10`)
  have hc004 := allocMeta_noReloc (off := 0x4) (len := 4) (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc004 (step_addsub_r64_imm (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8])
    (op := .sub) (r := .rsp) (imm := 16#64) (rb := rb3) (Or.inr rfl)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc008 : base + 0x4#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xec#8, 0x10#8].length = base + 0x8#64 := by
    rw [show [0x48#8, 0x83#8, 0xec#8, 0x10#8].length = 4 from rfl, BitVec.add_assoc]; rfl
  rw [hpc008]
  have hSubRsp : (if AluOp.sub = AluOp.add then rb3.readReg64 .rsp + 16#64 else rb3.readReg64 .rsp - 16#64) =
      rsp0 - 40#64 := by
    simp only [reduceCtorEq, ↓reduceIte]; dsimp only [rb3]; rw [readReg64_writeReg64_self]; bv_omega
  rw [hSubRsp]
  have hdf4 : (match AluOp.sub with
      | .add => computeAdd .Q64 (rb3.readReg64 .rsp) 16#64 false rb3.rflags.df
      | _ => computeSub .Q64 (rb3.readReg64 .rsp) 16#64 false rb3.rflags.df).2.df = false := hdf0
  generalize (match AluOp.sub with
      | .add => computeAdd .Q64 (rb3.readReg64 .rsp) 16#64 false rb3.rflags.df
      | _ => computeSub .Q64 (rb3.readReg64 .rsp) 16#64 false rb3.rflags.df).2 = rf4 at hdf4 ⊢
  let rb4 := (rb3.writeReg64 .rsp (rsp0 - 40#64)).setRFlags rf4
  -- `0x8`: `mov INIT_DONE(%rip), %eax` (6B, reloc `0xa`, addend `4`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x8) (relocOff := 0xa) (len := 6) (addend := 4)
    (pfx := [0x8b#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨a0, a1, a2, a3, hc008, ha008⟩
  have hdec008 : X86.decode [0x8b#8, 0x05#8, a0, a1, a2, a3] =
      some (.mov .D32 (.reg .rax) (.mem (ripRelAddr a0 a1 a2 a3)), 6) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  unfold UnlockedHeapInv AllocCtx
  have hs008 := step_mov_load32 (cfg := cfg) (pc := base + 0x8#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE)
    (bs := [0x8b#8, 0x05#8, a0, a1, a2, a3]) (dst := .rax) (rb := rb4)
    (q := .full) (v := BitVec.ofNat 32 st.initDone) rfl (by simp) (by simp) hdec008
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x8#64 + 6#64 = base + BitVec.ofNat 64 (0x8 + 6) := by
        rw [BitVec.add_assoc]; rfl
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1) = 6#64 from rfl, hpc, ha008]; rfl)
  refine step_bind (by simpa using hc008) hs008 (by dsimp only [ctxAddr]; sep_perm) ?_
  have hpc00e : base + 0x8#64 + BitVec.ofNat 64 ([0x8b#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length =
      base + 0xe#64 := by
    rw [show ([0x8b#8, 0x05#8, a0, a1, a2, a3] : List (BitVec 8)).length = 6 from rfl, BitVec.add_assoc]; rfl
  rw [hpc00e]
  let rb5 := rb4.writeReg64 .rax ((BitVec.ofNat 32 st.initDone).zeroExtend 64)
  -- `0xe`: `test %eax, %eax` (2B: `85 c0`)
  have hc00e := allocMeta_noReloc (off := 0xe) (len := 2) (bs := [0x85#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc00e (step_test_r32_self (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb5)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc010 : base + 0xe#64 + BitVec.ofNat 64 [0x85#8, 0xc0#8].length = base + 0x10#64 := by
    rw [show [0x85#8, 0xc0#8].length = 2 from rfl, BitVec.add_assoc]; rfl
  rw [hpc010]
  refine reaches_step_exists_elim fun rb6 => reaches_step_pure_elim fun hag6 => ?_
  obtain ⟨hregs6, _, _, hdf6, hzf6, _, _, _⟩ := agreeExcept_af_preserves hag6
  have hzf6_eq : rb6.rflags.zf = (BitVec.ofNat 32 st.initDone == 0#32) := by
    rw [hzf6]
    change (computeLogicFlags .D32 ((rb5.readReg32 .rax).zeroExtend 64) rb5.rflags.df).1.zf = _
    rw [computeLogicFlags_D32_zf]
    have hrax5 : rb5.readReg32 .rax = BitVec.ofNat 32 st.initDone := by
      change (rb5.readReg64 .rax).truncate 32 = _
      dsimp only [rb5]; rw [readReg64_writeReg64_self, bv32_truncate_zeroExtend]
    rw [hrax5]
  have hwf6 : AllocMetaRegsWf rb0 rb6 := by
    have hreg : ∀ r, r ≠ .rax → r ≠ .rsp → rb6.readReg64 r = rb0.readReg64 r := by
      intro r h1 h2
      change rb6.regs.get r = _; rw [hregs6, regs_setRFlags]
      change rb5.readReg64 r = _
      dsimp only [rb5, rb4, rb3, rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ h1.symm, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h2.symm,
          readReg64_writeReg64_of_ne _ h2.symm, readReg64_writeReg64_of_ne _ h2.symm]
    refine ⟨?_, ?_, ?_, ?_, ?_, hdf0⟩
    · change rb6.regs.get .rsp = _; rw [hregs6, regs_setRFlags]
      change rb5.readReg64 .rsp = _
      dsimp only [rb5, rb4]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
        readReg64_writeReg64_self]
    · rw [hreg .r13 (by decide) (by decide)]
    · rw [hreg .r14 (by decide) (by decide)]
    · rw [hreg .r15 (by decide) (by decide)]
    · rw [hdf6]; exact hdf4
  -- `0x10`: `je 0x5d` (2B: `74 4b`)
  have hc010 := allocMeta_noReloc (off := 0x10) (len := 2) (bs := [0x74#8, 0x4b#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc010 (step_jcc_rel (bs := [0x74#8, 0x4b#8]) (cc := .e) (disp := 0x4b#64) (rb := rb6)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hInitLe1 := (inv_extra_facts hInv).1
  by_cases hInit0 : st.initDone = 0
  · have hpc05d : (if evalCond .e rb6.rflags = true then
        base + 0x10#64 + BitVec.ofNat 64 [0x74#8, 0x4b#8].length + 0x4b#64
      else base + 0x10#64 + BitVec.ofNat 64 [0x74#8, 0x4b#8].length) = base + 0x5d#64 := by
      dsimp only [evalCond]; simp only [hzf6_eq, hInit0, beq_self_eq_true, ↓reduceIte]
      rw [show [0x74#8, 0x4b#8].length = 2 from rfl, BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc05d]
    have hInitF := Pure.initSecret_fields hInv hInit0
    have ⟨hfo, hPhys8, hSlots2⟩ : fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail := by
      rcases hBudgetAll with (hNe | hPos) | hOk
      · exact absurd hInitF.1 hNe
      · omega
      · exact hOk
    subst hfo
    have hInitCall := allocMeta_init_5d (retAddr := retAddr)
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh (hMetaVma rfl hInitF.1 hInitF.2.1 hInv hCap0) hSpecs hRandUnique hreal
      hcap128 hcap264 hspAlign0 hPhys8 hSlots2 hInv hVa hCap0 hAvLim0 hBrkLim0 hInit0 hwf6
    refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) hInitCall
    unfold AllocMetaSavedFrame UnlockedHeapInv AllocCtx
    dsimp only [ctxAddr, rsp0]; sep_perm
  · have hInit1 : st.initDone = 1 := by omega
    have hpc012 : (if evalCond .e rb6.rflags = true then
        base + 0x10#64 + BitVec.ofNat 64 [0x74#8, 0x4b#8].length + 0x4b#64
      else base + 0x10#64 + BitVec.ofNat 64 [0x74#8, 0x4b#8].length) = base + 0x12#64 := by
      dsimp only [evalCond]; simp only [hzf6_eq, hInit1]
      rw [show (BitVec.ofNat 32 1 == 0#32) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show [0x74#8, 0x4b#8].length = 2 from rfl, BitVec.add_assoc]; rfl
    rw [hpc012]
    have hDispCall := allocMeta_dispatch_12 (fastOnly := fastOnly) (retAddr := retAddr) hPl hLh
      (fun hfo hring havc0 => hMetaVma hfo hring havc0 hInv hCap0) hSpecs hreal
      hcap128 hcap264 hspAlign0 hBudgetAll hInv hVa hCap0 hAvLim0 hBrkLim0 hInit1 hwf6
    refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) hDispCall
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    unfold AllocMetaSavedFrame UnlockedHeapInv AllocCtx
    dsimp only [ctxAddr, rsp0]; sep_perm

/-- Granularity-general open-step x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s
    `__malloc_alloc_meta` (`malloc_alloc_metaAtom`) with materialized `m + 32` `flags` ownership,
    exact `AllocMetaStepOutcome`, and `metaShiftGuardAt vg st 0`. -/
public theorem alloc_meta_open_step_flags_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaOpenStepFlagsFnSpec vg fastOnly pl physAvail slotsAvail st 128) := by
  intro cfg
  unfold FnSpecAt
  intro rb0 retAddr cap hspAlign0 hdf0 hcap128
  dsimp only [allocMetaOpenStepFlagsFnSpec, x86V4Arch, x86V4ArchWith] at hcap128 ⊢
  rw [tlsRes_none]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜(st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
          (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧
            metaShiftGuardAt vg st 0)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPre => ?_
  have hBudgetAll : (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
      (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail) := by
    rcases hPre with hFast | ⟨hfo, hP, hS, _⟩
    · exact Or.inl hFast
    · exact Or.inr ⟨hfo, hP, hS⟩
  have hMetaVma : fastOnly = false → st.freeMetaRing = [] → st.availMetaCount = 0 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
        X86_MAX_HEAP_PHYS_INIT →
      st.availMetaAreas = 0 →
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes := by
    intro _ hring havc0 hInv hCap0 hav0
    have hGuard : metaShiftGuardAt vg st 0 := by
      rcases hPre with (hNe | hPos) | ⟨_, _, _, hG⟩
      · exact absurd hring hNe
      · omega
      · exact hG
    exact metaShiftGuardAt_implies_metaVma hInv hCap0 hGuard hav0
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (allocMeta_core_reaches (fastOnly := fastOnly) (retAddr := retAddr)
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hMetaVma hSpecs hRandUnique hspAlign0 hdf0 hcap128 hBudgetAll)
  unfold AllocMetaCoreReturnPost
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_))))
  cases readCallConvRets sysv6Cc rbOut with
  | nil => exact X86.Entails.rfl
  | cons r0 rs =>
    cases rs with
    | nil =>
      cases r0 with
      | int w m =>
        cases w with
        | w64 =>
          refine X86.sepExists_mono fun st' => X86.sepExists_mono fun physRem =>
            X86.sepExists_mono fun slotsRem => ?_
          refine X86.pure_sepConj_elim_left fun ⟨hP, hVa, hCap, hStep, _⟩ =>
            X86.pure_sepConj_intro_left ⟨hP, hVa, hCap, hStep⟩ X86.Entails.rfl
        | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
    | cons _ _ => simp only; exact X86.Entails.rfl

/-- Granularity-general open-step x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s
    `__malloc_alloc_meta` (`malloc_alloc_metaAtom`), matching `HeapP.Mmap63OpenStepAt` and
    ARM64's `allocMetaSpecAt` with exact `AllocMetaStepOutcome` conservation and
    `metaShiftGuardAt vg st 0`. -/
public theorem alloc_meta_open_step_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaOpenStepFnSpec vg fastOnly pl physAvail slotsAvail st 128) := by
  intro cfg rb0 retAddr cap hspAlign0 hdf0 hcap128
  have hFl := alloc_meta_open_step_flags_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (vg := vg) (fastOnly := fastOnly) (pl := pl) (ctxCallee := ctxCallee)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (st := st)
    hPl hLh hSpecs hRandUnique rb0 retAddr cap hspAlign0 hdf0 hcap128
  refine X86.Reaches.bupd_post (X86.Reaches.conseq X86.Entails.rfl (fun pc' => ?_) hFl)
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
  refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rbOut))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_))))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.bupd_frame_l _ _))))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _))))
  dsimp only [allocMetaOpenStepFnSpec, allocMetaOpenStepFlagsFnSpec]
  cases readCallConvRets sysv6Cc rbOut with
  | nil => exact X86.bupd_intro _
  | cons r0 rs =>
    cases rs with
    | nil =>
      cases r0 with
      | int w m =>
        cases w with
        | w64 =>
          refine X86.sepExists_elim fun st' => X86.sepExists_elim fun physRem =>
            X86.sepExists_elim fun slotsRem => ?_
          refine X86.pure_sepConj_elim_left fun hPure => ?_
          have hUninit24 :
              (X86.ptsToUninit (m + 16#64) 16 ∗ (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags)) ⊢
              |==> X86.ptsToUninit (m + 16#64) 24 := by
            have hToUn : (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
                |==> X86.ptsToUninit (m + 32#64) 8 :=
              X86.sepExists_elim fun v =>
                X86.Entails.trans (X86.ptsTo_to_uninit (m + 32#64) (AsmCore.leBytes64 v))
                  (by simp [AsmCore.leBytes64]; exact X86.Entails.rfl)
            refine X86.Entails.trans (X86.sepConj_mono_right _ hToUn) ?_
            refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
            have hAdd := X86.ptsToUninit_add (addr := m + 16#64) (n := 16) (m := 8) (by decide)
            have ha : (m + 16#64) + BitVec.ofNat 64 16 = m + 32#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha] at hAdd; rw [← hAdd]; exact X86.Entails.rfl
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((X86.ptsToUninit (m + 16#64) 16 ∗
                  (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags)) ∗ _)) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ hUninit24) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
          exact X86.pure_sepConj_intro_left hPure (by sep_perm)
        | _ => exact X86.bupd_intro _
      | _ => exact X86.bupd_intro _
    | cons _ _ => simp only; exact X86.bupd_intro _

/-- Granularity-general exact-budget x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s
    `__malloc_alloc_meta` (`malloc_alloc_metaAtom`), parameterized by a `st.metaAllocShift` VMA-size
    guard `hMetaVma` instead of `2 ^ 36 ≤ vg.maxVmaBytes` (enabling `.mib512`/`.mib256`/`.mib64`). -/
public theorem malloc_alloc_meta_exact_open_fnSpecAt_vg {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
        X86_MAX_HEAP_PHYS_INIT →
      st.availMetaAreas = 0 →
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaExactFnSpec vg pl physAvail slotsAvail st 128) := by
  intro cfg
  unfold FnSpecAt
  intro rb0 retAddr cap hspAlign0 hdf0 hcap128
  dsimp only [allocMetaExactFnSpec, x86V4Arch, x86V4ArchWith] at hcap128 ⊢
  rw [tlsRes_none]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜(st.initDone = 1 ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount)) ∨
          (16384 ≤ physAvail ∧ 10 ≤ slotsAvail)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hPre => ?_
  have hBudgetAll : (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
      (false = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail) := by
    rcases hPre with ⟨_, hFast⟩ | ⟨hP, hS⟩
    · exact Or.inl hFast
    · exact Or.inr ⟨rfl, by omega, by omega⟩
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (allocMeta_core_reaches (fastOnly := false) (retAddr := retAddr)
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh (fun _ _ _ => hMetaVma) hSpecs hRandUnique hspAlign0 hdf0 hcap128 hBudgetAll)
  unfold AllocMetaCoreReturnPost
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_))))
  cases readCallConvRets sysv6Cc rbOut with
  | nil => exact X86.Entails.rfl
  | cons r0 rs =>
    cases rs with
    | nil =>
      cases r0 with
      | int w m =>
        cases w with
        | w64 =>
          refine X86.sepExists_mono fun st' => X86.sepExists_mono fun physRem =>
            X86.sepExists_mono fun slotsRem => ?_
          refine X86.pure_sepConj_elim_left fun ⟨hP, hVa, _, hStep, hAvCnt⟩ => ?_
          have hGrpEq : st'.groups = st.groups := hP.2.2.1
          have hPhysCons :
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
              4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail := by
            rw [hGrpEq]
            rcases hStep with ⟨_, hma, _, hpEq, _⟩ | ⟨_, hma, _, _, _, _, _, _, _, _, hpSum⟩ <;> omega
          have hBud :
              (physRem = physAvail ∧ slotsRem = slotsAvail ∧ st.availMetaCount - 1 ≤ st'.availMetaCount) ∨
              (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
                physAvail - 16384 ≤ physRem ∧ slotsAvail - 10 ≤ slotsRem ∧ st'.availMetaCount = 100) := by
            rcases hStep with ⟨_, _, _, hpEq, hsEq⟩ | ⟨_, _, _, hav', hpLo, _, hsLo, _, hr0, hav0, _⟩
            · exact Or.inl ⟨hpEq, hsEq, hAvCnt⟩
            · exact Or.inr ⟨hr0, hav0,
                Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hpLo,
                Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hsLo, hav'⟩
          exact X86.pure_sepConj_intro_left ⟨hP, hVa, hPhysCons, hBud⟩ X86.Entails.rfl
        | _ => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
    | cons _ _ => simp only; exact X86.Entails.rfl

/-- Exact-budget x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s `__malloc_alloc_meta`
    (`malloc_alloc_metaAtom`), tracking zero-cost fast paths (`0` phys, `0` VA slots) separately
    from slow-path `meta_area` allocation (`≤ 16384` phys, `≤ 10` VA slots, `st'.availMetaCount = 100`). -/
public theorem malloc_alloc_meta_exact_open_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl) (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaExactFnSpec vg pl physAvail slotsAvail st 128) :=
  malloc_alloc_meta_exact_open_fnSpecAt_vg hPl hLh
    (fun hInv hCap0 hav0 => by
      have hmprot_lt : Pure.mprotectMetaCount st.metaAreas < 33554382 := by
        have hle := Pure.mprotectMetaCount_le_length st.metaAreas
        unfold X86_MAX_HEAP_PHYS_INIT at hCap0
        omega
      have hsh23 : st.metaAllocShift ≤ 23 := Pure.metaAllocShift_le_23_of_avail0 hInv hav0 hmprot_lt
      have hpow : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
      have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
      have h36 : (2 : Nat) ^ 36 = 68719476736 := by decide
      omega)
    hSpecs hRandUnique

/-- Granularity-general closed x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s
    `__malloc_alloc_meta` (`malloc_alloc_metaAtom`) parameterized by `hMetaVma`. -/
public theorem malloc_alloc_meta_open_fnSpecAt_vg {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
        X86_MAX_HEAP_PHYS_INIT →
      st.availMetaAreas = 0 →
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaOpenFnSpec vg pl physAvail slotsAvail st 128) := by
  intro cfg rb0 retAddr cap hspAlign0 hdf0 hcap128
  have hEx := malloc_alloc_meta_exact_open_fnSpecAt_vg (onExit := onExit) (oom := oom) (onFault := onFault)
    (vg := vg) (pl := pl) (ctxCallee := ctxCallee)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (st := st)
    hPl hLh hMetaVma hSpecs hRandUnique rb0 retAddr cap hspAlign0 hdf0 hcap128
  refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hEx)
  · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    dsimp only [allocMetaOpenFnSpec, allocMetaExactFnSpec]
    refine X86.sepConj_mono_left _ (X86.pure_elim fun h => X86.pure_intro (Or.inr h))
  · refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut => ?_)
    refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rbOut))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_))))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.bupd_frame_l _ _))))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _))))
    dsimp only [allocMetaOpenFnSpec, allocMetaExactFnSpec]
    cases readCallConvRets sysv6Cc rbOut with
    | nil => exact X86.bupd_intro _
    | cons r0 rs =>
      cases rs with
      | nil =>
        cases r0 with
        | int w m =>
          cases w with
          | w64 =>
            refine X86.sepExists_elim fun st' => X86.sepExists_elim fun physRem =>
              X86.sepExists_elim fun slotsRem => ?_
            refine X86.pure_sepConj_elim_left fun ⟨hP, hVa, hCons, hStep⟩ => ?_
            have hPhLe : physAvail - 16384 ≤ physRem := by rcases hStep with ⟨rfl, _, _⟩ | ⟨_, _, h, _, _⟩ <;> omega
            have hSlLe : slotsAvail - 10 ≤ slotsRem := by rcases hStep with ⟨_, rfl, _⟩ | ⟨_, _, _, h, _⟩ <;> omega
            have hUninit24 :
                (X86.ptsToUninit (m + 16#64) 16 ∗ (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags)) ⊢
                |==> X86.ptsToUninit (m + 16#64) 24 := by
              have hToUn : (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ⊢
                  |==> X86.ptsToUninit (m + 32#64) 8 :=
                X86.sepExists_elim fun v =>
                  X86.Entails.trans (X86.ptsTo_to_uninit (m + 32#64) (AsmCore.leBytes64 v))
                    (by simp [AsmCore.leBytes64]; exact X86.Entails.rfl)
              refine X86.Entails.trans (X86.sepConj_mono_right _ hToUn) ?_
              refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
              have hAdd := X86.ptsToUninit_add (addr := m + 16#64) (n := 16) (m := 8) (by decide)
              have ha : (m + 16#64) + BitVec.ofNat 64 16 = m + 32#64 := by rw [BitVec.add_assoc]; rfl
              rw [ha] at hAdd; rw [← hAdd]; exact X86.Entails.rfl
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ((X86.ptsToUninit (m + 16#64) 16 ∗
                    (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags)) ∗ _)) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _ hUninit24) ?_
            refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
            refine X86.pure_sepConj_intro_left ⟨hP, hVa, by omega⟩ ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (X86.ptsToU64 m .full 0#64 ∗ X86.ptsToU64 (m + 8#64) .full 0#64 ∗
                   X86.ptsToUninit (m + 16#64) 24 ∗
                   UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                   AllocatorExtraInv physRem st')) ?_
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono ?_ (allocatorExtraInv_mono hPhLe))))
            unfold UnlockedHeapInv
            exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (slabPool_mono hPhLe hSlLe)))))))
          | _ => exact X86.bupd_intro _
        | _ => exact X86.bupd_intro _
      | cons _ _ => simp only; exact X86.bupd_intro _

/-- Closed x86-64 machine-code `FnSpecAt` contract for musl `mallocng`'s `__malloc_alloc_meta`
    (`malloc_alloc_metaAtom`), parameterized over abstract `LinkPlacement`, `VaGranularity`,
    `AllocMetaCalleeSpecs` (`memcpy`, `mmap`, `mprotect`), and persistent `__libc` `auxv` context. -/
public theorem malloc_alloc_meta_open_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl) (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    FnSpecAt cfg (pl.atomAddr malloc_alloc_metaAtomId)
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ ctxCallee ∗
       MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte)
      (allocMetaOpenFnSpec vg pl physAvail slotsAvail st 128) :=
  malloc_alloc_meta_open_fnSpecAt_vg hPl hLh
    (fun hInv hCap0 hav0 => by
      have hmprot_lt : Pure.mprotectMetaCount st.metaAreas < 33554382 := by
        have hle := Pure.mprotectMetaCount_le_length st.metaAreas
        unfold X86_MAX_HEAP_PHYS_INIT at hCap0
        omega
      have hsh23 : st.metaAllocShift ≤ 23 := Pure.metaAllocShift_le_23_of_avail0 hInv hav0 hmprot_lt
      have hpow : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
      have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
      have h36 : (2 : Nat) ^ 36 = 68719476736 := by decide
      omega)
    hSpecs hRandUnique

end VerifiedLibraries.MallocngX86.AllocMeta
