/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc2
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d

/-!
# Zero-Warmup `PlainGuardPred` & `mkPlainGuardIface` (`Protocol.PoolAlloc4e3`)

Lightweight `sa ≤ 64` guard interface over `MallocngHeapPAt .gib2` without `POOL_WARMUP_PHYS`
(`8 MiB`) overhead, saving `8,388,608` B across `P002`, `P043`, `P035`, and `P028` when framing
`decode_varint_slice`, `decode_varint_slow`, and `bytes_merge_err_from_at_f8` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4e3

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec GName MachineRegs SepProp Entails emp Reaches
  sepExists_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right sepConj_elim_left false_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt LibcPostInitCtx)
open VerifiedLibraries.Mallocng (
  HeapStatePred Gib2IfacePred MallocngPlacement MallocngIface MallocngDepsIfaceAt
  MallocngCodeRodataCtx MallocngLibcAuxvCtx need_locks_zero_of_libcCtx
  mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt MallocngHeapCorePAt
  MallocngHeapPAt_eq_errno_sep MallocngHeapPAt_mono MallocngHeapCorePAt_mono
  FreeBlockOpenPost
  mallocNonOomSpec reallocNullNonOomSpec reallocGrowSpec
  free_p_sym_ok_at libc_free_p_sym_ok_at
  freeAtom libc_freeAtom nontrivial_freeAtom malloc_size_classesAtom
)
open VerifiedLibraries.Mallocng.Pure (
  MallocngState MallocngStateInv
  mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (gib2IfacePred_free mallocngHeapP_rebudget)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 (DeserPoolPred deserPoolPred_pe_se_floor)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (
  DeserPoolHeap deserPoolHeap_mono deserPoolPred_free_same
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq_with_pre)

@[expose] def PlainGuardPred (gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    HeapStatePred :=
  fun st pa pe sa se =>
    sa ≤ 64 ∧ paExit ≤ pe ∧ saExit ≤ se ∧ Gib2IfacePred st pa pe sa se ∧
    (sa = 64 →
      DeserPoolPred gid0 uCap wCap maxExtra
        (paExit + mallocPhysCost 72) (saExit + 64)
        remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)

theorem plainGuardPred_shiftMono (gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).ShiftMono := by
  unfold HeapStatePred.ShiftMono
  intro pa1 pa2 sa1 sa2 st pe se hpa hsa ⟨hsa64, h1, h2, hgib, hd⟩
  have hsm := PoolAlloc4b1.deserPoolPred_shiftMono gid0 uCap wCap maxExtra
    (paExit + mallocPhysCost 72) (saExit + 64)
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt
  unfold HeapStatePred.ShiftMono at hsm
  exact ⟨by omega, by omega, by omega, by unfold Gib2IfacePred at hgib ⊢; omega,
    fun h64 => hsm hpa hsa (hd (by omega))⟩

theorem plainGuardPred_free_step {gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt
      st2 (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  rcases hP with ⟨hsa, hpe, hse, hgib, hd⟩
  exact ⟨hsa, by omega, by omega, gib2IfacePred_free hgib hpost, fun h64 =>
    deserPoolPred_free_same hgPos hidx hinv (hd h64) hsl hpost⟩

theorem plainGuard_exit (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt pa sa : Nat) :
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl pa sa ⊢
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paExit + pa) (saExit + sa) :=
  mallocngHeapP_rebudget fun _ pe1 se1 _ ⟨_, hpe, hse, hgib, _⟩ =>
    ⟨pe1 - paExit, se1 - saExit, by omega, by omega, by unfold Gib2IfacePred at hgib ⊢; omega⟩

private theorem plain_to_plainGuard_lt {gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    (γ : GName) (pl : LinkPlacement) (pa sa : Nat) (hlt : sa < 64) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paExit + pa) (saExit + sa) ⊢
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl pa sa :=
  mallocngHeapP_rebudget fun _ pe1 se1 _ hgib =>
    ⟨paExit + pe1, saExit + se1, by omega, by omega, by omega, by omega, by omega,
      by unfold Gib2IfacePred at hgib ⊢; omega, fun h64 => absurd h64 (by omega)⟩

private theorem mallocSlotsCost_pos (req : Nat) : 1 ≤ mallocSlotsCost req := by
  unfold mallocSlotsCost; split <;> omega

private theorem reallocSlotsCost_pos (req : Nat) : 1 ≤ reallocSlotsCost req := by
  unfold reallocSlotsCost mallocSlotsCost; split <;> omega

private theorem plainGuard_conseq_aux {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {pl : LinkPlacement} {γ : GName} {gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt pa sa : Nat}
    {spec spec' : AbiSpec} {φ : MachineRegs → Prop}
    (hok : AbiCallOk onExit entry ctx spec) (hsn : spec.stackNeed ≤ spec'.stackNeed)
    (hφ : sa ≤ 64 → ∀ rb, spec'.pre rb ⊢ ⌜φ rb⌝)
    (hpre : sa ≤ 64 → ∀ rb, φ rb → spec'.pre rb ⊢ spec.pre rb)
    (hpost : sa ≤ 64 → ∀ rb rb', φ rb → spec.post rb rb' ⊢ spec'.post rb rb')
    (hheap : ∀ rb, spec'.pre rb ⊢ MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra
      paExit saExit remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl pa sa) :
    AbiCallOk onExit entry ctx spec' := by
  by_cases hsa64 : sa ≤ 64
  · exact abiCallOk_conseq_with_pre hok hsn (hφ hsa64) (hpre hsa64) (hpost hsa64)
  · apply AbiCallOk.of_exact_stack; intro rb _
    have hf : MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
        remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl pa sa ⊢ ⌜False⌝ := by
      unfold MallocngHeapPAt
      refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_
      exact pure_sepConj_elim_left fun ⟨_, _, h, _⟩ => False.elim (hsa64 h)
    exact Reaches.mono_pre
      (Entails.trans (AtomSep.sepConj_elim_right _ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _)
          (Entails.trans (AtomSep.sepConj_elim_right _ _)
            (Entails.trans (hheap rb) (Entails.trans hf (false_elim (⌜False⌝ ∗ emp)))))))
      (Reaches.pure_left False.elim)

section ConseqHelpers

variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {pl : LinkPlacement}
  {γ : GName} {gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt pa sa sn : Nat}

private abbrev pgHeap :=
  MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl

private theorem plainGuard_conseq_malloc (hsn : sn ≤ 4880)
    (hok : AbiCallOk onExit entry ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ)
        (paExit + pa) (saExit + sa) sn)) :
    AbiCallOk onExit entry ctx
      (mallocNonOomSpec (pgHeap (pl := pl) (γ := γ) (gid0 := gid0) (uCap := uCap) (wCap := wCap)
        (maxExtra := maxExtra) (paExit := paExit) (saExit := saExit) (remW := remW)
        (remCnt := remCnt) (remSlack := remSlack) (liveMmapPhys := liveMmapPhys)
        (remMmapPhys := remMmapPhys) (liveMmapCnt := liveMmapCnt) (remMmapCnt := remMmapCnt))
        (MallocngBlock γ) pa sa 4880) :=
  plainGuard_conseq_aux (sa := sa)
    (φ := fun rb => mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa)
    hok hsn
    (fun _ rb => Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim fun _ => pure_intro ⟨by omega, by omega⟩))
    (fun _ _ _ => pure_sepConj_elim_left fun ⟨h1, _, _⟩ =>
      pure_sepConj_intro_left ⟨h1, by omega, by omega⟩ (plainGuard_exit γ pl _ _ _ _ _ _ _ _ _ _ _ _ _ pa sa))
    (fun hsa64 rb _ ⟨hpc, hsc⟩ => by
      dsimp only [mallocNonOomSpec]
      have hpos := mallocSlotsCost_pos rb.x0.toNat
      rw [show (paExit + pa) - mallocPhysCost rb.x0.toNat = paExit + (pa - mallocPhysCost rb.x0.toNat) by omega,
          show (saExit + sa) - mallocSlotsCost rb.x0.toNat = saExit + (sa - mallocSlotsCost rb.x0.toNat) by omega]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (plain_to_plainGuard_lt γ pl _ _ (by omega)))))
    (fun _ => by dsimp only [mallocNonOomSpec]; sep_cancel)

private theorem plainGuard_conseq_rnull (hsn : sn ≤ 4960)
    (hok : AbiCallOk onExit entry ctx
      (reallocNullNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ)
        (paExit + pa) (saExit + sa) sn)) :
    AbiCallOk onExit entry ctx
      (reallocNullNonOomSpec (pgHeap (pl := pl) (γ := γ) (gid0 := gid0) (uCap := uCap) (wCap := wCap)
        (maxExtra := maxExtra) (paExit := paExit) (saExit := saExit) (remW := remW)
        (remCnt := remCnt) (remSlack := remSlack) (liveMmapPhys := liveMmapPhys)
        (remMmapPhys := remMmapPhys) (liveMmapCnt := liveMmapCnt) (remMmapCnt := remMmapCnt))
        (MallocngBlock γ) pa sa 4960) :=
  plainGuard_conseq_aux (sa := sa)
    (φ := fun rb => mallocPhysCost rb.x1.toNat ≤ pa ∧ mallocSlotsCost rb.x1.toNat ≤ sa)
    hok hsn
    (fun _ rb => Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim fun _ => pure_intro ⟨by omega, by omega⟩))
    (fun _ _ _ => pure_sepConj_elim_left fun ⟨h0, h1, _, _⟩ =>
      pure_sepConj_intro_left ⟨h0, h1, by omega, by omega⟩ (plainGuard_exit γ pl _ _ _ _ _ _ _ _ _ _ _ _ _ pa sa))
    (fun hsa64 rb _ ⟨hpc, hsc⟩ => by
      dsimp only [reallocNullNonOomSpec]
      have hpos := mallocSlotsCost_pos rb.x1.toNat
      rw [show (paExit + pa) - mallocPhysCost rb.x1.toNat = paExit + (pa - mallocPhysCost rb.x1.toNat) by omega,
          show (saExit + sa) - mallocSlotsCost rb.x1.toNat = saExit + (sa - mallocSlotsCost rb.x1.toNat) by omega]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (plain_to_plainGuard_lt γ pl _ _ (by omega)))))
    (fun _ => by dsimp only [reallocNullNonOomSpec]; sep_cancel)

private theorem plainGuard_conseq_realloc {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq : Nat}
    (hsn : sn ≤ 4960)
    (hok : AbiCallOk onExit entry ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ)
        ptr bs oldReq (paExit + pa) (saExit + sa) sn)) :
    AbiCallOk onExit entry ctx
      (reallocGrowSpec (pgHeap (pl := pl) (γ := γ) (gid0 := gid0) (uCap := uCap) (wCap := wCap)
        (maxExtra := maxExtra) (paExit := paExit) (saExit := saExit) (remW := remW)
        (remCnt := remCnt) (remSlack := remSlack) (liveMmapPhys := liveMmapPhys)
        (remMmapPhys := remMmapPhys) (liveMmapCnt := liveMmapCnt) (remMmapCnt := remMmapCnt))
        (MallocngBlock γ) ptr bs oldReq pa sa 4960) :=
  plainGuard_conseq_aux (sa := sa)
    (φ := fun rb => reallocPhysCost rb.x1.toNat ≤ pa ∧ reallocSlotsCost rb.x1.toNat ≤ sa)
    hok hsn
    (fun _ rb => Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim fun _ => pure_intro ⟨by omega, by omega⟩))
    (fun _ _ _ => pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, _, _⟩ =>
      pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, by omega, by omega⟩
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (plainGuard_exit γ pl _ _ _ _ _ _ _ _ _ _ _ _ _ pa sa)))))
    (fun hsa64 rb _ ⟨hpc, hsc⟩ => by
      dsimp only [reallocGrowSpec]
      have hpos := reallocSlotsCost_pos rb.x1.toNat
      rw [show (paExit + pa) - reallocPhysCost rb.x1.toNat + freePhysRefund oldReq =
              paExit + (pa - reallocPhysCost rb.x1.toNat + freePhysRefund oldReq) by omega,
          show (saExit + sa) - reallocSlotsCost rb.x1.toNat =
              saExit + (sa - reallocSlotsCost rb.x1.toNat) by omega]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (plain_to_plainGuard_lt γ pl _ _ (by omega))))))
    (fun _ => by dsimp only [reallocGrowSpec]; sep_cancel)

end ConseqHelpers

section PlainGuardIface

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
  (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
  (gid0 uCap wCap maxExtra paExit saExit
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat)

def mkPlainGuardIface : MallocngIface onExit pl :=
  let m := mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  let cCtx := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  have hwf : cCtx ⊢ CodeAtomLoaded freeAtom pl := by unfold cCtx MallocngCodeRodataCtx; sep_frame
  have hlf : cCtx ⊢ CodeAtomLoaded libc_freeAtom pl := by unfold cCtx MallocngCodeRodataCtx; sep_frame
  have hnf : cCtx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by unfold cCtx MallocngCodeRodataCtx; sep_frame
  have hsc : cCtx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by unfold cCtx MallocngCodeRodataCtx; sep_frame
  have hdc : cCtx ⊢ deps.Ctx := by unfold cCtx MallocngCodeRodataCtx; sep_frame
  have hnl : cCtx ⊢ AtomSep.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (show cCtx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      unfold cCtx MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx
  { Ctx := m.Ctx
    Heap := MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl
    HeapCore := MallocngHeapCorePAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl
    Block := MallocngBlock γ
    heap_eq_errno_sep := MallocngHeapPAt_eq_errno_sep .gib2 _ γ pl
    Heap_mono := MallocngHeapPAt_mono (plainGuardPred_shiftMono _ _ _ _ _ _ _ _ _ _ _ _ _)
    HeapCore_mono := MallocngHeapCorePAt_mono (plainGuardPred_shiftMono _ _ _ _ _ _ _ _ _ _ _ _ _)
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := fun pa sa => plainGuard_conseq_malloc
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_mallocStackNeed])
      (m.malloc_ok (paExit + pa) (saExit + sa))
    libc_malloc_impl_ok := fun pa sa => plainGuard_conseq_malloc
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_mallocStackNeed])
      (m.libc_malloc_impl_ok (paExit + pa) (saExit + sa))
    realloc_null_ok := fun pa sa => plainGuard_conseq_rnull
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed])
      (m.realloc_null_ok (paExit + pa) (saExit + sa))
    libc_realloc_null_ok := fun pa sa => plainGuard_conseq_rnull
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed])
      (m.libc_realloc_null_ok (paExit + pa) (saExit + sa))
    realloc_ok := fun ptr bs oldReq pa sa => plainGuard_conseq_realloc
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed])
      (m.realloc_ok ptr bs oldReq (paExit + pa) (saExit + sa))
    libc_realloc_ok := fun ptr bs oldReq pa sa => plainGuard_conseq_realloc
      (by dsimp only [m]; rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed])
      (m.libc_realloc_ok ptr bs oldReq (paExit + pa) (saExit + sa))
    free_ok := fun rf pa sa => free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl deps hwf hlf hnf
      hsc hnl hdc rf pa sa fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
        plainGuardPred_free_step hgPos hidx hinv hP hsl hpost
    libc_free_ok := fun rf pa sa => libc_free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl deps hlf
      hnf hsc hnl hdc rf pa sa fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
        plainGuardPred_free_step hgPos hidx hinv hP hsl hpost }

@[simp] theorem mkPlainGuardIface_ctx :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).Ctx =
    (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := by
  unfold mkPlainGuardIface; rfl

@[simp] theorem mkPlainGuardIface_heap :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).Heap =
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl := by
  unfold mkPlainGuardIface; rfl

@[simp] theorem mkPlainGuardIface_block :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).Block =
    MallocngBlock γ := by
  unfold mkPlainGuardIface; rfl

@[simp] theorem mkPlainGuardIface_mallocStackNeed :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).mallocStackNeed = 4880 := by
  unfold mkPlainGuardIface; rfl

@[simp] theorem mkPlainGuardIface_reallocStackNeed :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).reallocStackNeed = 4960 := by
  unfold mkPlainGuardIface; rfl

@[simp] theorem mkPlainGuardIface_freeStackNeed :
    (mkPlainGuardIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt).freeStackNeed = 1680 := by
  unfold mkPlainGuardIface; rfl

end PlainGuardIface

theorem deserPoolHeap_to_plainGuard (γ : GName) (pl : LinkPlacement)
    {gid0 uCap wCap maxExtra paExit saExit paDeser saDeser
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    (hpa : paExit + mallocPhysCost 72 ≤ paDeser) (hsa : saExit + 64 ≤ saDeser) :
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paDeser saDeser
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt 0 0 ⊢
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl
      (mallocPhysCost 72) 64 := by
  refine Entails.trans (deserPoolHeap_mono γ pl hpa hsa
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    (mallocngHeapP_rebudget fun st pe1 se1 _ hP => ?_)
  obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
  obtain ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, hp, hs⟩ := hP
  have hgib' : Gib2IfacePred st (mallocPhysCost 72) (pe1 - mallocPhysCost 72) 64 (se1 - 64) := by
    unfold Gib2IfacePred at hgib ⊢; omega
  exact ⟨pe1 - mallocPhysCost 72, se1 - 64, by omega, by omega, Nat.le_refl 64, by omega, by omega,
    hgib', fun _ => ⟨hgib', hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
      usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, by omega, by omega⟩⟩

theorem plainGuard_to_deserPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    MallocngHeapPAt .gib2 (PlainGuardPred gid0 uCap wCap maxExtra paExit saExit
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl
      (mallocPhysCost 72) 64 ⊢
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra (paExit + mallocPhysCost 72) (saExit + 64)
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt 0 0 := by
  refine mallocngHeapP_rebudget fun _ pe1 se1 _ ⟨_, _, _, _, hd⟩ =>
    ⟨mallocPhysCost 72 + pe1, 64 + se1, by omega, by omega, ?_⟩
  obtain ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, hp, hs⟩ := hd rfl
  exact ⟨by unfold Gib2IfacePred at hgib ⊢; omega, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0,
    m63Phys0, m63Cnt0, usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc,
    by omega, by omega⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc4e3
