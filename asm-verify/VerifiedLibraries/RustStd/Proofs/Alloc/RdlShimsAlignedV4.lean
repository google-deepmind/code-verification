/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocBase
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Alloc.RdlShimsAlignedV4
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V4 L1/L2 Slow-Path Lowering Certificates for Aligned `RdlShims` (`RdlShimsAlignedV4`)

Exposes Cert 1 (`checkArm64Atom`) + Cert 2 (`checkRaise`) lowering soundness theorems for the
over-aligned slow paths of:
1. `_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc` (`rdlAllocSlow_lower_l2`: `posix_memalign`),
2. `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` (`rdlReallocSlow_lower_l2`: `posix_memalign` +
   `memcpy` + `free`),
exposing `FrameChunksAbLayout` so callers know the stack out-pointer slot `ab 0` is non-null,
8-byte-aligned, and within `USER_VA_LIMIT`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.AllocV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem rdlAlloc_reloc_cases {r : RelocSite}
    (hr : r ∈ rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.relocs) :
    r = { offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 } ∨
    r = { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x18, kind := .jump26, target := .sym "malloc" false, addend := 0 },
      { offset := 0x3c, kind := .call26, target := .sym "posix_memalign" false, addend := 0 }] := hr
  simpa using this

private theorem rdlRealloc_reloc_cases {r : RelocSite}
    (hr : r ∈ rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.relocs) :
    r = { offset := 0x40, kind := .jump26, target := .sym "realloc" false, addend := 0 } ∨
    r = { offset := 0x60, kind := .call26, target := .sym "posix_memalign" false, addend := 0 } ∨
    r = { offset := 0x88, kind := .call26, target := .sym "memcpy" false, addend := 0 } ∨
    r = { offset := 0x90, kind := .call26, target := .sym "free" false, addend := 0 } := by
  have : r ∈ [
      { offset := 0x40, kind := .jump26, target := .sym "realloc" false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym "posix_memalign" false, addend := 0 },
      { offset := 0x88, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x90, kind := .call26, target := .sym "free" false, addend := 0 }] := hr
  simpa using this

@[expose] def rdlAllocSlow_chunks : List FrameChunk :=
  [.pad 8, .localAlloca 0 8, .saved, .saved]

@[expose] def rdlReallocSlow_chunks : List FrameChunk :=
  [.pad 8, .localAlloca 0 8, .saved, .saved, .saved, .saved, .saved, .saved]

/-- Lowering soundness for `__rdl_alloc` on the slow `posix_memalign` path, exposing
    `FrameChunksAbLayout` for the 8-byte stack out-pointer slot `ab 0`. -/
theorem rdlAllocSlow_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (pmStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hVenPm : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none)
    (hPm : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "posix_memalign")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 pmStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx envCtx
      cc2_1 (32 + pmStackNeed) .sysv
      (FrameChunksAbLayout 32 rdlAllocSlow_chunks) rdlAllocSlow_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded atom rdlAllocSlow_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases rdlAlloc_reloc_cases hr with rfl | rfl
    · exfalso; simp [isLiveAtomOffset, rdlAllocSlow_hints] at hlive
    · exact hVenPm
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    rustStdCallConvTable cc2_1 rdlAllocSlow_hints rdlAllocSlow_l1 envCtx
    pmStackNeed (fun _ => pmStackNeed) rfl (fun _ hl => hl) (by decide)
    hCode hVen' rdlAllocSlow_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlAllocSlow_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 3 1 pmStackNeed .sysv := by
        simpa [callConvToCallSig?_cc3_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hPm spec hcall)
    (hTailTop := Or.inr (Or.inr (fun d hd _ hle => by
      simp only [rdlAllocSlow_hints, List.mem_singleton] at hd
      subst hd; exact absurd hle (by decide))))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocSlow_l2 rdlAllocSlow_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlAllocSlow_l1 rdlAllocSlow_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlAllocSlow_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := rdlAllocSlow_l2)
    (fnLo := rdlAllocSlow_l1) rfl (affine_elim ctx) hRef hL1
  simpa [rdlAllocSlow_hints, rdlAllocSlow_chunks] using hL2

/-- Lowering soundness for `__rdl_realloc` on the slow `posix_memalign` + `memcpy` + `free` path,
    exposing `FrameChunksAbLayout` for the 8-byte stack out-pointer slot `ab 0`. -/
theorem rdlReallocSlow_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (pmStackNeed memcpyStackNeed freeStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hVenPm : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hVenMemcpy : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none)
    (hVenFree : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hPm : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "posix_memalign")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 pmStackNeed .sysv) spec))
    (hMemcpy : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 memcpyStackNeed .sysv) spec))
    (hFree : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "free")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 freeStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx envCtx
      cc4_1 (64 + Nat.max pmStackNeed (Nat.max memcpyStackNeed freeStackNeed)) .sysv
      (FrameChunksAbLayout 64 rdlReallocSlow_chunks) rdlReallocSlow_l2 := by
  let atom := rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded atom rdlReallocSlow_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr _ hlive
    rcases rdlRealloc_reloc_cases hr with rfl | rfl | rfl | rfl
    · exfalso; simp [isLiveAtomOffset, rdlReallocSlow_hints] at hlive
    · exact hVenPm
    · exact hVenMemcpy
    · exact hVenFree
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then pmStackNeed else if d.sym == 1 then memcpyStackNeed else freeStackNeed
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    rustStdCallConvTable cc4_1 rdlReallocSlow_hints rdlReallocSlow_l1 envCtx
    (Nat.max pmStackNeed (Nat.max memcpyStackNeed freeStackNeed)) calleeStack rfl
    (fun _ hl => hl) (by decide) hCode hVen' rdlReallocSlow_cert1
    (fun d hd => by
      simp only [rdlReallocSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [rdlReallocSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 pmStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hPm spec hcall
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 memcpyStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hcall
      · have hccEq : calleeCc = cc1_0 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 1 0 freeStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc1_0] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFree spec hcall)
    (hTailTop := Or.inr (Or.inr (fun d hd _ hle => by
      simp only [rdlReallocSlow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact absurd hle (by decide))))
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlReallocSlow_l2 rdlReallocSlow_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      rdlReallocSlow_l1 rdlReallocSlow_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) rdlReallocSlow_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := rdlReallocSlow_l2)
    (fnLo := rdlReallocSlow_l1) rfl (affine_elim ctx) hRef hL1
  simpa [rdlReallocSlow_hints, rdlReallocSlow_chunks] using hL2

/-! ## Shared Alignment, Budget, & `memcpy` Prefix Helpers -/

open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

theorem pow2_dvd_of_le {a b : Nat} (ha : IsPow2Align a) (hb : IsPow2Align b) (hle : a ≤ b) :
    a ∣ b := by
  obtain ⟨k, _, rfl⟩ := IsPow2Align.exists_exp_le16 ha
  obtain ⟨m, _, rfl⟩ := IsPow2Align.exists_exp_le16 hb
  have hkm : k ≤ m := Classical.byContradiction fun hgt => by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m < k); omega
  exact Nat.pow_dvd_pow 2 hkm

theorem mod_eq_zero_of_pow2_le {x a b : Nat} (ha : IsPow2Align a) (hb : IsPow2Align b)
    (hle : a ≤ b) (hmod : x % b = 0) : x % a = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (pow2_dvd_of_le ha hb hle) (Nat.dvd_of_mod_eq_zero hmod))

theorem isPow2Align_max8 {a : Nat} (ha : IsPow2Align a) : IsPow2Align (Nat.max a 8) := by
  by_cases h : a ≤ 8
  · rw [show Nat.max a 8 = 8 by unfold Nat.max; omega]
    exact IsPow2Align.of_pow2 (k := 3) (by decide)
  · rw [show Nat.max a 8 = a by unfold Nat.max; omega]; exact ha

theorem alignedAllocEffReq_max8 (a req : Nat) :
    alignedAllocEffReq (Nat.max a 8) req = alignedAllocEffReq a req := by
  unfold alignedAllocEffReq Nat.max; omega

theorem max8_eq_ite_ult (aBv : BitVec 64) :
    (if (8#64 : BitVec 64).ult aBv then aBv else 8#64).toNat = Nat.max aBv.toNat 8 := by
  by_cases h : (8#64 : BitVec 64).ult aBv = true
  · simp only [h, ↓reduceIte]; rw [BitVec.ult] at h; simp only [BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, decide_eq_true_eq] at h; unfold Nat.max; omega
  · simp only [Bool.not_eq_true] at h; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ult] at h; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      decide_eq_false_iff_not] at h; unfold Nat.max; simp; omega

theorem effReq_le_min_of_slow {align req maxReq : Nat}
    (hle16 : align ≤ 16 → req ≤ maxReq)
    (hgt16 : 16 < align → alignedAllocEffReq align req ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1))
    (hslow : ¬ (align ≤ 16 ∧ align ≤ req)) :
    alignedAllocEffReq align req ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1) := by
  by_cases h16 : align ≤ 16
  · rw [alignedAllocEffReq_of_le16 h16]
    have hmmap : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
    exact Nat.le_min.mpr ⟨hle16 h16, by omega⟩
  · exact hgt16 (by omega)

theorem vecBuf_va_bound {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq : Nat}
    (h1 : 1 ≤ oldReq) (hle : bs.length ≤ oldReq) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ⊢
      ⌜ptr.toNat + oldReq ≤ USER_VA_LIMIT⌝ := by
  by_cases hbs : bs = []
  · subst hbs; simp only [List.length_nil, Nat.sub_zero, show ptr + BitVec.ofNat 64 0 = ptr by simp]
    exact Entails.trans (sepConj_elim_right _ _) (ptsToUninit_va_bound (by omega))
  · by_cases heq : bs.length = oldReq
    · rw [← heq]; exact Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hbs)
    · refine Entails.trans (sepConj_mono
        (assert_pure_left (ptsTo_va_bound (addr := ptr) (dq := .full) hbs))
        (assert_pure_left (ptsToUninit_va_bound
          (addr := ptr + BitVec.ofNat 64 bs.length) (len := oldReq - bs.length) (by omega)))) ?_
      refine Entails.trans (Entails.of_eq (by sep_perm :
        ((⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo ptr .full bs) ∗
          (⌜(ptr + BitVec.ofNat 64 bs.length).toNat + (oldReq - bs.length) ≤ USER_VA_LIMIT⌝ ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length))) =
        (⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗
          ⌜(ptr + BitVec.ofNat 64 bs.length).toNat + (oldReq - bs.length) ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length))))) ?_
      refine pure_sepConj_elim_left fun hva1 => pure_sepConj_elim_left fun hva2 => ?_
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hadd : (ptr + BitVec.ofNat 64 bs.length).toNat = ptr.toNat + bs.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hadd] at hva2
      exact Entails.trans (affine_elim _) (pure_intro (by omega))

theorem memcpyVecPrefix_of_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (bs : List (BitVec 8)) (copyLen : Nat) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyVecPrefixSpec bs copyLen) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [memcpyVecPrefixSpec]
  refine Reaches.assert_pure
    (φ := bs.length ≤ copyLen ∧ rb0.x2.toNat = copyLen ∧
      rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64)
    (by sep_frame) fun ⟨hlen, hx2, hd_bnd, hs_bnd⟩ => ?_
  refine Reaches.mono_pre (by sep_frame :
    _ ⊢ ptsToUninit (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit rb0.x0 copyLen ∗ ptsTo rb0.x1 .full bs)) ?_
  refine AtomSep.Reaches.materialize_uninit
    (rb0.x1 + BitVec.ofNat 64 bs.length) (copyLen - bs.length) fun tailBs htail => ?_
  have hap_len : bs.length + tailBs.length ≤ 2 ^ 64 := by omega
  have hcall := hmemcpy (bs ++ tailBs) rb0 0 hsp0 (Nat.le_refl 0)
  refine Reaches.bupd_post (Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall))
  · dsimp only [memcpyUninitSpec]
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' =>
      Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ ?_) (bupd_frame_l _ _))) (bupd_frame_l _ _)))
        (bupd_frame_l _ _)) (bupd_sepExists _))) (bupd_frame_l _ _)
    rw [ptsTo_append hap_len, ptsTo_append hap_len]
    have hu (a : BitVec 64) : ptsTo (a + BitVec.ofNat 64 bs.length) .full tailBs ⊢
        |==> ptsToUninit (a + BitVec.ofNat 64 bs.length) (copyLen - bs.length) := by
      rw [← htail]; exact ptsTo_uninit_of_full _ tailBs
    have hboth := Entails.trans (sepConj_mono (hu rb0.x0) (hu rb0.x1)) (bupd_sepConj _ _)
    refine Entails.trans (Entails.of_eq (by sep_perm :
      ((ptsTo rb0.x0 .full bs ∗ ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
        (ptsTo rb0.x1 .full bs ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
        ⌜rb'.x0 = rb0.x0⌝) =
      ((ptsTo (rb0.x0 + BitVec.ofNat 64 bs.length) .full tailBs ∗
          ptsTo (rb0.x1 + BitVec.ofNat 64 bs.length) .full tailBs) ∗
        (⌜rb'.x0 = rb0.x0⌝ ∗ ptsTo rb0.x0 .full bs ∗ ptsTo rb0.x1 .full bs)))) ?_
    exact Entails.trans (sepConj_mono_left _ hboth)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  · dsimp only [memcpyUninitSpec]; rw [ptsTo_append hap_len, hx2]
    have hp : (bs ++ tailBs).length = copyLen ∧
        rb0.x0.toNat + copyLen ≤ 2 ^ 64 ∧ rb0.x1.toNat + copyLen ≤ 2 ^ 64 :=
      ⟨by simp [List.length_append, htail, hlen], hd_bnd, hs_bnd⟩
    sep_frame

theorem vecBuf_to_uninit {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq : Nat}
    (hbs : bs.length ≤ oldReq) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ⊢
      |==> ptsToUninit ptr oldReq :=
  Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails rfl (by omega))))

theorem vecBuf_merge_tail {ptr : BitVec 64} {bsLen oldReq newReq : Nat}
    (hbs : bsLen ≤ oldReq) (hold : oldReq ≤ newReq) :
    (ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (oldReq - bsLen) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 oldReq) (newReq - oldReq)) ⊢
      ptsToUninit (ptr + BitVec.ofNat 64 bsLen) (newReq - bsLen) :=
  AtomSep.IPM.EnvsEntails.ptsToUninit_merge_entails
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega) (by omega)

theorem effReq_lt_mmap_of_gt16 {align req maxReq : Nat}
    (hgt16 : 16 < align → alignedAllocEffReq align req ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1))
    (h16 : ¬ align ≤ 16) :
    alignedAllocEffReq align req < Mallocng.Pure.MMAP_THRESHOLD ∧ req < Mallocng.Pure.MMAP_THRESHOLD := by
  have heff := Nat.le_trans (hgt16 (by omega)) (Nat.min_le_right _ _)
  have hge := alignedAllocEffReq_ge (align := align) (req := req)
  have hmmap : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
  omega

end VerifiedLibraries.RustStd.AllocV4
end
