/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

/-!
# Shared Byte-Relocation, Clone Cost/Packer Helpers, & `protoChainCloneSpec` (`Cli.HandshakeClone0`)

Provides `RelocAt`, exact `ProtoChainData` / `ProtoSessionData` clone allocation cost models,
cloned-part packers, and `protoChainCloneSpec` for `Cli.Handshake*` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeClone0

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec Dfrac MachineRegs CalleeSavedPreserved SepProp Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  sepExists_sepConj_right sepImp_intro sepImp_mp pure_true pure_sepConj_elim_left sepConj_assoc
  emp_sepConj sepConj_emp sepConj_elim_left sepConj_mono_left sepConj_mono_right bupd_frame_r
  false_elim
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn
  ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn
)

/-! ## 1. Shared Pure, Uninit, SIMD, & Byte-Relocation Helpers -/

theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp :=
  (congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ => h⟩)).trans pure_true

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) (hperm : P ⊢ ptsTo p .full bs ∗ R)
    (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs)) (bupd_frame_r _ R)))
    hk

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h; exact h.symm

theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [ofNat64_toNat h] at ht

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at ht
  omega

theorem reaches_strip_alloc_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {o : BitVec 64} {n : Nat} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜o ≠ 0#64 ∧ o.toNat % 16 = 0 ∧ o.toNat + n ≤ USER_VA_LIMIT ∧ o.toNat + n ≤ 2 ^ 64⌝ ∗ R)
    (hk : o ≠ 0#64 → o.toNat % 16 = 0 → o.toNat + n ≤ 2 ^ 64 → Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left fun ⟨h1, h2, _, h4⟩ => hk h1 h2 h4)

@[expose] def SimdCsEq (r0 r : MachineRegs) : Prop :=
  r.simd.v8.truncate 64 = r0.simd.v8.truncate 64 ∧ r.simd.v9.truncate 64 = r0.simd.v9.truncate 64 ∧
    r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧ r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
    r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧ r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
    r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧ r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

theorem simdCsEq_refl (r : MachineRegs) : SimdCsEq r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCsEq_upd {r0 r1 r2 : MachineRegs} (h1 : SimdCsEq r0 r1) (hs : r1.simd = r2.simd) :
    SimdCsEq r0 r2 := by dsimp only [SimdCsEq] at h1 ⊢; rwa [← hs]

theorem simdCsEq_v8_15 {r0 r1 r2 : MachineRegs} (h1 : SimdCsEq r0 r1)
    (h8 : r2.simd.v8 = r1.simd.v8 := by rfl) (h9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h1

theorem simdCsEq_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCsEq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2) (hs : r1.simd = r1'.simd := by rfl) : SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢; rw [hs] at h1
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨d8.trans e8, d9.trans e9, d10.trans e10, d11.trans e11,
    d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩

@[expose] def RelocAt (P : BitVec 64 → SepProp) (dq : Dfrac) (n : Nat) : Prop :=
  ∀ (src dst : BitVec 64), dst.toNat + n ≤ 2 ^ 64 →
    P src ⊢ ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo src dq bs ∗ (ptsTo dst dq bs -∗ P dst)

theorem reloc_ptsTo (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAt (fun p => ptsTo p dq bs) dq bs.length := by
  intro src dst _; dsimp only
  refine Entails.trans ?_ (sepExists_intro (fun raw => ⌜raw.length = bs.length⌝ ∗ ptsTo src dq raw ∗ (ptsTo dst dq raw -∗ ptsTo dst dq bs)) bs)
  rw [pure_eq_emp rfl, emp_sepConj]; conv_lhs => rw [← sepConj_emp (ptsTo src dq bs)]
  exact sepConj_mono_right _ (sepImp_intro (P := emp) (Q := ptsTo dst dq bs) (R := ptsTo dst dq bs) (by rw [emp_sepConj]; exact Entails.rfl))

theorem reloc_pure {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P dq n) :
    RelocAt (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) dq n := by
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun _ => Entails.trans (h src dst hdst) (sepExists_mono fun bs => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

theorem reloc_frame_r {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp)
    (h : RelocAt P dq n) : RelocAt (fun p => P p ∗ H) dq n := by
  intro src dst hdst; dsimp only
  refine Entails.trans (sepConj_mono_left H (h src dst hdst)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_mono fun bs => ?_
  have hp1 : ((⌜bs.length = n⌝ ∗ ptsTo src dq bs ∗ (ptsTo dst dq bs -∗ P dst)) ∗ H) =
      (⌜bs.length = n⌝ ∗ ptsTo src dq bs ∗ ((ptsTo dst dq bs -∗ P dst) ∗ H)) := by sep_perm
  rw [hp1]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : (((ptsTo dst dq bs -∗ P dst) ∗ H) ∗ ptsTo dst dq bs) =
      (((ptsTo dst dq bs -∗ P dst) ∗ ptsTo dst dq bs) ∗ H) := by sep_perm
  rw [hp2]; exact sepConj_mono_left H (sepImp_mp _ _)

theorem reloc_exists {dq : Dfrac} {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, RelocAt (F x) dq n) : RelocAt (fun p => ∃ₛ x, F x p) dq n := by
  intro src dst hdst; dsimp only
  refine sepExists_elim fun x => Entails.trans (h x src dst hdst) (sepExists_mono fun bs => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  exact Entails.trans (sepImp_mp _ _) (sepExists_intro (fun y => F y dst) x)

theorem reloc_pair {dq : Dfrac} {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : RelocAt P1 dq n1) (h2 : RelocAt P2 dq n2) :
    RelocAt (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) dq (n1 + n2) := by
  intro src dst hdst; dsimp only; have hdst1 : dst.toNat + n1 ≤ 2 ^ 64 := by omega
  have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans (sepConj_mono_left _ (h1 src dst hdst1))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1) (dst + BitVec.ofNat 64 n1) hdst2)) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  have hp0 : ((⌜bs1.length = n1⌝ ∗ ptsTo src dq bs1 ∗ (ptsTo dst dq bs1 -∗ P1 dst)) ∗
      (⌜bs2.length = n2⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) dq bs2 ∗ (ptsTo (dst + BitVec.ofNat 64 n1) dq bs2 -∗ P2 (dst + BitVec.ofNat 64 n1)))) =
      (⌜bs1.length = n1⌝ ∗ ⌜bs2.length = n2⌝ ∗ (ptsTo src dq bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) dq bs2) ∗
      ((ptsTo dst dq bs1 -∗ P1 dst) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) dq bs2 -∗ P2 (dst + BitVec.ofNat 64 n1)))) := by sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun hl1 => pure_sepConj_elim_left fun hl2 => ?_
  have hsum64 : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have happ_src := (ptsTo_append (addr := src) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum64).symm
  have happ_dst := ptsTo_append (addr := dst) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum64
  rw [hl1] at happ_src happ_dst
  refine Entails.trans ?_ (sepExists_intro (fun bs => ⌜bs.length = n1 + n2⌝ ∗ ptsTo src dq bs ∗ (ptsTo dst dq bs -∗ (P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)))) (bs1 ++ bs2))
  rw [pure_eq_emp (by simp [hl1, hl2]), emp_sepConj, happ_src]
  refine sepConj_mono_right _ (sepImp_intro ?_); rw [happ_dst]
  have hp1 : (((ptsTo dst dq bs1 -∗ P1 dst) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) dq bs2 -∗ P2 (dst + BitVec.ofNat 64 n1))) ∗
      (ptsTo dst dq bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) dq bs2)) =
      (((ptsTo dst dq bs1 -∗ P1 dst) ∗ ptsTo dst dq bs1) ∗
      ((ptsTo (dst + BitVec.ofNat 64 n1) dq bs2 -∗ P2 (dst + BitVec.ofNat 64 n1)) ∗ ptsTo (dst + BitVec.ofNat 64 n1) dq bs2)) := by sep_perm
  rw [hp1]; exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (sepConj_mono_right _ (sepImp_mp _ _))

theorem reloc_congr {dq : Dfrac} {n : Nat} {P Q : BitVec 64 → SepProp}
    (heq : ∀ p, P p = Q p) (h : RelocAt P dq n) : RelocAt Q dq n := by
  intro src dst hdst; rw [← heq src, ← heq dst]; exact h src dst hdst

theorem reloc_hdr24 (dq : Dfrac) (w0 w1 w2 : BitVec 64) :
    RelocAt (fun p => ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2) dq 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  refine reloc_congr (fun p => ?_)
    (reloc_pair (reloc_pair (reloc_ptsTo dq (leBytes64 w0)) (reloc_ptsTo dq (leBytes64 w1))) (reloc_ptsTo dq (leBytes64 w2)))
  rw [hl, hl]; exact sepConj_assoc _ _ _

theorem reloc_vecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAt (fun p => RustVecU8Own block p dq bs) dq 24 := by
  dsimp only [RustVecU8Own]; refine reloc_exists fun cap => reloc_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let H := if cap = 0 then emp else (ptsTo bufPtr dq bs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
  have h := reloc_frame_r H (reloc_hdr24 dq (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length)) src dst hdst; dsimp only at h
  have ha : (ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 bs.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hle, hc63, hne, hbnd⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by simp only [sepConj_assoc, H]; exact Entails.rfl)

theorem reloc_vecMk (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (mks : List ProtoMessageKeyData) :
    RelocAt (fun p => VecProtoMessageKeyOwn block p dq mks) dq 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine reloc_exists fun cap => reloc_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp else (ProtoMessageKeySliceOwn block bufPtr dq mks ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗ block bufPtr (104 * cap) else emp)
  have h := reloc_frame_r H (reloc_hdr24 dq (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 mks.length)) src dst hdst; dsimp only at h
  have ha : (ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 mks.length) ∗ H) =
      ((ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 mks.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by simp only [sepConj_assoc, H]; exact Entails.rfl)

theorem reloc_vecChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (chs : List ProtoChainData) :
    RelocAt (fun p => VecProtoChainOwn block p dq chs) dq 24 := by
  dsimp only [VecProtoChainOwn]; refine reloc_exists fun cap => reloc_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp else (ProtoChainSliceOwn block bufPtr dq chs ∗ if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ block bufPtr (104 * cap) else emp)
  have h := reloc_frame_r H (reloc_hdr24 dq (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 chs.length)) src dst hdst; dsimp only at h
  have ha : (ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 chs.length) ∗ H) =
      ((ptsToU64 src dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) dq bufPtr ∗ ptsToU64 (src + 16#64) dq (BitVec.ofNat 64 chs.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by simp only [sepConj_assoc, H]; exact Entails.rfl)

theorem reloc_niche (dq : Dfrac) (nTail : Nat) :
    RelocAt (fun p => ∃ₛ tail : List (BitVec 8), ⌜p.toNat + (8 + nTail) ≤ 2 ^ 64 ∧ tail.length = nTail⌝ ∗ ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) dq (8 + nTail) := by
  refine reloc_exists fun tail => ?_; intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_; subst hlen
  have h := reloc_pair (reloc_ptsTo dq (leBytes64 vecNoneNicheWord)) (reloc_ptsTo dq tail) src dst hdst; dsimp only at h
  refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, rfl⟩, emp_sepConj]; exact sepImp_mp _ _

theorem reloc_optChainKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoChainKeyData) : RelocAt (fun p => OptProtoChainKeyOwn block p dq opt) dq 32 := by
  cases opt with
  | none => exact reloc_niche dq 24
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine reloc_exists fun pad => ?_
    intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := reloc_pair (reloc_vecU8 block dq ck.key) (reloc_pair (reloc_ptsTo dq (leBytes32 ck.index)) (hpad ▸ reloc_ptsTo dq pad : RelocAt (fun q => ptsTo q dq pad) dq 4)) src dst hdst; dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad) =
        (RustVecU8Own block p dq ck.key ∗ ptsTo (p + 24#64) dq (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) dq pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]; refine Entails.trans h32 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj, heq dst]; exact sepImp_mp _ _

theorem reloc_protoChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ch : ProtoChainData) :
    RelocAt (fun p => ProtoChainOwn block p dq ch) dq 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := reloc_pure (reloc_pair (reloc_pair (reloc_pair (reloc_vecU8 block dq ch.senderRatchetKey) (reloc_vecU8 block dq ch.senderRatchetKeyPrivate)) (reloc_vecMk block dq ch.messageKeys)) (reloc_optChainKey block dq ch.chainKey))
  refine reloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

theorem reloc_optChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (opt : Option ProtoChainData) :
    RelocAt (fun p => OptProtoChainOwn block p dq opt) dq 104 := by
  cases opt with | none => exact reloc_niche dq 96 | some ch => exact reloc_protoChain block dq ch

theorem reloc_ppk_opt_id (dq : Dfrac) (optId : Option (BitVec 32)) :
    RelocAt (fun q => match optId with
      | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 q dq 0#32 ∗ ptsTo (q + 4#64) dq padId
      | some id => ptsToU32 q dq 1#32 ∗ ptsToU32 (q + 4#64) dq id) dq 8 := by
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  cases optId with
  | none =>
    refine reloc_exists fun padId => ?_
    intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun hpad => ?_
    have h8 := reloc_pair (reloc_ptsTo dq (leBytes32 0#32)) (hpad ▸ reloc_ptsTo dq padId : RelocAt (fun r => ptsTo r dq padId) dq 4) src dst hdst
    simp only [hl32] at h8
    refine Entails.trans h8 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp hpad, emp_sepConj]; exact sepImp_mp _ _
  | some id =>
    refine reloc_congr (fun _ => ?_) (reloc_pair (reloc_ptsTo dq (leBytes32 1#32)) (reloc_ptsTo dq (leBytes32 id)))
    simp only [hl32]; rfl

theorem reloc_ppk_tail (dq : Dfrac) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (hpadEnd : padEnd.length = 4) :
    RelocAt (fun q => (match ppk.preKeyId with
      | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 q dq 0#32 ∗ ptsTo (q + 4#64) dq padId
      | some id => ptsToU32 q dq 1#32 ∗ ptsToU32 (q + 4#64) dq id) ∗
      ptsToU64 (q + 8#64) dq ppk.timestamp ∗ ptsToU32 (q + 16#64) dq ppk.signedPreKeyId ∗ ptsTo (q + 20#64) dq padEnd) dq 24 := by
  have hl64 : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have htail16 := reloc_pair (reloc_ptsTo dq (leBytes64 ppk.timestamp)) (reloc_pair (reloc_ptsTo dq (leBytes32 ppk.signedPreKeyId)) (hpadEnd ▸ reloc_ptsTo dq padEnd : RelocAt (fun r => ptsTo r dq padEnd) dq 4))
  refine reloc_congr (fun q => ?_) (reloc_pair (reloc_ppk_opt_id dq ppk.preKeyId) htail16)
  simp only [hl64, hl32]
  rw [show (q + 8#64) + 8#64 = q + 16#64 by bv_omega, show (q + 16#64) + 4#64 = q + 20#64 by bv_omega]; rfl

theorem reloc_optPendingPreKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoPendingPreKeyData) : RelocAt (fun p => OptPendingPreKeyOwn block p dq opt) dq 48 := by
  cases opt with
  | none => exact reloc_niche dq 40
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn]; refine reloc_exists fun padEnd => ?_
    intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpadEnd⟩ => ?_
    have h48 := reloc_pair (reloc_vecU8 block dq ppk.baseKey) (reloc_ppk_tail dq ppk padEnd hpadEnd) src dst hdst; dsimp only at h48
    cases hpki : ppk.preKeyId <;> (simp only [hpki] at h48; simp only)
    all_goals
      rw [show (src + 24#64) + 4#64 = src + 28#64 by bv_omega, show (src + 24#64) + 8#64 = src + 32#64 by bv_omega,
          show (src + 24#64) + 16#64 = src + 40#64 by bv_omega, show (src + 24#64) + 20#64 = src + 44#64 by bv_omega,
          show (dst + 24#64) + 4#64 = dst + 28#64 by bv_omega, show (dst + 24#64) + 8#64 = dst + 32#64 by bv_omega,
          show (dst + 24#64) + 16#64 = dst + 40#64 by bv_omega, show (dst + 24#64) + 20#64 = dst + 44#64 by bv_omega,
          show (24 : Nat) + 24 = 48 from rfl] at h48
      refine Entails.trans h48 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      have hpure' : dst.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 := ⟨hdst, hpadEnd⟩
      rw [pure_eq_emp hpure', emp_sepConj]; exact sepImp_mp _ _

theorem reloc_optPendingKyber (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoPendingKyberData) : RelocAt (fun p => OptPendingKyberOwn block p dq opt) dq 32 := by
  cases opt with
  | none => exact reloc_niche dq 24
  | some pkp =>
    dsimp only [OptPendingKyberOwn]; refine reloc_exists fun pad => ?_
    intro src dst hdst; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := reloc_pair (reloc_vecU8 block dq pkp.ciphertext) (reloc_pair (reloc_ptsTo dq (leBytes32 pkp.preKeyId)) (hpad ▸ reloc_ptsTo dq pad : RelocAt (fun q => ptsTo q dq pad) dq 4)) src dst hdst; dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p dq pkp.ciphertext ∗ ptsToU32 (p + 24#64) dq pkp.preKeyId ∗ ptsTo (p + 28#64) dq pad) =
        (RustVecU8Own block p dq pkp.ciphertext ∗ ptsTo (p + 24#64) dq (leBytes32 pkp.preKeyId) ∗ ptsTo ((p + 24#64) + 4#64) dq pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]; refine Entails.trans h32 (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    have hpure' : dst.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4 := ⟨hdst, hpad⟩
    rw [pure_eq_emp hpure', emp_sepConj, heq dst]; exact sepImp_mp _ _

theorem reloc_sessionStructure (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (sd : ProtoSessionData) :
    RelocAt (fun p => SessionStructureOwn block p dq sd) dq 344 := by
  dsimp only [SessionStructureOwn]
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have h1 := reloc_pair (reloc_vecU8 block dq sd.localIdentityPublic) (reloc_vecU8 block dq sd.remoteIdentityPublic)
  have h2 := reloc_pair (reloc_pair (reloc_pair h1 (reloc_vecU8 block dq sd.rootKey)) (reloc_vecChain block dq sd.receiverChains)) (reloc_vecU8 block dq sd.aliceBaseKey)
  have h3 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h2 (reloc_vecU8 block dq sd.pqRatchetState)) (reloc_optChain block dq sd.senderChain)) (reloc_optPendingPreKey block dq sd.pendingPreKey)) (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  have h4 := reloc_pure (reloc_pair (reloc_pair (reloc_pair (reloc_pair h3 (reloc_ptsTo dq (leBytes32 sd.sessionVersion))) (reloc_ptsTo dq (leBytes32 sd.previousCounter))) (reloc_ptsTo dq (leBytes32 sd.remoteRegistrationId))) (reloc_ptsTo dq (leBytes32 sd.localRegistrationId)))
  refine reloc_congr (fun p => ?_) h4; simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl

theorem uninit_of_reloc {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P .full n)
    (p : BitVec 64) (hbnd : p.toNat + n ≤ 2 ^ 64) : P p ⊢ |==> ptsToUninit p n := by
  refine Entails.trans (h p p hbnd) (sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_)
  exact Entails.trans (sepConj_elim_left _ _) (hlen ▸ ptsTo_uninit_of_full p bs)

theorem reaches_forget_reloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Q R : SepProp}
    {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAt P .full n) (p : BitVec 64)
    (hbnd : p.toNat + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : Q ⊢ P p ∗ R) (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) :
    Reaches onExit pc Q post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_reloc h p hbnd)) (bupd_frame_r _ R)))
    hk

/-! ## 2. Exact Clone Allocation Cost Functions, Boundedness, Packers, & `protoChainCloneSpec` -/

@[expose] def vecU8ClonePhysCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocPhysCost bs.length
@[expose] def vecU8CloneSlotsCost (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else mallocSlotsCost bs.length
@[expose] def mkClonePhysCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8ClonePhysCost mk.cipherKey + vecU8ClonePhysCost mk.macKey +
  vecU8ClonePhysCost mk.iv + vecU8ClonePhysCost mk.seed
@[expose] def mkCloneSlotsCost (mk : ProtoMessageKeyData) : Nat :=
  vecU8CloneSlotsCost mk.cipherKey + vecU8CloneSlotsCost mk.macKey +
  vecU8CloneSlotsCost mk.iv + vecU8CloneSlotsCost mk.seed
@[expose] def mkSliceClonePhysCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkClonePhysCost mk + mkSliceClonePhysCost mks
@[expose] def mkSliceCloneSlotsCost : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkCloneSlotsCost mk + mkSliceCloneSlotsCost mks
@[expose] def vecMkClonePhysCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocPhysCost (104 * mks.length) + mkSliceClonePhysCost mks
@[expose] def vecMkCloneSlotsCost (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocSlotsCost (104 * mks.length) + mkSliceCloneSlotsCost mks
@[expose] def optChainKeyClonePhysCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8ClonePhysCost ck.key
@[expose] def optChainKeyCloneSlotsCost : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8CloneSlotsCost ck.key
@[expose] def protoChainClonePhysCost (ch : ProtoChainData) : Nat :=
  vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
  optChainKeyClonePhysCost ch.chainKey + vecMkClonePhysCost ch.messageKeys
@[expose] def protoChainCloneSlotsCost (ch : ProtoChainData) : Nat :=
  vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
  optChainKeyCloneSlotsCost ch.chainKey + vecMkCloneSlotsCost ch.messageKeys

@[expose] def ProtoMessageKeyCloneBounded (mk : ProtoMessageKeyData) : Prop :=
  mk.cipherKey.length ≤ MAX_MALLOC_REQ ∧ mk.macKey.length ≤ MAX_MALLOC_REQ ∧
  mk.iv.length ≤ MAX_MALLOC_REQ ∧ mk.seed.length ≤ MAX_MALLOC_REQ

@[expose] def ProtoChainCloneBounded (ch : ProtoChainData) : Prop :=
  ch.senderRatchetKey.length ≤ MAX_MALLOC_REQ ∧ ch.senderRatchetKeyPrivate.length ≤ MAX_MALLOC_REQ ∧
  (match ch.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ) ∧
  104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ ∧ (∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)

@[expose] def ClonedVecParts (block : BitVec 64 → Nat → SepProp) (outBuf : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  if bs.length = 0 then emp else ptsTo outBuf .full bs ∗ block outBuf bs.length

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem clonedVecParts_empty (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ ClonedVecParts block 1#64 [] := by
  dsimp only [ClonedVecParts]; rw [pure_eq_emp ⟨by decide, by decide, by decide⟩, emp_sepConj]
  simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl

theorem clonedVecParts_nonempty {block : BitVec 64 → Nat → SepProp} {outBuf : BitVec 64}
    {bs : List (BitVec 8)} (hne0 : bs.length ≠ 0) (h63 : bs.length < 2 ^ 63)
    (hne : outBuf ≠ 0#64) (hbnd : outBuf.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo outBuf .full bs ∗ block outBuf bs.length) ⊢ ClonedVecParts block outBuf bs := by
  dsimp only [ClonedVecParts]; rw [pure_eq_emp ⟨h63, hne, hbnd⟩, emp_sepConj]
  simp only [hne0, ↓reduceIte]; exact Entails.rfl

theorem pack_clonedVecParts {block : BitVec 64 → Nat → SepProp} {hdrPtr outBuf : BitVec 64}
    {bs : List (BitVec 8)} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ClonedVecParts block outBuf bs) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [ClonedVecParts, RustVecU8Own]
  have hp : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (⌜bs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        if bs.length = 0 then emp else ptsTo outBuf .full bs ∗ block outBuf bs.length)) =
      (⌜bs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        if bs.length = 0 then emp else ptsTo outBuf .full bs ∗ block outBuf bs.length) := by sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun ⟨h63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) bs.length)
  refine Entails.trans ?_ (sepExists_intro _ outBuf)
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl _, h63, hne, hbnd⟩, emp_sepConj]
  by_cases h0 : bs.length = 0 <;>
    simp only [h0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj, sepConj_emp] <;> sep_frame

theorem pack_rustVecU8Src {block : BitVec 64 → Nat → SepProp} {ptr bufPtr : BitVec 64}
    {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) dq bufPtr ∗
      ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      if cap = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ⊢
    RustVecU8Own block ptr dq bs := by
  dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp hp, emp_sepConj]; sep_frame

theorem alloc_u8_pure {n pa sa : Nat} (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ)
    (hpa : mallocPhysCost n ≤ pa) (hsa : mallocSlotsCost n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    mallocPhysCost (BitVec.ofNat 64 n).toNat ≤ pa ∧ mallocSlotsCost (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]
  exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

theorem memcpy_u8_pure {n : Nat} {dst src : BitVec 64} (hmax : n ≤ MAX_MALLOC_REQ)
    (hdst : dst.toNat + n ≤ 2 ^ 64) (hsrc : src.toNat + n ≤ 2 ^ 64) :
    n = (BitVec.ofNat 64 n).toNat ∧ dst.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧
    src.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]; exact ⟨rfl, hdst, hsrc⟩

@[expose] def ClonedOptCkParts (block : BitVec 64 → Nat → SepProp) (wCap wBuf : BitVec 64)
    (wIdx : BitVec 32) : Option ProtoChainKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ck => ⌜wCap = BitVec.ofNat 64 ck.key.length ∧ wIdx = ck.index⌝ ∗ ClonedVecParts block wBuf ck.key

theorem pack_clonedOptCkParts {block : BitVec 64 → Nat → SepProp} {hdrPtr wCap wBuf : BitVec 64}
    {wIdx : BitVec 32} {pad : List (BitVec 8)} {opt : Option ProtoChainKeyData}
    (hhdr : hdrPtr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wIdx ∗
      ptsTo (hdrPtr + 28#64) .full pad ∗ ClonedOptCkParts block wCap wBuf wIdx opt) ⊢
    OptProtoChainKeyOwn block hdrPtr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptCkParts, OptProtoChainKeyOwn]
    have hp : (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wIdx ∗
        ptsTo (hdrPtr + 28#64) .full pad ∗ ⌜wCap = vecNoneNicheWord⌝) =
        (⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wIdx ∗
        ptsTo (hdrPtr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hw => ?_; subst hw
    have ha1 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have ha2 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) (bs2 := leBytes32 wIdx) (by simp)).symm
    have ha3 := (ptsTo_append (addr := hdrPtr + 8#64) (dq := .full) (bs1 := (leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wIdx) (bs2 := pad) (by simp [hpad])).symm
    simp only [List.length_append, show (leBytes64 wBuf).length = 8 by simp, show (leBytes64 vecNoneNicheWord).length = 8 by simp, show (leBytes32 wIdx).length = 4 by simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2 ha3
    refine Entails.trans ?_ (sepExists_intro _ (((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wIdx) ++ pad))
    rw [pure_eq_emp ⟨hhdr, by simp [hpad]⟩, emp_sepConj, ← ha3, ← ha2, ← ha1]; sep_frame
  | some ck =>
    dsimp only [ClonedOptCkParts, OptProtoChainKeyOwn]
    have hp : (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ptsToU32 (hdrPtr + 24#64) .full wIdx ∗
        ptsTo (hdrPtr + 28#64) .full pad ∗ (⌜wCap = BitVec.ofNat 64 ck.key.length ∧ wIdx = ck.index⌝ ∗ ClonedVecParts block wBuf ck.key)) =
        (⌜wCap = BitVec.ofNat 64 ck.key.length ∧ wIdx = ck.index⌝ ∗
        (ptsToU64 hdrPtr .full wCap ∗ ptsToU64 (hdrPtr + 8#64) .full wBuf ∗ ptsToU64 (hdrPtr + 16#64) .full wCap ∗ ClonedVecParts block wBuf ck.key) ∗
        ptsToU32 (hdrPtr + 24#64) .full wIdx ∗ ptsTo (hdrPtr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun ⟨hc, hi⟩ => ?_; subst hc hi
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hhdr, hpad⟩, emp_sepConj]
    sep_rw [pack_clonedVecParts (by omega : hdrPtr.toNat + 24 ≤ 2 ^ 64)]; sep_frame

@[expose] def ClonedVecMkParts (block : BitVec 64 → Nat → SepProp) (outBuf : BitVec 64)
    (mks : List ProtoMessageKeyData) : SepProp :=
  ⌜mks.length < 2 ^ 63 ∧ 104 * mks.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * mks.length ≤ 2 ^ 64⌝ ∗
  if mks.length = 0 then emp else ProtoMessageKeySliceOwn block outBuf .full mks ∗ block outBuf (104 * mks.length)

theorem pack_clonedVecMkParts {block : BitVec 64 → Nat → SepProp} {hdrPtr outBuf : BitVec 64}
    {mks : List ProtoMessageKeyData} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 mks.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ ClonedVecMkParts block outBuf mks) ⊢
    VecProtoMessageKeyOwn block hdrPtr .full mks := by
  dsimp only [ClonedVecMkParts, VecProtoMessageKeyOwn]
  have hp : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 mks.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 mks.length) ∗
      (⌜mks.length < 2 ^ 63 ∧ 104 * mks.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * mks.length ≤ 2 ^ 64⌝ ∗
        if mks.length = 0 then emp else ProtoMessageKeySliceOwn block outBuf .full mks ∗ block outBuf (104 * mks.length))) =
      (⌜mks.length < 2 ^ 63 ∧ 104 * mks.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * mks.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 mks.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 mks.length) ∗
        if mks.length = 0 then emp else ProtoMessageKeySliceOwn block outBuf .full mks ∗ block outBuf (104 * mks.length)) := by sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) mks.length)
  refine Entails.trans ?_ (sepExists_intro _ outBuf)
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl _, h1, h2, h3, h4, h5⟩, emp_sepConj]
  by_cases h0 : mks.length = 0 <;>
    simp only [h0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj, sepConj_emp] <;> sep_frame

theorem ze64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by simp
theorem ite_true_of {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : c) :
    (if c then t else e) = t := by split <;> [rfl; contradiction]
theorem ite_false_of {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by split <;> [contradiction; rfl]

theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), ofNat64_toNat h]
  omega

@[expose] def optChainClonePhysCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainClonePhysCost ch
@[expose] def optChainCloneSlotsCost : Option ProtoChainData → Nat
  | none => 0
  | some ch => protoChainCloneSlotsCost ch
@[expose] def chainSliceClonePhysCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainClonePhysCost ch + chainSliceClonePhysCost chs
@[expose] def chainSliceCloneSlotsCost : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => protoChainCloneSlotsCost ch + chainSliceCloneSlotsCost chs
@[expose] def vecChainClonePhysCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocPhysCost (104 * chs.length) + chainSliceClonePhysCost chs
@[expose] def vecChainCloneSlotsCost (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocSlotsCost (104 * chs.length) + chainSliceCloneSlotsCost chs
@[expose] def optPendingPreKeyClonePhysCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.baseKey
@[expose] def optPendingPreKeyCloneSlotsCost : Option ProtoPendingPreKeyData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.baseKey
@[expose] def optPendingKyberClonePhysCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8ClonePhysCost p.ciphertext
@[expose] def optPendingKyberCloneSlotsCost : Option ProtoPendingKyberData → Nat
  | none => 0
  | some p => vecU8CloneSlotsCost p.ciphertext
@[expose] def sessionStructureClonePhysCost (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + optChainClonePhysCost sd.senderChain +
  vecChainClonePhysCost sd.receiverChains + optPendingPreKeyClonePhysCost sd.pendingPreKey +
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState
@[expose] def sessionStructureCloneSlotsCost (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + optChainCloneSlotsCost sd.senderChain +
  vecChainCloneSlotsCost sd.receiverChains + optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

@[expose] def SessionStructureCloneBounded (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length ≤ MAX_MALLOC_REQ ∧ sd.remoteIdentityPublic.length ≤ MAX_MALLOC_REQ ∧
  sd.rootKey.length ≤ MAX_MALLOC_REQ ∧
  (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
  104 * sd.receiverChains.length ≤ MAX_MALLOC_REQ ∧ (∀ ch ∈ sd.receiverChains, ProtoChainCloneBounded ch) ∧
  (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
  (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
  sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ ∧ sd.pqRatchetState.length ≤ MAX_MALLOC_REQ

@[expose] def ClonedVecChainParts (block : BitVec 64 → Nat → SepProp) (outBuf : BitVec 64)
    (chs : List ProtoChainData) : SepProp :=
  ⌜chs.length < 2 ^ 63 ∧ 104 * chs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * chs.length ≤ 2 ^ 64⌝ ∗
  if chs.length = 0 then emp else ProtoChainSliceOwn block outBuf .full chs ∗ block outBuf (104 * chs.length)

theorem pack_clonedVecChainParts {block : BitVec 64 → Nat → SepProp} {hdrPtr outBuf : BitVec 64}
    {chs : List ProtoChainData} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 chs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ ClonedVecChainParts block outBuf chs) ⊢
    VecProtoChainOwn block hdrPtr .full chs := by
  dsimp only [ClonedVecChainParts, VecProtoChainOwn]
  have hp : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 chs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (⌜chs.length < 2 ^ 63 ∧ 104 * chs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * chs.length ≤ 2 ^ 64⌝ ∗
        if chs.length = 0 then emp else ProtoChainSliceOwn block outBuf .full chs ∗ block outBuf (104 * chs.length))) =
      (⌜chs.length < 2 ^ 63 ∧ 104 * chs.length < 2 ^ 63 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat % 8 = 0 ∧ outBuf.toNat + 104 * chs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 chs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full outBuf ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        if chs.length = 0 then emp else ProtoChainSliceOwn block outBuf .full chs ∗ block outBuf (104 * chs.length)) := by sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) chs.length)
  refine Entails.trans ?_ (sepExists_intro _ outBuf)
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl _, h1, h2, h3, h4, h5⟩, emp_sepConj]
  by_cases h0 : chs.length = 0 <;>
    simp only [h0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj, sepConj_emp] <;> sep_frame

@[expose] def protoChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧ protoChainClonePhysCost ch ≤ physAvail ∧
      protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - protoChainClonePhysCost ch) (slotsAvail - protoChainCloneSlotsCost ch)

@[simp] theorem protoChainCloneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) :
    (protoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem protoChainCloneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) :
    (protoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.HandshakeClone0
