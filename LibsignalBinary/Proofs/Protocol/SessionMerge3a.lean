/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import

/-!
# `Chain::merge` Universal Slice Relocation & `104`-Byte Copy Helpers (`Protocol.SessionMerge3a`)

Defines `RelocAny` (for relocating `Vec<MessageKey>` and `Vec<Chain>` slices across `grow_one`
before the new buffer address is materialized), `104`-byte SIMD `q0` copy helpers,
`decodeVarint_len_drop`, and `chainSavedRegs_v8_15` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_nil ptsTo_append
)
open CryptoVerification.LibsignalProtoCodec (decodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeVarint_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  protoMessageKeySliceOwn_nil protoChainSliceOwn_nil
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  uninit_split ChainSavedRegs
)

/-! ## 1. `decodeVarint_len_drop`, `reaches_sep_pure_left`, & `ChainSavedRegs` SIMD Step -/

theorem decodeVarint_len_drop {bs bs' : List (BitVec 8)} {val : BitVec 64}
    (hd : decodeVarint bs = some (val, bs')) :
    1 ≤ bs.length - bs'.length ∧ bs'.length < bs.length ∧
      bs' = bs.drop (bs.length - bs'.length) := by
  obtain ⟨k, hk1, hkle, rfl⟩ := decodeVarint_some_drop hd
  have hsub : bs.length - (bs.drop k).length = k := by rw [List.length_drop]; omega
  rw [hsub, List.length_drop]
  exact ⟨hk1, by omega, rfl⟩

/-- Extracts `P` after `sep_rw` places `⌜P⌝ ∗ A` in front of `B` (`ctx ∗ regsOwn _ ∗ ...`),
putting `B` back in front so `sym_steps` / `sym_call` immediately see `ctx ∗ regsOwn _`. -/
theorem reaches_sep_pure_left {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {P : Prop} {A B : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit addr (B ∗ A) post) :
    Reaches onExit addr ((⌜P⌝ ∗ A) ∗ B) post := by
  rw [sepConj_assoc, sepConj_comm A B]
  exact Reaches.pure_left h

theorem chainSavedRegs_v8_15 {rb r1 : MachineRegs} (r2 : MachineRegs)
    (hs : ChainSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 256#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 256#64) + 160#64 := by rfl)
    (h8 : r2.simd.v8 = r1.simd.v8 := by rfl)
    (h9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl)
    (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl)
    (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl)
    (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    ChainSavedRegs rb r2 := by
  rcases hs with ⟨_, _, hcs⟩
  exact ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
    d8_eq := (congrArg (BitVec.truncate 64) h8).trans hcs.d8_eq,
    d9_eq := (congrArg (BitVec.truncate 64) h9).trans hcs.d9_eq,
    d10_eq := (congrArg (BitVec.truncate 64) h10).trans hcs.d10_eq,
    d11_eq := (congrArg (BitVec.truncate 64) h11).trans hcs.d11_eq,
    d12_eq := (congrArg (BitVec.truncate 64) h12).trans hcs.d12_eq,
    d13_eq := (congrArg (BitVec.truncate 64) h13).trans hcs.d13_eq,
    d14_eq := (congrArg (BitVec.truncate 64) h14).trans hcs.d14_eq,
    d15_eq := (congrArg (BitVec.truncate 64) h15).trans hcs.d15_eq }⟩

/-! ## 2. Destination-Agnostic Slice Relocation (`RelocAny`) -/

/-- Extracts `n` raw bytes at `src` plus a heap resource `H` that reconstitutes `P dst` at ANY
`dst` with `dst.toNat + n ≤ 2 ^ 64` (used across `RawVec::grow_one`). -/
@[expose] def RelocAny (P : BitVec 64 → SepProp) (dq : Dfrac) (n : Nat) : Prop :=
  ∀ src : BitVec 64,
    P src ⊢ ∃ₛ bs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst dq bs ∗ H ⊢ P dst)⌝ ∗
      ptsTo src dq bs ∗ H

theorem relocAny_ptsTo (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAny (fun p => ptsTo p dq bs) dq bs.length := by
  intro src
  let F : List (BitVec 8) → SepProp → SepProp := fun raw H =>
    ⌜raw.length = bs.length ∧
      ∀ dst : BitVec 64, dst.toNat + bs.length ≤ 2 ^ 64 → (ptsTo dst dq raw ∗ H ⊢ ptsTo dst dq bs)⌝ ∗
    ptsTo src dq raw ∗ H
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (F bs) emp)
      (sepExists_intro (fun raw => ∃ₛ H, F raw H) bs))
  dsimp only [F]
  rw [sepConj_emp]
  exact pure_sepConj_intro_left ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩ Entails.rfl

theorem relocAny_pure {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp}
    (h : RelocAny P dq n) :
    RelocAny (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) dq n := by
  intro src; refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine pure_sepConj_intro_left ⟨hl, fun dst hdst => ?_⟩ Entails.rfl
  exact pure_sepConj_intro_left hdst (hr dst hdst)

theorem relocAny_frame_r {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp}
    (F : SepProp) (h : RelocAny P dq n) :
    RelocAny (fun p => P p ∗ F) dq n := by
  intro src
  refine Entails.trans (sepConj_mono_left F (h src)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_mono fun bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  have hp : ((⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst dq bs ∗ H ⊢ P dst)⌝ ∗
      ptsTo src dq bs ∗ H) ∗ F) =
      (⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst dq bs ∗ H ⊢ P dst)⌝ ∗
      ptsTo src dq bs ∗ (H ∗ F)) := by sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  let G : SepProp → SepProp := fun H' =>
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst dq bs ∗ H' ⊢ P dst ∗ F)⌝ ∗
    ptsTo src dq bs ∗ H'
  refine Entails.trans ?_ (sepExists_intro G (H ∗ F))
  dsimp only [G]
  refine pure_sepConj_intro_left ⟨hl, fun dst hdst => ?_⟩ Entails.rfl
  rw [← sepConj_assoc]
  exact sepConj_mono_left F (hr dst hdst)

theorem relocAny_exists {dq : Dfrac} {α : Type} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, RelocAny (F x) dq n) :
    RelocAny (fun p => ∃ₛ x, F x p) dq n := by
  intro src; refine sepExists_elim fun x => ?_
  refine Entails.trans (h x src) (sepExists_mono fun bs => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  exact pure_sepConj_intro_left
    ⟨hl, fun dst hdst => Entails.trans (hr dst hdst) (sepExists_intro (fun y => F y dst) x)⟩
    Entails.rfl

theorem relocAny_congr {dq : Dfrac} {n : Nat} {P Q : BitVec 64 → SepProp}
    (heq : ∀ p, P p = Q p) (h : RelocAny P dq n) : RelocAny Q dq n := by
  intro src; rw [← heq src]
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  exact pure_sepConj_intro_left ⟨hl, fun dst hdst => heq dst ▸ hr dst hdst⟩ Entails.rfl

theorem relocAny_pair {dq : Dfrac} {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (hn : n1 + n2 ≤ 2 ^ 64) (h1 : RelocAny P1 dq n1) (h2 : RelocAny P2 dq n2) :
    RelocAny (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) dq (n1 + n2) := by
  intro src
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun H2 => ?_
  have hp :
    ((⌜bs1.length = n1 ∧ ∀ dst : BitVec 64, dst.toNat + n1 ≤ 2 ^ 64 → (ptsTo dst dq bs1 ∗ H1 ⊢ P1 dst)⌝ ∗
        ptsTo src dq bs1 ∗ H1) ∗
     (⌜bs2.length = n2 ∧ ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst dq bs2 ∗ H2 ⊢ P2 dst)⌝ ∗
        ptsTo (src + BitVec.ofNat 64 n1) dq bs2 ∗ H2)) =
    (⌜bs1.length = n1 ∧ ∀ dst : BitVec 64, dst.toNat + n1 ≤ 2 ^ 64 → (ptsTo dst dq bs1 ∗ H1 ⊢ P1 dst)⌝ ∗
     ⌜bs2.length = n2 ∧ ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst dq bs2 ∗ H2 ⊢ P2 dst)⌝ ∗
     (ptsTo src dq bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) dq bs2) ∗ (H1 ∗ H2)) := by sep_perm
  rw [hp]
  refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have happ_src := (ptsTo_append (addr := src) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum).symm
  rw [hl1] at happ_src
  let F : List (BitVec 8) → SepProp → SepProp := fun bs H =>
    ⌜bs.length = n1 + n2 ∧
      ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
        (ptsTo dst dq bs ∗ H ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1))⌝ ∗
    ptsTo src dq bs ∗ H
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (F (bs1 ++ bs2)) (H1 ∗ H2))
      (sepExists_intro (fun bs => ∃ₛ H, F bs H) (bs1 ++ bs2)))
  dsimp only [F]
  rw [happ_src]
  refine pure_sepConj_intro_left ⟨by simp [hl1, hl2], fun dst hdst => ?_⟩ Entails.rfl
  have hdst1 : dst.toNat + n1 ≤ 2 ^ 64 := by omega
  have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
  have happ_dst := ptsTo_append (addr := dst) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum
  rw [hl1] at happ_dst
  rw [happ_dst]
  have hp2 : ((ptsTo dst dq bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) dq bs2) ∗ (H1 ∗ H2)) =
      ((ptsTo dst dq bs1 ∗ H1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) dq bs2 ∗ H2)) := by sep_perm
  rw [hp2]
  exact Entails.trans (sepConj_mono_left _ (hr1 dst hdst1)) (sepConj_mono_right _ (hr2 _ hdst2))

private theorem relocAny_hdr24 (dq : Dfrac) (w0 w1 w2 : BitVec 64) :
    RelocAny (fun p => ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2) dq 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  refine relocAny_congr (fun p => ?_)
    (relocAny_pair (by simp)
      (relocAny_pair (by simp) (relocAny_ptsTo dq (leBytes64 w0)) (relocAny_ptsTo dq (leBytes64 w1)))
      (relocAny_ptsTo dq (leBytes64 w2)))
  rw [hl, hl]; exact sepConj_assoc _ _ _

theorem relocAny_vecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAny (fun p => RustVecU8Own block p dq bs) dq 24 := by
  dsimp only [RustVecU8Own]
  refine relocAny_exists fun cap => relocAny_exists fun bufPtr => ?_
  intro src; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let Rest := if cap = 0 then emp else
    (ptsTo bufPtr dq bs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap else emp)
  have ha : ∀ p, (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ Rest) =
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length)) ∗ Rest) :=
    fun _ => by simp only [sepConj_assoc]
  rw [ha src]
  refine Entails.trans (relocAny_frame_r Rest (relocAny_hdr24 dq _ _ _) src)
    (sepExists_mono fun raw => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine pure_sepConj_intro_left ⟨hl, fun dst hdst => ?_⟩ Entails.rfl
  exact pure_sepConj_intro_left ⟨hdst, hle, hc63, hne, hbnd⟩
    (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))

theorem relocAny_protoMessageKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mk : ProtoMessageKeyData) : RelocAny (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 := by
  dsimp only [ProtoMessageKeyOwn]
  refine relocAny_exists fun pad => ?_
  intro src; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hl32 : (leBytes32 mk.index).length = 4 := by simp
  have h4vecs := relocAny_pair (by decide)
    (relocAny_pair (by decide)
      (relocAny_pair (by decide) (relocAny_vecU8 block dq mk.cipherKey) (relocAny_vecU8 block dq mk.macKey))
      (relocAny_vecU8 block dq mk.iv))
    (relocAny_vecU8 block dq mk.seed)
  have h104 := relocAny_pair (by simp [hl32])
    (relocAny_pair (by simp [hl32]) h4vecs (relocAny_ptsTo dq (leBytes32 mk.index)))
    (hpad ▸ relocAny_ptsTo dq pad : RelocAny (fun q => ptsTo q dq pad) dq 4)
  have ha : ∀ p, (RustVecU8Own block p dq mk.cipherKey ∗
      RustVecU8Own block (p + 24#64) dq mk.macKey ∗
      RustVecU8Own block (p + 48#64) dq mk.iv ∗
      RustVecU8Own block (p + 72#64) dq mk.seed ∗
      ptsToU32 (p + 96#64) dq mk.index ∗ ptsTo (p + 100#64) dq pad) =
      ((((RustVecU8Own block p dq mk.cipherKey ∗
          RustVecU8Own block (p + 24#64) dq mk.macKey) ∗
         RustVecU8Own block ((p + 48#64)) dq mk.iv) ∗
        RustVecU8Own block (p + 72#64) dq mk.seed) ∗
       ptsTo (p + 96#64) dq (leBytes32 mk.index)) ∗
      ptsTo (p + BitVec.ofNat 64 (96 + (leBytes32 mk.index).length)) dq pad := by
    intro p; simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl
  rw [ha src]
  refine Entails.trans (h104 src) (sepExists_mono fun raw => sepExists_mono fun H => ?_)
  simp only [hl32, Nat.reduceAdd]
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  exact pure_sepConj_intro_left ⟨hl, fun dst hdst =>
    pure_sepConj_intro_left ⟨hdst, hpad⟩ (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))⟩
    Entails.rfl

theorem relocAny_mkSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData),
      104 * mks.length ≤ 2 ^ 64 →
      RelocAny (fun p => ProtoMessageKeySliceOwn block p dq mks) dq (104 * mks.length)
  | [], _ =>
    relocAny_congr (fun p => (ptsTo_nil p dq).trans (protoMessageKeySliceOwn_nil block p dq).symm)
      (relocAny_ptsTo dq [])
  | mk :: mks, hlen => by
    simp only [List.length_cons] at hlen
    have h := relocAny_pair (by omega)
      (relocAny_protoMessageKey block dq mk)
      (relocAny_mkSlice block dq mks (by omega))
    refine relocAny_congr (fun _ => rfl) ?_
    rwa [show 104 + 104 * mks.length = 104 * (mks.length + 1) by omega] at h

theorem relocAny_vecMk (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mks : List ProtoMessageKeyData) :
    RelocAny (fun p => VecProtoMessageKeyOwn block p dq mks) dq 24 := by
  dsimp only [VecProtoMessageKeyOwn]
  refine relocAny_exists fun cap => relocAny_exists fun bufPtr => ?_
  intro src; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let Rest := if cap = 0 then emp else
    (ProtoMessageKeySliceOwn block bufPtr dq mks ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
        block bufPtr (104 * cap) else emp)
  have ha : ∀ p, (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 mks.length) ∗ Rest) =
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 mks.length)) ∗ Rest) :=
    fun _ => by simp only [sepConj_assoc]
  rw [ha src]
  refine Entails.trans (relocAny_frame_r Rest (relocAny_hdr24 dq _ _ _) src)
    (sepExists_mono fun raw => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine pure_sepConj_intro_left ⟨hl, fun dst hdst => ?_⟩ Entails.rfl
  exact pure_sepConj_intro_left ⟨hdst, h1, h2, h3, h4, h5, h6⟩
    (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))

private theorem relocAny_niche (dq : Dfrac) (nTail : Nat) (hn : 8 + nTail ≤ 2 ^ 64) :
    RelocAny (fun p => ∃ₛ tail : List (BitVec 8),
      ⌜p.toNat + (8 + nTail) ≤ 2 ^ 64 ∧ tail.length = nTail⌝ ∗
      ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) dq (8 + nTail) := by
  refine relocAny_exists fun tail => ?_
  intro src; refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_; subst hlen
  have h := relocAny_pair hn (relocAny_ptsTo dq (leBytes64 vecNoneNicheWord)) (relocAny_ptsTo dq tail)
  refine Entails.trans (h src) (sepExists_mono fun raw => sepExists_mono fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  exact pure_sepConj_intro_left ⟨hl, fun dst hdst =>
    pure_sepConj_intro_left ⟨hdst, rfl⟩ (hr dst hdst)⟩ Entails.rfl

theorem relocAny_optChainKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoChainKeyData) : RelocAny (fun p => OptProtoChainKeyOwn block p dq opt) dq 32 := by
  cases opt with
  | none => exact relocAny_niche dq 24 (by decide)
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    refine relocAny_exists fun pad => ?_
    intro src; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have hl32 : (leBytes32 ck.index).length = 4 := by simp
    have h32 := relocAny_pair (by simp [hl32])
      (relocAny_pair (by simp [hl32]) (relocAny_vecU8 block dq ck.key)
        (relocAny_ptsTo dq (leBytes32 ck.index)))
      (hpad ▸ relocAny_ptsTo dq pad : RelocAny (fun q => ptsTo q dq pad) dq 4)
    have ha : ∀ p, (RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗
        ptsTo (p + 28#64) dq pad) =
        ((RustVecU8Own block p dq ck.key ∗ ptsTo (p + 24#64) dq (leBytes32 ck.index)) ∗
         ptsTo (p + BitVec.ofNat 64 (24 + (leBytes32 ck.index).length)) dq pad) := by
      intro p; simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl
    rw [ha src]
    refine Entails.trans (h32 src) (sepExists_mono fun raw => sepExists_mono fun H => ?_)
    simp only [hl32, Nat.reduceAdd]
    refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
    exact pure_sepConj_intro_left ⟨hl, fun dst hdst =>
      pure_sepConj_intro_left ⟨hdst, hpad⟩ (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))⟩
      Entails.rfl

theorem relocAny_protoChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (ch : ProtoChainData) : RelocAny (fun p => ProtoChainOwn block p dq ch) dq 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := relocAny_pure (relocAny_pair (by decide)
    (relocAny_pair (by decide)
      (relocAny_pair (by decide) (relocAny_vecU8 block dq ch.senderRatchetKey)
        (relocAny_vecU8 block dq ch.senderRatchetKeyPrivate))
      (relocAny_vecMk block dq ch.messageKeys))
    (relocAny_optChainKey block dq ch.chainKey))
  refine relocAny_congr (fun _ => ?_) h104
  simp only [Nat.reduceAdd, sepConj_assoc]

theorem relocAny_chainSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (chs : List ProtoChainData),
      104 * chs.length ≤ 2 ^ 64 →
      RelocAny (fun p => ProtoChainSliceOwn block p dq chs) dq (104 * chs.length)
  | [], _ =>
    relocAny_congr (fun p => (ptsTo_nil p dq).trans (protoChainSliceOwn_nil block p dq).symm)
      (relocAny_ptsTo dq [])
  | ch :: chs, hlen => by
    simp only [List.length_cons] at hlen
    have h := relocAny_pair (by omega)
      (relocAny_protoChain block dq ch)
      (relocAny_chainSlice block dq chs (by omega))
    refine relocAny_congr (fun _ => rfl) ?_
    rwa [show 104 + 104 * chs.length = 104 * (chs.length + 1) by omega] at h

/-! ## 3. `104`-Byte 7-Chunk SIMD Copy Helpers -/

theorem leBytes128_of_len16 {c : List (BitVec 8)} (h : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := c) (off := 0) (by omega), List.drop_zero]
  exact List.take_of_length_le (by omega)

theorem leBytes64_of_len8 {c : List (BitVec 8)} (h : c.length = 8) :
    leBytes64 (word64OfBytesLE c 0) = c := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := c) (off := 0) (by omega), List.drop_zero]
  exact List.take_of_length_le (by omega)

theorem split_bytes_104 {raw : List (BitVec 8)} (h104 : raw.length = 104) :
    ∃ c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8),
      c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧
      c3.length = 16 ∧ c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 8 ∧
      raw = c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6))))) := by
  refine ⟨raw.take 16, (raw.drop 16).take 16, (raw.drop 32).take 16,
    (raw.drop 48).take 16, (raw.drop 64).take 16, (raw.drop 80).take 16, raw.drop 96,
    by simp [h104], by simp [h104], by simp [h104], by simp [h104],
    by simp [h104], by simp [h104], by simp [h104], ?_⟩
  have s5 : (raw.drop 80).take 16 ++ raw.drop 96 = raw.drop 80 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (raw.drop 80)
  have s4 : (raw.drop 64).take 16 ++ raw.drop 80 = raw.drop 64 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (raw.drop 64)
  have s3 : (raw.drop 48).take 16 ++ raw.drop 64 = raw.drop 48 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (raw.drop 48)
  have s2 : (raw.drop 32).take 16 ++ raw.drop 48 = raw.drop 32 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (raw.drop 32)
  have s1 : (raw.drop 16).take 16 ++ raw.drop 32 = raw.drop 16 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (raw.drop 16)
  rw [s5, s4, s3, s2, s1]
  exact (List.take_append_drop 16 raw).symm

theorem ptsTo_chunks_104 (p : BitVec 64) (dq : Dfrac)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16)
    (h3 : c3.length = 16) (h4 : c4.length = 16) (h5 : c5.length = 16) (h6 : c6.length = 8) :
    ptsTo p dq (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) =
      (ptsTo p dq c0 ∗
       ptsTo (p + 16#64) dq c1 ∗
       ptsTo (p + 32#64) dq c2 ∗
       ptsTo (p + 48#64) dq c3 ∗
       ptsTo (p + 64#64) dq c4 ∗
       ptsTo (p + 80#64) dq c5 ∗
       ptsTo (p + 96#64) dq c6) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]), h0,
      ptsTo_append (by simp [h1, h2, h3, h4, h5, h6]), h1,
      ptsTo_append (by simp [h2, h3, h4, h5, h6]), h2,
      ptsTo_append (by simp [h3, h4, h5, h6]), h3,
      ptsTo_append (by simp [h4, h5, h6]), h4,
      ptsTo_append (by simp [h5, h6]), h5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem uninit_chunks_104 (dst : BitVec 64) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ptsToUninit dst 104 =
      (ptsToUninit dst 16 ∗
       ptsToUninit (dst + 16#64) 16 ∗
       ptsToUninit (dst + 32#64) 16 ∗
       ptsToUninit (dst + 48#64) 16 ∗
       ptsToUninit (dst + 64#64) 16 ∗
       ptsToUninit (dst + 80#64) 16 ∗
       ptsToUninit (dst + 96#64) 8) := by
  have h0 : ptsToUninit dst 104 = ptsToUninit (dst + 0#64) (104 - 0) := by rw [BitVec.add_zero]
  rw [h0,
      uninit_split dst 0 16 104 (by omega) hdst,
      uninit_split dst 16 16 104 (by omega) hdst,
      uninit_split dst 32 16 104 (by omega) hdst,
      uninit_split dst 48 16 104 (by omega) hdst,
      uninit_split dst 64 16 104 (by omega) hdst,
      uninit_split dst 80 16 104 (by omega) hdst,
      BitVec.add_zero]

theorem madd_104_eq (bufPtr : BitVec 64) (len : Nat) (hlen : 104 * len < 2 ^ 64) :
    bufPtr + BitVec.ofNat 64 len * 104#64 = bufPtr + BitVec.ofNat 64 (104 * len) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  change (len * 104) % 2 ^ 64 = (104 * len) % 2 ^ 64
  rw [Nat.mul_comm]

end LibsignalBinary.Proofs.Protocol.SessionMerge3a
