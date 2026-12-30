/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstBytes1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 -- proof-setup: allow-public-import

/-!
# `Chain::merge` Slice Relocation, `104`-Byte Copy Helpers, & Saved Frame (`Cli.HandshakeDecryptPrekeyPrev1c`)

Provides canonical wire-length lemmas, `RelocAny` slice relocation across `RawVec::grow_one`,
`104`-byte 7-chunk SIMD copy helpers, and the `ChainMergeSavedRegs`/`ChainMergeSavedArea` frame
for `handshakeMessageMergeChainAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs CalleeSavedPreserved SepProp Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow Reaches
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepImp_intro
  ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_le_of_bounds)
open CryptoVerification.LibsignalProtoCodec (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  SimdCsEq simdCsEq_step RelocAt
)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  cliBytesMergeSubStack cliBytesMergeSubStack_bounds uninit_split_at bv_add_ofNat_assoc
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeVarint_length_bounds encodeProto3U32 encodeProto3Bytes encodeDelimited
)

/-! ## 1. Canonical Encoding Length Bounds & Cursor Split Helpers -/

theorem rawVecGrowCap0_le_max {n : Nat} (h : n ≤ 2 ^ 24) :
    rawVecGrowCap 0 n ≤ MAX_MALLOC_REQ :=
  rawVecGrowCap_le_of_bounds (Nat.le_trans h (by decide)) (by decide) (by decide)

theorem encodeProto3Bytes_len_ge (t : BitVec 8) (bs : List (BitVec 8)) :
    bs.length ≤ (encodeProto3Bytes t bs).length := by
  unfold encodeProto3Bytes; by_cases h : bs.length = 0 <;> simp [h]; omega

theorem encodeDelimited_len_ge (t : BitVec 8) (body : List (BitVec 8)) :
    body.length + 2 ≤ (encodeDelimited t body).length := by
  have hb := (encodeVarint_length_bounds (BitVec.ofNat 64 body.length)).1
  unfold encodeDelimited; simp only [List.length_append, List.length_singleton]; omega

theorem proto3U32_cursor_split {tagByte : BitVec 8} {val : BitVec 32} {rem : List (BitVec 8)}
    (curPtr : BitVec 64) (dq : Dfrac) (hnz : val ≠ 0#32)
    (hlen62 : (encodeProto3U32 tagByte val ++ rem).length < 2 ^ 62) :
    let vBs := encodeVarint (val.zeroExtend 64)
    1 + vBs.length = (encodeProto3U32 tagByte val).length ∧
    (curPtr + 1#64) + BitVec.ofNat 64 vBs.length =
      curPtr + BitVec.ofNat 64 (encodeProto3U32 tagByte val).length ∧
    ptsTo (curPtr + 1#64) dq (vBs ++ rem) =
      (ptsTo (curPtr + 1#64) dq vBs ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 tagByte val).length) dq rem) ∧
    (ptsTo curPtr dq [tagByte] ∗ ptsTo (curPtr + 1#64) dq vBs) =
      ptsTo curPtr dq (encodeProto3U32 tagByte val) := by
  intro vBs
  have hseg : encodeProto3U32 tagByte val = [tagByte] ++ vBs := by simp [encodeProto3U32, hnz, vBs]
  have hlen : 1 + vBs.length = (encodeProto3U32 tagByte val).length := by rw [hseg]; simp; omega
  have hlt : 1 + vBs.length + rem.length < 2 ^ 62 := by rw [hseg] at hlen62; simp at hlen62; omega
  have hptr : (curPtr + 1#64) + BitVec.ofNat 64 vBs.length =
      curPtr + BitVec.ofNat 64 (encodeProto3U32 tagByte val).length := by
    rw [← hlen]; exact bv_add_ofNat_assoc curPtr 1 _ (by omega)
  refine ⟨hlen, hptr, ?_, ?_⟩
  · rw [← hptr]; exact ptsTo_append (by omega)
  · rw [hseg]; exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tagByte]) (bs2 := vBs) (by simp; omega)).symm

theorem proto3Bytes_cursor_split {tagByte : BitVec 8} {fieldBs rem : List (BitVec 8)}
    (curPtr : BitVec 64) (dq : Dfrac) (hnil : fieldBs.length ≠ 0)
    (hlen62 : (encodeProto3Bytes tagByte fieldBs ++ rem).length < 2 ^ 62) :
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    1 + (vBs.length + fieldBs.length) = (encodeProto3Bytes tagByte fieldBs).length ∧
    (curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + fieldBs.length) =
      curPtr + BitVec.ofNat 64 (encodeProto3Bytes tagByte fieldBs).length ∧
    ptsTo (curPtr + 1#64) dq (vBs ++ (fieldBs ++ rem)) =
      (ptsTo (curPtr + 1#64) dq (vBs ++ fieldBs) ∗
        ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tagByte fieldBs).length) dq rem) ∧
    (ptsTo curPtr dq [tagByte] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ fieldBs)) =
      ptsTo curPtr dq (encodeProto3Bytes tagByte fieldBs) := by
  intro vBs
  have hseg : encodeProto3Bytes tagByte fieldBs = [tagByte] ++ (vBs ++ fieldBs) := by
    simp [encodeProto3Bytes, hnil, vBs]
  have hlen : 1 + (vBs.length + fieldBs.length) = (encodeProto3Bytes tagByte fieldBs).length := by
    rw [hseg]; simp; omega
  have hlt : 1 + (vBs.length + fieldBs.length) + rem.length < 2 ^ 62 := by
    rw [hseg] at hlen62; simp [List.length_append] at hlen62; omega
  have hptr : (curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + fieldBs.length) =
      curPtr + BitVec.ofNat 64 (encodeProto3Bytes tagByte fieldBs).length := by
    rw [← hlen]; exact bv_add_ofNat_assoc curPtr 1 _ (by omega)
  refine ⟨hlen, hptr, ?_, ?_⟩
  · rw [← List.append_assoc, ← hptr, ← List.length_append]
    exact ptsTo_append (by simp [List.length_append]; omega)
  · rw [hseg]
    exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tagByte]) (bs2 := vBs ++ fieldBs)
      (by simp [List.length_append]; omega)).symm

/-! ## 2. `RelocAny`, Slice Appends, & `104`-Byte 7-Chunk SIMD Helpers -/

theorem reaches_sep_pure_left {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {P : Prop} {A B : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit addr (B ∗ A) post) :
    Reaches onExit addr ((⌜P⌝ ∗ A) ∗ B) post := by
  rw [sepConj_assoc, sepConj_comm A B]; exact Reaches.pure_left h

theorem protoMessageKeySliceOwn_nil (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) : ProtoMessageKeySliceOwn block p dq [] = emp := rfl

theorem protoChainSliceOwn_nil (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) : ProtoChainSliceOwn block p dq [] = emp := rfl

private theorem sliceOwn104_append {α : Type} (elem : BitVec 64 → α → SepProp)
    (slice : BitVec 64 → List α → SepProp)
    (hnil : ∀ p, slice p [] = emp)
    (hcons : ∀ p x xs, slice p (x :: xs) = (elem p x ∗ slice (p + 104#64) xs)) :
    ∀ (xs : List α) (x : α) (p : BitVec 64), 104 * xs.length < 2 ^ 64 →
      slice p (xs ++ [x]) = (slice p xs ∗ elem (p + BitVec.ofNat 64 (104 * xs.length)) x)
  | [], x, p, _ => by
    rw [List.nil_append, List.length_nil, hcons, hnil, hnil, Nat.mul_zero,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, sepConj_emp, emp_sepConj]
  | hd :: tl, x, p, hlen => by
    simp only [List.length_cons] at hlen
    have ih := sliceOwn104_append elem slice hnil hcons tl x (p + 104#64) (by omega)
    have hadd : (p + 104#64) + BitVec.ofNat 64 (104 * tl.length) =
        p + BitVec.ofNat 64 (104 * (tl.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 104 * tl.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 104 + 104 * tl.length < 2 ^ 64),
        Nat.mod_eq_of_lt hlen]; omega
    rw [List.cons_append, hcons, hcons, ih, hadd, sepConj_assoc, List.length_cons]

theorem protoMessageKeySliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mks : List ProtoMessageKeyData) (mk : ProtoMessageKeyData) (p : BitVec 64)
    (hlen : 104 * mks.length < 2 ^ 64) :
    ProtoMessageKeySliceOwn block p dq (mks ++ [mk]) =
      (ProtoMessageKeySliceOwn block p dq mks ∗
        ProtoMessageKeyOwn block (p + BitVec.ofNat 64 (104 * mks.length)) dq mk) :=
  sliceOwn104_append (fun q x => ProtoMessageKeyOwn block q dq x)
    (fun q xs => ProtoMessageKeySliceOwn block q dq xs) (fun _ => rfl) (fun _ _ _ => rfl) mks mk p hlen

theorem protoChainSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chs : List ProtoChainData) (ch : ProtoChainData) (p : BitVec 64)
    (hlen : 104 * chs.length < 2 ^ 64) :
    ProtoChainSliceOwn block p dq (chs ++ [ch]) =
      (ProtoChainSliceOwn block p dq chs ∗
        ProtoChainOwn block (p + BitVec.ofNat 64 (104 * chs.length)) dq ch) :=
  sliceOwn104_append (fun q x => ProtoChainOwn block q dq x)
    (fun q xs => ProtoChainSliceOwn block q dq xs) (fun _ => rfl) (fun _ _ _ => rfl) chs ch p hlen

@[expose] def RelocAny (P : BitVec 64 → SepProp) (dq : Dfrac) (n : Nat) : Prop :=
  ∀ src : BitVec 64,
    P src ⊢ ∃ₛ bs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst dq bs ∗ H ⊢ P dst)⌝ ∗
      ptsTo src dq bs ∗ H

private theorem relocAny_to_relocAt {P : BitVec 64 → SepProp} {dq : Dfrac} {n : Nat}
    (h : RelocAny P dq n) : RelocAt P dq n := by
  intro src dst hdst
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_elim fun H => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => pure_sepConj_intro_left hl ?_
  exact sepConj_mono_right _ (sepImp_intro (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hr dst hdst)))

theorem relocAny_ptsTo (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAny (fun p => ptsTo p dq bs) dq bs.length := fun src => by
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ emp)
    (sepExists_intro (fun raw => ∃ₛ H, ⌜raw.length = bs.length ∧
      ∀ dst : BitVec 64, dst.toNat + bs.length ≤ 2 ^ 64 → (ptsTo dst dq raw ∗ H ⊢ ptsTo dst dq bs)⌝ ∗
      ptsTo src dq raw ∗ H) bs))
  rw [sepConj_emp]
  exact pure_sepConj_intro_left ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩ Entails.rfl

private theorem relocAny_pure {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp} (h : RelocAny P dq n) :
    RelocAny (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) dq n := fun src =>
  pure_sepConj_elim_left fun _ => Entails.trans (h src) (sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun dst hdst => pure_sepConj_intro_left hdst (hr dst hdst)⟩ Entails.rfl)

private theorem relocAny_frame_r {dq : Dfrac} {n : Nat} {P : BitVec 64 → SepProp}
    (F : SepProp) (h : RelocAny P dq n) : RelocAny (fun p => P p ∗ F) dq n := fun src => by
  refine Entails.trans (sepConj_mono_left F (h src)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_mono fun bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => Entails.trans ?_ (sepExists_intro _ (H ∗ F))
  exact pure_sepConj_intro_left ⟨hl, fun dst hdst => by rw [← sepConj_assoc]; exact sepConj_mono_left F (hr dst hdst)⟩ Entails.rfl

theorem relocAny_exists {dq : Dfrac} {α : Type} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, RelocAny (F x) dq n) : RelocAny (fun p => ∃ₛ x, F x p) dq n := fun src =>
  sepExists_elim fun x => Entails.trans (h x src) (sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun dst hdst => Entails.trans (hr dst hdst) (sepExists_intro (fun y => F y dst) x)⟩ Entails.rfl)

theorem relocAny_congr {dq : Dfrac} {n : Nat} {P Q : BitVec 64 → SepProp}
    (heq : ∀ p, P p = Q p) (h : RelocAny P dq n) : RelocAny Q dq n := fun src => by
  rw [← heq src]
  exact Entails.trans (h src) (sepExists_mono fun _ => sepExists_mono fun _ =>
    pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun dst hdst => heq dst ▸ hr dst hdst⟩ Entails.rfl)

theorem relocAny_pair {dq : Dfrac} {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (hn : n1 + n2 ≤ 2 ^ 64) (h1 : RelocAny P1 dq n1) (h2 : RelocAny P2 dq n2) :
    RelocAny (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) dq (n1 + n2) := fun src => by
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun H2 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm :
    ((ptsTo src dq bs1 ∗ H1) ∗
      (⌜bs2.length = n2 ∧ ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst dq bs2 ∗ H2 ⊢ P2 dst)⌝ ∗
        ptsTo (src + BitVec.ofNat 64 n1) dq bs2 ∗ H2)) =
    (⌜bs2.length = n2 ∧ ∀ dst : BitVec 64, dst.toNat + n2 ≤ 2 ^ 64 → (ptsTo dst dq bs2 ∗ H2 ⊢ P2 dst)⌝ ∗
      (ptsTo src dq bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) dq bs2) ∗ (H1 ∗ H2)))) ?_
  refine pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have happ_src := (ptsTo_append (addr := src) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum).symm
  rw [hl1] at happ_src
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ (H1 ∗ H2))
    (sepExists_intro (fun bs => ∃ₛ H, ⌜bs.length = n1 + n2 ∧
      ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
        (ptsTo dst dq bs ∗ H ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1))⌝ ∗
      ptsTo src dq bs ∗ H) (bs1 ++ bs2)))
  rw [happ_src]
  refine pure_sepConj_intro_left ⟨by simp [hl1, hl2], fun dst hdst => ?_⟩ Entails.rfl
  have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
    by_cases hn2 : n2 = 0
    · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
  have happ_dst := ptsTo_append (addr := dst) (dq := dq) (bs1 := bs1) (bs2 := bs2) hsum
  rw [hl1] at happ_dst; rw [happ_dst]
  exact Entails.trans (Entails.of_eq (by sep_perm))
    (Entails.trans (sepConj_mono_left _ (hr1 dst (by omega))) (sepConj_mono_right _ (hr2 _ hdst2)))

private theorem relocAny_hdr24 (dq : Dfrac) (w0 w1 w2 : BitVec 64) :
    RelocAny (fun p => ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2) dq 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  refine relocAny_congr (fun _ => by rw [hl, hl]; exact sepConj_assoc _ _ _)
    (relocAny_pair (by simp) (relocAny_pair (by simp) (relocAny_ptsTo dq (leBytes64 w0))
      (relocAny_ptsTo dq (leBytes64 w1))) (relocAny_ptsTo dq (leBytes64 w2)))

private theorem relocAny_vec24 {dq : Dfrac} (w0 w1 w2 : BitVec 64) (Q : Prop) (Rest : SepProp) :
    RelocAny (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ Q⌝ ∗
      ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2 ∗ Rest) dq 24 := fun src => by
  refine pure_sepConj_elim_left fun ⟨_, hq⟩ => ?_
  have ha : ∀ p, (ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2 ∗ Rest) =
      ((ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1 ∗ ptsToU64 (p + 16#64) dq w2) ∗ Rest) :=
    fun _ => by simp only [sepConj_assoc]
  rw [ha src]
  refine Entails.trans (relocAny_frame_r Rest (relocAny_hdr24 dq w0 w1 w2) src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  exact pure_sepConj_intro_left ⟨hl, fun dst hdst =>
    pure_sepConj_intro_left ⟨hdst, hq⟩ (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))⟩ Entails.rfl

theorem relocAny_vecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAny (fun p => RustVecU8Own block p dq bs) dq 24 :=
  relocAny_exists fun _ => relocAny_exists fun _ => relocAny_vec24 _ _ _ _ _

private theorem relocAny_protoMessageKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mk : ProtoMessageKeyData) : RelocAny (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 := by
  refine relocAny_exists fun pad => fun src => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have hl32 : (leBytes32 mk.index).length = 4 := by simp
  have h104 := relocAny_pair (by simp [hl32])
    (relocAny_pair (by simp [hl32])
      (relocAny_pair (by decide)
        (relocAny_pair (by decide)
          (relocAny_pair (by decide) (relocAny_vecU8 block dq mk.cipherKey) (relocAny_vecU8 block dq mk.macKey))
          (relocAny_vecU8 block dq mk.iv))
        (relocAny_vecU8 block dq mk.seed))
      (relocAny_ptsTo dq (leBytes32 mk.index)))
    (hpad ▸ relocAny_ptsTo dq pad : RelocAny (fun q => ptsTo q dq pad) dq 4)
  have ha : ∀ p, (RustVecU8Own block p dq mk.cipherKey ∗ RustVecU8Own block (p + 24#64) dq mk.macKey ∗
      RustVecU8Own block (p + 48#64) dq mk.iv ∗ RustVecU8Own block (p + 72#64) dq mk.seed ∗
      ptsToU32 (p + 96#64) dq mk.index ∗ ptsTo (p + 100#64) dq pad) =
      ((((RustVecU8Own block p dq mk.cipherKey ∗ RustVecU8Own block (p + 24#64) dq mk.macKey) ∗
         RustVecU8Own block (p + 48#64) dq mk.iv) ∗ RustVecU8Own block (p + 72#64) dq mk.seed) ∗
       ptsTo (p + 96#64) dq (leBytes32 mk.index)) ∗
      ptsTo (p + BitVec.ofNat 64 (96 + (leBytes32 mk.index).length)) dq pad := fun p => by
    simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl
  rw [ha src]
  refine Entails.trans (h104 src) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
  simp only [hl32, Nat.reduceAdd]
  exact pure_sepConj_elim_left fun ⟨hl, hr⟩ => pure_sepConj_intro_left ⟨hl, fun dst hdst =>
    pure_sepConj_intro_left ⟨hdst, hpad⟩ (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))⟩ Entails.rfl

theorem reloc_protoMessageKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mk : ProtoMessageKeyData) : RelocAt (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 :=
  relocAny_to_relocAt (relocAny_protoMessageKey block dq mk)

theorem relocAny_mkSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData), 104 * mks.length ≤ 2 ^ 64 →
      RelocAny (fun p => ProtoMessageKeySliceOwn block p dq mks) dq (104 * mks.length)
  | [], _ => relocAny_congr (fun p => ptsTo_nil p dq) (relocAny_ptsTo dq [])
  | mk :: mks, hlen => by
    simp only [List.length_cons] at hlen
    have h := relocAny_pair (by omega) (relocAny_protoMessageKey block dq mk) (relocAny_mkSlice block dq mks (by omega))
    refine relocAny_congr (fun _ => rfl) ?_
    rwa [show 104 + 104 * mks.length = 104 * (mks.length + 1) by omega] at h

private theorem relocAny_vecMk (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mks : List ProtoMessageKeyData) : RelocAny (fun p => VecProtoMessageKeyOwn block p dq mks) dq 24 :=
  relocAny_exists fun _ => relocAny_exists fun _ => relocAny_vec24 _ _ _ _ _

private theorem relocAny_optChainKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoChainKeyData) : RelocAny (fun p => OptProtoChainKeyOwn block p dq opt) dq 32 := by
  cases opt with
  | none =>
    refine relocAny_exists fun tail => fun src => pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := relocAny_pair (by decide) (relocAny_ptsTo dq (leBytes64 vecNoneNicheWord))
      (hlen ▸ relocAny_ptsTo dq tail : RelocAny (fun q => ptsTo q dq tail) dq 24) src
    exact Entails.trans h (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ =>
      pure_sepConj_intro_left ⟨hl, fun dst hdst => pure_sepConj_intro_left ⟨hdst, hlen⟩ (hr dst hdst)⟩ Entails.rfl)
  | some ck =>
    refine relocAny_exists fun pad => fun src => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have hl32 : (leBytes32 ck.index).length = 4 := by simp
    have h32 := relocAny_pair (by simp [hl32])
      (relocAny_pair (by simp [hl32]) (relocAny_vecU8 block dq ck.key) (relocAny_ptsTo dq (leBytes32 ck.index)))
      (hpad ▸ relocAny_ptsTo dq pad : RelocAny (fun q => ptsTo q dq pad) dq 4)
    have ha : ∀ p, (RustVecU8Own block p dq ck.key ∗ ptsToU32 (p + 24#64) dq ck.index ∗ ptsTo (p + 28#64) dq pad) =
        ((RustVecU8Own block p dq ck.key ∗ ptsTo (p + 24#64) dq (leBytes32 ck.index)) ∗
         ptsTo (p + BitVec.ofNat 64 (24 + (leBytes32 ck.index).length)) dq pad) := fun p => by
      simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl
    rw [ha src]
    refine Entails.trans (h32 src) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    simp only [hl32, Nat.reduceAdd]
    exact pure_sepConj_elim_left fun ⟨hl, hr⟩ => pure_sepConj_intro_left ⟨hl, fun dst hdst =>
      pure_sepConj_intro_left ⟨hdst, hpad⟩ (Entails.trans (hr dst hdst) (Entails.of_eq (ha dst).symm))⟩ Entails.rfl

theorem relocAny_protoChain (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (ch : ProtoChainData) : RelocAny (fun p => ProtoChainOwn block p dq ch) dq 104 :=
  relocAny_congr (fun _ => by unfold ProtoChainOwn; simp only [Nat.reduceAdd, sepConj_assoc])
    (relocAny_pure (relocAny_pair (by decide)
      (relocAny_pair (by decide)
        (relocAny_pair (by decide) (relocAny_vecU8 block dq ch.senderRatchetKey)
          (relocAny_vecU8 block dq ch.senderRatchetKeyPrivate))
        (relocAny_vecMk block dq ch.messageKeys))
      (relocAny_optChainKey block dq ch.chainKey)))

theorem relocAny_chainSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (chs : List ProtoChainData), 104 * chs.length ≤ 2 ^ 64 →
      RelocAny (fun p => ProtoChainSliceOwn block p dq chs) dq (104 * chs.length)
  | [], _ => relocAny_congr (fun p => ptsTo_nil p dq) (relocAny_ptsTo dq [])
  | ch :: chs, hlen => by
    simp only [List.length_cons] at hlen
    have h := relocAny_pair (by omega) (relocAny_protoChain block dq ch) (relocAny_chainSlice block dq chs (by omega))
    refine relocAny_congr (fun _ => rfl) ?_
    rwa [show 104 + 104 * chs.length = 104 * (chs.length + 1) by omega] at h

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
  have step : ∀ k, (raw.drop k).take 16 ++ raw.drop (k + 16) = raw.drop k := fun k => by simp
  rw [step 80, step 64, step 48, step 32, step 16]; exact (List.take_append_drop 16 raw).symm

theorem ptsTo_chunks_104 (p : BitVec 64) (dq : Dfrac)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16)
    (h3 : c3.length = 16) (h4 : c4.length = 16) (h5 : c5.length = 16) (h6 : c6.length = 8) :
    ptsTo p dq (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) =
      (ptsTo p dq c0 ∗ ptsTo (p + 16#64) dq c1 ∗ ptsTo (p + 32#64) dq c2 ∗
       ptsTo (p + 48#64) dq c3 ∗ ptsTo (p + 64#64) dq c4 ∗ ptsTo (p + 80#64) dq c5 ∗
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
      (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗ ptsToUninit (dst + 32#64) 16 ∗
       ptsToUninit (dst + 48#64) 16 ∗ ptsToUninit (dst + 64#64) 16 ∗
       ptsToUninit (dst + 80#64) 16 ∗ ptsToUninit (dst + 96#64) 8) := by
  have h0 : ptsToUninit dst 104 = ptsToUninit (dst + 0#64) (104 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split_at dst 0 16 104 (by omega) hdst, uninit_split_at dst 16 16 104 (by omega) hdst,
      uninit_split_at dst 32 16 104 (by omega) hdst, uninit_split_at dst 48 16 104 (by omega) hdst,
      uninit_split_at dst 64 16 104 (by omega) hdst, uninit_split_at dst 80 16 104 (by omega) hdst,
      BitVec.add_zero]

theorem madd_104_eq (bufPtr : BitVec 64) (len : Nat) (hlen : 104 * len < 2 ^ 64) :
    bufPtr + BitVec.ofNat 64 len * 104#64 = bufPtr + BitVec.ofNat 64 (104 * len) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  change (len * 104) % 2 ^ 64 = (104 * len) % 2 ^ 64; rw [Nat.mul_comm]

theorem pack_empty_vec_u8 {block : BitVec 64 → Nat → SepProp} {hdrPtr bufPtr : BitVec 64}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hne : bufPtr ≠ 0#64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
      RustVecU8Own block hdrPtr .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ bp,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ c ∧ c < 2 ^ 63 ∧
      bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdrPtr + 8#64) .full bp ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
    (if c = 0 then emp else ptsTo bp .full [] ∗
      (if (Dfrac.full : Dfrac) = .full then ptsToUninit (bp + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
        (c - ([] : List (BitVec 8)).length) ∗ block bp c else emp))) 0)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, by decide, hne, Nat.le_of_lt bufPtr.isLt⟩ Entails.rfl

/-! ## 3. `handshakeMessageMergeChainAtom` Saved Frame -/

def chainMergeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  Nat.max (224 + cliBytesMergeSubStack m) pops.callStack

theorem chainMergeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    160 + m.mallocStackNeed ≤ chainMergeSubStack m pops ∧
    224 + cliBytesMergeSubStack m ≤ chainMergeSubStack m pops ∧
    pops.callStack ≤ chainMergeSubStack m pops := by
  have hdec := (cliBytesMergeSubStack_bounds m).2.2.1
  have h1 := Nat.le_max_left (224 + cliBytesMergeSubStack m) pops.callStack
  exact ⟨Nat.le_trans (by omega) h1, h1, Nat.le_max_right _ _⟩

theorem chainMergeSubStack_congr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m1 m2 : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hm : m1.mallocStackNeed = m2.mallocStackNeed) (hr : m1.reallocStackNeed = m2.reallocStackNeed)
    (hf : m1.freeStackNeed = m2.freeStackNeed) :
    chainMergeSubStack m1 pops = chainMergeSubStack m2 pops := by
  unfold chainMergeSubStack cliBytesMergeSubStack; rw [hm, hr, hf]

theorem chainMergeSubStack_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) :
    chainMergeSubStack m pops ≤
      464 + pops.callStack + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed := by
  unfold chainMergeSubStack cliBytesMergeSubStack
  have h1 : Nat.max m.reallocStackNeed m.freeStackNeed ≤ m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have h2 : Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) ≤
      m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have h3 : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

@[expose] def ChainMergeSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 240#64 ∧ r.x29 = (rb.sp - 240#64) + 160#64 ∧
  r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧ SimdCsEq rb r

theorem chainMergeSavedRegs_upd {rb r1 : MachineRegs} (r2 : MachineRegs)
    (hs : ChainMergeSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 240#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 240#64) + 160#64 := by rfl)
    (hx26 : r2.x26 = r1.x26 := by rfl) (hx27 : r2.x27 = r1.x27 := by rfl) (hx28 : r2.x28 = r1.x28 := by rfl)
    (h8 : r2.simd.v8 = r1.simd.v8 := by rfl) (h9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    ChainMergeSavedRegs rb r2 := by
  rcases hs with ⟨_, _, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hsp, hx29, hx26.trans e26, hx27.trans e27, hx28.trans e28,
    (congrArg (BitVec.truncate 64) h8).trans d8, (congrArg (BitVec.truncate 64) h9).trans d9,
    (congrArg (BitVec.truncate 64) h10).trans d10, (congrArg (BitVec.truncate 64) h11).trans d11,
    (congrArg (BitVec.truncate 64) h12).trans d12, (congrArg (BitVec.truncate 64) h13).trans d13,
    (congrArg (BitVec.truncate 64) h14).trans d14, (congrArg (BitVec.truncate 64) h15).trans d15⟩

theorem chainMergeSavedRegs_after_call {rb rPre rCall rPost : MachineRegs}
    (hs : ChainMergeSavedRegs rb rPre) (hcs : CalleeSavedPreserved rCall rPost)
    (hsp : rCall.sp = rb.sp - 240#64 := by rfl) (hx29 : rCall.x29 = (rb.sp - 240#64) + 160#64 := by rfl)
    (hx26 : rCall.x26 = rPre.x26 := by rfl) (hx27 : rCall.x27 = rPre.x27 := by rfl)
    (hx28 : rCall.x28 = rPre.x28 := by rfl) (hsimd : rPre.simd = rCall.simd := by rfl) :
    ChainMergeSavedRegs rb rPost := by
  rcases hs with ⟨_, _, e26, e27, e28, hsc⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x29_eq.trans hx29,
    hcs.x26_eq.trans (hx26.trans e26), hcs.x27_eq.trans (hx27.trans e27),
    hcs.x28_eq.trans (hx28.trans e28), simdCsEq_step hsc hcs hsimd⟩

theorem chainMergeSavedRegs_csp {rb rPre rEnd : MachineRegs}
    (hs : ChainMergeSavedRegs rb rPre)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rb.x25 := by rfl) (hx26 : rEnd.x26 = rPre.x26 := by rfl)
    (hx27 : rEnd.x27 = rPre.x27 := by rfl) (hx28 : rEnd.x28 = rPre.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd = rPre.simd := by rfl) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25,
    hx26.trans e26, hx27.trans e27, hx28.trans e28, hx29, hsp,
    (congrArg (fun s => s.v8.truncate 64) hsimd).trans d8, (congrArg (fun s => s.v9.truncate 64) hsimd).trans d9,
    (congrArg (fun s => s.v10.truncate 64) hsimd).trans d10, (congrArg (fun s => s.v11.truncate 64) hsimd).trans d11,
    (congrArg (fun s => s.v12.truncate 64) hsimd).trans d12, (congrArg (fun s => s.v13.truncate 64) hsimd).trans d13,
    (congrArg (fun s => s.v14.truncate 64) hsimd).trans d14, (congrArg (fun s => s.v15.truncate 64) hsimd).trans d15⟩

@[expose] def ChainMergeSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 240#64) subStack ∗
  ptsTo ((rb.sp - 240#64) + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 ((rb.sp - 240#64) + 176#64) .full rb.x25 ∗
  ptsToUninit ((rb.sp - 240#64) + 184#64) 8 ∗
  ptsTo ((rb.sp - 240#64) + 192#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 240#64) + 208#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 240#64) + 224#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem sp_sub240_bound {sp : BitVec 64} {sub : Nat} (h : 240 + sub ≤ sp.toNat) :
    (sp - 240#64).toNat + 240 ≤ 2 ^ 64 := by bv_omega

theorem sp_sub240_aligned {sp : BitVec 64} {sub : Nat}
    (hal : sp.toNat % 16 = 0) (_h : 240 + sub ≤ sp.toNat) :
    (sp - 240#64).toNat % 16 = 0 := by bv_omega

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
