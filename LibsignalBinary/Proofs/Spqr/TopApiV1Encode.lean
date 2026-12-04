/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# SPQR v1.6.0 `spqr::recv` V1 Success Encode & Cleanup (`+0xa88 .. +0xb6c`, `TopApiV1Encode`)

Provides shared tail-frame combinators, stack/byte-chunk split lemmas, and machine-code
verification of `spqr::recv` from `+0xa88` (`14`-chunk SIMD assembly -> `encode_to_vec` ->
empty-key filter -> `drop_pq_state` -> optional `vn` dealloc -> `+0x370`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Encode

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_comm sepConj_mono sepExists_intro sepExists_elim
  sepExists_sepConj_left pure_sepConj_intro_left bupd_frame_l bupd_frame_r)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Epoch Chain VersionNegotiationPB PqRatchetState
  V1State States MsgPreamble V1Recv spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pbToPqRatchetState recv)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn
  ChainOwn ChainPBOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn V1StatePBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec_frameX16
  pqRatchetEncodeToVecSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable add_ofNat_bound relocatable_spqrByteVecOwn
  bytes_split_16 bytes_eq_leBytes64 ptsTo_80_split_add ptsTo_128_split_add)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn reaches_materialize_4th)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props ofNat64_ne_zero_of_pos)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_off simd_stepN
  reaches_unpack_budget_4th reaches_unpack_drop_4th)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps recvStackNeed recvPhysNeed
  recvSlotsNeed recv_encode_len_lt)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn RecvAt370)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (optVnWordOwn_drop_lt1 optVnWordOwn_prep_dealloc)

attribute [local simp]
  pqRatchetEncodeToVecSpec_frameX16 pqRatchetEncodeToVecSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  word128OfBytesLE_leBytes128

/-! ## 1. Tail Combinators, Saved-Register Bundle, & Byte-Chunk Split Helpers -/

theorem reaches_entails_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ∗ R) (hpq : P ⊢ Q)
    (hk : Reaches onExit pc (A ∗ B ∗ Q ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (Entails.trans hperm (sepConj_mono hpq Entails.rfl)))) hk

theorem reaches_focus_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ∗ R) (hk : Reaches onExit pc (A ∗ B ∗ P ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_entails_4th hperm Entails.rfl hk

theorem reaches_exists_4th {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {Body : α → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (A ∗ B ∗ Body x ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ (∃ₛ x : α, Body x) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ (∃ₛ x : α, Body x) ∗ R) ⊢ ((∃ₛ x : α, Body x) ∗ (A ∗ B ∗ R))) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x)

theorem reaches_pure_4th {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B P R : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ P ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ (⌜φ⌝ ∗ P) ∗ R) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ (⌜φ⌝ ∗ P) ∗ R) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ P ∗ R)))
    (Reaches.pure_left hk)

theorem reaches_pure_head_4th {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ Tail) post) :
    Reaches onExit pc (A ∗ B ∗ ⌜φ⌝ ∗ Tail) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ ⌜φ⌝ ∗ Tail) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ Tail)))
    (Reaches.pure_left hk)

theorem reaches_reloc_at {sz : Nat} {P : BitVec 64 → SepProp}
    {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {A B Tail R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ptr ∗ R) (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (A ∗ B ∗ ptsTo ptr .full bs ∗ H ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post := by
  refine reaches_entails_4th hperm (hrel ptr hbnd) ?_
  refine reaches_exists_4th fun bs => reaches_exists_4th fun H => ?_
  simp only [sepConj_assoc]
  exact reaches_pure_head_4th fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

theorem reaches_materialize_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (ptr : BitVec 64) (sz : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ ptsToUninit ptr sz ∗ R)
    (hk : ∀ (bs : List (BitVec 8)), bs.length = sz →
      Reaches onExit pc (A ∗ B ∗ ptsTo ptr .full bs ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post := by
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    (reaches_materialize_4th (C := emp) (rest := R) ptr sz fun bs hbs => ?_)
  · rw [emp_sepConj]; exact hperm
  · refine Reaches.mono_pre ?_ (hk bs hbs)
    rw [emp_sepConj]; exact Entails.rfl

theorem reaches_bupd_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ P ∗ R) (hb : P ⊢ |==> Q)
    (hk : Reaches onExit pc (A ∗ B ∗ Q ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post := by
  refine Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm)) ?_
  refine Reaches.bupd_left ?_ hk
  exact Entails.trans
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (Entails.trans (sepConj_mono hb Entails.rfl) (bupd_frame_r _ _))))
    (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem reaches_forget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (ptr : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    {post : BitVec 64 → SepProp} (hperm : Tail ⊢ ptsTo ptr .full bs ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit ptr n ∗ R) post)
    (hlen : bs.length = n := by simp [leBytes64, leBytes128]) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_bupd_4th hperm (hlen ▸ ptsTo_uninit_of_full ptr bs) hk

theorem reaches_forget_u64_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (ptr : BitVec 64) {w : BitVec 64}
    {post : BitVec 64 → SepProp} (hperm : Tail ⊢ ptsToU64 ptr .full w ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit ptr 8 ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_bupd_4th hperm (ptsTo_uninit_of_full ptr (leBytes64 w)) hk

theorem reaches_merge_uninit_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (b o o2 : BitVec 64) (n1 n2 m : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ (ptsToUninit (b + o) n1 ∗ ptsToUninit (b + o2) n2) ∗ R)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit (b + o) m ∗ R) post)
    (hn : n1 + n2 = m := by rfl) (ho : o + BitVec.ofNat 64 n1 = o2 := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  reaches_entails_4th hperm (Entails.of_eq (split_uninit_off b o o2 n1 n2 m hn ho h64).symm) hk

theorem spF_align16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hbnd : 0x1380 ≤ sp.toNat) :
    (sp - 0x1380#64).toNat % 16 = 0 := by
  have hf : (0x1380#64 : BitVec 64).toNat = 0x1380 := rfl
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hf]; omega), hf]; omega

theorem not_decide_isPanic {b : Bool} (h : (!b) = true) : (!decide (b = true)) = true := by
  cases b <;> simp_all

def RecvFrameRegsSaved (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 0x50#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 0x40#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 0x30#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 0x20#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 0x10#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem recvFrameSavedOwn_eq (rb : MachineRegs) (stackNeed : Nat) :
    RecvFrameSavedOwn rb stackNeed =
      (StackBelow (rb.sp - 0x1380#64) (stackNeed - 0x1380) ∗ RecvFrameRegsSaved rb) := by
  unfold RecvFrameSavedOwn RecvFrameRegsSaved; sep_perm

theorem ptsTo_pair64 (ptr : BitVec 64) (a b : BitVec 64) :
    ptsTo ptr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 ptr .full a ∗ ptsToU64 (ptr + 8#64) .full b) := by
  rw [ptsTo_append (by simp [leBytes64]), (by simp [leBytes64] : (leBytes64 a).length = 8)]; rfl

theorem ptsTo_24_split_16_8_ptr (ptr : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo ptr .full bs =
      (ptsTo ptr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (ptr + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0))) := by
  have h16 := bytes_split_16 (bs := bs) (by omega)
  have h8 := bytes_eq_leBytes64 (bs := bs.drop 16) (by simp [h])
  conv_lhs => rw [h16, h8]
  rw [ptsTo_append (by simp [leBytes128, leBytes64]),
      (by simp [leBytes128] : (leBytes128 (word128OfBytesLE bs 0)).length = 16)]

theorem ptsTo_24_split_16_8 (b o o16 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 24) (ho16 : o + 16#64 = o16 := by decide) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + o16) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0))) := by
  rw [ptsTo_24_split_16_8_ptr (b + o) h, (by subst ho16; bv_omega : (b + o) + 16#64 = b + o16)]

theorem ptsTo_24_split_8_8_8_ptr (ptr : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo ptr .full bs =
      (ptsTo ptr .full (leBytes64 (word64OfBytesLE (bs.take 8) 0)) ∗
       ptsTo (ptr + 8#64) .full (leBytes64 (word64OfBytesLE ((bs.drop 8).take 8) 0)) ∗
       ptsTo (ptr + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0))) := by
  have hd16 : bs.drop 16 = (bs.drop 8).drop 8 := by rw [List.drop_drop]
  have hbs : bs = leBytes64 (word64OfBytesLE (bs.take 8) 0) ++
      (leBytes64 (word64OfBytesLE ((bs.drop 8).take 8) 0) ++
       leBytes64 (word64OfBytesLE (bs.drop 16) 0)) := by
    rw [← bytes_eq_leBytes64 (by simp [h]), ← bytes_eq_leBytes64 (by simp [h]),
        ← bytes_eq_leBytes64 (by simp [h]), hd16,
        List.take_append_drop 8 (bs.drop 8), List.take_append_drop 8 bs]
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [leBytes64]), (by simp [leBytes64] : (leBytes64 _).length = 8),
      ptsTo_append (by simp [leBytes64]), (by simp [leBytes64] : (leBytes64 _).length = 8),
      (by bv_omega : (ptr + 8#64) + 8#64 = ptr + 16#64)]

theorem ptsTo_24_split_8_8_8 (b o o8 o16 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 24) (ho8 : o + 8#64 = o8 := by decide) (ho16 : o + 16#64 = o16 := by decide) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes64 (word64OfBytesLE (bs.take 8) 0)) ∗
       ptsTo (b + o8) .full (leBytes64 (word64OfBytesLE ((bs.drop 8).take 8) 0)) ∗
       ptsTo (b + o16) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0))) := by
  rw [ptsTo_24_split_8_8_8_ptr (b + o) h,
      (by subst ho8; bv_omega : (b + o) + 8#64 = b + o8),
      (by subst ho16; bv_omega : (b + o) + 16#64 = b + o16)]

theorem ptsTo_224_split_at (b o o10 o20 o30 o40 o50 o60 o70 o80 o90 oa0 ob0 oc0 od0 : BitVec 64)
    {bs : List (BitVec 8)} (h : bs.length = 224)
    (h10 : o + 0x10#64 = o10 := by rfl) (h20 : o + 0x20#64 = o20 := by rfl)
    (h30 : o + 0x30#64 = o30 := by rfl) (h40 : o + 0x40#64 = o40 := by rfl)
    (h50 : o + 0x50#64 = o50 := by rfl) (h60 : o + 0x60#64 = o60 := by rfl)
    (h70 : o + 0x70#64 = o70 := by rfl) (h80 : o + 0x80#64 = o80 := by rfl)
    (h90 : o + 0x90#64 = o90 := by rfl) (ha0 : o + 0xa0#64 = oa0 := by rfl)
    (hb0 : o + 0xb0#64 = ob0 := by rfl) (hc0 : o + 0xc0#64 = oc0 := by rfl)
    (hd0 : o + 0xd0#64 = od0 := by rfl) :
    ptsTo (b + o) .full bs =
      ((ptsTo (b + o) .full (leBytes128 (word128OfBytesLE (bs.take 128) 0)) ∗
        ptsTo (b + o10) .full (leBytes128 (word128OfBytesLE (bs.take 128) 16)) ∗
        ptsTo (b + o20) .full (leBytes128 (word128OfBytesLE (bs.take 128) 32)) ∗
        ptsTo (b + o30) .full (leBytes128 (word128OfBytesLE (bs.take 128) 48)) ∗
        ptsTo (b + o40) .full (leBytes128 (word128OfBytesLE (bs.take 128) 64)) ∗
        ptsTo (b + o50) .full (leBytes128 (word128OfBytesLE (bs.take 128) 80)) ∗
        ptsTo (b + o60) .full (leBytes128 (word128OfBytesLE (bs.take 128) 96)) ∗
        ptsTo (b + o70) .full (leBytes128 (word128OfBytesLE (bs.take 128) 112))) ∗
       (ptsTo (b + o80) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 0)) ∗
        ptsTo (b + o90) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 16)) ∗
        ptsTo (b + oa0) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 32)) ∗
        ptsTo (b + ob0) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 48)) ∗
        ptsTo (b + oc0) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 80) 64))) ∗
       ptsTo (b + od0) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  subst h10 h20 h30 h40 h50 h60 h70 h80 h90 ha0 hb0 hc0 hd0
  have ht128 : (bs.take 128).length = 128 := by simp [h]
  have ht80 : ((bs.drop 128).take 80).length = 80 := by simp [h]
  have hd208 : (bs.drop 208).length = 16 := by simp [h]
  have hbs : bs = bs.take 128 ++ (((bs.drop 128).take 80) ++ bs.drop 208) := by
    have hd : (bs.drop 128).drop 80 = bs.drop 208 := by rw [List.drop_drop]
    rw [← hd, List.take_append_drop 80 (bs.drop 128), List.take_append_drop 128 bs]
  have h16_last : bs.drop 208 = leBytes128 (word128OfBytesLE (bs.drop 208) 0) := by
    have hs := bytes_split_16 (bs := bs.drop 208) (by rw [hd208])
    have hnil : (bs.drop 208).drop 16 = [] := List.drop_eq_nil_of_le (by rw [hd208])
    rw [hnil, List.append_nil] at hs; exact hs
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [ht128, ht80, hd208]), ht128, (by bv_omega : (b + o) + 128#64 = b + (o + 0x80#64)),
      ptsTo_append (by simp [ht80, hd208]), ht80, (by bv_omega : (b + (o + 0x80#64)) + 80#64 = b + (o + 0xd0#64)),
      ptsTo_128_split_add b o ht128, ptsTo_80_split_add b (o + 0x80#64) ht80]
  conv_lhs => rw [h16_last]
  simp only [BitVec.add_assoc]; rfl

theorem zext_trunc32_dropPre (dropPre : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if dropPre then 1#64 else 0#64)) =
      (if dropPre then 1#64 else 0#64) := by cases dropPre <;> rfl

theorem efp_sub_88_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x88#64 = (e.rb.sp - 0x1380#64) + 0x1298#64 := by dsimp only [RecvEnv.fp]; bv_omega
theorem efp_sub_30_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x30#64 = (e.rb.sp - 0x1380#64) + 0x12f0#64 := by dsimp only [RecvEnv.fp]; bv_omega
theorem efp_sub_20_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x20#64 = (e.rb.sp - 0x1380#64) + 0x1300#64 := by dsimp only [RecvEnv.fp]; bv_omega

theorem simd_of_eq {rb r1 r2 : MachineRegs} (h : SimdD8To15Eq rb r1)
    (hd8 : r2.simd.v8 = r1.simd.v8 := by rfl) (hd9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (hd10 : r2.simd.v10 = r1.simd.v10 := by rfl) (hd11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (hd12 : r2.simd.v12 = r1.simd.v12 := by rfl) (hd13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (hd14 : r2.simd.v14 = r1.simd.v14 := by rfl) (hd15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    SimdD8To15Eq rb r2 :=
  ⟨hd8 ▸ h.d8_eq, hd9 ▸ h.d9_eq, hd10 ▸ h.d10_eq, hd11 ▸ h.d11_eq,
   hd12 ▸ h.d12_eq, hd13 ▸ h.d13_eq, hd14 ▸ h.d14_eq, hd15 ▸ h.d15_eq⟩

private theorem sn_step {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem sn_bounds {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    d.deallocSN ≤ recvStackNeed d - 0x1380 ∧ d.dropPqSN ≤ recvStackNeed d - 0x1380 ∧
    d.dropStatesSN ≤ recvStackNeed d - 0x1380 ∧ d.dropChainSN ≤ recvStackNeed d - 0x1380 ∧
    d.dropPbInnerSN ≤ recvStackNeed d - 0x1380 ∧ d.encSN ≤ recvStackNeed d - 0x1380 ∧
    d.statesIntoPbSN ≤ recvStackNeed d - 0x1380 ∧ d.chainIntoPbSN ≤ recvStackNeed d - 0x1380 ∧
    d.chainRecvKeySN ≤ recvStackNeed d - 0x1380 ∧ d.chainAddEpochSN ≤ recvStackNeed d - 0x1380 ∧
    d.chainFromSN ≤ recvStackNeed d - 0x1380 ∧ d.statesRecvSN ≤ recvStackNeed d - 0x1380 ∧
    d.statesFromPbSN ≤ recvStackNeed d - 0x1380 ∧ d.msgDeserSN ≤ recvStackNeed d - 0x1380 := by
  unfold recvStackNeed; rw [Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _ | apply sn_step

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv encodeState
  PreSlotOwn OptVnWordOwn StatesOwn ChainOwn V1StatePBOwn ChainPBOwn PqRatchetStatePBOwn
  States.into_pb Chain.intoPb

@[expose] def recvFinishCost {F : ShaCompress}
    (rkCost : Chain → Epoch → BitVec 32 → Nat) (stPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chPbCost : Chain → Nat) (encCost : PqRatchetState → Nat)
    (mp : MsgPreamble) (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) : Nat :=
  rkCost ch1 (mp.epoch - 1#64) mp.index +
  match ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
  | .error _ => 0
  | .ok (ch2, _) =>
    stPbCost rOut.state + chPbCost ch2 +
    encCost (pbToPqRatchetState {
      inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })

private theorem uninit_merge_b4c (b : BitVec 64) :
    (ptsToUninit (b + 0x190#64) 0x240 ∗ ptsToUninit (b + 0x3d0#64) 0x3a0 ∗
      ptsToUninit (b + 0x770#64) 0x20 ∗ ptsToUninit (b + 0x790#64) 0x160 ∗
      ptsToUninit (b + 0x8f0#64) 0x260 ∗ ptsToUninit (b + 0xb50#64) 16 ∗
      ptsToUninit (b + 0xb60#64) 8 ∗ ptsToUninit (b + 0xb68#64) 200 ∗
      ptsToUninit (b + 0xc30#64) (0x1298 - 0xc30) ∗ ptsToUninit (b + 0x1298#64) 0x58 ∗
      ptsToUninit (b + 0x12f0#64) 16 ∗ ptsToUninit (b + 0x1300#64) 8 ∗
      ptsToUninit (b + 0x1308#64) 24) = ptsToUninit (b + 0x190#64) (0x1320 - 0x190) := by
  conv_rhs =>
    rw [split_uninit_off b 0x190#64 0x3d0#64 0x240 (0x1320 - 0x3d0) (0x1320 - 0x190),
        split_uninit_off b 0x3d0#64 0x770#64 0x3a0 (0x1320 - 0x770) (0x1320 - 0x3d0),
        split_uninit_off b 0x770#64 0x790#64 0x20 (0x1320 - 0x790) (0x1320 - 0x770),
        split_uninit_off b 0x790#64 0x8f0#64 0x160 (0x1320 - 0x8f0) (0x1320 - 0x790),
        split_uninit_off b 0x8f0#64 0xb50#64 0x260 (0x1320 - 0xb50) (0x1320 - 0x8f0),
        split_uninit_off b 0xb50#64 0xc30#64 0xe0 (0x1320 - 0xc30) (0x1320 - 0xb50),
        split_uninit_off b 0xb50#64 0xb68#64 24 200 0xe0,
        split_uninit_off b 0xb50#64 0xb60#64 16 8 24,
        split_uninit_off b 0xc30#64 0x1298#64 (0x1298 - 0xc30) 0x88 (0x1320 - 0xc30),
        split_uninit_off b 0x1298#64 0x12f0#64 0x58 0x30 0x88,
        split_uninit_off b 0x12f0#64 0x1308#64 24 24 0x30,
        split_uninit_off b 0x12f0#64 0x1300#64 16 8 24]
  simp only [sepConj_assoc]

/-! ## 2. Drops & VN Deallocation `+0xb4c .. +0xb6c` (`recv_at_b4c`) -/

set_option maxHeartbeats 400000 in
private theorem recv_at_b4c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h370 : ∀ cur dropPre preVn preInner pa sa, RecvAt370 e cur dropPre preVn preInner pa sa)
    (curB : MachineRegs) (x20Orig vnWord : BitVec 64) (dropPre : Bool)
    (preVn stVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pqOut : PqRatchetState) (paB saB : Nat)
    (hspB : curB.sp = e.rb.sp - 0x1380#64) (hx20B : curB.x20 = x20Orig)
    (hx23B : curB.x23 = vnWord) (hx26B : curB.x26 = (if dropPre then 1#64 else 0#64))
    (hsimdB : SimdD8To15Eq e.rb curB)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ paB)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ saB) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xb4c#64)
      (ctx ∗ regsOwn curB ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x240 ∗ ptsToUninit (spF + 0x3d0#64) 0x3a0 ∗
        ptsToUninit (spF + 0x770#64) 0x20 ∗ PqRatchetStatePBOwn m.Block (spF + 0x790#64) .full pqOut ∗
        ptsToUninit (spF + 0x8f0#64) 0x260 ∗ ptsToUninit (spF + 0xb50#64) 16 ∗
        ptsToUninit (spF + 0xb60#64) 8 ∗ ptsToUninit (spF + 0xb68#64) 200 ∗
        ptsToUninit (spF + 0xc30#64) (0x1298 - 0xc30) ∗ ptsToUninit (spF + 0x1298#64) 0x58 ∗
        ptsToUninit (spF + 0x12f0#64) 16 ∗ ptsToUninit (spF + 0x1300#64) 8 ∗
        ptsToUninit (spF + 0x1308#64) 24 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap paB saB ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hv_b50 := e.hpl.ven_0xb50; have hv_b68 := e.hpl.ven_0xb68
  obtain ⟨hsn_dealloc, hsn_dpq, _⟩ := sn_bounds d
  obtain ⟨_, _, h790_bnd160⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x160 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [spF] at *
  have hcurB : curB = { curB with
      sp := e.rb.sp - 0x1380#64, x20 := x20Orig, x23 := vnWord,
      x26 := if dropPre then 1#64 else 0#64 } := by
    cases curB; simp_all
  conv in regsOwn _ => rw [hcurB]
  sym_steps
  have hdpq := d.drop_pq_state_ok ((e.rb.sp - 0x1380#64) + 0x790#64) pqOut paB saB
  sym_call hdpq
  have hs5 := simd_stepN (by assumption) hsimdB
  refine reaches_unpack_drop_4th fun pa5 hpa5 => ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
    (Entails.of_eq (uninit_merge_b4c (e.rb.sp - 0x1380#64))) ?_
  sym_steps to 0xb58
  sym_branch hvn_lt
  · have hslt : BitVec.slt vnWord 1#64 = true := by simpa using hvn_lt
    refine reaches_bupd_4th (by sep_frame; exact Entails.rfl)
      (optVnWordOwn_drop_lt1 m.Block ((e.rb.sp - 0x1380#64) + 0x160#64) vnWord stVn hslt) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x190#64 0x30 (0x1320 - 0x190) (0x1320 - 0x160)
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (h370 rbCur dropPre preVn preInner pa5 saB rfl (simd_of_eq hs5) rfl (by omega) (by omega))
    dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm
  · have hslt_f : BitVec.slt vnWord 1#64 = false := by simpa using hvn_lt
    refine reaches_bupd_4th (by sep_frame; exact Entails.rfl)
      (optVnWordOwn_prep_dealloc m.Block ((e.rb.sp - 0x1380#64) + 0x160#64) vnWord stVn hslt_f) ?_
    refine reaches_exists_4th fun vnCap => ?_
    refine reaches_exists_4th fun vnBuf => ?_
    refine reaches_pure_4th fun ⟨hvn_eq, hvn_pos, hvn_lt63, hvn_nz⟩ => ?_
    have h168 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x168#64 := by bv_omega
    have h170 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x170#64 := by bv_omega
    rw [h168, h170]; try simp only [sepConj_assoc]
    sym_steps
    have hdealloc := dealloc_no_refund_ok m vnBuf vnCap pa5 saB d.deallocSN d.dealloc_ok
    sym_call hdealloc
    have hs6 := simd_stepN (by assumption) hs5
    try simp only [sepConj_assoc]
    sym_steps to 0x370
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x160#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x168#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x168#64 8 8 16
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x170#64 16 32 0x30
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x160#64 0x190#64 0x30 (0x1320 - 0x190) (0x1320 - 0x160)
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (h370 rbCur dropPre preVn preInner pa5 saB rfl (simd_of_eq hs6) rfl (by omega) (by omega))
    dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

/-! ## 3. Encode & Empty-Key Filter `+0xb08 .. +0xb48` (`recv_at_b08`) -/

set_option maxHeartbeats 400000 in
private theorem recv_at_b08 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h370 : ∀ cur dropPre preVn preInner pa sa, RecvAt370 e cur dropPre preVn preInner pa sa)
    (curE : MachineRegs) (x20Orig vnWord : BitVec 64) (dropPre : Bool)
    (preVn stVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pqOut : PqRatchetState) (rawKey : List (BitVec 8)) (keyCap : Nat) (keyBufPtr : BitVec 64)
    (pa3 sa3 : Nat)
    (hspE : curE.sp = e.rb.sp - 0x1380#64) (hx29E : curE.x29 = e.fp)
    (hx0E : curE.x0 = (e.rb.sp - 0x1380#64) + 0xb50#64)
    (hx1E : curE.x1 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx19E : curE.x19 = e.sretPtr) (hx20E : curE.x20 = x20Orig)
    (hx21E : curE.x21 = BitVec.ofNat 64 keyCap) (hx22E : curE.x22 = keyBufPtr)
    (hx23E : curE.x23 = vnWord) (hx24E : curE.x24 = BitVec.ofNat 64 rawKey.length)
    (hx25E : curE.x25 = vecNoneNicheWord) (hx26E : curE.x26 = (if dropPre then 1#64 else 0#64))
    (hsimdE : SimdD8To15Eq e.rb curE)
    (hk_le : rawKey.length ≤ keyCap) (hk_cap63 : keyCap < 2 ^ 63)
    (hk_nz : keyBufPtr ≠ 0#64) (hk_bnd : keyBufPtr.toNat + keyCap ≤ 2 ^ 64)
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
      state := encodeState pqOut, key := if rawKey.isEmpty then none else some rawKey })
    (hpa_enc : d.encPhys pqOut ≤ pa3)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa3 - d.encPhys pqOut)
    (hsa_enc : d.encSlots pqOut ≤ sa3)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa3 - d.encSlots pqOut) :
    let spF := e.rb.sp - 0x1380#64
    let keyBufOwn : SepProp := if keyCap = 0 then emp else
      ptsTo keyBufPtr .full rawKey ∗
      ptsToUninit (keyBufPtr + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
      m.Block keyBufPtr keyCap
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xb08#64)
      (ctx ∗ regsOwn curE ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x240 ∗ ptsToUninit (spF + 0x3d0#64) 0x3a0 ∗
        ptsToUninit (spF + 0x770#64) 0x20 ∗ PqRatchetStatePBOwn m.Block (spF + 0x790#64) .full pqOut ∗
        ptsToUninit (spF + 0x8f0#64) 0x260 ∗ ptsToUninit (spF + 0xb50#64) 24 ∗
        ptsToUninit (spF + 0xb68#64) 200 ∗ ptsToUninit (spF + 0xc30#64) (0x1298 - 0xc30) ∗
        ptsToUninit (spF + 0x1298#64) 0x58 ∗ ptsToUninit (spF + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗ keyBufOwn ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa3 sa3 ∗ e.extraPre)
      e.exitPost := by
  intro spF keyBufOwn
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_b08 := e.hpl.ven_0xb08; have hv_b48 := e.hpl.ven_0xb48
  obtain ⟨hsn_dealloc, _, _, _, _, hsn_enc, _⟩ := sn_bounds d
  have henc_lt : (encodeState pqOut).length < 2 ^ 62 := recv_encode_len_lt F K e.hstate_lt32 hrecv_ok
  obtain ⟨_, hb50_al, hb50_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0xb50 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h790_al, h790_bnd160⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x160 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb50_bnd24 : ((e.rb.sp - 0x1380#64) + 0xb50#64).toNat + 24 ≤ 2 ^ 64 := by omega
  dsimp only [spF] at *
  have hcurE : curE = { curE with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x0 := (e.rb.sp - 0x1380#64) + 0xb50#64, x1 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x19 := e.sretPtr, x20 := x20Orig, x21 := BitVec.ofNat 64 keyCap, x22 := keyBufPtr,
      x23 := vnWord, x24 := BitVec.ofNat 64 rawKey.length, x25 := vecNoneNicheWord,
      x26 := if dropPre then 1#64 else 0#64 } := by
    cases curE; simp_all
  conv in regsOwn _ => rw [hcurE]
  try simp only [sepConj_assoc]
  have henc_call := d.encode_to_vec_ok
    ((e.rb.sp - 0x1380#64) + 0xb50#64) ((e.rb.sp - 0x1380#64) + 0x790#64)
    .full pqOut pa3 sa3
  sym_call henc_call
  have hs4 := simd_stepN (by assumption) hsimdE
  refine reaches_unpack_budget_4th fun pa4 sa4 ⟨hpa4, hsa4⟩ => ?_
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (relocatable_spqrByteVecOwn m.Block (encodeState pqOut)) hb50_bnd24
    fun encBs Henc henc_len henc_rec => ?_
  rw [ptsTo_24_split_16_8 (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 henc_len,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x12f0#64 0x1308#64 24 24 0x30,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x12f0#64 0x1300#64 16 8 24]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 0x10#64) 8 ∗
       ptsToUninit (e.sretPtr + 0x18#64) 24) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 24) (n := 24) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr) (m := 16) (n := 8) (by decide)
    simpa [sepConj_assoc] using h1.trans (congrArg (· ∗ ptsToUninit (e.sretPtr + 0x18#64) 24) h2)
  rw [hsret_split, ← efp_sub_30_eq_spF e, ← efp_sub_20_eq_spF e]
  simp only [sepConj_assoc]
  sym_steps to 0xb24
  rw [efp_sub_30_eq_spF e, efp_sub_20_eq_spF e]
  have henc_fold :
      (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE encBs 0)) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes64 (word64OfBytesLE (encBs.drop 16) 0)) ∗ Henc) ⊢
      SpqrByteVecOwn m.Block e.sretPtr .full (encodeState pqOut) := by
    rw [← sepConj_assoc, ← ptsTo_24_split_16_8_ptr e.sretPtr henc_len]
    exact henc_rec e.sretPtr (by have := e.hsret_bnd; omega)
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) henc_fold ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x12f0#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x1300#64) 8 (by sep_frame; exact Entails.rfl) ?_
  have hsret18_bnd24 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 24) e.hsret_bnd
  cases rawKey with
  | nil =>
    dsimp only [List.length, List.isEmpty] at *
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0]
    have hsret18_split : ptsToUninit (e.sretPtr + 0x18#64) 24 =
        (ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16) := by
      have ha : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by bv_omega
      simpa [ha] using ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 8) (n := 16) (by decide)
    have hpack_none : ∀ (tail16 : List (BitVec 8)), tail16.length = 16 →
        (SpqrByteVecOwn m.Block e.sretPtr .full (encodeState pqOut) ∗
          ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo (e.sretPtr + 0x20#64) .full tail16) ⊢
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) := by
      intro tail16 htail16; rw [hrecv_ok]
      refine Entails.trans ?_ (pack_recvResult_ok_full m.Block e.sretPtr (encodeState pqOut) none e.hsret_bnd)
      refine sepConj_mono Entails.rfl ?_; dsimp only [SpqrOptByteVecOwn]
      have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by bv_omega
      rw [ha20]; refine Entails.trans ?_ (sepExists_intro _ tail16)
      exact pure_sepConj_intro_left ⟨hsret18_bnd24, htail16⟩ Entails.rfl
    rw [hsret18_split]; simp only [sepConj_assoc]; sym_steps to 0xb38
    cases keyCap with
    | zero =>
      dsimp only [keyBufOwn, ↓reduceIte]; rw [h0]; sym_steps to 0xb4c
      refine reaches_materialize_at (e.sretPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
        fun tail16 htail16 => ?_
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hpack_none tail16 htail16) ?_
      sym_bind_regs rbCur
      refine Reaches.mono_pre ?_
        (recv_at_b4c m d e h370 rbCur x20Orig vnWord dropPre preVn stVn preInner pqOut pa4 sa4
          rfl rfl rfl rfl (simd_of_eq hs4) (by omega) (by omega))
      sep_perm
    | succ cap' =>
      dsimp only [keyBufOwn]
      simp only [List.length, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero, sepConj_assoc]
      have hcap_nz : BitVec.ofNat 64 (cap' + 1) ≠ 0#64 := ofNat64_ne_zero_of_pos (by omega) (by omega)
      try simp only [sepConj_assoc]
      sym_branch hcbz_cap
      · exfalso; exact hcap_nz (by simpa using hcbz_cap)
      · sym_steps
        have hdealloc := dealloc_no_refund_ok m keyBufPtr (cap' + 1) pa4 sa4 d.deallocSN d.dealloc_ok
        sym_call hdealloc
        have hsK := simd_stepN (by assumption) hs4
        refine reaches_materialize_at (e.sretPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
          fun tail16 htail16 => ?_
        refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (hpack_none tail16 htail16) ?_
        sym_bind_regs rbCur
        refine Reaches.mono_pre ?_
          (recv_at_b4c m d e h370 rbCur x20Orig vnWord dropPre preVn stVn preInner pqOut pa4 sa4
            rfl rfl rfl rfl (simd_of_eq hsK) (by omega) (by omega))
        sep_perm
  | cons kb kbs =>
    dsimp only [List.isEmpty] at hrecv_ok
    have hlen_nz : BitVec.ofNat 64 (kb :: kbs).length ≠ 0#64 :=
      ofNat64_ne_zero_of_pos (by simp) (by simp only [List.length_cons] at hk_le ⊢; omega)
    have hsret18_split : ptsToUninit (e.sretPtr + 0x18#64) 24 =
        (ptsToUninit (e.sretPtr + 0x18#64) 16 ∗ ptsToUninit (e.sretPtr + 0x28#64) 8) := by
      have ha : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by bv_omega
      simpa [ha] using ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 16) (n := 8) (by decide)
    rw [hsret18_split]; try simp only [sepConj_assoc]
    sym_branch hcbz_len
    · exfalso; exact hlen_nz (by simpa using hcbz_len)
    · sym_steps to 0xb4c
      have hres_pack :
          (SpqrByteVecOwn m.Block e.sretPtr .full (encodeState pqOut) ∗
            ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 keyCap) ++ leBytes64 keyBufPtr) ∗
            ptsTo (e.sretPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 (kb :: kbs).length)) ∗
            keyBufOwn) ⊢
          RecvResultOwn m.Block e.sretPtr .full
            (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) := by
        rw [hrecv_ok, ptsTo_pair64]
        refine Entails.trans ?_
          (pack_recvResult_ok_full m.Block e.sretPtr (encodeState pqOut) (some (kb :: kbs)) e.hsret_bnd)
        refine sepConj_mono Entails.rfl ?_
        dsimp only [SpqrOptByteVecOwn, SpqrByteVecOwn, ptsToU64, keyBufOwn]
        have ha28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by bv_omega
        rw [← ha28]
        refine Entails.trans ?_ (sepExists_intro _ keyCap)
        refine Entails.trans ?_ (sepExists_intro _ keyBufPtr)
        refine pure_sepConj_intro_left ⟨hsret18_bnd24, hk_le, hk_cap63, hk_nz, hk_bnd⟩ ?_
        simp only [↓reduceIte, sepConj_assoc]; exact Entails.rfl
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hres_pack ?_
      sym_bind_regs rbCur
      refine Reaches.mono_pre ?_
        (recv_at_b4c m d e h370 rbCur x20Orig vnWord dropPre preVn stVn preInner pqOut pa4 sa4
          rfl rfl rfl rfl (simd_of_eq hs4) (by omega) (by omega))
      sep_perm

/-! ## 4. Success SIMD Assembly `+0xa88 .. +0xb04` (`recv_at_a88`) -/

set_option maxHeartbeats 400000 in
theorem recv_at_a88 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h370 : ∀ cur dropPre preVn preInner pa sa, RecvAt370 e cur dropPre preVn preInner pa sa)
    (curA : MachineRegs) (x20Orig vnWord : BitVec 64) (dropPre : Bool)
    (preVn stVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stNext : States spqrPolyApi (spqrAuthApi F)) (ch2 : Chain)
    (rawKey : List (BitVec 8)) (keyCap : Nat) (keyBufPtr : BitVec 64) (pa3 sa3 : Nat)
    (hspA : curA.sp = e.rb.sp - 0x1380#64) (hx29A : curA.x29 = e.fp)
    (hx19A : curA.x19 = e.sretPtr) (hx20A : curA.x20 = x20Orig)
    (hx21A : curA.x21 = BitVec.ofNat 64 keyCap) (hx22A : curA.x22 = keyBufPtr)
    (hx23A : curA.x23 = vnWord) (hx24A : curA.x24 = BitVec.ofNat 64 rawKey.length)
    (hx26A : curA.x26 = (if dropPre then 1#64 else 0#64)) (hsimdA : SimdD8To15Eq e.rb curA)
    (hk_le : rawKey.length ≤ keyCap) (hk_cap63 : keyCap < 2 ^ 63)
    (hk_nz : keyBufPtr ≠ 0#64) (hk_bnd : keyBufPtr.toNat + keyCap ≤ 2 ^ 64)
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
      state := encodeState (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
      key := if rawKey.isEmpty then none else some rawKey })
    (hpa_enc : d.encPhys (pbToPqRatchetState {
      inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ pa3)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa3 - d.encPhys (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }))
    (hsa_enc : d.encSlots (pbToPqRatchetState {
      inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ sa3)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa3 - d.encSlots (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb })) :
    let spF := e.rb.sp - 0x1380#64
    let keyBufOwn : SepProp := if keyCap = 0 then emp else
      ptsTo keyBufPtr .full rawKey ∗
      ptsToUninit (keyBufPtr + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
      m.Block keyBufPtr keyCap
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xa88#64)
      (ctx ∗ regsOwn curA ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x240 ∗ ptsToUninit (spF + 0x3d0#64) 0x3a0 ∗
        ptsToUninit (spF + 0x770#64) 0x20 ∗ ptsToUninit (spF + 0x790#64) 0x08 ∗
        ptsToUninit (spF + 0x798#64) 0x28 ∗
        ChainPBOwn m.Block (spF + 0x7c0#64) .full ch2.intoPb ∗
        ptsToUninit (spF + 0x810#64) 0xe0 ∗ ptsToUninit (spF + 0x8f0#64) 0x260 ∗
        V1StatePBOwn m.Block (spF + 0xb50#64) .full stNext.into_pb ∗
        ptsToUninit (spF + 0xc30#64) (0x1298 - 0xc30) ∗ ptsToUninit (spF + 0x1298#64) 0x58 ∗
        ptsToUninit (spF + 0x12f0#64) 0x30 ∗ ptsToUninit e.sretPtr 0x30 ∗ keyBufOwn ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa3 sa3 ∗ e.extraPre)
      e.exitPost := by
  intro spF keyBufOwn
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  let pqOut : PqRatchetState := pbToPqRatchetState {
    inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }
  obtain ⟨_, _, hb50_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0xb50 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h790_bnd160⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x160 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h810_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0x810 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [spF] at *
  have hcurA : curA = { curA with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x21 := BitVec.ofNat 64 keyCap, x22 := keyBufPtr, x23 := vnWord,
      x24 := BitVec.ofNat 64 rawKey.length, x26 := if dropPre then 1#64 else 0#64 } := by
    cases curA; simp_all
  conv in regsOwn _ => rw [hcurA]
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_v1_pb stNext.into_pb) hb50_bnde0 fun v1Bs Hv1 hv1_len hv1_rec => ?_
  have hb50_split := ptsTo_224_split_at (e.rb.sp - 0x1380#64)
    0xb50#64 0xb60#64 0xb70#64 0xb80#64 0xb90#64 0xba0#64 0xbb0#64 0xbc0#64
    0xbd0#64 0xbe0#64 0xbf0#64 0xc00#64 0xc10#64 0xc20#64 hv1_len
  rw [hb50_split]
  simp only [sepConj_assoc]
  sym_steps
  have hdst_fold :
      ((ptsTo ((e.rb.sp - 0x1380#64) + 0x810#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 0)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x820#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 16)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x830#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 32)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x840#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 48)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x850#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 64)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x860#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 80)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x870#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 96)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x880#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 112))) ∗
       (ptsTo ((e.rb.sp - 0x1380#64) + 0x890#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 0)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x8a0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 16)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x8b0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 32)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x8c0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 48)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0x8d0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 64))) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0)) ∗
       Hv1) ⊢
      V1StatePBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x810#64) .full stNext.into_pb := by
    have h810_split := ptsTo_224_split_at (e.rb.sp - 0x1380#64)
      0x810#64 0x820#64 0x830#64 0x840#64 0x850#64 0x860#64 0x870#64 0x880#64
      0x890#64 0x8a0#64 0x8b0#64 0x8c0#64 0x8d0#64 0x8e0#64 hv1_len
    refine Entails.trans ?_ (hv1_rec ((e.rb.sp - 0x1380#64) + 0x810#64) h810_bnde0)
    rw [h810_split]; sep_perm
  have hsrc_fold :
      ((ptsTo ((e.rb.sp - 0x1380#64) + 0xb50#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 0)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xb60#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 16)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xb70#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 32)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xb80#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 48)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xb90#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 64)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xba0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 80)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xbb0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 96)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xbc0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 128) 112))) ∗
       (ptsTo ((e.rb.sp - 0x1380#64) + 0xbd0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 0)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xbe0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 16)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xbf0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 32)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xc00#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 48)) ∗
        ptsTo ((e.rb.sp - 0x1380#64) + 0xc10#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 80) 64))) ∗
       ptsTo ((e.rb.sp - 0x1380#64) + 0xc20#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      |==> ptsToUninit ((e.rb.sp - 0x1380#64) + 0xb50#64) 0xe0 := by
    rw [← hb50_split]; exact hv1_len ▸ ptsTo_uninit_of_full _ v1Bs
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hdst_fold ?_
  refine reaches_bupd_4th (by sep_frame; exact Entails.rfl) hsrc_fold ?_
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 200 0xe0]
  refine reaches_materialize_at ((e.rb.sp - 0x1380#64) + 0x798#64) 40
    (by sep_frame; exact Entails.rfl) fun vnTail40 hvn40 => ?_
  have hpq_pack :
      ((ptsTo ((e.rb.sp - 0x1380#64) + 0x790#64) .full (leBytes64 (-1#64)) ∗
          ptsTo ((e.rb.sp - 0x1380#64) + 0x798#64) .full vnTail40) ∗
        ChainPBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x7c0#64) .full ch2.intoPb ∗
        V1StatePBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x810#64) .full stNext.into_pb) ⊢
      PqRatchetStatePBOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full pqOut := by
    have hm1 : (-1#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hm1]; unfold PqRatchetStatePBOwn
    dsimp only [pqOut, pbToPqRatchetState, Option.map,
      OptVersionNegotiationPBOwn, OptChainPBOwn, OptPqRatchetInnerPBOwn, ptsToU64]
    rw [(by bv_omega : (e.rb.sp - 0x1380#64) + 0x790#64 + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64),
        (by bv_omega : (e.rb.sp - 0x1380#64) + 0x790#64 + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x7c0#64),
        (by bv_omega : (e.rb.sp - 0x1380#64) + 0x790#64 + 0x80#64 = (e.rb.sp - 0x1380#64) + 0x810#64)]
    refine pure_sepConj_intro_left h790_bnd160 (sepConj_mono ?_ Entails.rfl)
    refine Entails.trans ?_ (sepExists_intro _ vnTail40)
    exact pure_sepConj_intro_left ⟨by omega, hvn40⟩ Entails.rfl
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hpq_pack ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_ (recv_at_b08 m d e h370 rbCur x20Orig vnWord dropPre preVn stVn
    preInner pqOut rawKey keyCap keyBufPtr pa3 sa3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (simd_of_eq hsimdA) hk_le hk_cap63 hk_nz hk_bnd hrecv_ok hpa_enc hpa_rem hsa_enc hsa_rem)
  dsimp only [keyBufOwn]; sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1Encode
