/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesDefs
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Reserve & Framing Helpers (`ChunkedRecvSendCt2Reserve`)

Proves the `+0x2b8..+0x2cc` / `+0x434..+0x44c` `RawVec::reserve` sub-phase (`ct1_reserve_phase_ok`)
and separation-logic ownership assembly/uninit-collapse lemmas for `Ct1SentEkReceived::send_ct2` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left emp_sepConj bupd_frame_l bupd_frame_r
  word128OfBytesLE_append_leBytes128_sixteen
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_le_of_bounds
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator MlKem spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt2SentOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx ct1SentEkRecvSendCt2Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SendCt2OutOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  maxAllocPhysBound mallocPhysCost_le_maxAllocPhysBound reallocPhysCost_le_maxAllocPhysBound
  mallocSlotsCost_le_32 reallocSlotsCost_le_36
)

attribute [local simp]
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  word128OfBytesLE_leBytes128 word128OfBytesLE_append_leBytes128_sixteen

/-! ## 1. Separation-Logic Framing, Uninit Collapse, & Output Assembly -/

theorem ptsToU64_pair_eq_128 (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes128 (b ++ a)) := by
  change (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = _
  rw [Carbon.array_leBytes128_append64 b a,
      ptsTo_append (by
        have ha : (leBytes64 a).length = 8 := rfl
        have hb : (leBytes64 b).length = 8 := rfl
        omega)]
  rfl

theorem vec_buf_expose (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
     else ptsTo ptr .full bs ∗
       (if (.full : Dfrac) = .full then
         ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap
        else emp)) =
    (ptsTo ptr .full bs ∗
     (if cap = 0 then emp
      else ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) := by
  by_cases hc : cap = 0
  · subst hc
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    simp [ptsTo_nil]
  · simp [hc]

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp}
    (hlen : bs.length = len)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr len ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ ptsTo addr .full bs ∗ rest) post := by
  subst hlen
  refine Reaches.bupd_left (Q := A ∗ B ∗ ptsToUninit addr bs.length ∗ rest) ?_ hk
  exact Entails.trans
    (sepConj_mono_right A (sepConj_mono_right B
      (Entails.trans (sepConj_mono_left rest (ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ rest))))
    (Entails.trans (sepConj_mono_right A (bupd_frame_l B _)) (bupd_frame_l A _))

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} (addr val : BitVec 64) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr 8 ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ ptsToU64 addr .full val ∗ rest) post :=
  reaches_forget_ptsTo addr 8 rfl hk

theorem reaches_forget_buf_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} (ptr : BitVec 64) {bs : List (BitVec 8)} (cap : Nat)
    {post : BitVec 64 → SepProp}
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit ptr cap ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ rest) post := by
  have hmerge : (ptsToUninit ptr bs.length ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit ptr cap := by
    rw [← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_forget_ptsTo (A := A) (B := B)
      (rest := ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ rest)
      ptr bs.length rfl ?_)
  refine Reaches.mono_pre ?_ hk
  rw [← hmerge]; sep_perm

theorem sp_frame_slot_bnd {sp : BitVec 64} {off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : 0x150 ≤ sp.toNat) (hhi : off + sz ≤ 0x150)
    (ho8 : off % 8 = 0) :
    ((sp - 0x150#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((sp - 0x150#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub : (sp - 0x150#64).toNat = sp.toNat - 0x150 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hframe)]
    rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - 0x150#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 0x150 + off := by
    rw [BitVec.toNat_add, hsub, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

/-- Collapses the 16 `u64` / `u128` header slots at `selfPtr + 0x00 .. +0x80` into
`ptsToUninit selfPtr 0x80`. -/
theorem reaches_collapse_selfPtr_128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} (selfPtr : BitVec 64)
    (q0 q1 q6 : BitVec 128) (w20 w28 w30 w38 w40 w48 w50 w58 w70 w78 : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit selfPtr 0x80 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗
        (ptsTo selfPtr .full (leBytes128 q0) ∗
         ptsTo (selfPtr + 0x10#64) .full (leBytes128 q1) ∗
         ptsToU64 (selfPtr + 0x20#64) .full w20 ∗
         ptsToU64 (selfPtr + 0x28#64) .full w28 ∗
         ptsToU64 (selfPtr + 0x30#64) .full w30 ∗
         ptsToU64 (selfPtr + 0x38#64) .full w38 ∗
         ptsToU64 (selfPtr + 0x40#64) .full w40 ∗
         ptsToU64 (selfPtr + 0x48#64) .full w48 ∗
         ptsToU64 (selfPtr + 0x50#64) .full w50 ∗
         ptsToU64 (selfPtr + 0x58#64) .full w58 ∗
         ptsTo (selfPtr + 0x60#64) .full (leBytes128 q6) ∗
         ptsToU64 (selfPtr + 0x70#64) .full w70 ∗
         ptsToU64 (selfPtr + 0x78#64) .full w78) ∗ rest) post := by
  have hjoin :
      ptsTo selfPtr .full
        (leBytes128 q0 ++ (leBytes128 q1 ++ (leBytes64 w20 ++ (leBytes64 w28 ++
          (leBytes64 w30 ++ (leBytes64 w38 ++ (leBytes64 w40 ++ (leBytes64 w48 ++
            (leBytes64 w50 ++ (leBytes64 w58 ++ (leBytes128 q6 ++
              (leBytes64 w70 ++ leBytes64 w78)))))))))))) =
      (ptsTo selfPtr .full (leBytes128 q0) ∗
       ptsTo (selfPtr + 0x10#64) .full (leBytes128 q1) ∗
       ptsToU64 (selfPtr + 0x20#64) .full w20 ∗
       ptsToU64 (selfPtr + 0x28#64) .full w28 ∗
       ptsToU64 (selfPtr + 0x30#64) .full w30 ∗
       ptsToU64 (selfPtr + 0x38#64) .full w38 ∗
       ptsToU64 (selfPtr + 0x40#64) .full w40 ∗
       ptsToU64 (selfPtr + 0x48#64) .full w48 ∗
       ptsToU64 (selfPtr + 0x50#64) .full w50 ∗
       ptsToU64 (selfPtr + 0x58#64) .full w58 ∗
       ptsTo (selfPtr + 0x60#64) .full (leBytes128 q6) ∗
       ptsToU64 (selfPtr + 0x70#64) .full w70 ∗
       ptsToU64 (selfPtr + 0x78#64) .full w78) := by
    repeat rw [ptsTo_append (by
      simp only [List.length_append, Carbon.Pure.leBytes128_length,
        show ∀ x : BitVec 64, (leBytes64 x).length = 8 from fun _ => rfl]
      omega)]
    simp only [Carbon.Pure.leBytes128_length,
      show ∀ x : BitVec 64, (leBytes64 x).length = 8 from fun _ => rfl,
      BitVec.add_assoc]
    rfl
  rw [← hjoin]
  exact reaches_forget_ptsTo selfPtr 0x80
    (by simp [Carbon.Pure.leBytes128_length, show ∀ x : BitVec 64, (leBytes64 x).length = 8 from fun _ => rfl]) hk

/-- Folds the written `0x68` bytes at `outPtr` and heap buffers into `SendCt2OutOwn`. -/
theorem assemble_sendCt2OutOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (auth : Authenticator) (epoch : BitVec 64) (ct2 mac : List (BitVec 8))
    (rkCap : Nat) (rkPtr : BitVec 64) (mkCap : Nat) (mkPtr : BitVec 64)
    (ct2Ptr : BitVec 64) (macCap : Nat) (macPtr : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hrk_le : auth.rootKey.length ≤ rkCap) (hrk_lt : rkCap < 2 ^ 63)
    (hrk_nz : rkPtr ≠ 0#64) (hrk_bnd : rkPtr.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : auth.macKey.length ≤ mkCap) (hmk_lt : mkCap < 2 ^ 63)
    (hmk_nz : mkPtr ≠ 0#64) (hmk_bnd : mkPtr.toNat + mkCap ≤ 2 ^ 64)
    (hct2_len : ct2.length = 128) (hct2_nz : ct2Ptr ≠ 0#64)
    (hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ macCap) (hmac_lt : macCap < 2 ^ 63)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : macPtr.toNat + macCap ≤ 2 ^ 64) :
    (ptsTo outPtr .full (leBytes128 (rkPtr ++ BitVec.ofNat 64 rkCap)) ∗
     ptsTo (outPtr + 0x10#64) .full
       (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 auth.rootKey.length)) ∗
     ptsToU64 (outPtr + 0x20#64) .full mkPtr ∗
     ptsToU64 (outPtr + 0x28#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
     ptsToU64 (outPtr + 0x30#64) .full epoch ∗
     ptsToU64 (outPtr + 0x38#64) .full 128#64 ∗
     ptsToU64 (outPtr + 0x40#64) .full ct2Ptr ∗
     ptsToU64 (outPtr + 0x48#64) .full 128#64 ∗
     ptsTo (outPtr + 0x50#64) .full (leBytes128 (macPtr ++ BitVec.ofNat 64 macCap)) ∗
     ptsToU64 (outPtr + 0x60#64) .full (BitVec.ofNat 64 mac.length) ∗
     (if rkCap = 0 then emp
      else ptsTo rkPtr .full auth.rootKey ∗
        (if (.full : Dfrac) = .full then
          ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
            (rkCap - auth.rootKey.length) ∗ block rkPtr rkCap
         else emp)) ∗
     ptsTo mkPtr .full auth.macKey ∗
     (if mkCap = 0 then emp
      else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
          (mkCap - auth.macKey.length) ∗ block mkPtr mkCap) ∗
     ptsTo ct2Ptr .full ct2 ∗ block ct2Ptr 128 ∗
     (if macCap = 0 then emp
      else ptsTo macPtr .full mac ∗
        (if (.full : Dfrac) = .full then
          ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) (macCap - mac.length) ∗
            block macPtr macCap
         else emp))) ⊢
    SendCt2OutOwn block outPtr .full (({ epoch := epoch, auth := auth } : Ct2Sent (spqrAuthApi F)), ct2, mac) := by
  rw [← ptsToU64_pair_eq_128 outPtr,
      ← ptsToU64_pair_eq_128 (outPtr + 0x10#64),
      ← ptsToU64_pair_eq_128 (outPtr + 0x50#64)]
  have ha18 : (outPtr + 0x10#64) + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha20 : outPtr + 0x20#64 = (outPtr + 24#64) + 8#64 := by simp [BitVec.add_assoc]
  have ha28 : outPtr + 0x28#64 = (outPtr + 24#64) + 16#64 := by simp [BitVec.add_assoc]
  have ha40 : outPtr + 0x40#64 = (outPtr + 0x38#64) + 8#64 := by simp [BitVec.add_assoc]
  have ha48 : outPtr + 0x48#64 = (outPtr + 0x38#64) + 16#64 := by simp [BitVec.add_assoc]
  have ha60 : outPtr + 0x60#64 = (outPtr + 0x50#64) + 16#64 := by simp [BitVec.add_assoc]
  rw [ha18, ha20, ha28, ha40, ha48, ha60]
  have hmk_bnd24 : (outPtr + 24#64).toNat + 24 ≤ 2 ^ 64 :=
    LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)
  have hct2_bnd38 : (outPtr + 0x38#64).toNat + 24 ≤ 2 ^ 64 :=
    LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (n1 := 0x38) (n2 := 24) (by omega)
  have hmac_bnd50 : (outPtr + 0x50#64).toNat + 24 ≤ 2 ^ 64 :=
    LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (n1 := 0x50) (n2 := 24) hout_bnd
  unfold SendCt2OutOwn UnchunkedCt2SentOwn AuthenticatorOwn
  dsimp only
  refine pure_sepConj_intro_left hout_bnd ?_
  have hrkOwn :
      (ptsToU64 outPtr .full (BitVec.ofNat 64 rkCap) ∗
       ptsToU64 (outPtr + 8#64) .full rkPtr ∗
       ptsToU64 (outPtr + 0x10#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
       (if rkCap = 0 then emp
        else ptsTo rkPtr .full auth.rootKey ∗
          (if (.full : Dfrac) = .full then
            ptsToUninit (rkPtr + BitVec.ofNat 64 auth.rootKey.length)
              (rkCap - auth.rootKey.length) ∗ block rkPtr rkCap
           else emp))) ⊢
      SpqrByteVecOwn block outPtr .full auth.rootKey := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ rkCap)
    refine Entails.trans ?_ (sepExists_intro _ rkPtr)
    exact pure_sepConj_intro_left ⟨by omega, hrk_le, hrk_lt, hrk_nz, hrk_bnd⟩ Entails.rfl
  have hmkOwn :
      (ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
       ptsToU64 ((outPtr + 24#64) + 8#64) .full mkPtr ∗
       ptsToU64 ((outPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 auth.macKey.length) ∗
       ptsTo mkPtr .full auth.macKey ∗
       (if mkCap = 0 then emp
        else ptsToUninit (mkPtr + BitVec.ofNat 64 auth.macKey.length)
            (mkCap - auth.macKey.length) ∗ block mkPtr mkCap)) ⊢
      SpqrByteVecOwn block (outPtr + 24#64) .full auth.macKey := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ mkCap)
    refine Entails.trans ?_ (sepExists_intro _ mkPtr)
    rw [vec_buf_expose block mkPtr mkCap auth.macKey hmk_le]
    exact pure_sepConj_intro_left ⟨hmk_bnd24, hmk_le, hmk_lt, hmk_nz, hmk_bnd⟩ (by sep_perm)
  have hct2Own :
      (ptsToU64 (outPtr + 0x38#64) .full 128#64 ∗
       ptsToU64 ((outPtr + 0x38#64) + 8#64) .full ct2Ptr ∗
       ptsToU64 ((outPtr + 0x38#64) + 16#64) .full 128#64 ∗
       ptsTo ct2Ptr .full ct2 ∗ block ct2Ptr 128) ⊢
      SpqrByteVecOwn block (outPtr + 0x38#64) .full ct2 := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ 128)
    refine Entails.trans ?_ (sepExists_intro _ ct2Ptr)
    rw [hct2_len]
    simp only [show ¬ (128 = 0) by decide, ↓reduceIte, Nat.sub_self, Carbon.ptsToUninit_zero]
    exact pure_sepConj_intro_left ⟨hct2_bnd38, Nat.le_refl _, by decide, hct2_nz, hct2_bnd⟩
      (by sep_cancel)
  have hmacOwn :
      (ptsToU64 (outPtr + 0x50#64) .full (BitVec.ofNat 64 macCap) ∗
       ptsToU64 ((outPtr + 0x50#64) + 8#64) .full macPtr ∗
       ptsToU64 ((outPtr + 0x50#64) + 16#64) .full (BitVec.ofNat 64 mac.length) ∗
       (if macCap = 0 then emp
        else ptsTo macPtr .full mac ∗
          (if (.full : Dfrac) = .full then
            ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) (macCap - mac.length) ∗
              block macPtr macCap
           else emp))) ⊢
      SpqrByteVecOwn block (outPtr + 0x50#64) .full mac := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ macCap)
    refine Entails.trans ?_ (sepExists_intro _ macPtr)
    exact pure_sepConj_intro_left ⟨hmac_bnd50, hmac_le, hmac_lt, hmac_nz, hmac_bnd⟩ Entails.rfl
  sep_rw [hrkOwn, hmkOwn, hct2Own, hmacOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block outPtr .full auth.rootKey ∗
      SpqrByteVecOwn block (outPtr + 24#64) .full auth.macKey) ∗
     ptsToU64 (outPtr + 0x30#64) .full epoch) ∗
    SpqrByteVecOwn block (outPtr + 0x38#64) .full ct2 ∗
    SpqrByteVecOwn block (outPtr + 0x50#64) .full mac) ?_
  refine sepConj_mono ?_ Entails.rfl
  refine pure_sepConj_intro_left (by omega) ?_
  exact sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl

/-! ## 2. `ct1` Reserve Helper (`+0x2b8..+0x2cc` & `+0x434..+0x44c`) -/

private theorem reaches_let_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (k : ∀ r : MachineRegs, r = rb' → Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb' ∗ rest) post :=
  k rb' rfl

private theorem cs_of_eq {pre r t : MachineRegs} (hr : r = t)
    (h : CalleeSavedPreserved pre t) : CalleeSavedPreserved pre r :=
  ⟨(congrArg MachineRegs.x19 hr).trans h.x19_eq,
   (congrArg MachineRegs.x20 hr).trans h.x20_eq,
   (congrArg MachineRegs.x21 hr).trans h.x21_eq,
   (congrArg MachineRegs.x22 hr).trans h.x22_eq,
   (congrArg MachineRegs.x23 hr).trans h.x23_eq,
   (congrArg MachineRegs.x24 hr).trans h.x24_eq,
   (congrArg MachineRegs.x25 hr).trans h.x25_eq,
   (congrArg MachineRegs.x26 hr).trans h.x26_eq,
   (congrArg MachineRegs.x27 hr).trans h.x27_eq,
   (congrArg MachineRegs.x28 hr).trans h.x28_eq,
   (congrArg MachineRegs.x29 hr).trans h.x29_eq,
   (congrArg MachineRegs.sp hr).trans h.sp_eq,
   (congrArg (fun m => m.simd.v8.truncate 64) hr).trans h.d8_eq,
   (congrArg (fun m => m.simd.v9.truncate 64) hr).trans h.d9_eq,
   (congrArg (fun m => m.simd.v10.truncate 64) hr).trans h.d10_eq,
   (congrArg (fun m => m.simd.v11.truncate 64) hr).trans h.d11_eq,
   (congrArg (fun m => m.simd.v12.truncate 64) hr).trans h.d12_eq,
   (congrArg (fun m => m.simd.v13.truncate 64) hr).trans h.d13_eq,
   (congrArg (fun m => m.simd.v14.truncate 64) hr).trans h.d14_eq,
   (congrArg (fun m => m.simd.v15.truncate 64) hr).trans h.d15_eq⟩

private theorem regs_sp_eq (rb : MachineRegs) (fp : BitVec 64) (hsp : rb.sp = fp) :
    rb = { rb with sp := fp } := by
  cases rb; dsimp only at hsp; subst hsp; rfl

theorem ct1_reserve_phase_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (fp ct1Ptr : BitVec 64) (ct1Cap : Nat) (ct1 : List (BitVec 8))
    (pa_cur sa_cur stackCap : Nat) (rb : MachineRegs) (R : SepProp)
    {post : BitVec 64 → SepProp}
    (hsp_eq : rb.sp = fp)
    (hfp_align : fp.toNat % 16 = 0)
    (hfp20_bnd : (fp + 0x20#64).toNat + 24 ≤ 2 ^ 64)
    (hstack_alloc : 112 + deps.allocSN ≤ stackCap)
    (hstack_realloc : 112 + deps.reallocSN ≤ stackCap)
    (hct1_le : ct1.length ≤ ct1Cap)
    (hct1_cap_lt : ct1Cap < 2 ^ 63)
    (hct1_nz : ct1Ptr ≠ 0#64)
    (hct1_bnd : ct1Ptr.toNat + ct1Cap ≤ 2 ^ 64)
    (hct1_u32 : ct1.length + 128 < 2 ^ 32)
    (hphys : maxAllocPhysBound (2 * (ct1.length + 128)) ≤ pa_cur)
    (hslots : 36 ≤ sa_cur)
    (hcont : ∀ (rb' : MachineRegs) (ct1Cap' : Nat) (ct1Ptr' : BitVec 64),
      CalleeSavedPreserved rb rb' →
      rb'.x1 = BitVec.ofNat 64 ct1.length →
      ct1.length + 128 ≤ ct1Cap' →
      ct1Cap' < 2 ^ 63 →
      ct1Ptr' ≠ 0#64 →
      ct1Ptr'.toNat + ct1Cap' ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x2cc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow fp stackCap ∗
          ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap') ∗
          ptsToU64 (fp + 0x28#64) .full ct1Ptr' ∗
          ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 ct1.length) ∗
          ptsTo ct1Ptr' .full ct1 ∗
          ptsToUninit (ct1Ptr' + BitVec.ofNat 64 ct1.length) (ct1Cap' - ct1.length) ∗
          m.Block ct1Ptr' ct1Cap' ∗
          m.Heap (pa_cur - maxAllocPhysBound (2 * (ct1.length + 128))) (sa_cur - 36) ∗ R) post) :
    Reaches onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id + 0x2b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow fp stackCap ∗
        ptsToU64 (fp + 0x20#64) .full (BitVec.ofNat 64 ct1Cap) ∗
        ptsToU64 (fp + 0x28#64) .full ct1Ptr ∗
        ptsToU64 (fp + 0x30#64) .full (BitVec.ofNat 64 ct1.length) ∗
        (if ct1Cap = 0 then emp
         else ptsTo ct1Ptr .full ct1 ∗
           ptsToUninit (ct1Ptr + BitVec.ofNat 64 ct1.length) (ct1Cap - ct1.length) ∗
           m.Block ct1Ptr ct1Cap) ∗
        m.Heap pa_cur sa_cur ∗ R) post := by
  have _hven444 := hpl.ven_send_ct2 0x444 (by decide)
  have hsub_bv :
      BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 ct1.length =
        BitVec.ofNat 64 (ct1Cap - ct1.length) := by
    apply BitVec.eq_of_toNat_eq
    have hc1 : (BitVec.ofNat 64 ct1Cap).toNat = ct1Cap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc2 : (BitVec.ofNat 64 ct1.length).toNat = ct1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc1, hc2]; exact hct1_le), hc1, hc2,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrb_sp := regs_sp_eq rb fp hsp_eq
  rw [hrb_sp]
  sym_steps
  rw [hsub_bv]
  sym_branch hls_7f
  · have hrem_le127 : ct1Cap - ct1.length ≤ 127 := by
      have hle_bv : (BitVec.ofNat 64 (ct1Cap - ct1.length)).toNat ≤ 127 := by
        simpa [BitVec.le_def] using hls_7f
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle_bv
      exact hle_bv
    set newCap := rawVecGrowCapGen 1 ct1Cap (ct1.length + 128)
    have hnew_ge : ct1.length + 128 ≤ newCap := rawVecGrowCapGen_ge_req 1 ct1Cap _
    have hnew_le_2B : newCap ≤ 2 * (ct1.length + 128) := by
      refine rawVecGrowCapGen_le_of_bounds (by omega) (by omega) ?_
      change 8 ≤ 2 * (ct1.length + 128)
      omega
    have hnew_max : 1 * newCap ≤ MAX_MALLOC_REQ := by
      unfold MAX_MALLOC_REQ; omega
    have hnew_lt63 : newCap < 2 ^ 63 := by omega
    have hfp20_bnd16 : (fp + 0x20#64).toNat + 16 ≤ 2 ^ 64 := by omega
    have hlen_toNat : (BitVec.ofNat 64 ct1.length).toNat = ct1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym_steps
    have h128_red : BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 := rfl
    rw [h128_red]
    have hreq_eq : (BitVec.ofNat 64 ct1.length).toNat + (128#64 : BitVec 64).toNat = ct1.length + 128 := by
      rw [hlen_toNat]; rfl
    by_cases hcap0 : ct1Cap = 0
    · subst hcap0
      have hct1_nil : ct1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hct1_nil
      dsimp only [newCap, List.length_nil] at hnew_ge hnew_le_2B hnew_max hnew_lt63 ⊢
      simp only [Nat.zero_add, ↓reduceIte] at hnew_ge hnew_le_2B hnew_max hnew_lt63 hphys ⊢
      have hmax_raw :
          1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (128#64 : BitVec 64).toNat) ≤
            MAX_MALLOC_REQ := hnew_max
      have hphys_f :
          mallocPhysCost (1 * rawVecGrowCapGen 1 0
            ((0#64 : BitVec 64).toNat + (128#64 : BitVec 64).toNat)) ≤ pa_cur := by
        change mallocPhysCost (rawVecGrowCapGen 1 0 128) ≤ pa_cur
        exact Nat.le_trans (mallocPhysCost_le_maxAllocPhysBound hnew_le_2B) hphys
      have hslots_f :
          mallocSlotsCost (1 * rawVecGrowCapGen 1 0
            ((0#64 : BitVec 64).toNat + (128#64 : BitVec 64).toNat)) ≤ sa_cur := by
        change mallocSlotsCost (rawVecGrowCapGen 1 0 128) ≤ sa_cur
        have := mallocSlotsCost_le_32 (rawVecGrowCapGen 1 0 128); omega
      have hcall_res := deps.do_reserve_fresh_ok hpl hctx (fp + 0x20#64) ct1Ptr 1 1 pa_cur sa_cur
      sym_call hcall_res
      have hcs_res := ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newPtr, hnew_nz, _, _, hnew_bnd⟩
      simp only [Nat.one_mul] at hnew_bnd ⊢
      sym_block to 0x2cc
      apply reaches_let_regs; intro rb_cur hrb_cur
      have hcs_tot : CalleeSavedPreserved rb rb_cur :=
        cs_of_eq hrb_cur ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsp_eq.symm,
          hcs_res.d8_eq, hcs_res.d9_eq, hcs_res.d10_eq, hcs_res.d11_eq,
          hcs_res.d12_eq, hcs_res.d13_eq, hcs_res.d14_eq, hcs_res.d15_eq⟩
      refine Reaches.mono_pre ?_
        (hcont rb_cur (rawVecGrowCapGen 1 0 128) newPtr hcs_tot
          (congrArg MachineRegs.x1 hrb_cur) hnew_ge hnew_lt63 hnew_nz hnew_bnd)
      have hheap_mono :
          m.Heap (pa_cur - mallocPhysCost (rawVecGrowCapGen 1 0 128))
              (sa_cur - mallocSlotsCost (rawVecGrowCapGen 1 0 128)) ⊢
            m.Heap (pa_cur - maxAllocPhysBound (2 * 128)) (sa_cur - 36) := by
        have hp := mallocPhysCost_le_maxAllocPhysBound hnew_le_2B
        have hs := mallocSlotsCost_le_32 (rawVecGrowCapGen 1 0 128)
        exact m.Heap_mono (by omega) (by omega)
      simp only [List.length_nil, Nat.zero_add, BitVec.add_zero, Nat.sub_zero, ptsTo_nil]
      sep_rw [hheap_mono]
      sep_perm
    · have hcap_pos : 1 ≤ ct1Cap := by omega
      simp only [hcap0, ↓reduceIte]
      have hmax_raw :
          1 * rawVecGrowCapGen 1 ct1Cap
            ((BitVec.ofNat 64 ct1.length).toNat + (128#64 : BitVec 64).toNat) ≤
            MAX_MALLOC_REQ := by rw [hreq_eq]; exact hnew_max
      have hphys_g :
          reallocPhysCost (1 * rawVecGrowCapGen 1 ct1Cap
            ((BitVec.ofNat 64 ct1.length).toNat + (128#64 : BitVec 64).toNat)) ≤ pa_cur := by
        rw [hreq_eq, Nat.one_mul]
        exact Nat.le_trans (reallocPhysCost_le_maxAllocPhysBound hnew_le_2B) hphys
      have hslots_g :
          reallocSlotsCost (1 * rawVecGrowCapGen 1 ct1Cap
            ((BitVec.ofNat 64 ct1.length).toNat + (128#64 : BitVec 64).toNat)) ≤ sa_cur := by
        rw [hreq_eq, Nat.one_mul]
        exact Nat.le_trans (reallocSlotsCost_le_36 _) hslots
      have hct1_le_raw : ct1.length ≤ 1 * ct1Cap := by omega
      have hcall_res := deps.do_reserve_grow_ok hpl hctx
        (fp + 0x20#64) ct1Ptr 1 1 ct1Cap ct1 pa_cur sa_cur
      conv in m.Block ct1Ptr ct1Cap => rw [← Nat.one_mul ct1Cap]
      sym_call hcall_res
      have hcs_res := ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newPtr, hnew_nz, _, _, hnew_bnd⟩
      simp only [hlen_toNat, Nat.one_mul] at hnew_bnd ⊢
      sym_block to 0x2cc
      apply reaches_let_regs; intro rb_cur hrb_cur
      have hcs_tot : CalleeSavedPreserved rb rb_cur :=
        cs_of_eq hrb_cur ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsp_eq.symm,
          hcs_res.d8_eq, hcs_res.d9_eq, hcs_res.d10_eq, hcs_res.d11_eq,
          hcs_res.d12_eq, hcs_res.d13_eq, hcs_res.d14_eq, hcs_res.d15_eq⟩
      refine Reaches.mono_pre ?_
        (hcont rb_cur newCap newPtr hcs_tot (congrArg MachineRegs.x1 hrb_cur)
          hnew_ge hnew_lt63 hnew_nz hnew_bnd)
      have hheap_mono :
          m.Heap (pa_cur - reallocPhysCost newCap + freePhysRefund ct1Cap)
              (sa_cur - reallocSlotsCost newCap) ⊢
            m.Heap (pa_cur - maxAllocPhysBound (2 * (ct1.length + 128))) (sa_cur - 36) := by
        have hp := reallocPhysCost_le_maxAllocPhysBound hnew_le_2B
        have hs := reallocSlotsCost_le_36 newCap
        exact m.Heap_mono (by omega) (by omega)
      sep_rw [hheap_mono]
      sep_perm
  · have hrem_ge128 : 128 ≤ ct1Cap - ct1.length := by
      have hnle : ¬ ((BitVec.ofNat 64 (ct1Cap - ct1.length)).toNat ≤ 127) := by
        simpa [BitVec.le_def] using hls_7f
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnle
      omega
    have hcap_ge : ct1.length + 128 ≤ ct1Cap := by omega
    have hcap_nz : ct1Cap ≠ 0 := by omega
    simp only [hcap_nz, ↓reduceIte]
    apply reaches_let_regs; intro rb_cur hrb_cur
    have hcs_tot : CalleeSavedPreserved rb rb_cur :=
      cs_of_eq hrb_cur (by constructor <;> first | rfl | exact hsp_eq.symm)
    refine Reaches.mono_pre ?_
      (hcont rb_cur ct1Cap ct1Ptr hcs_tot (congrArg MachineRegs.x1 hrb_cur)
        hcap_ge hct1_cap_lt hct1_nz hct1_bnd)
    have hheap_mono :
        m.Heap pa_cur sa_cur ⊢
          m.Heap (pa_cur - maxAllocPhysBound (2 * (ct1.length + 128))) (sa_cur - 36) :=
      m.Heap_mono (by omega) (by omega)
    sep_rw [hheap_mono]
    sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Reserve
