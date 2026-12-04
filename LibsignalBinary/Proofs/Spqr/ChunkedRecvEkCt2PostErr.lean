/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Error Epilogue & Shared Drop Tail (`ChunkedRecvEkCt2PostErr`)

Steps the shared `decoded` deallocation + `SortedSet<Pt>[16]` drop tail (`0x5c8..0x5e0`) and the
MAC-failure `.error (.err .macVerifyFailed)` epilogue (`0x4ec..0x5c4 -> 0x5c8/0x5d8 -> 0x5e0`) of
`EkSentCt1Received::recv_ct2_chunk` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepExists_intro
  pure_sepConj_intro_left
  ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  SortedSetPt Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SortedSetSliceOwn SpqrErrorOwn SpqrErrorBytesMatch
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement resultErrNicheWord ekSentCt1RecvRecvCt2ChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  movw_1 movw_32 movw_128
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_materialize_pull reaches_exists_pull
  u64_pair_eq_ptsTo16 SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack (
  err_out24_bytes_match authHdr6 authHdr6_length ptsTo_auth6_eq
)

theorem writeSlice_length_eq (bs : List (BitVec 8)) (off : Nat) (val : List (BitVec 8)) :
    (Carbon.Pure.writeSlice bs off val).length =
      min off bs.length + val.length + (bs.length - (off + val.length)) := by
  simp [Carbon.Pure.writeSlice]; omega

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  writeSlice_length_eq

attribute [local irreducible] Carbon.Pure.writeSlice word64OfBytesLE word128OfBytesLE

/-! ## 1. Pure & Spatial Helpers -/

theorem bv64_ofNat_ne_zero {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at ht
  rw [Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem reaches_intro_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rb' : MachineRegs, rb' = rb →
      Reaches onExit pc (ctx ∗ regsOwn rb' ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  hk rb rfl

theorem reaches_bind_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (addr : BitVec 64)
    (hpull : pre ⊢ ptsTo addr .full bs ∗ frame)
    (hk : ∀ bs' : List (BitVec 8), bs' = bs → Reaches onExit pc (ptsTo addr .full bs' ∗ frame) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (hk bs rfl)

theorem ptsTo_pair64_uninit16 (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 := by
  rw [u64_pair_eq_ptsTo16 p w0 w1]
  simpa using ptsTo_uninit_of_full p (leBytes64 w0 ++ leBytes64 w1)

private theorem err_res_intro {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (errBs tail472 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hmatch : SpqrErrorBytesMatch errBs .macVerifyFailed)
    (htail : tail472.length = 472) :
    (ptsTo outPtr .full (leBytes64 resultErrNicheWord) ∗
     ptsTo (outPtr + 8#64) .full errBs ∗
     ptsTo (outPtr + 32#64) .full tail472) ⊢
      EkSentCt1RecvCt2ResOwn (F := F) block outPtr .full (.error (.err .macVerifyFailed)) := by
  have herr : ptsTo (outPtr + 8#64) .full errBs ⊢ SpqrErrorOwn (outPtr + 8#64) .full .macVerifyFailed := by
    unfold SpqrErrorOwn; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ errBs)
    have hbnd8 := add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x18) (by omega)
    apply pure_sepConj_intro_left ⟨hbnd8, hmatch⟩
    sep_cancel
  unfold EkSentCt1RecvCt2ResOwn; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ tail472)
  apply pure_sepConj_intro_left ⟨hout_bnd, htail⟩
  change (ptsToU64 outPtr .full resultErrNicheWord ∗
    ptsTo (outPtr + 8#64) .full errBs ∗
    ptsTo (outPtr + 0x20#64) .full tail472) ⊢ _
  exact sepConj_mono Entails.rfl (sepConj_mono herr Entails.rfl)

/-! ## 2. Shared `decoded` Deallocation & `SortedSet<Pt>[16]` Drop Tail (`0x5c8..0x5e0`) -/

theorem ek_ct2_drop_sorted16_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : deps.dropSortedSet16SN ≤ stackRem)
    (hsets : sets.length = 16)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb' : MachineRegs) (pa' : Nat),
      pa ≤ pa' → SpSimdEq rb rb' →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackRem ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          m.Heap pa' sa ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5d8#64) pre post := by
  have hven := hpl.ven_ek_sent_ct1 0x5dc (by decide)
  have h48_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x48) (n2 := 0x180) (by omega)
  refine Reaches.mono_pre hpull ?_
  sym_steps 1
  have hdrop := deps.drop_sorted_set16_ok (rb.sp + 0x48#64) sets pa sa hsets
  sym_call hdrop
  refine reaches_intro_regs fun rb1 hrb1 => ?_
  refine reaches_exists_pull
    (F := fun pa' => ⌜pa ≤ pa'⌝ ∗ ptsToUninit (rb.sp + 0x48#64) 0x180 ∗ m.Heap pa' sa)
    (by sep_cancel; exact Entails.rfl) fun pa' => ?_
  rw [sepConj_assoc]; apply Reaches.pure_left; intro hpa'
  exact Reaches.mono_pre (by sep_perm) (hk rb1 pa' hpa' (by prove_sp_simd [hrb1]))

theorem ek_ct2_dealloc_dec_and_drop_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem decCap pa sa : Nat) (decPtr : BitVec 64)
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hx21 : rb.x21 = decPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 decCap)
    (hdec_nz : decPtr ≠ 0#64)
    (hsets : sets.length = 16)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit decPtr decCap ∗ m.Block decPtr decCap ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb' : MachineRegs) (pa' : Nat),
      pa ≤ pa' → SpSimdEq rb rb' →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp stackRem ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          m.Heap pa' sa ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5c8#64) pre post := by
  have hven_da := hpl.ven_ek_sent_ct1 0x5d4 (by decide)
  refine Reaches.mono_pre hpull ?_
  sym_steps 3
  rw [hx21, hx24]
  simp only [movw_1]
  have hda := deps.dealloc_no_refund_ok decPtr decCap pa sa
  sym_call hda
  refine reaches_intro_regs fun rb1 hrb1 => ?_
  have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
  exact ek_ct2_drop_sorted16_reaches (frame := frame) hcode hpl deps rb1 stackRem pa sa sets
    (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd)
    (by simp only [Nat.max_le] at hst; exact hst.2) hsets
    (by rw [hrb1_sp]; sep_perm)
    (fun rb' pa' hpa' hsp' => by
      rw [hrb1_sp]
      exact hk rb' pa' hpa' (spSimdEq_trans (by prove_sp_simd [hrb1]) hsp'))

/-! ## 3. Error Epilogue (`0x4ec..0x5e0`) -/

private theorem ek_ct2_err_from_588_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem decCap pa sa : Nat)
    (outPtr decPtr macPtr ct2Ptr : BitVec 64)
    (s1f0 s210 out24 tail472 : List (BitVec 8))
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = rb.sp + 0x1f0#64)
    (hx21 : rb.x21 = decPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 decCap)
    (hx25 : rb.x25 = ct2Ptr)
    (hct2_nz : ct2Ptr ≠ 0#64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hsets : sets.length = 16)
    (hs1f0 : s1f0.length = 32) (hs210 : s210.length = 48)
    (hout24 : out24.length = 24) (htail472 : tail472.length = 472)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit outPtr 8 ∗
      ptsTo (outPtr + 8#64) .full out24 ∗
      ptsTo (outPtr + 32#64) .full tail472 ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsTo (rb.sp + 0x1f0#64) .full s1f0 ∗
      ptsTo (rb.sp + 0x210#64) .full s210 ∗
      ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end : Nat),
      pa ≤ pa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          ptsToUninit (rb.sp + 0x30#64) 8 ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
          ptsToUninit (rb.sp + 0x210#64) 48 ∗
          m.Heap pa_end sa ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x588#64) pre post := by
  have hven_594 := hpl.ven_ek_sent_ct1 0x594 (by decide)
  refine Reaches.mono_pre hpull ?_
  sep_rw [ptsTo_uninit_of_full (rb.sp + 0x30#64) (leBytes64 macPtr)]
  sym_steps 3
  rw [hx19, hx20, hx21, hx24, hx25]
  simp only [movw_128, movw_1]
  sym_call (deps.dealloc_no_refund_ok ct2Ptr 128 pa sa)
  sym_steps 11
  refine reaches_bind_ptsTo (outPtr + 8#64) (by sep_cancel; exact Entails.rfl) fun errBs herrBs => ?_
  refine reaches_bind_ptsTo (rb.sp + 0x1f0#64) (by sep_cancel; exact Entails.rfl) fun s1f0' hs1f0' => ?_
  have hmatch : SpqrErrorBytesMatch errBs .macVerifyFailed := by
    rw [herrBs]; exact err_out24_bytes_match out24 hout24 _ _
  have hu_1f0 : ptsTo (rb.sp + 0x1f0#64) .full s1f0' ⊢ |==> ptsToUninit (rb.sp + 0x1f0#64) 32 := by
    have hl : s1f0'.length = 32 := by rw [hs1f0']; simp [hs1f0]
    simpa only [hl] using ptsTo_uninit_of_full (rb.sp + 0x1f0#64) s1f0'
  have hu_210 : ptsTo (rb.sp + 0x210#64) .full s210 ⊢ |==> ptsToUninit (rb.sp + 0x210#64) 48 := by
    simpa only [hs210] using ptsTo_uninit_of_full (rb.sp + 0x210#64) s210
  have herr_intro := err_res_intro (F := F) m.Block outPtr errBs tail472 hout_bnd hmatch htail472
  dsimp only [resultErrNicheWord] at herr_intro
  sep_rw [herr_intro, hu_1f0, hu_210]
  by_cases hdec0 : decCap = 0
  · simp only [hdec0, ↓reduceIte]
    sym_branch hbr_dec
    refine reaches_intro_regs fun rb1 hrb1 => ?_
    have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
    exact ek_ct2_drop_sorted16_reaches hcode hpl deps rb1 stackRem pa sa sets
      (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd)
      (by simp only [Nat.max_le] at hst; exact hst.2) hsets
      (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
      (fun rb_end pa' hpa' hsp' => by
        rw [hrb1_sp]
        exact Reaches.mono_pre (by sep_perm)
          (hk rb_end pa' hpa' (spSimdEq_trans (by prove_sp_simd [hrb1]) hsp')))
  · simp only [hdec0, ↓reduceIte]
    have hdec_bv_nz := bv64_ofNat_ne_zero (by omega) hdec_cap.1
    sym_branch hbr_dec
    · exact absurd (beq_iff_eq.mp hbr_dec) hdec_bv_nz
    · refine reaches_intro_regs fun rb1 hrb1 => ?_
      have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
      exact ek_ct2_dealloc_dec_and_drop_reaches hcode hpl deps rb1 stackRem
        decCap pa sa decPtr sets
        (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst
        (by rw [hrb1]) (by rw [hrb1]) (hdec_cap.2 hdec0) hsets
        (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
        (fun rb_end pa' hpa' hsp' => by
          rw [hrb1_sp]
          exact Reaches.mono_pre (by sep_perm)
            (hk rb_end pa' hpa' (spSimdEq_trans (by prove_sp_simd [hrb1]) hsp')))

set_option maxHeartbeats 400000 in
/-- Steps the `.error` epilogue (`0x4ec..0x5e0`) of `EkSentCt1Received::recv_ct2_chunk`. -/
theorem ek_ct2_err_epilogue_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ss0Ptr ct2Ptr ssPtr hmacPtr rkPtr' mkPtr' : BitVec 64)
    (decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap' : Nat)
    (auth' : Authenticator)
    (mac ss : List (BitVec 8))
    (sets : List SortedSetPt)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rb.sp + 0x1f0#64)
    (hx21 : rb.x21 = decPtr) (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr) (hx27 : rb.x27 = ssPtr)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hmac_le : mac.length ≤ 32) (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16)
    (hinfo_cap : 1 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64)
    (hct1_cap : 1 ≤ ct1Cap' ∧ ct1Cap' < 2 ^ 63 ∧ ct1Ptr' ≠ 0#64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hct2_nz : ct2Ptr ≠ 0#64) (hss_nz : ssPtr ≠ 0#64)
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit outPtr 0x1f8 ∗
      ptsToU64 rb.sp .full mkPtr' ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToU64 (rb.sp + 0x10#64) .full infoPtr ∗
      ptsToU64 (rb.sp + 0x18#64) .full dkPtr ∗
      ptsToU64 (rb.sp + 0x20#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (rb.sp + 0x28#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToU64 (rb.sp + 0x38#64) .full ct1Ptr' ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
      ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToU64 (rb.sp + 0x490#64) .full (BitVec.ofNat 64 rkCap') ∗
      ptsToU64 (rb.sp + 0x498#64) .full rkPtr' ∗
      ptsToU64 (rb.sp + 0x4a0#64) .full 32#64 ∗
      ptsToU64 (rb.sp + 0x4a8#64) .full (BitVec.ofNat 64 mkCap') ∗
      ptsToU64 (rb.sp + 0x4b0#64) .full mkPtr' ∗
      ptsToU64 (rb.sp + 0x4b8#64) .full 32#64 ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗
      ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr' ∗
      ptsToU64 (rb.sp + 0x4e0#64) .full (BitVec.ofNat 64 hmacCap) ∗
      ptsToU64 (rb.sp + 0x4e8#64) .full hmacPtr ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsTo ssPtr .full ss ∗ m.Block ssPtr 32 ∗
      ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap ∗
      ptsToUninit ss0Ptr 32 ∗ m.Block ss0Ptr 32 ∗
      ptsToUninit ct1Ptr' ct1Cap' ∗ m.Block ct1Ptr' ct1Cap' ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      ptsTo rkPtr' .full auth'.rootKey ∗
      ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsTo mkPtr' .full auth'.macKey ∗
      ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      (if mac.length = 0 then emp else ptsToUninit macPtr mac.length ∗ m.Block macPtr mac.length) ∗
      ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end : Nat),
      pa ≤ pa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full (.error (.err .macVerifyFailed)) ∗
          ptsToUninit rb.sp 8 ∗
          ptsToUninit (rb.sp + 8#64) 8 ∗
          ptsToUninit (rb.sp + 0x10#64) 16 ∗
          ptsToUninit (rb.sp + 0x20#64) 8 ∗
          ptsToUninit (rb.sp + 0x28#64) 8 ∗
          ptsToUninit (rb.sp + 0x30#64) 8 ∗
          ptsToUninit (rb.sp + 0x38#64) 8 ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗
          ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
          ptsToUninit (rb.sp + 0x210#64) 48 ∗
          ptsToUninit (rb.sp + 0x490#64) 48 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 16 ∗
          ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4ec#64) pre post := by
  have hven_4f8 := hpl.ven_ek_sent_ct1 0x4f8 (by decide)
  have hven_50c := hpl.ven_ek_sent_ct1 0x50c (by decide)
  have hven_51c := hpl.ven_ek_sent_ct1 0x51c (by decide)
  have hven_534 := hpl.ven_ek_sent_ct1 0x534 (by decide)
  have hven_548 := hpl.ven_ek_sent_ct1 0x548 (by decide)
  have hven_55c := hpl.ven_ek_sent_ct1 0x55c (by decide)
  have hven_570 := hpl.ven_ek_sent_ct1 0x570 (by decide)
  have hven_584 := hpl.ven_ek_sent_ct1 0x584 (by decide)
  refine Reaches.mono_pre hpull ?_
  have hinfo_nz := bv64_ofNat_ne_zero hinfo_cap.1 hinfo_cap.2.1
  have hct1_nz := bv64_ofNat_ne_zero hct1_cap.1 hct1_cap.2.1
  have hdk_nz := bv64_ofNat_ne_zero hdk_cap.1 hdk_cap.2.1
  have hinfo_p := hinfo_cap.2.2
  have hct1_p := hct1_cap.2.2
  have hdk_p := hdk_cap.2.2
  have hrk_p := hrk_cap.2.2
  have hmk_p := hmk_cap.2.2
  have hx29m38 : rb.sp + 0x960#64 + 0xffffffffffffffc8#64 = rb.sp + 0x928#64 := by
    rw [BitVec.add_assoc]; rfl
  have hss_u : ptsTo ssPtr .full ss ⊢ |==> ptsToUninit ssPtr 32 := by
    simpa only [hss_len] using ptsTo_uninit_of_full ssPtr ss
  have hrk_reclaim :
      (ptsTo rkPtr' .full auth'.rootKey ∗
       ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap') ⊢
        |==> (ptsToUninit rkPtr' rkCap' ∗ m.Block rkPtr' rkCap') := by
    have h := reclaim_byteVec_buf m (bs := auth'.rootKey) (bufPtr := rkPtr') (cap := rkCap')
      (by omega) hrk_cap.2.1
    simpa only [hrk_len] using h
  have hmk_reclaim :
      (ptsTo mkPtr' .full auth'.macKey ∗
       ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap') ⊢
        |==> (ptsToUninit mkPtr' mkCap' ∗ m.Block mkPtr' mkCap') := by
    have h := reclaim_byteVec_buf m (bs := auth'.macKey) (bufPtr := mkPtr') (cap := mkCap')
      (by omega) hmk_cap.2.1
    simpa only [hmk_len] using h
  have hsp10_pair := u64_pair_eq_ptsTo16 (rb.sp + 0x10#64) infoPtr dkPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp10_pair
  sep_rw [hss_u, hrk_reclaim, hmk_reclaim, Entails.of_eq hsp10_pair]
  -- 0x4ec..0x4f8: free `ss`
  sym_steps 3
  rw [hx19, hx20, hx21, hx23, hx24, hx25, hx27, hx29]
  simp only [movw_32, movw_1]
  sym_call (deps.dealloc_no_refund_ok ssPtr 32 pa sa)
  -- 0x4fc..0x50c: free `info`
  sym_steps 2
  sym_branch hbr_info
  · exact absurd (beq_iff_eq.mp hbr_info) hinfo_nz
  · sym_steps 1
    simp only [movw_1]
    sym_call (deps.dealloc_no_refund_ok infoPtr infoCap pa sa)
    -- 0x510..0x51c: free `ss0`
    sym_steps 3
    simp only [movw_32, movw_1]
    sym_call (deps.dealloc_no_refund_ok ss0Ptr 32 pa sa)
    -- 0x520..0x534: load `x24 = decCap`, free `ct1'`
    sym_steps 2
    sym_branch hbr_ct1
    · exact absurd (beq_iff_eq.mp hbr_ct1) hct1_nz
    · sym_steps 2
      simp only [movw_1]
      sym_call (deps.dealloc_no_refund_ok ct1Ptr' ct1Cap' pa sa)
      -- 0x538..0x548: free `dk` (`x22 = dkPtr`)
      sym_steps 1
      sym_branch hbr_dk
      · exact absurd (beq_iff_eq.mp hbr_dk) hdk_nz
      · sym_steps 2
        simp only [movw_1]
        sym_call (deps.dealloc_no_refund_ok dkPtr dkCap pa sa)
        -- 0x54c..0x55c: free `auth'.rootKey`
        have hrk_bv_nz := bv64_ofNat_ne_zero (by omega) hrk_cap.2.1
        sym_steps 1
        sym_branch hbr_rk
        · exact absurd (beq_iff_eq.mp hbr_rk) hrk_bv_nz
        · sym_steps 2
          simp only [movw_1]
          sym_call (deps.dealloc_no_refund_ok rkPtr' rkCap' pa sa)
          -- 0x560..0x570: free `auth'.macKey`
          have hmk_bv_nz := bv64_ofNat_ne_zero (by omega) hmk_cap.2.1
          sym_steps 1
          sym_branch hbr_mk
          · exact absurd (beq_iff_eq.mp hbr_mk) hmk_bv_nz
          · sym_steps 2
            simp only [movw_1]
            sym_call (deps.dealloc_no_refund_ok mkPtr' mkCap' pa sa)
            -- Split `outPtr = 8 + 24 + 472` and materialize `s1f0`, `s210`, `out24`, `tail472`
            rw [ptsToUninit_split2 outPtr 8 496 (by decide),
                ptsToUninit_split2 (outPtr + 8#64) 24 472 (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            refine reaches_materialize_pull (rb.sp + 0x1f0#64) 32 (by sep_cancel; exact Entails.rfl)
              fun s1f0 hs1f0 => ?_
            refine reaches_materialize_pull (rb.sp + 0x210#64) 48 (by sep_cancel; exact Entails.rfl)
              fun s210 hs210 => ?_
            refine reaches_materialize_pull (outPtr + 8#64) 24 (by sep_cancel; exact Entails.rfl)
              fun out24 hout24 => ?_
            refine reaches_materialize_pull (outPtr + 32#64) 472 (by sep_cancel; exact Entails.rfl)
              fun tail472 htail472 => ?_
            have ha48_u :
                (ptsToU64 (rb.sp + 0x490#64) .full (BitVec.ofNat 64 rkCap') ∗
                 ptsToU64 (rb.sp + 0x498#64) .full rkPtr' ∗
                 ptsToU64 (rb.sp + 0x4a0#64) .full 32#64 ∗
                 ptsToU64 (rb.sp + 0x4a8#64) .full (BitVec.ofNat 64 mkCap') ∗
                 ptsToU64 (rb.sp + 0x4b0#64) .full mkPtr' ∗
                 ptsToU64 (rb.sp + 0x4b8#64) .full 32#64) ⊢
                  |==> ptsToUninit (rb.sp + 0x490#64) 48 := by
              have heq := ptsTo_auth6_eq (rb.sp + 0x490#64)
                (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
              rw [heq]
              have hu := ptsTo_uninit_of_full (rb.sp + 0x490#64)
                (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64)
              rw [authHdr6_length] at hu; exact hu
            have h928_u :
                (ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
                 ptsToUninit (rb.sp + 0x930#64) 8) ⊢ |==> ptsToUninit (rb.sp + 0x928#64) 16 := by
              have hu := ptsTo_uninit_of_full (rb.sp + 0x928#64) (leBytes64 (BitVec.ofNat 64 infoCap))
              simp only [Carbon.Pure.leBytes64_length] at hu
              sep_rw [hu]
              have hm := (ptsToUninit_add (addr := rb.sp + 0x928#64) (by decide : 8 + 8 ≤ 2 ^ 64)).symm
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
              rw [hm]; exact Carbon.bupd_intro _
            have h10_u :
                ptsTo (rb.sp + 0x10#64) .full (leBytes64 infoPtr ++ leBytes64 dkPtr) ⊢
                  |==> ptsToUninit (rb.sp + 0x10#64) 16 := by
              simpa using ptsTo_uninit_of_full (rb.sp + 0x10#64) (leBytes64 infoPtr ++ leBytes64 dkPtr)
            sep_rw [ha48_u, h928_u, h10_u,
              ptsTo_uninit_of_full rb.sp (leBytes64 mkPtr'),
              ptsTo_uninit_of_full (rb.sp + 8#64) (leBytes64 (BitVec.ofNat 64 (128 + mac.length))),
              ptsTo_uninit_of_full (rb.sp + 0x20#64) (leBytes64 (BitVec.ofNat 64 decCap)),
              ptsTo_uninit_of_full (rb.sp + 0x28#64) (leBytes64 (BitVec.ofNat 64 dkCap)),
              ptsTo_uninit_of_full (rb.sp + 0x38#64) (leBytes64 ct1Ptr'),
              ptsTo_pair64_uninit16 (rb.sp + 0x4c0#64) (BitVec.ofNat 64 ct1Cap') ct1Ptr',
              ptsTo_pair64_uninit16 (rb.sp + 0x4e0#64) (BitVec.ofNat 64 hmacCap) hmacPtr]
            -- 0x574..0x584: free `mac` if `mac.length ≠ 0`, then jump to `0x588`
            by_cases hmac0 : mac.length = 0
            · simp only [hmac0, ↓reduceIte]
              sym_branch hbr_mac
              refine reaches_intro_regs fun rb1 hrb1 => ?_
              have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
              exact ek_ct2_err_from_588_reaches hcode hpl deps rb1 stackRem decCap pa sa
                outPtr decPtr macPtr ct2Ptr s1f0 s210 out24 tail472 sets
                (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst hout_bnd
                (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                hct2_nz hdec_cap hsets hs1f0 hs210 hout24 htail472
                (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
                (fun rb_end pa' hpa' hsp' => by
                  rw [hrb1_sp]
                  refine Reaches.mono_pre (by sep_perm) (hk rb_end pa' hpa' (spSimdEq_trans ?_ hsp'))
                  repeat cases ‹Carbon.CalleeSavedPreserved _ _›
                  constructor <;> simp only [*])
            · simp only [hmac0, ↓reduceIte]
              have hmac_bv_nz := bv64_ofNat_ne_zero (by omega) (by omega : mac.length < 2 ^ 63)
              sym_branch hbr_mac
              · exact absurd (beq_iff_eq.mp hbr_mac) hmac_bv_nz
              · sym_steps 3
                simp only [movw_1]
                have hmac_nz := hmac_ptr hmac0
                sym_call (deps.dealloc_no_refund_ok macPtr mac.length pa sa)
                refine reaches_intro_regs fun rb1 hrb1 => ?_
                have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
                exact ek_ct2_err_from_588_reaches hcode hpl deps rb1 stackRem decCap pa sa
                  outPtr decPtr macPtr ct2Ptr s1f0 s210 out24 tail472 sets
                  (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst hout_bnd
                  (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                  hct2_nz hdec_cap hsets hs1f0 hs210 hout24 htail472
                  (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
                  (fun rb_end pa' hpa' hsp' => by
                    rw [hrb1_sp]
                    refine Reaches.mono_pre (by sep_perm) (hk rb_end pa' hpa' (spSimdEq_trans ?_ hsp'))
                    repeat cases ‹Carbon.CalleeSavedPreserved _ _›
                    constructor <;> simp only [*])

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
