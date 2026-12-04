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
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Post

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Upper Continuation (`ChunkedRecvEkCt2Upper`)

Steps `0x2ac..0x5e0` of `EkSentCt1Received::recv_ct2_chunk` (`ct1.extend_from_slice(ct2)` copy,
`slice_concat3`, `hmac`, constant-time MAC compare `ek_ct2_compare_reaches`, and both `.ok`/`.error`
post-compare epilogues `ek_ct2_after_compare_reaches`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_elim_left sepExists_sepConj_left bupd_intro
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch SortedSetPt Authenticator StatesResult MlKem
  compare_prefix spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement optAllocPhysCost optAllocSlotsCost
  ekSentCt1RecvRecvCt2ChunkAtom ctLabelAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30
  libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder movw_1 movw_3 movw_8 movw_32 movw_35 readSlice_leBytes128_pair
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_exists_pull reaches_pure_pull u64_pair_eq_ptsTo16
  leBytes64_rev64_eq_u64ToBeBytes u64ToBeBytes_eq_toBEBytes8
  SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (
  bv64_ofNat_ne_zero reaches_intro_regs
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (
  word128_readSlice16 reaches_pull_regs
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare (ek_ct2_compare_reaches)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Post (ek_ct2_after_compare_reaches)

attribute [local irreducible] hmacWith

theorem getD_readSlice32 (bs : List (BitVec 8)) (off k : Nat) (hk : k < 32) :
    (Carbon.Pure.readSlice bs off 32).getD k 0#8 = bs.getD (off + k) 0#8 := by
  simp [Carbon.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

theorem word128_readSlice32_0 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE; simp only [Nat.zero_add]
  repeat rw [getD_readSlice32 bs off _ (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

theorem word128_readSlice32_16 (bs : List (BitVec 8)) :
    word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16 = word128OfBytesLE bs 16 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  repeat rw [getD_readSlice32 bs 0 _ (by decide)]

theorem sp_frame_sub (sp a b : BitVec 64) :
    sp + a - b = sp + (a - b) := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30
  libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30
  readSlice_leBytes128_pair word128_readSlice16
  word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

/-! ## 1. Shared `SpqrByteVecOwn` & `128`-Byte Quad-SIMD Split Helpers -/

theorem u64_triple_uninit (p : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := ptsTo_uninit_of_full p (leBytes64 v0)
  have h1 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v1)
  have h2 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 v2)
  simp only [Carbon.Pure.leBytes64_length] at h0 h1 h2
  change (ptsTo p .full _ ∗ ptsTo (p + 8#64) .full _ ∗ ptsTo (p + 16#64) .full _) ⊢ _
  sep_rw [h0, h1, h2]
  have hm1 := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
  have hm2 := (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2
  sep_rw [Entails.of_eq hm1, Entails.of_eq hm2]; exact bupd_intro _

theorem spqrByteVecOwn_eq (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr dq bs =
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
          bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap
            else emp)) := rfl

theorem ptsTo_128_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 32) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 32) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 32) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  have h2 : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 32)).symm
  have h3 : bs.drop 64 = (bs.drop 64).take 32 ++ bs.drop 96 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 64)).symm
  conv_lhs => rw [h1, h2, h3]
  rw [ptsTo_append (addr := p) (bs1 := bs.take 32) (by simp [h]),
      show (bs.take 32).length = 32 by simp [h],
      ptsTo_append (addr := p + 32#64) (bs1 := (bs.drop 32).take 32) (by simp [h]),
      show ((bs.drop 32).take 32).length = 32 by simp [h],
      ptsTo_append (addr := (p + 32#64) + 32#64) (bs1 := (bs.drop 64).take 32) (by simp [h]),
      show ((bs.drop 64).take 32).length = 32 by simp [h]]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_128_quad_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 32) 0) ++
       leBytes128 (word128OfBytesLE (bs.take 32) 16)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 32) 0) ++
       leBytes128 (word128OfBytesLE ((bs.drop 32).take 32) 16)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 32) 0) ++
       leBytes128 (word128OfBytesLE ((bs.drop 64).take 32) 16)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE (bs.drop 96) 0) ++
       leBytes128 (word128OfBytesLE (bs.drop 96) 16))) =
      ptsTo p .full bs := by
  have h32 : ∀ s : List (BitVec 8), s.length = 32 →
      leBytes128 (word128OfBytesLE s 0) ++ leBytes128 (word128OfBytesLE s 16) = s := by
    intro s hs
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
    simp only [List.drop_zero,
      show (s.drop 16).take 16 = s.drop 16 from List.take_of_length_le (by simp [hs])]
    exact List.take_append_drop 16 s
  rw [h32 (bs.take 32) (by simp [h]),
      h32 ((bs.drop 32).take 32) (by simp [h]),
      h32 ((bs.drop 64).take 32) (by simp [h]),
      h32 (bs.drop 96) (by simp [h])]
  exact (ptsTo_128_split p h).symm

/-! ## 2. Upper Continuation (`0x2ac..0x5e0`) -/

set_option maxHeartbeats 400000 in
private theorem ek_ct2_from_320_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_c3 sa_c3 : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ss0Ptr ct2Ptr ssPtr rkPtr' mkPtr' dataPtr : BitVec 64)
    (decCap infoCap dkCap ct1Cap' rkCap' mkCap' dataCap : Nat)
    (ep : Epoch) (auth' : Authenticator)
    (ctMacData mac ss : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst_16 : 16 ≤ stackRem) (hst_hm : deps.hmacSN ≤ stackRem) (hst_da : deps.deallocSN ≤ stackRem)
    (hst_post : Nat.max deps.allocSN (Nat.max deps.deallocSN deps.dropSortedSet16SN) ≤ stackRem)
    (hpa_need : deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa_c3)
    (hsa_need : deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa_c3)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = 32#64)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr)
    (hx26 : rb.x26 = mkPtr') (hx27 : rb.x27 = ssPtr)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hl_data : ctMacData.length = 1131) (hmac_le : mac.length ≤ 32) (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16)
    (hcomp_len32 : ((hmacWith F auth'.macKey ctMacData).take 32).length = 32)
    (hinfo_cap : 1 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64)
    (hct1_cap : 1088 ≤ ct1Cap' ∧ ct1Cap' < 2 ^ 63 ∧ ct1Ptr' ≠ 0#64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64 ∧ rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64 ∧ mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hdata_cap : 1131 ≤ dataCap ∧ dataCap < 2 ^ 63 ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat + dataCap ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hct2_nz : ct2Ptr ≠ 0#64)
    (hss_nz : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (herr : (compare_prefix mac ((hmacWith F auth'.macKey ctMacData).take 32) != 0#8) = true →
      res = .error (.err .macVerifyFailed))
    (hok : (compare_prefix mac ((hmacWith F auth'.macKey ctMacData).take 32) != 0#8) = false →
      ep ≠ BitVec.allOnes 64 ∧
      res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit outPtr 0x1f8 ∗
      ptsToUninit rb.sp 8 ∗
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
      ptsToUninit (rb.sp + 0x240#64) 64 ∗
      ptsToUninit (rb.sp + 0x480#64) 16 ∗
      ptsToU64 (rb.sp + 0x490#64) .full (BitVec.ofNat 64 rkCap') ∗
      ptsToU64 (rb.sp + 0x498#64) .full rkPtr' ∗
      ptsToU64 (rb.sp + 0x4a0#64) .full 32#64 ∗
      ptsTo rkPtr' .full auth'.rootKey ∗
      ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsToU64 (rb.sp + 0x4a8#64) .full (BitVec.ofNat 64 mkCap') ∗
      ptsToU64 (rb.sp + 0x4b0#64) .full mkPtr' ∗
      ptsToU64 (rb.sp + 0x4b8#64) .full 32#64 ∗
      ptsTo mkPtr' .full auth'.macKey ∗
      ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗
      ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr' ∗
      ptsToUninit (rb.sp + 0x4e0#64) 24 ∗
      ptsToUninit (rb.sp + 0x4f8#64) 24 ∗
      ptsToU64 (rb.sp + 0x8a0#64) .full (BitVec.ofNat 64 dataCap) ∗
      ptsTo (rb.sp + 0x8a8#64) .full (leBytes64 dataPtr ++ leBytes64 1131#64) ∗
      ptsTo dataPtr .full ctMacData ∗
      ptsToUninit (dataPtr + 1131#64) (dataCap - 1131) ∗ m.Block dataPtr dataCap ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsToUninit ct1Ptr' ct1Cap' ∗ m.Block ct1Ptr' ct1Cap' ∗
      ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      ptsTo ssPtr .full ss ∗ m.Block ssPtr 32 ∗
      ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap ∗
      ptsToUninit ss0Ptr 32 ∗ m.Block ss0Ptr 32 ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_c3 sa_c3 ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa_c3 - (deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa_c3 - (deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa_end →
      SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full res ∗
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
          ptsToUninit (rb.sp + 0x240#64) 64 ∗
          ptsToUninit (rb.sp + 0x480#64) 16 ∗
          ptsToUninit (rb.sp + 0x490#64) 48 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
          ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x320#64) pre post := by
  have hven_344 := hpl.ven_ek_sent_ct1 0x344 (by decide)
  have hven_358 := hpl.ven_ek_sent_ct1 0x358 (by decide)
  have hven_4c4 := hpl.ven_ek_sent_ct1 0x4c4 (by decide)
  subst hx19 hx21 hx22 hx24 hx25 hx26 hx27
  obtain ⟨hrk_le, hrk_lt, hrk_nz, hrk_bnd⟩ := hrk_cap
  obtain ⟨hmk_le, hmk_lt, hmk_nz, hmk_bnd⟩ := hmk_cap
  obtain ⟨hdata_le, hdata_lt, hdata_nz, hdata_bnd⟩ := hdata_cap
  refine Reaches.mono_pre hpull ?_
  have hrb_eq : regsOwn rb =
      regsOwn { rb with x20 := 32#64, x23 := BitVec.ofNat 64 mac.length, x29 := rb.sp + 0x960#64 } :=
    congrArg regsOwn (by cases rb; simp_all)
  sep_rw [Entails.of_eq hrb_eq]
  sym_steps 9
  simp only [movw_1, movw_32]
  have hmk_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 auth'.macKey.length := by rw [hmk_len]
  have hdata_bv : (1131#64 : BitVec 64) = BitVec.ofNat 64 ctMacData.length := by rw [hl_data]
  have hhmac := deps.hmac_ok (rb.sp + 0x4e0#64) rb.x26 dataPtr .full .full
    auth'.macKey ctMacData pa_c3 sa_c3
  sym_call hhmac
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa_hm => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa_hm
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa_hm, hsa_hm⟩
  have hdata_bv_nz := bv64_ofNat_ne_zero (by omega) hdata_lt
  have hu_data :
      (ptsTo dataPtr .full ctMacData ∗
       ptsToUninit (dataPtr + 1131#64) (dataCap - 1131) ∗ m.Block dataPtr dataCap) ⊢
        |==> (ptsToUninit dataPtr dataCap ∗ m.Block dataPtr dataCap) := by
    have h := reclaim_byteVec_buf m (bs := ctMacData) (bufPtr := dataPtr) (cap := dataCap)
      (by omega) hdata_lt
    simpa only [hl_data] using h
  have hu_8a0 :
      (ptsToU64 (rb.sp + 0x8a0#64) .full (BitVec.ofNat 64 dataCap) ∗
       ptsTo (rb.sp + 0x8a8#64) .full (leBytes64 dataPtr ++ leBytes64 1131#64)) ⊢
        |==> ptsToUninit (rb.sp + 0x8a0#64) 24 := by
    have hp := (u64_pair_eq_ptsTo16 (rb.sp + 0x8a8#64) dataPtr 1131#64).symm
    have ht := u64_triple_uninit (rb.sp + 0x8a0#64) (BitVec.ofNat 64 dataCap) dataPtr 1131#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp ht
    rw [hp]; exact Entails.trans (by sep_perm) ht
  sep_rw [hu_data]
  sym_steps 1
  sym_branch hbr_data
  · exact absurd (beq_iff_eq.mp hbr_data) hdata_bv_nz
  · sym_steps 2
    simp only [movw_1]
    sym_call (deps.dealloc_no_refund_ok dataPtr dataCap pa_hm sa_hm)
    sep_rw [hu_8a0]
    rw [ptsToUninit_split2 (rb.sp + 0x8a0#64) 16 8 (by decide)]
    let computedMac := (hmacWith F auth'.macKey ctMacData).take 32
    have hcomp_len : computedMac.length = 32 := hcomp_len32
    rw [spqrByteVecOwn_eq m.Block (rb.sp + 0x4e0#64) .full computedMac]
    refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun hmacCap => ?_
    rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro hmacPtr
    rw [sepConj_assoc]; apply Reaches.pure_left
    rintro ⟨_, hhmac_le, hhmac_lt, hhmac_nz, hhmac_bnd⟩
    have hhmac0 : hmacCap ≠ 0 := by omega
    simp only [hhmac0, hcomp_len, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps 1
    refine reaches_intro_regs fun rb_pre hrb_pre => ?_
    have hpre_sp : rb_pre.sp = rb.sp := by rw [hrb_pre]
    refine ek_ct2_compare_reaches hcode hven_4c4 deps.is_non_zero_ok
      rb_pre stackRem macPtr hmacPtr mac computedMac
      (by rw [hpre_sp]; exact hsp) hst_16 hmac_le hcomp_len
      (by rw [hrb_pre]) (by rw [hrb_pre])
      (fun hm => (hmac_ptr hm).2) (by omega)
      (by rw [hpre_sp]; sep_cancel; exact Entails.rfl) ?_
    intro rb_cmp hx0_cmp hx19_c _ hx21_c hx22_c hx23_c hx24_c hx25_c _ hx27_c hx28_c hx29_c hsp_c
    rw [hpre_sp]
    have hu_hmac :
        (ptsTo hmacPtr .full computedMac ∗
         ptsToUninit (hmacPtr + 32#64) (hmacCap - 32) ∗ m.Block hmacPtr hmacCap) ⊢
          |==> (ptsToUninit hmacPtr hmacCap ∗ m.Block hmacPtr hmacCap) := by
      have h := reclaim_byteVec_buf m (bs := computedMac) (bufPtr := hmacPtr) (cap := hmacCap)
        (by omega) hhmac_lt
      simpa only [hcomp_len] using h
    have hu_mac2 :
        (ptsTo macPtr .full mac ∗
         (if mac.length = 0 then emp
          else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) (mac.length - mac.length) ∗
            m.Block macPtr mac.length)) ⊢
          |==> (if mac.length = 0 then emp else ptsToUninit macPtr mac.length ∗ m.Block macPtr mac.length) := by
      by_cases hm0 : mac.length = 0
      · have hnil : mac = [] := List.eq_nil_of_length_eq_zero hm0
        subst hnil; simp [ptsTo_nil]; exact bupd_intro _
      · simp only [hm0, ↓reduceIte]
        exact reclaim_byteVec_buf m (Nat.le_refl mac.length) (by omega)
    simp only [Nat.sub_self] at hu_mac2
    have hu_4f0 :
        (ptsToU64 (rb.sp + 0x4f0#64) .full 32#64 ∗ ptsToUninit (rb.sp + 0x4f8#64) 24) ⊢
          |==> ptsToUninit (rb.sp + 0x4f0#64) 32 := by
      have hu := ptsTo_uninit_of_full (rb.sp + 0x4f0#64) (leBytes64 32#64)
      simp only [Carbon.Pure.leBytes64_length] at hu
      change (ptsTo (rb.sp + 0x4f0#64) .full _ ∗ _) ⊢ _
      sep_rw [hu]
      have hm := (ptsToUninit_add (addr := rb.sp + 0x4f0#64) (by decide : 8 + 24 ≤ 2 ^ 64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
      rw [hm]; exact bupd_intro _
    sep_rw [hu_hmac, hu_mac2, hu_4f0]
    have hsp_eq : rb_cmp.sp = rb.sp := hsp_c.sp_eq.trans hpre_sp
    refine ek_ct2_after_compare_reaches hcode hpl deps rb_cmp stackRem pa_hm sa_hm
      rb.x19 rb.x21 infoPtr dkPtr macPtr ct1Ptr' rb.x24 rb.x25 rb.x27 hmacPtr rkPtr' rb.x26
      decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap'
      rb.x22 auth' mac computedMac ss sets res
      (by rw [hsp_eq]; exact hsp) (by rw [hsp_eq]; exact hsp_bnd) hst_post
      (by omega) (by omega) hout_bnd hx0_cmp
      (by rw [hx19_c, hrb_pre]) (by rw [hx21_c, hrb_pre])
      (by rw [hx22_c, hrb_pre]) (by rw [hx23_c, hrb_pre])
      (by rw [hx24_c, hrb_pre]) (by rw [hx25_c, hrb_pre])
      (by rw [hx27_c, hrb_pre]) (by rw [hx28_c, hrb_pre])
      (by rw [hx29_c, hsp_eq, hrb_pre])
      hmac_le hss_len hrk_len hmk_len hsets
      ⟨by omega, hhmac_lt, hhmac_nz⟩ hinfo_cap
      ⟨by omega, hct1_cap.2.1, hct1_cap.2.2⟩ hdk_cap
      ⟨hrk_le, hrk_lt, hrk_nz, hrk_bnd⟩ ⟨hmk_le, hmk_lt, hmk_nz, hmk_bnd⟩
      hdec_cap (fun hm => (hmac_ptr hm).1) hss0_nz hct2_nz hss_nz hss_bnd
      herr hok
      (by rw [hsp_eq]; sep_cancel; exact Entails.rfl) ?_
    intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
    have hm_4e0 : (ptsToUninit (rb.sp + 0x4e0#64) 16 ∗ ptsToUninit (rb.sp + 0x4f0#64) 32) =
        ptsToUninit (rb.sp + 0x4e0#64) 48 := by
      have h := (ptsToUninit_add (addr := rb.sp + 0x4e0#64) (by decide : 16 + 32 ≤ 2 ^ 64)).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have hm_8a0 : (ptsToUninit (rb.sp + 0x8a0#64) 16 ∗ ptsToUninit (rb.sp + 0x8b0#64) 8) =
        ptsToUninit (rb.sp + 0x8a0#64) 24 := by
      have h := (ptsToUninit_add (addr := rb.sp + 0x8a0#64) (by decide : 16 + 8 ≤ 2 ^ 64)).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    rw [hsp_eq]
    sep_rw [Entails.of_eq hm_4e0, Entails.of_eq hm_8a0]
    refine Reaches.mono_pre (by sep_cancel)
      (hk rb_end pa_end sa_end (by omega) (by omega)
        (spSimdEq_trans ?_ (spSimdEq_trans hsp_c hsp_end)))
    repeat cases ‹Carbon.CalleeSavedPreserved _ _›
    constructor <;> simp only [*]

set_option maxHeartbeats 400000 in
/-- Continuation from `0x2ac` (`ct1.extend_from_slice(ct2)` write, `slice_concat3`, `hmac`,
`ek_ct2_compare_reaches`, and `ek_ct2_after_compare_reaches`) to `0x5e0`. -/
theorem ek_ct2_from_2ac_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ss0Ptr ct2Ptr ssPtr : BitVec 64)
    (decCap infoCap dkCap ct1Cap' : Nat)
    (ep : Epoch) (auth' : Authenticator)
    (ct1 ct2 mac ss : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.deallocSN
      (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))) ≤ stackRem)
    (hpa_need : optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa)
    (hsa_need : optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx8 : rb.x8 = 960#64) (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rev64 ep)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr) (hx27 : rb.x27 = ssPtr)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hct1_len : ct1.length = 960) (hct2_len : ct2.length = 128)
    (hmac_le : mac.length ≤ 32) (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16)
    (hinfo_cap : 1 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64)
    (hct1_cap : 1088 ≤ ct1Cap' ∧ ct1Cap' < 2 ^ 63 ∧ ct1Ptr' ≠ 0#64 ∧ ct1Ptr'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hct2_nz : ct2Ptr ≠ 0#64)
    (hss_nz : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (herr :
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ ct2))).take 32
      (compare_prefix mac computedMac != 0#8) = true →
        res = .error (.err .macVerifyFailed))
    (hok :
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ ct2))).take 32
      (compare_prefix mac computedMac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsToUninit outPtr 0x1f8 ∗
      ptsToUninit rb.sp 8 ∗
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
      ptsToUninit (rb.sp + 0x240#64) 64 ∗
      ptsToUninit (rb.sp + 0x480#64) 16 ∗
      AuthenticatorOwn m.Block (rb.sp + 0x490#64) .full auth' ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗
      ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr' ∗
      ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
      ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsTo ct1Ptr' .full ct1 ∗
      ptsToUninit (ct1Ptr' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Ptr' ct1Cap' ∗
      ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      ptsTo ssPtr .full ss ∗ m.Block ssPtr 32 ∗
      ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap ∗
      ptsToUninit ss0Ptr 32 ∗ m.Block ss0Ptr 32 ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa - (optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa - (optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa_end →
      SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full res ∗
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
          ptsToUninit (rb.sp + 0x240#64) 64 ∗
          ptsToUninit (rb.sp + 0x480#64) 16 ∗
          ptsToUninit (rb.sp + 0x490#64) 48 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
          ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x2ac#64) pre post := by
  have hven_31c := hpl.ven_ek_sent_ct1 0x31c (by decide)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (Carbon.sepConj_elim_left _ _) hcode
  subst hx19 hx21 hx22 hx24 hx25 hx27
  have hst_16 : 16 ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.1
  have hst_c3 : deps.concat3SN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.1
  have hst_hm : deps.hmacSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.1
  have hst_da : deps.deallocSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.1
  have hst_post : Nat.max deps.allocSN (Nat.max deps.deallocSN deps.dropSortedSet16SN) ≤ stackRem := by
    simp only [Nat.max_le] at hst ⊢
    exact ⟨hst.2.1, hst.2.2.1, hst.2.2.2.2.2⟩
  have hct1_p := hct1_cap.2.2.1
  have hct1_bnd := hct1_cap.2.2.2
  refine Reaches.mono_pre hpull ?_
  unfold AuthenticatorOwn
  refine reaches_pure_pull (φ := (rb.sp + 0x490#64).toNat + 48 ≤ 2 ^ 64)
    (by sep_cancel; exact Entails.rfl) fun _ => ?_
  rw [spqrByteVecOwn_eq m.Block (rb.sp + 0x490#64) .full auth'.rootKey]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun rkCap' => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro rkPtr'
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hrk_le, hrk_lt, hrk_nz, hrk_bnd⟩
  have hrk0 : rkCap' ≠ 0 := by omega
  simp only [hrk0, hrk_len, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  rw [spqrByteVecOwn_eq m.Block (rb.sp + 0x4a8#64) .full auth'.macKey]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun mkCap' => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro mkPtr'
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hmk_le, hmk_lt, hmk_nz, hmk_bnd⟩
  have hmk0 : mkCap' ≠ 0 := by omega
  simp only [hmk0, hmk_len, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have hct1_tail_split :
      ptsToUninit (ct1Ptr' + 960#64) (ct1Cap' - 960) =
        (ptsToUninit (ct1Ptr' + 960#64) 128 ∗
         ptsToUninit (ct1Ptr' + 1088#64) (ct1Cap' - 1088)) := by
    have h := ptsToUninit_add (addr := ct1Ptr' + 960#64) (m := 128) (n := ct1Cap' - 1088) (by omega)
    have hsum : 128 + (ct1Cap' - 1088) = ct1Cap' - 960 := by omega
    have ha : (ct1Ptr' + 960#64) + 128#64 = ct1Ptr' + 1088#64 := by rw [BitVec.add_assoc]; rfl
    rw [← hsum, h, ha]
  rw [hct1_tail_split,
      ptsToUninit_split2 (ct1Ptr' + 960#64) 64 64 (by decide),
      ptsToUninit_split2 (ct1Ptr' + 960#64) 32 32 (by decide),
      ptsToUninit_split2 ((ct1Ptr' + 960#64) + 64#64) 32 32 (by decide),
      ptsTo_128_split rb.x25 hct2_len,
      ptsToUninit_split2 (rb.sp + 0x240#64) 8 56 (by decide),
      ptsToUninit_split2 (rb.sp + 0x4e0#64) 16 32 (by decide),
      ptsToUninit_split2 (rb.sp + 0x4e0#64) 8 8 (by decide),
      ptsToUninit_split2 ((rb.sp + 0x4e0#64) + 16#64) 16 16 (by decide),
      ptsToUninit_split2 ((rb.sp + 0x4e0#64) + 16#64) 8 8 (by decide),
      ptsToUninit_split2 (((rb.sp + 0x4e0#64) + 16#64) + 16#64) 8 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 1
  rw [hx8, hx20, hx23, hx29]
  sym_steps 27
  repeat rw [word128_readSlice32_0]
  repeat rw [word128_readSlice32_16]
  repeat rw [sp_frame_sub]
  simp only [movw_35, movw_3, movw_8]
  have hct2_back := ptsTo_128_split rb.x25 hct2_len
  have hct1_app_128 := ptsTo_128_quad_eq (ct1Ptr' + 960#64) hct2_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hct1_app_128
  sep_rw [Entails.of_eq hct2_back.symm, Entails.of_eq hct1_app_128]
  have hct1_full :
      (ptsTo ct1Ptr' .full ct1 ∗ ptsTo (ct1Ptr' + 960#64) .full ct2) =
        ptsTo ct1Ptr' .full (ct1 ++ ct2) := by
    have h := (ptsTo_append (addr := ct1Ptr') (dq := .full) (bs1 := ct1) (bs2 := ct2)
      (by simp [hct1_len, hct2_len])).symm
    simpa only [hct1_len] using h
  have hbe_ep : ptsTo (rb.sp + 0x240#64) .full (leBytes64 (rev64 rb.x22)) =
      ptsTo (rb.sp + 0x240#64) .full (toBEBytes 8 rb.x22) := by
    rw [leBytes64_rev64_eq_u64ToBeBytes, u64ToBeBytes_eq_toBEBytes8]
  have hl_ctl : Authenticator.ctLabel.length = 35 := by decide
  have hl_be : (toBEBytes 8 rb.x22).length = 8 := by simp [toBEBytes]
  have hl_ct12 : (ct1 ++ ct2).length = 1088 := by simp [hct1_len, hct2_len]
  have h4f8_len : ptsTo (rb.sp + 0x4f8#64) .full (leBytes64 8#64) =
      ptsToU64 (rb.sp + 0x4f8#64) .full (BitVec.ofNat 64 (toBEBytes 8 rb.x22).length) := by
    rw [hl_be]; rfl
  have h508_len : ptsTo (rb.sp + 0x508#64) .full (leBytes64 1088#64) =
      ptsToU64 (rb.sp + 0x508#64) .full (BitVec.ofNat 64 (ct1.length + ct2.length)) := by
    rw [hct1_len, hct2_len]; rfl
  have htot1131 : Authenticator.ctLabel.length + (toBEBytes 8 rb.x22).length + (ct1.length + ct2.length) = 1131 := by
    rw [hl_ctl, hl_be, hct1_len, hct2_len]
  have htot_max : Authenticator.ctLabel.length + (toBEBytes 8 rb.x22).length + (ct1.length + ct2.length) ≤ MAX_MALLOC_REQ := by
    rw [htot1131]; decide
  have hpa_c3 : optAllocPhysCost (Authenticator.ctLabel.length + (toBEBytes 8 rb.x22).length + (ct1.length + ct2.length)) ≤ pa := by
    rw [htot1131]; omega
  have hsa_c3 : optAllocSlotsCost (Authenticator.ctLabel.length + (toBEBytes 8 rb.x22).length + (ct1.length + ct2.length)) ≤ sa := by
    rw [htot1131]; omega
  sep_rw [Entails.of_eq hct1_full, Entails.of_eq hbe_ep, Entails.of_eq h4f8_len, Entails.of_eq h508_len]
  have hc3 := deps.slice_concat3_ok (rb.sp + 0x8a0#64) (rb.sp + 0x4e0#64)
    (pl.atomAddr ctLabelAtom.id) (rb.sp + 0x240#64) ct1Ptr'
    .full .discarded .full .full
    Authenticator.ctLabel (toBEBytes 8 rb.x22) (ct1 ++ ct2) pa sa
  sym_call hc3
  try rw [htot1131]
  try rw [hl_ctl]
  try rw [hl_be]
  try rw [hct1_len]
  try rw [hct2_len]
  let ctMacData := Authenticator.ctLabel ++ toBEBytes 8 rb.x22 ++ (ct1 ++ ct2)
  have hl_data : ctMacData.length = 1131 := by dsimp [ctMacData]; simp [hl_ctl, hl_be, hl_ct12]
  rw [spqrByteVecOwn_eq m.Block (rb.sp + 0x8a0#64) .full ctMacData]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun dataCap => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro dataPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hdata_le, hdata_lt, hdata_nz, hdata_bnd⟩
  have hdata0 : dataCap ≠ 0 := by omega
  simp only [hdata0, hl_data, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have h8a8_pair := u64_pair_eq_ptsTo16 (rb.sp + 0x8a8#64) dataPtr 1131#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h8a8_pair
  have hu_4e0_24 := u64_triple_uninit (rb.sp + 0x4e0#64)
    (pl.atomAddr ctLabelAtom.id) 35#64 (rb.sp + 0x240#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu_4e0_24
  have hu_4f8_24 := u64_triple_uninit (rb.sp + 0x4f8#64) 8#64 ct1Ptr' 1088#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu_4f8_24
  have hu_240 :
      (ptsTo (rb.sp + 0x240#64) .full (toBEBytes 8 rb.x22) ∗ ptsToUninit (rb.sp + 0x248#64) 56) ⊢
        |==> ptsToUninit (rb.sp + 0x240#64) 64 := by
    have hu := ptsTo_uninit_of_full (rb.sp + 0x240#64) (toBEBytes 8 rb.x22)
    rw [hl_be] at hu
    sep_rw [hu]
    have hm := (ptsToUninit_add (addr := rb.sp + 0x240#64) (by decide : 8 + 56 ≤ 2 ^ 64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    rw [hm]; exact bupd_intro _
  have hu_ct1' :
      (ptsTo ct1Ptr' .full (ct1 ++ ct2) ∗
       ptsToUninit (ct1Ptr' + 1088#64) (ct1Cap' - 1088) ∗ m.Block ct1Ptr' ct1Cap') ⊢
        |==> (ptsToUninit ct1Ptr' ct1Cap' ∗ m.Block ct1Ptr' ct1Cap') := by
    have h := reclaim_byteVec_buf m (bs := ct1 ++ ct2) (bufPtr := ct1Ptr') (cap := ct1Cap')
      (by omega) hct1_cap.2.1
    simpa only [hl_ct12] using h
  have hu_ct2 : ptsTo rb.x25 .full ct2 ⊢ |==> ptsToUninit rb.x25 128 := by
    simpa only [hct2_len] using ptsTo_uninit_of_full rb.x25 ct2
  sep_rw [Entails.of_eq h8a8_pair, hu_4e0_24, hu_4f8_24, hu_240, hu_ct1', hu_ct2]
  refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_320 hrb_320 => ?_
  have hsp_320 : rb_320.sp = rb.sp := by rw [hrb_320]
  refine ek_ct2_from_320_reaches hcode hpl deps rb_320 stackRem
    (pa - optAllocPhysCost 1131) (sa - optAllocSlotsCost 1131)
    rb.x19 rb.x21 infoPtr dkPtr macPtr ct1Ptr' rb.x24 rb.x25 rb.x27 rkPtr' mkPtr' dataPtr
    decCap infoCap dkCap ct1Cap' rkCap' mkCap' dataCap
    rb.x22 auth' ctMacData mac ss sets res
    (by rw [hsp_320]; exact hsp) (by rw [hsp_320]; exact hsp_bnd)
    hst_16 hst_hm hst_da hst_post
    (by omega) (by omega) hout_bnd
    (by rw [hrb_320]) (by rw [hrb_320]) (by rw [hrb_320]) (by rw [hrb_320])
    (by rw [hrb_320]) (by rw [hrb_320]) (by rw [hrb_320])
    (by rw [hrb_320]) (by rw [hrb_320]) (by rw [hrb_320])
    hl_data hmac_le hss_len hrk_len hmk_len hsets
    (Authenticator.length_macCtUnchecked F auth' rb.x22 (ct1 ++ ct2))
    hinfo_cap ⟨hct1_cap.1, hct1_cap.2.1, hct1_cap.2.2.1⟩ hdk_cap
    ⟨by omega, hrk_lt, hrk_nz, hrk_bnd⟩ ⟨by omega, hmk_lt, hmk_nz, hmk_bnd⟩
    ⟨by omega, hdata_lt, hdata_nz, hdata_bnd⟩
    hdec_cap hmac_ptr hss0_nz hct2_nz hss_nz hss_bnd herr hok
    (by rw [hsp_320]; sep_cancel; exact Entails.rfl) ?_
  intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
  rw [hsp_320]
  refine Reaches.mono_pre (by sep_cancel)
    (hk rb_end pa_end sa_end (by omega) (by omega)
      (spSimdEq_trans ?_ hsp_end))
  repeat cases ‹Carbon.CalleeSavedPreserved _ _›
  constructor <;> simp only [*]

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
