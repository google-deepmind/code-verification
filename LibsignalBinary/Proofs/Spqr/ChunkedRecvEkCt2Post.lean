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
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Post-Compare Dispatcher (`ChunkedRecvEkCt2Post`)

Steps `0x4c8..0x5e0` of `EkSentCt1Received::recv_ct2_chunk` in [LibsignalBinary](../../../README.md),
dispatching the `.error`
branch (`0x4ec..0x5e0`) to `ChunkedRecvEkCt2PostErr.ek_ct2_err_epilogue_reaches` and stepping
`0x600..0x6c0` of the `.ok` branch into `ChunkedRecvEkCt2PostOk.ek_ct2_ok_from_6c4_reaches`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Post

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch SortedSetPt Authenticator StatesResult MlKem
  compare_prefix spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (SortedSetSliceOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement ekSentCt1RecvRecvCt2ChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (emptyPolyDecoder movw_1 movw_32)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_materialize_pull reaches_pure_pull SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack (
  authHdr6 authHdr6_length ptsTo_auth6_eq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (
  bv64_ofNat_ne_zero reaches_intro_regs writeSlice_length_eq ek_ct2_err_epilogue_reaches
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (
  getD_readSlice word64_readSlice8 word128_readSlice16 ek_ct2_ok_from_6c4_reaches
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  writeSlice_length_eq word64_readSlice8 word128_readSlice16

attribute [local irreducible] Carbon.Pure.writeSlice

/-! ## 1. BitVec & Slice Helpers for `0x4c8..0x6c0` -/

private theorem tst_w26_zero_beq (c : BitVec 8) :
    (BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c)) &&&
        1095216660735#64) == 0#32) = !(c != 0#8) := by
  revert c; decide

private theorem zext8_trunc (b : BitVec 8) :
    (((b.zeroExtend 32).zeroExtend 64).truncate 32).truncate 8 = b ∧
    ((b.zeroExtend 32).zeroExtend 64).truncate 8 = b ∧
    ((b.zeroExtend 64).truncate 32).truncate 8 = b ∧
    (b.zeroExtend 64).truncate 8 = b := by
  revert b; decide

private theorem leBytes128_pair_eq_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero,
    show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp; omega)]
  exact List.take_append_drop 16 bs

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

/-! ## 2. Post-Compare Dispatcher (`0x4c8..0x5e0`) -/

set_option maxHeartbeats 400000 in
/-- Steps `0x4c8 .. 0x5e0` of `EkSentCt1Received::recv_ct2_chunk` across both `.error`
(`0x4ec..0x5c4`) and `.ok` (`0x600..0x81c`) branches, converging at `0x5e0: add sp, sp, #0x960`
with all temporary heap blocks freed and all touched stack slots restored to `ptsToUninit`. -/
theorem ek_ct2_after_compare_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ss0Ptr ct2Ptr ssPtr hmacPtr rkPtr' mkPtr' : BitVec 64)
    (decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap' : Nat)
    (ep : Epoch) (auth' : Authenticator)
    (mac computedMac ss : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max deps.allocSN (Nat.max deps.deallocSN deps.dropSortedSet16SN) ≤ stackRem)
    (hpa32 : mallocPhysCost 32 ≤ pa) (hsa32 : mallocSlotsCost 32 ≤ sa)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hx0 : rb.x0 = (compare_prefix mac computedMac).zeroExtend 64)
    (hx19 : rb.x19 = outPtr) (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr) (hx27 : rb.x27 = ssPtr)
    (hx28 : rb.x28 = hmacPtr) (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hmac_le : mac.length ≤ 32) (hss_len : ss.length = 32)
    (hrk_len : auth'.rootKey.length = 32) (hmk_len : auth'.macKey.length = 32)
    (hsets : sets.length = 16)
    (hhmac_cap : 1 ≤ hmacCap ∧ hmacCap < 2 ^ 63 ∧ hmacPtr ≠ 0#64)
    (hinfo_cap : 1 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64)
    (hct1_cap : 1 ≤ ct1Cap' ∧ ct1Cap' < 2 ^ 63 ∧ ct1Ptr' ≠ 0#64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hrk_cap : 32 ≤ rkCap' ∧ rkCap' < 2 ^ 63 ∧ rkPtr' ≠ 0#64 ∧ rkPtr'.toNat + rkCap' ≤ 2 ^ 64)
    (hmk_cap : 32 ≤ mkCap' ∧ mkCap' < 2 ^ 63 ∧ mkPtr' ≠ 0#64 ∧ mkPtr'.toNat + mkCap' ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hct2_nz : ct2Ptr ≠ 0#64)
    (hss_nz : ssPtr ≠ 0#64) (_hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (herr : (compare_prefix mac computedMac != 0#8) = true → res = .error (.err .macVerifyFailed))
    (hok : (compare_prefix mac computedMac != 0#8) = false →
      ep ≠ BitVec.allOnes 64 ∧
      res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsToUninit outPtr 0x1f8 ∗ ptsToU64 rb.sp .full mkPtr' ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToU64 (rb.sp + 0x10#64) .full infoPtr ∗ ptsToU64 (rb.sp + 0x18#64) .full dkPtr ∗
      ptsToU64 (rb.sp + 0x20#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (rb.sp + 0x28#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗ ptsToU64 (rb.sp + 0x38#64) .full ct1Ptr' ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗ ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗ ptsToUninit (rb.sp + 0x480#64) 16 ∗
      ptsToU64 (rb.sp + 0x490#64) .full (BitVec.ofNat 64 rkCap') ∗
      ptsToU64 (rb.sp + 0x498#64) .full rkPtr' ∗ ptsToU64 (rb.sp + 0x4a0#64) .full 32#64 ∗
      ptsToU64 (rb.sp + 0x4a8#64) .full (BitVec.ofNat 64 mkCap') ∗
      ptsToU64 (rb.sp + 0x4b0#64) .full mkPtr' ∗ ptsToU64 (rb.sp + 0x4b8#64) .full 32#64 ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗ ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr' ∗
      ptsToU64 (rb.sp + 0x4e0#64) .full (BitVec.ofNat 64 hmacCap) ∗ ptsToU64 (rb.sp + 0x4e8#64) .full hmacPtr ∗
      ptsToUninit (rb.sp + 0x8a0#64) 16 ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗ ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsToUninit hmacPtr hmacCap ∗ m.Block hmacPtr hmacCap ∗
      ptsTo ssPtr .full ss ∗ m.Block ssPtr 32 ∗ ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap ∗
      ptsToUninit ss0Ptr 32 ∗ m.Block ss0Ptr 32 ∗ ptsToUninit ct1Ptr' ct1Cap' ∗ m.Block ct1Ptr' ct1Cap' ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      ptsTo rkPtr' .full auth'.rootKey ∗ ptsToUninit (rkPtr' + 32#64) (rkCap' - 32) ∗ m.Block rkPtr' rkCap' ∗
      ptsTo mkPtr' .full auth'.macKey ∗ ptsToUninit (mkPtr' + 32#64) (mkCap' - 32) ∗ m.Block mkPtr' mkCap' ∗
      (if mac.length = 0 then emp else ptsToUninit macPtr mac.length ∗ m.Block macPtr mac.length) ∗
      ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa - mallocPhysCost 32 ≤ pa_end → sa - mallocSlotsCost 32 ≤ sa_end → SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full res ∗
          ptsToUninit rb.sp 8 ∗ ptsToUninit (rb.sp + 8#64) 8 ∗ ptsToUninit (rb.sp + 0x10#64) 16 ∗
          ptsToUninit (rb.sp + 0x20#64) 8 ∗ ptsToUninit (rb.sp + 0x28#64) 8 ∗
          ptsToUninit (rb.sp + 0x30#64) 8 ∗ ptsToUninit (rb.sp + 0x38#64) 8 ∗
          ptsToUninit (rb.sp + 0x48#64) 0x180 ∗ ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
          ptsToUninit (rb.sp + 0x210#64) 48 ∗ ptsToUninit (rb.sp + 0x240#64) 64 ∗
          ptsToUninit (rb.sp + 0x480#64) 16 ∗ ptsToUninit (rb.sp + 0x490#64) 48 ∗
          ptsToUninit (rb.sp + 0x4c0#64) 16 ∗ ptsToUninit (rb.sp + 0x4e0#64) 16 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 16 ∗ ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x4c8#64) pre post := by
  have hven_4dc := hpl.ven_ek_sent_ct1 0x4dc (by decide)
  have hven_60c := hpl.ven_ek_sent_ct1 0x60c (by decide)
  have hven_618 := hpl.ven_ek_sent_ct1 0x618 (by decide)
  have hven_65c := hpl.ven_ek_sent_ct1 0x65c (by decide)
  have hven_670 := hpl.ven_ek_sent_ct1 0x670 (by decide)
  have hven_680 := hpl.ven_ek_sent_ct1 0x680 (by decide)
  have hven_698 := hpl.ven_ek_sent_ct1 0x698 (by decide)
  have hven_6ac := hpl.ven_ek_sent_ct1 0x6ac (by decide)
  have hven_6c0 := hpl.ven_ek_sent_ct1 0x6c0 (by decide)
  refine Reaches.mono_pre hpull ?_
  have hhmac_nz := bv64_ofNat_ne_zero hhmac_cap.1 hhmac_cap.2.1
  have hinfo_nz := bv64_ofNat_ne_zero hinfo_cap.1 hinfo_cap.2.1
  have hct1_nz := bv64_ofNat_ne_zero hct1_cap.1 hct1_cap.2.1
  have hdk_nz := bv64_ofNat_ne_zero hdk_cap.1 hdk_cap.2.1
  have hhmac_p := hhmac_cap.2.2
  have hinfo_p := hinfo_cap.2.2
  have hct1_p := hct1_cap.2.2
  have hdk_p := hdk_cap.2.2
  have hst_sub : Nat.max deps.deallocSN deps.dropSortedSet16SN ≤ stackRem := by
    simp only [Nat.max_le] at hst ⊢; exact hst.2
  have hst_alloc : deps.allocSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.1
  have hst_dealloc : deps.deallocSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.1
  -- 0x4c8..0x4dc: free `computedMac` (`hmacPtr`, `hmacCap`)
  sym_steps 2
  sym_branch hbr_hmac
  · exact absurd (beq_iff_eq.mp hbr_hmac) hhmac_nz
  · sym_steps 2
    rw [hx0, hx19, hx21, hx22, hx23, hx24, hx25, hx27, hx28, hx29]
    simp only [movw_1]
    sym_call (deps.dealloc_no_refund_ok hmacPtr hmacCap pa sa)
    -- 0x4e0..0x4e8: `tst w26, #0xff; add x20, sp, #0x1f0; b.eq 0x600`
    sym_steps 2
    sym_branch hbr_cmp
    · -- `.ok` branch (`0x600..0x81c`)
      have hcmp_false : (compare_prefix mac computedMac != 0#8) = false := by
        rw [tst_w26_zero_beq] at hbr_cmp; simpa using hbr_cmp
      obtain ⟨hep_ne_max, hres_ok⟩ := hok hcmp_false
      subst hres_ok
      -- 0x600..0x604: `adds x8, x22, #1; b.hs 0x8dc`
      sym_steps 1
      sym_branch hbr_ovf
      · exfalso
        have hep_lt : ep.toNat + 1 < 2 ^ 64 := by
          by_contra hge; apply hep_ne_max; apply BitVec.eq_of_toNat_eq
          have := ep.isLt; change ep.toNat = 2 ^ 64 - 1; omega
        simp at hbr_ovf; omega
      · sym_steps 1; sym_call deps.shim_ok; sym_steps 2
        simp only [movw_32, movw_1]
        sym_call (deps.alloc_ok pa sa)
        refine reaches_intro_regs fun rb_al hrb_al => ?_
        refine reaches_pure_pull
          (φ := rb_al.x0 ≠ 0#64 ∧ rb_al.x0.toNat % 16 = 0 ∧
            rb_al.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_al.x0.toNat + 32 ≤ 2 ^ 64)
          (by sep_cancel <;> first | exact Entails.rfl | simp_all)
          fun ⟨hssOut_nz, _, _, hssOut_bnd⟩ => ?_
        rw [hrb_al]
        sym_branch hbr_oom
        · have hnz' := hssOut_nz; rw [hrb_al] at hnz'
          exact absurd (beq_iff_eq.mp hbr_oom) hnz'
        · let a48 := authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64
          have ha48_len : (authHdr6 (BitVec.ofNat 64 rkCap') rkPtr' 32#64
            (BitVec.ofNat 64 mkCap') mkPtr' 32#64).length = 48 := authHdr6_length _ _ _ _ _ _
          have ha48_eq := ptsTo_auth6_eq (rb.sp + 0x490#64)
            (BitVec.ofNat 64 rkCap') rkPtr' 32#64 (BitVec.ofNat 64 mkCap') mkPtr' 32#64
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha48_eq
          sep_rw [Entails.of_eq ha48_eq]
          refine reaches_materialize_pull (rb.sp + 0x210#64) 48 (by sep_cancel; exact Entails.rfl)
            fun s210 hs210 => ?_
          sym_steps 15
          simp only [word64_readSlice8, word128_readSlice16,
            movw_32, movw_1, leBytes128_pair_eq_of_len32 hss_len]
          have hss_uninit : ptsTo ssPtr .full ss ⊢ |==> ptsToUninit ssPtr 32 := by
            simpa only [hss_len] using ptsTo_uninit_of_full ssPtr ss
          sep_rw [hss_uninit]
          sym_call (deps.dealloc_no_refund_ok ssPtr 32 (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
          sym_steps 1
          sym_branch hbr_info
          · exact absurd (beq_iff_eq.mp hbr_info) hinfo_nz
          · sym_steps 2; simp only [movw_1]
            sym_call (deps.dealloc_no_refund_ok infoPtr infoCap
              (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
            sym_steps 3; simp only [movw_32, movw_1]
            sym_call (deps.dealloc_no_refund_ok ss0Ptr 32
              (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
            sym_steps 2; sym_branch hbr_ct1
            · exact absurd (beq_iff_eq.mp hbr_ct1) hct1_nz
            · sym_steps 2; simp only [movw_1]
              sym_call (deps.dealloc_no_refund_ok ct1Ptr' ct1Cap'
                (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
              sym_steps 1; sym_branch hbr_dk
              · exact absurd (beq_iff_eq.mp hbr_dk) hdk_nz
              · sym_steps 2; simp only [movw_1]
                sym_call (deps.dealloc_no_refund_ok dkPtr dkCap
                  (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
                have hz8 := zext8_trunc (a48.getD 8 0#8)
                have hr8 : (Carbon.Pure.readSlice a48 8 1).getD 0 0#8 = a48.getD 8 0#8 := by
                  simpa only [Nat.add_zero] using getD_readSlice a48 8 1 0 (by decide)
                dsimp only [a48] at hz8 hr8
                by_cases hmac0 : mac.length = 0
                · simp only [hmac0, ↓reduceIte]
                  sym_branch hbr_mac
                  refine reaches_intro_regs fun rb1 hrb1 => ?_
                  have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
                  exact ek_ct2_ok_from_6c4_reaches hcode hpl deps rb1 stackRem
                    (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
                    outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ct2Ptr rb_al.x0 hmacPtr rkPtr' mkPtr'
                    decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap' ep auth' ss s210 sets
                    (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst_sub hout_bnd
                    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                    (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1, hrb_al])
                    (by rw [hrb1]; dsimp only; rw [hr8]; exact ⟨hz8.2.2.1, hz8.2.2.2⟩) (by rw [hrb1])
                    hss_len hrk_len hmk_len hsets hs210 hrk_cap hmk_cap hdec_cap
                    hct2_nz hssOut_nz (by simpa using hssOut_bnd)
                    (by rw [hrb1_sp, hrb_al]; sep_cancel; exact Entails.rfl)
                    (fun rb_end pa' hpa' hsp' => by
                      rw [hrb1_sp]
                      refine Reaches.mono_pre (by sep_perm)
                        (hk rb_end pa' (sa - mallocSlotsCost 32) hpa' (Nat.le_refl _)
                          (spSimdEq_trans ?_ hsp'))
                      repeat cases ‹Carbon.CalleeSavedPreserved _ _›
                      constructor <;> simp only [*])
                · simp only [hmac0, ↓reduceIte]
                  have hmac_bv_nz := bv64_ofNat_ne_zero (by omega) (by omega : mac.length < 2 ^ 63)
                  sym_branch hbr_mac
                  · exact absurd (beq_iff_eq.mp hbr_mac) hmac_bv_nz
                  · sym_steps 3; simp only [movw_1]
                    have hmac_nz := hmac_ptr hmac0
                    sym_call (deps.dealloc_no_refund_ok macPtr mac.length
                      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
                    refine reaches_intro_regs fun rb1 hrb1 => ?_
                    have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
                    exact ek_ct2_ok_from_6c4_reaches hcode hpl deps rb1 stackRem
                      (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
                      outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ct2Ptr rb_al.x0 hmacPtr rkPtr' mkPtr'
                      decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap' ep auth' ss s210 sets
                      (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst_sub hout_bnd
                      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1, hrb_al])
                      (by rw [hrb1]; dsimp only; rw [hr8]; exact ⟨hz8.2.2.1, hz8.2.2.2⟩) (by rw [hrb1])
                      hss_len hrk_len hmk_len hsets hs210 hrk_cap hmk_cap hdec_cap
                      hct2_nz hssOut_nz (by simpa using hssOut_bnd)
                      (by rw [hrb1_sp, hrb_al]; sep_cancel; exact Entails.rfl)
                      (fun rb_end pa' hpa' hsp' => by
                        rw [hrb1_sp]
                        refine Reaches.mono_pre (by sep_perm)
                          (hk rb_end pa' (sa - mallocSlotsCost 32) hpa' (Nat.le_refl _)
                            (spSimdEq_trans ?_ hsp'))
                        repeat cases ‹Carbon.CalleeSavedPreserved _ _›
                        constructor <;> simp only [*])
    · -- `.error` branch (`0x4ec..0x5e0`)
      have hcmp_true : (compare_prefix mac computedMac != 0#8) = true := by
        rw [tst_w26_zero_beq] at hbr_cmp; simpa using hbr_cmp
      have hres_err := herr hcmp_true
      subst hres_err
      refine reaches_intro_regs fun rb1 hrb1 => ?_
      have hrb1_sp : rb1.sp = rb.sp := by rw [hrb1]
      exact ek_ct2_err_epilogue_reaches hcode hpl deps rb1 stackRem pa sa
        outPtr decPtr infoPtr dkPtr macPtr ct1Ptr' ss0Ptr ct2Ptr ssPtr hmacPtr rkPtr' mkPtr'
        decCap infoCap dkCap ct1Cap' hmacCap rkCap' mkCap'
        auth' mac ss sets
        (by rw [hrb1_sp]; exact hsp) (by rw [hrb1_sp]; exact hsp_bnd) hst_sub hout_bnd
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        hmac_le hss_len hrk_len hmk_len hsets
        hinfo_cap hct1_cap hdk_cap
        ⟨hrk_cap.1, hrk_cap.2.1, hrk_cap.2.2.1⟩
        ⟨hmk_cap.1, hmk_cap.2.1, hmk_cap.2.2.1⟩
        hdec_cap hmac_ptr hss0_nz hct2_nz hss_nz
        (by rw [hrb1_sp]; sep_cancel; exact Entails.rfl)
        (fun rb_end pa' hpa' hsp' => by
          rw [hrb1_sp]
          refine Reaches.mono_pre (by sep_perm)
            (hk rb_end pa' sa (by omega) (by omega) (spSimdEq_trans ?_ hsp'))
          repeat cases ‹Carbon.CalleeSavedPreserved _ _›
          constructor <;> simp only [*])

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Post
