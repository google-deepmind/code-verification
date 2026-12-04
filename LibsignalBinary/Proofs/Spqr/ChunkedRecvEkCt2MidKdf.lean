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
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` KDF & Reserve Continuation (`ChunkedRecvEkCt2MidKdf`)

Steps `0x23c..0x2ac` (`alloc_zeroed`, `hkdf_to_slice`, `Authenticator::update`, and `ct1.reserve(128)`
via `do_reserve_grow_ok`), chaining into `ChunkedRecvEkCt2Upper.ek_ct2_from_2ac_reaches` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2MidKdf

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_elim_left sepExists_sepConj_left bupd_intro
  ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rawVecGrowCapGen rawVecMinNonZeroCap
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch SortedSetPt Authenticator StatesResult MlKem
  hkdfMaxOkmLen hkdfToSliceUnchecked compare_prefix spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (AuthenticatorOwn SortedSetSliceOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx optAllocPhysCost optAllocSlotsCost
  ekSentCt1RecvRecvCt2ChunkAtom ctLabelAtom zeroSalt32Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  hkdfToSliceCallSpec_frameX16 hkdfToSliceCallSpec_frameX30
  authUpdateCallSpec_frameX16 authUpdateCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  maxUpTo le_maxUpTo emptyPolyDecoder movw_1 movw_32 movw_128 movw_960
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_exists_pull reaches_pure_pull hkdfToSliceUnchecked_length authUpdate_lengths
  SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (reaches_intro_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (reaches_pull_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper (
  sp_frame_sub ek_ct2_from_2ac_reaches
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  hkdfToSliceCallSpec_frameX16 hkdfToSliceCallSpec_frameX30
  authUpdateCallSpec_frameX16 authUpdateCallSpec_frameX30
  sp_frame_sub

attribute [local irreducible] hkdfToSliceUnchecked hmacWith word64OfBytesLE word128OfBytesLE

private theorem rawVecGrowCapGen_ct1_le {ct1Cap : Nat} (hge : 960 ≤ ct1Cap) (hle : ct1Cap ≤ 1087) :
    rawVecGrowCapGen 1 ct1Cap 1088 ≤ 2174 ∧ 1088 ≤ rawVecGrowCapGen 1 ct1Cap 1088 := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap
  simp only [↓reduceIte, Nat.max_def]
  split <;> split <;> omega

/-! ## 1. Auth Update + `ct1.reserve(128)` (`0x284..0x2ac`) -/

set_option maxHeartbeats 400000 in
private theorem ek_ct2_from_284_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_hk sa_hk : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr ss0Ptr ct2Ptr ssPtr : BitVec 64)
    (decCap infoCap dkCap ct1Cap : Nat)
    (ep : Epoch) (auth : Authenticator)
    (ct1 ct2 mac ss : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst_upper : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.deallocSN
      (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))) ≤ stackRem)
    (hst_au : deps.authUpdateSN ≤ stackRem)
    (hst_re : 112 + deps.reallocSN ≤ stackRem)
    (hpa_need : deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa_hk)
    (hsa_need : deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa_hk)
    (hroot_max : auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rev64 ep)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr) (hx27 : rb.x27 = ssPtr)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hct1_len : ct1.length = 960) (hct2_len : ct2.length = 128)
    (hmac_le : mac.length ≤ 32) (hss_len : ss.length = 32) (hsets : sets.length = 16)
    (hinfo_cap : 1 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64)
    (hct1_cap : 960 ≤ ct1Cap ∧ ct1Cap < 2 ^ 63 ∧ ct1Ptr ≠ 0#64 ∧ ct1Ptr.toNat + ct1Cap ≤ 2 ^ 64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hct2_nz : ct2Ptr ≠ 0#64)
    (hss_nz : ssPtr ≠ 0#64) (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (herr :
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ ct2))).take 32
      (compare_prefix mac computedMac != 0#8) = true →
        res = .error (.err .macVerifyFailed))
    (hok :
      let auth' := auth.update F ep ss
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
      ptsToU64 (rb.sp + 0x38#64) .full ct1Ptr ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
      ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗
      ptsToUninit (rb.sp + 0x480#64) 16 ∗
      AuthenticatorOwn m.Block (rb.sp + 0x490#64) .full auth ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr ∗
      ptsToU64 (rb.sp + 0x4d0#64) .full 960#64 ∗
      ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
      ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsToUninit (rb.sp + 0x930#64) 8 ∗
      ptsTo ct1Ptr .full ct1 ∗
      ptsToUninit (ct1Ptr + 960#64) (ct1Cap - 960) ∗ m.Block ct1Ptr ct1Cap ∗
      ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      ptsTo ssPtr .full ss ∗ m.Block ssPtr 32 ∗
      ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap ∗
      ptsToUninit ss0Ptr 32 ∗ m.Block ss0Ptr 32 ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_hk sa_hk ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa_hk - (deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
        optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa_hk - (deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
        optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa_end →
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
          ptsToUninit (rb.sp + 0x4c0#64) 24 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
          ptsToUninit (rb.sp + 0x928#64) 16 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x284#64) pre post := by
  have hven_294 := hpl.ven_ek_sent_ct1 0x294 (by decide)
  have hven_888 := hpl.ven_ek_sent_ct1 0x888 (by decide)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  subst hx19 hx21 hx22 hx24 hx25 hx27
  obtain ⟨hct1_ge, hct1_lt, hct1_nz, hct1_bnd⟩ := hct1_cap
  refine Reaches.mono_pre hpull ?_
  have hrb_eq : regsOwn rb =
      regsOwn { rb with x20 := rev64 rb.x22, x23 := BitVec.ofNat 64 mac.length, x29 := rb.sp + 0x960#64 } :=
    congrArg regsOwn (by cases rb; simp_all)
  sep_rw [Entails.of_eq hrb_eq]
  sym_steps 4
  simp only [movw_32]
  have hsp_490_al : (rb.sp + 0x490#64).toNat % 8 = 0 := by
    have : (rb.sp + 0x490#64).toNat = rb.sp.toNat + 0x490 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    omega
  have hsp_490_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x490) (n2 := 48) (by omega)
  have hroot_max' : auth.rootKey.length + ss.length ≤ MAX_MALLOC_REQ := by rw [hss_len]; exact hroot_max
  have hss_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 ss.length := by rw [hss_len]
  have hau := deps.auth_update_ok (rb.sp + 0x490#64) rb.x27 .full auth rb.x22 ss pa_hk sa_hk (by omega)
  sym_call hau
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa_au => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa_au
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa_au, hsa_au⟩
  let auth' := auth.update F rb.x22 ss
  obtain ⟨hrk_len, hmk_len⟩ := authUpdate_lengths F auth rb.x22 ss
  have m4c0 := (ptsToUninit_add (addr := rb.sp + 0x4c0#64) (by decide : 16 + 8 ≤ 2 ^ 64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at m4c0
  have hu_4d0 : ptsToU64 (rb.sp + 0x4d0#64) .full 960#64 ⊢ |==> ptsToUninit (rb.sp + 0x4d0#64) 8 := by
    change ptsTo (rb.sp + 0x4d0#64) .full (leBytes64 960#64) ⊢ _
    simpa only [Carbon.Pure.leBytes64_length] using ptsTo_uninit_of_full (rb.sp + 0x4d0#64) (leBytes64 960#64)
  have hct1_bv_ge : (0x3c0#64 : BitVec 64) ≤ BitVec.ofNat 64 ct1Cap := by
    rw [BitVec.le_def]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ct1Cap < 2 ^ 64)]
    exact hct1_ge
  sym_steps 3
  by_cases hgrow : ct1Cap ≤ 1087
  · have hls : BitVec.ofNat 64 ct1Cap - 0x3c0#64 ≤ 0x7f#64 := by
      rw [BitVec.le_def, BitVec.toNat_sub_of_le hct1_bv_ge,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ct1Cap - 960 ≤ 127; omega
    sym_branch hbr_grow
    · sym_steps 5
      simp only [movw_960, movw_128, movw_1]
      obtain ⟨hnew_le, hnew_ge⟩ := rawVecGrowCapGen_ct1_le hct1_ge hgrow
      have hnew_max : 1 * rawVecGrowCapGen 1 ct1Cap 1088 ≤ MAX_MALLOC_REQ :=
        Nat.le_trans (by rw [Nat.one_mul]; exact hnew_le) (by decide : 2174 ≤ MAX_MALLOC_REQ)
      have hp_re := le_maxUpTo reallocPhysCost hnew_le
      have hs_re := le_maxUpTo reallocSlotsCost hnew_le
      have hct1_rem :
          ptsToUninit (ct1Ptr + 960#64) (ct1Cap - 960) =
            ptsToUninit (ct1Ptr + BitVec.ofNat 64 ct1.length) (1 * ct1Cap - ct1.length) := by
        rw [hct1_len, Nat.one_mul]
      have hct1_blk : m.Block ct1Ptr ct1Cap = m.Block ct1Ptr (1 * ct1Cap) := by rw [Nat.one_mul]
      sep_rw [Entails.of_eq hct1_rem, Entails.of_eq hct1_blk]
      have hres := deps.do_reserve_grow_ok hpl hctx (rb.sp + 0x4c0#64) ct1Ptr 1 1 ct1Cap ct1 pa_au sa_au
      sym_call hres
      refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun ct1Ptr' => ?_
      rw [sepConj_assoc]; apply Reaches.pure_left
      rintro ⟨hct1Ptr'_nz, _, _, hct1Ptr'_bnd⟩
      let ct1Cap' := rawVecGrowCapGen 1 ct1Cap 1088
      have hct1Cap'_lt : ct1Cap' < 2 ^ 63 := by dsimp [ct1Cap']; omega
      sym_steps 4
      sep_rw [hu_4d0]
      refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_2ac hrb_2ac => ?_
      have hsp_cur : rb_2ac.sp = rb.sp := by rw [hrb_2ac]
      refine ek_ct2_from_2ac_reaches hcode hpl deps rb_2ac stackRem
        (pa_au - reallocPhysCost (1 * ct1Cap') + freePhysRefund (1 * ct1Cap))
        (sa_au - reallocSlotsCost (1 * ct1Cap'))
        rb.x19 rb.x21 infoPtr dkPtr macPtr ct1Ptr' rb.x24 rb.x25 rb.x27
        decCap infoCap dkCap ct1Cap' rb.x22 auth' ct1 ct2 mac ss sets res
        (by rw [hsp_cur]; exact hsp) (by rw [hsp_cur]; exact hsp_bnd) hst_upper
        (by dsimp [ct1Cap']; rw [Nat.one_mul]; omega)
        (by dsimp [ct1Cap']; rw [Nat.one_mul]; omega)
        hout_bnd hctl_bnd
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        hct1_len hct2_len hmac_le hss_len hrk_len hmk_len hsets
        hinfo_cap
        ⟨hnew_ge, hct1Cap'_lt, hct1Ptr'_nz, by simpa [Nat.one_mul] using hct1Ptr'_bnd⟩
        hdk_cap hdec_cap hmac_ptr hss0_nz hct2_nz hss_nz hss_bnd herr hok
        (by rw [hsp_cur]; dsimp only [auth']; try rw [hct1_len]; simp only [Nat.one_mul]; unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
      intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
      rw [hsp_cur]
      sep_rw [Entails.of_eq m4c0]
      refine Reaches.mono_pre (by sep_cancel)
        (hk rb_end pa_end sa_end
          (by dsimp [ct1Cap'] at hpa_end; rw [Nat.one_mul] at hpa_end; omega)
          (by dsimp [ct1Cap'] at hsa_end; rw [Nat.one_mul] at hsa_end; omega)
          (spSimdEq_trans ?_ hsp_end))
      repeat cases ‹Carbon.CalleeSavedPreserved _ _›
      constructor <;> simp only [*]
    · exact absurd hls (decide_eq_false_iff_not.mp hbr_grow)
  · have hnls : ¬ (BitVec.ofNat 64 ct1Cap - 0x3c0#64 ≤ 0x7f#64) := by
      rw [BitVec.le_def, BitVec.toNat_sub_of_le hct1_bv_ge,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ¬ (ct1Cap - 960 ≤ 127); omega
    sym_branch hbr_grow
    · exact absurd (of_decide_eq_true hbr_grow) hnls
    · sym_steps 1
      simp only [movw_960]
      sep_rw [hu_4d0]
      refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_2ac hrb_2ac => ?_
      have hsp_cur : rb_2ac.sp = rb.sp := by rw [hrb_2ac]
      refine ek_ct2_from_2ac_reaches hcode hpl deps rb_2ac stackRem pa_au sa_au
        rb.x19 rb.x21 infoPtr dkPtr macPtr ct1Ptr rb.x24 rb.x25 rb.x27
        decCap infoCap dkCap ct1Cap rb.x22 auth' ct1 ct2 mac ss sets res
        (by rw [hsp_cur]; exact hsp) (by rw [hsp_cur]; exact hsp_bnd) hst_upper
        (by omega) (by omega) hout_bnd hctl_bnd
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        (by rw [hrb_2ac]) (by rw [hrb_2ac]) (by rw [hrb_2ac])
        hct1_len hct2_len hmac_le hss_len hrk_len hmk_len hsets
        hinfo_cap ⟨by omega, hct1_lt, hct1_nz, hct1_bnd⟩ hdk_cap
        hdec_cap hmac_ptr hss0_nz hct2_nz hss_nz hss_bnd herr hok
        (by rw [hsp_cur]; dsimp only [auth']; unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
      intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
      rw [hsp_cur]
      sep_rw [Entails.of_eq m4c0]
      refine Reaches.mono_pre (by sep_cancel)
        (hk rb_end pa_end sa_end (by omega) (by omega) (spSimdEq_trans ?_ hsp_end))
      repeat cases ‹Carbon.CalleeSavedPreserved _ _›
      constructor <;> simp only [*]

/-! ## 2. `alloc_zeroed` + `hkdf_to_slice` (`0x23c..0x284`) -/

set_option maxHeartbeats 400000 in
/-- Continuation from `0x23c` (`alloc_zeroed`, `hkdf_to_slice`, `Authenticator::update`,
`ct1.reserve(128)`, and `ek_ct2_from_2ac_reaches`) to `0x5e0`. -/
theorem ek_ct2_from_23c_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa_c2 sa_c2 : Nat)
    (outPtr decPtr infoPtr dkPtr macPtr ct1Ptr ss0Ptr ct2Ptr : BitVec 64)
    (decCap infoCap dkCap ct1Cap : Nat)
    (ep : Epoch) (auth : Authenticator)
    (ss0 info ct1 ct2 mac : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst_upper : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.deallocSN
      (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))) ≤ stackRem)
    (hst_alz : deps.allocZeroedSN ≤ stackRem)
    (hst_hk : deps.hkdfSN ≤ stackRem)
    (hst_au : deps.authUpdateSN ≤ stackRem)
    (hst_re : 112 + deps.reallocSN ≤ stackRem)
    (hpa_need : mallocPhysCost 32 + deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa_c2)
    (hsa_need : mallocSlotsCost 32 + deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa_c2)
    (hroot_max : auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hsalt_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = rev64 ep)
    (hx21 : rb.x21 = decPtr) (hx22 : rb.x22 = ep)
    (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = ss0Ptr) (hx25 : rb.x25 = ct2Ptr)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hss0_len : ss0.length = 32) (hl_info : info.length = 41)
    (hct1_len : ct1.length = 960) (hct2_len : ct2.length = 128)
    (hmac_le : mac.length ≤ 32) (hsets : sets.length = 16)
    (hinfo_cap : 41 ≤ infoCap ∧ infoCap < 2 ^ 63 ∧ infoPtr ≠ 0#64 ∧ infoPtr.toNat + infoCap ≤ 2 ^ 64)
    (hct1_cap : 960 ≤ ct1Cap ∧ ct1Cap < 2 ^ 63 ∧ ct1Ptr ≠ 0#64 ∧ ct1Ptr.toNat + ct1Cap ≤ 2 ^ 64)
    (hdk_cap : 1 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hss0_nz : ss0Ptr ≠ 0#64) (hss0_bnd : ss0Ptr.toNat + 32 ≤ 2 ^ 64)
    (hct2_nz : ct2Ptr ≠ 0#64)
    (herr :
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ ct2))).take 32
      (compare_prefix mac computedMac != 0#8) = true →
        res = .error (.err .macVerifyFailed))
    (hok :
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ ct2))).take 32
      (compare_prefix mac computedMac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsToUninit outPtr 0x1f8 ∗
      ptsToUninit rb.sp 8 ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToUninit (rb.sp + 0x10#64) 8 ∗
      ptsToU64 (rb.sp + 0x18#64) .full dkPtr ∗
      ptsToU64 (rb.sp + 0x20#64) .full (BitVec.ofNat 64 decCap) ∗
      ptsToU64 (rb.sp + 0x28#64) .full (BitVec.ofNat 64 dkCap) ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToU64 (rb.sp + 0x38#64) .full ct1Ptr ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
      ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗
      ptsToUninit (rb.sp + 0x480#64) 16 ∗
      AuthenticatorOwn m.Block (rb.sp + 0x490#64) .full auth ∗
      ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr ∗
      ptsToU64 (rb.sp + 0x4d0#64) .full 960#64 ∗
      ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
      ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
      ptsToU64 (rb.sp + 0x928#64) .full (BitVec.ofNat 64 infoCap) ∗
      ptsTo (rb.sp + 0x930#64) .full (leBytes64 infoPtr ++ leBytes64 41#64) ∗
      ptsTo infoPtr .full info ∗
      ptsToUninit (infoPtr + 41#64) (infoCap - 41) ∗ m.Block infoPtr infoCap ∗
      ptsTo ss0Ptr .full ss0 ∗ m.Block ss0Ptr 32 ∗
      ptsTo ct1Ptr .full ct1 ∗
      ptsToUninit (ct1Ptr + 960#64) (ct1Cap - 960) ∗ m.Block ct1Ptr ct1Cap ∗
      ptsTo ct2Ptr .full ct2 ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      ptsToUninit dkPtr dkCap ∗ m.Block dkPtr dkCap ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa_c2 sa_c2 ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa_c2 - (mallocPhysCost 32 + deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
        optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa_c2 - (mallocSlotsCost 32 + deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
        optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa_end →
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
          ptsToUninit (rb.sp + 0x4c0#64) 24 ∗
          ptsToUninit (rb.sp + 0x4e0#64) 48 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 24 ∗
          ptsToUninit (rb.sp + 0x928#64) 24 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x23c#64) pre post := by
  have hven_240 := hpl.ven_ek_sent_ct1 0x240 (by decide)
  have hven_24c := hpl.ven_ek_sent_ct1 0x24c (by decide)
  have hven_280 := hpl.ven_ek_sent_ct1 0x280 (by decide)
  have hcode_2 :
      (ctx ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_2la :
      ((ctx ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    simp only [sepConj_assoc]; exact hcode_2
  subst hx19 hx21 hx22 hx24 hx25
  obtain ⟨hinfo_ge, hinfo_lt, hinfo_nz, hinfo_bnd⟩ := hinfo_cap
  refine Reaches.mono_pre hpull ?_
  have hrb_eq : regsOwn rb =
      regsOwn { rb with x20 := rev64 rb.x22, x23 := BitVec.ofNat 64 mac.length, x29 := rb.sp + 0x960#64 } :=
    congrArg regsOwn (by cases rb; simp_all)
  sep_rw [Entails.of_eq hrb_eq]
  sym_steps 1
  have hu_930 :
      ptsTo (rb.sp + 0x930#64) .full (leBytes64 infoPtr ++ leBytes64 41#64) ⊢
        |==> (ptsToUninit (rb.sp + 0x930#64) 8 ∗ ptsToUninit (rb.sp + 0x938#64) 8) := by
    have hu := ptsTo_uninit_of_full (rb.sp + 0x930#64) (leBytes64 infoPtr ++ leBytes64 41#64)
    simp only [List.length_append, Carbon.Pure.leBytes64_length] at hu
    rw [ptsToUninit_split2 (rb.sp + 0x930#64) 8 8 (by decide)] at hu
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hu
  sep_rw [hu_930]
  sym_call deps.shim_ok
  sym_steps 2
  simp only [movw_32, movw_1]
  sym_call (deps.alloc_zeroed_ok pa_c2 sa_c2)
  rw [← sepConj_assoc, ← sepConj_assoc]
  refine reaches_intro_regs fun rb_ss hrb_ss => ?_
  refine reaches_pure_pull
    (φ := rb_ss.x0 ≠ 0#64 ∧ rb_ss.x0.toNat % 16 = 0 ∧
      rb_ss.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_ss.x0.toNat + 32 ≤ 2 ^ 64)
    (by sep_cancel <;> first | exact Entails.rfl | simp_all)
    fun ⟨hss_nz, _, _, hss_bnd⟩ => ?_
  rw [hrb_ss]
  sym_branch hbr_ss_oom
  · have hnz' := hss_nz; rw [hrb_ss] at hnz'
    exact absurd (beq_iff_eq.mp hbr_ss_oom) hnz'
  · sym_steps 11
    simp only [movw_32]
    have hu_ss_init := ptsTo_uninit_of_full rb_ss.x0 (List.replicate 32 0#8)
    simp only [List.length_replicate] at hu_ss_init
    rw [hrb_ss] at hu_ss_init
    dsimp only [List.replicate] at hu_ss_init
    sep_rw [hu_ss_init]
    have hss_bnd' : rb_ss.x0.toNat + 32 ≤ 2 ^ 64 := by simpa using hss_bnd
    have hsalt_lt : (List.replicate 32 (0#8 : BitVec 8)).length < 2 ^ 61 := by decide
    have hss0_lt : ss0.length < 2 ^ 61 := by rw [hss0_len]; decide
    have hinfo_lt61 : info.length < 2 ^ 61 := by rw [hl_info]; decide
    have hokm_max : 32 ≤ hkdfMaxOkmLen := by decide
    have hinfo_bnd41 : infoPtr.toNat + info.length ≤ 2 ^ 64 := by omega
    have hss0_bnd32 : rb.x24.toNat + ss0.length ≤ 2 ^ 64 := by omega
    have hss0_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 ss0.length := by rw [hss0_len]
    have hinfo_bv : (41#64 : BitVec 64) = BitVec.ofNat 64 info.length := by rw [hl_info]
    have hhkdf := deps.hkdf_to_slice_ok (pa_c2 - mallocPhysCost 32) (sa_c2 - mallocSlotsCost 32)
      (pl.atomAddr zeroSalt32Atom.id)
      rb.x24 infoPtr rb_ss.x0 .discarded .full .full (List.replicate 32 0#8) ss0 info 32
    have hss_bnd_ret := hss_bnd'
    rw [hrb_ss] at hhkdf hss_bnd_ret; dsimp only at hhkdf hss_bnd_ret
    sym_call hhkdf
    let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
    have hss_len : ss.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32
    have hu_ss0 : ptsTo rb.x24 .full ss0 ⊢ |==> ptsToUninit rb.x24 32 := by
      simpa only [hss0_len] using ptsTo_uninit_of_full rb.x24 ss0
    have hu_info :
        (ptsTo infoPtr .full info ∗
         ptsToUninit (infoPtr + 41#64) (infoCap - 41) ∗ m.Block infoPtr infoCap) ⊢
          |==> (ptsToUninit infoPtr infoCap ∗ m.Block infoPtr infoCap) := by
      have h := reclaim_byteVec_buf m (bs := info) (bufPtr := infoPtr) (cap := infoCap)
        (by omega) hinfo_lt
      simpa only [hl_info] using h
    sep_rw [hu_ss0, hu_info]
    refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_284 hrb_284 => ?_
    have hsp_284 : rb_284.sp = rb.sp := by rw [hrb_284]
    refine ek_ct2_from_284_reaches hcode hctx hpl deps rb_284 stackRem
      (pa_c2 - mallocPhysCost 32) (sa_c2 - mallocSlotsCost 32)
      rb.x19 rb.x21 infoPtr dkPtr macPtr ct1Ptr rb.x24 rb.x25 rb_ss.x0
      decCap infoCap dkCap ct1Cap rb.x22 auth ct1 ct2 mac ss sets res
      (by rw [hsp_284]; exact hsp) (by rw [hsp_284]; exact hsp_bnd)
      hst_upper hst_au hst_re (by omega) (by omega) hroot_max hout_bnd hctl_bnd
      (by rw [hrb_284]) (by rw [hrb_284]) (by rw [hrb_284]) (by rw [hrb_284])
      (by rw [hrb_284]) (by rw [hrb_284]) (by rw [hrb_284])
      (by rw [hrb_284, hrb_ss]) (by rw [hrb_284])
      hct1_len hct2_len hmac_le hss_len hsets
      ⟨by omega, hinfo_lt, hinfo_nz⟩ hct1_cap hdk_cap hdec_cap hmac_ptr
      hss0_nz hct2_nz hss_nz hss_bnd' herr hok
      (by rw [hsp_284, hrb_ss]; dsimp only [ss]; unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
    intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
    rw [hsp_284]
    have m928 := (ptsToUninit_add (addr := rb.sp + 0x928#64) (by decide : 16 + 8 ≤ 2 ^ 64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at m928
    sep_rw [Entails.of_eq m928]
    refine Reaches.mono_pre (by sep_cancel)
      (hk rb_end pa_end sa_end (by omega) (by omega) (spSimdEq_trans ?_ hsp_end))
    repeat cases ‹Carbon.CalleeSavedPreserved _ _›
    constructor <;> simp only [*]

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2MidKdf
