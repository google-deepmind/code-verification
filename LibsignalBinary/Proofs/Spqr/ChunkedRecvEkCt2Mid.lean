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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2MidKdf

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Middle Continuation (`ChunkedRecvEkCt2Mid`)

Steps `0x128..0x23c` (`ct2` copy, `ct1` `960`-byte copy, `ML-KEM-768` `decaps`, `ss0` heap copy,
and `slice_concat2` `info`), chaining into `ChunkedRecvEkCt2MidKdf.ek_ct2_from_23c_reaches` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Mid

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
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch SortedSetPt Authenticator StatesResult MlKem
  sckaKeyInfoPrefix u64ToBeBytes hkdfToSliceUnchecked compare_prefix
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx optAllocPhysCost optAllocSlotsCost
  ekSentCt1RecvRecvCt2ChunkAtom ctLabelAtom sckaLabelAtom zeroSalt32Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps
  sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30
  mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (EkSentCt1RecvCt2ResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  maxUpTo emptyPolyDecoder
  movw_1 movw_2 movw_8 movw_32 movw_33 movw_960
  readSlice_leBytes128_pair memcpy_pure ptsTo_48_split_add
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (
  reaches_reloc_pull reaches_exists_pull reaches_pure_pull u64_pair_eq_ptsTo16
  leBytes64_rev64_eq_u64ToBeBytes SpSimdEq spSimdEq_trans
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (reaches_intro_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (
  word128_readSlice16 reaches_pull_regs
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper (
  spqrByteVecOwn_eq ptsTo_128_split ptsTo_128_quad_eq
  word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2MidKdf (ek_ct2_from_23c_reaches)

@[local simp]
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [Carbon.Pure.readSlice]

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30
  mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30
  readSlice_leBytes128_pair word128_readSlice16
  word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub

attribute [local irreducible] hkdfToSliceUnchecked hmacWith word64OfBytesLE word128OfBytesLE

/-! ## 1. `ML-KEM-768` Decaps + `ss0` Alloc + `slice_concat2` (`0x198..0x23c`) -/

set_option maxHeartbeats 400000 in
private theorem ek_ct2_from_198_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (outPtr decPtr dkPtr macPtr ct1Ptr ct2Ptr : BitVec 64)
    (decCap dkCap ct1Cap : Nat)
    (ep : Epoch) (auth : Authenticator)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (mac : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst_upper : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.deallocSN
      (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))) ≤ stackRem)
    (hst_al : deps.allocSN ≤ stackRem)
    (hst_alz : deps.allocZeroedSN ≤ stackRem)
    (hst_re : 112 + deps.reallocSN ≤ stackRem)
    (hst_dc : deps.decapsSN ≤ stackRem)
    (hst_c2 : deps.concat2SN ≤ stackRem)
    (hst_hk : deps.hkdfSN ≤ stackRem)
    (hst_au : deps.authUpdateSN ≤ stackRem)
    (hpa_need : mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
      deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa)
    (hsa_need : mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
      deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa)
    (hroot_max : auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hscka_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = 2400#64) (hx21 : rb.x21 = decPtr)
    (hx22 : rb.x22 = ep) (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx25 : rb.x25 = ct2Ptr) (hx27 : rb.x27 = BitVec.ofNat 64 decCap)
    (hx28 : rb.x28 = dkPtr) (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hmac_le : mac.length ≤ 32) (hsets : sets.length = 16)
    (hdk_cap : 2400 ≤ dkCap ∧ dkCap < 2 ^ 63 ∧ dkPtr ≠ 0#64 ∧ dkPtr.toNat + dkCap ≤ 2 ^ 64)
    (hct1_cap : 960 ≤ ct1Cap ∧ ct1Cap < 2 ^ 63 ∧ ct1Ptr ≠ 0#64 ∧ ct1Ptr.toNat + ct1Cap ≤ 2 ^ 64)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64))
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hct2_nz : ct2Ptr ≠ 0#64)
    (herr :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32
      (compare_prefix mac computedMac != 0#8) = true →
        res = .error (.err .macVerifyFailed))
    (hok :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32
      (compare_prefix mac computedMac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsToUninit outPtr 0x1f8 ∗
      ptsToUninit rb.sp 8 ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToUninit (rb.sp + 0x10#64) 8 ∗
      ptsToUninit (rb.sp + 0x18#64) 16 ∗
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
      ptsTo (rb.sp + 0x4e0#64) .full ct1Vec.toList ∗
      ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
      ptsToUninit (rb.sp + 0x928#64) 32 ∗
      ptsTo dkPtr .full dkVec.toList ∗
      ptsToUninit (dkPtr + 2400#64) (dkCap - 2400) ∗ m.Block dkPtr dkCap ∗
      ptsTo ct1Ptr .full ct1Vec.toList ∗
      ptsToUninit (ct1Ptr + 960#64) (ct1Cap - 960) ∗ m.Block ct1Ptr ct1Cap ∗
      ptsTo ct2Ptr .full ct2Vec.toList ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa - (mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
        deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
        optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa - (mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
        deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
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
          ptsToUninit (rb.sp + 0x4e0#64) 960 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
          ptsToUninit (rb.sp + 0x928#64) 32 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x198#64) pre post := by
  have hven_1dc := hpl.ven_ek_sent_ct1 0x1dc (by decide)
  have hven_1e0 := hpl.ven_ek_sent_ct1 0x1e0 (by decide)
  have hven_1ec := hpl.ven_ek_sent_ct1 0x1ec (by decide)
  have hven_238 := hpl.ven_ek_sent_ct1 0x238 (by decide)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_la :
      (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    simp only [sepConj_assoc]; exact hcode_ra
  subst hx19 hx21 hx22 hx25 hx28
  obtain ⟨hdk_le, hdk_lt, hdk_nz, hdk_bnd⟩ := hdk_cap
  have hdk_len : dkVec.toList.length = 2400 := dkVec.2
  have hct1_len : ct1Vec.toList.length = 960 := ct1Vec.2
  have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  have hsp_4e0_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x4e0) (n2 := 960) (by omega)
  refine Reaches.mono_pre hpull ?_
  have hrb_eq : regsOwn rb =
      regsOwn { rb with
        x20 := 2400#64, x23 := BitVec.ofNat 64 mac.length,
        x27 := BitVec.ofNat 64 decCap, x29 := rb.sp + 0x960#64 } :=
    congrArg regsOwn (by cases rb; simp_all)
  sep_rw [Entails.of_eq hrb_eq]
  rw [ptsTo_128_split rb.x25 hct2_len,
      ptsToUninit_split2 (rb.sp + 0x8a0#64) 64 64 (by decide),
      ptsToUninit_split2 (rb.sp + 0x8a0#64) 32 32 (by decide),
      ptsToUninit_split2 ((rb.sp + 0x8a0#64) + 64#64) 32 32 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 9
  repeat rw [word128_readSlice32_0]
  repeat rw [word128_readSlice32_16]
  sym_branch hbr_2400
  · sym_branch hbr_dk0
    · exact absurd (beq_iff_eq.mp hbr_dk0) hdk_nz
    · sym_steps 6
      repeat rw [sp_frame_sub]
      have hct2_ptr_back := (ptsTo_128_split rb.x25 hct2_len).symm
      have hct2_8a0 := ptsTo_128_quad_eq (rb.sp + 0x8a0#64) hct2_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hct2_8a0
      sep_rw [Entails.of_eq hct2_ptr_back, Entails.of_eq hct2_8a0]
      have hsp_8a0_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x8a0) (n2 := 128) (by omega)
      have hsp_928_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x928) (n2 := 32) (by omega)
      have hdk_2400_bnd : rb.x28.toNat + 2400 ≤ 2 ^ 64 := by omega
      have hdecaps := deps.decaps_ok rb.x28 (rb.sp + 0x4e0#64) (rb.sp + 0x8a0#64) (rb.sp + 0x928#64)
        .full .full .full dkVec ct1Vec ct2Vec
      sym_call hdecaps
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      have hss0_len : ss0.length = 32 := (K.decaps dkVec ct1Vec ct2Vec).2
      have hu_dk :
          (ptsTo rb.x28 .full dkVec.toList ∗
           ptsToUninit (rb.x28 + 2400#64) (dkCap - 2400) ∗ m.Block rb.x28 dkCap) ⊢
            |==> (ptsToUninit rb.x28 dkCap ∗ m.Block rb.x28 dkCap) := by
        have h := reclaim_byteVec_buf m (bs := dkVec.toList) (bufPtr := rb.x28) (cap := dkCap)
          (by omega) hdk_lt
        simpa only [hdk_len] using h
      have hu_4e0_960 : ptsTo (rb.sp + 0x4e0#64) .full ct1Vec.toList ⊢
          |==> (ptsToUninit (rb.sp + 0x4e0#64) 48 ∗ ptsToUninit (rb.sp + 0x510#64) 912) := by
        have hu := ptsTo_uninit_of_full (rb.sp + 0x4e0#64) ct1Vec.toList
        rw [hct1_len, ptsToUninit_split2 (rb.sp + 0x4e0#64) 48 912 (by decide)] at hu
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hu
      have hu_8a0_128 : ptsTo (rb.sp + 0x8a0#64) .full ct2Vec.toList ⊢
          |==> (ptsToUninit (rb.sp + 0x8a0#64) 24 ∗ ptsToUninit (rb.sp + 0x8b8#64) 104) := by
        have hu := ptsTo_uninit_of_full (rb.sp + 0x8a0#64) ct2Vec.toList
        rw [hct2_len, ptsToUninit_split2 (rb.sp + 0x8a0#64) 24 104 (by decide)] at hu
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hu
      sep_rw [hu_dk, hu_4e0_960, hu_8a0_128]
      sym_call deps.shim_ok
      sym_steps 2
      simp only [movw_32, movw_1]
      sym_call (deps.alloc_ok pa sa)
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
      refine reaches_intro_regs fun rb_ss0 hrb_ss0 => ?_
      refine reaches_pure_pull
        (φ := rb_ss0.x0 ≠ 0#64 ∧ rb_ss0.x0.toNat % 16 = 0 ∧
          rb_ss0.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_ss0.x0.toNat + 32 ≤ 2 ^ 64)
        (by sep_cancel <;> first | exact Entails.rfl | simp_all)
        fun ⟨hss0_nz, _, _, hss0_bnd⟩ => ?_
      rw [hrb_ss0]
      sym_branch hbr_ss0_oom
      · have hnz' := hss0_nz; rw [hrb_ss0] at hnz'
        exact absurd (beq_iff_eq.mp hbr_ss0_oom) hnz'
      · rw [ptsToUninit_split2 (rb.sp + 0x8a0#64) 8 16 (by decide),
            ptsToUninit_split2 (rb.sp + 0x4e0#64) 32 16 (by decide),
            ptsToUninit_split2 (rb.sp + 0x4e0#64) 16 16 (by decide),
            ptsToUninit_split2 (rb.sp + 0x4e0#64) 8 8 (by decide),
            ptsToUninit_split2 ((rb.sp + 0x4e0#64) + 16#64) 8 8 (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps 17
        repeat rw [word128_readSlice32_0]
        repeat rw [word128_readSlice32_16]
        repeat rw [sp_frame_sub]
        simp only [movw_33, movw_8, movw_2]
        have hss0_pair :
            leBytes128 (word128OfBytesLE ss0 0) ++ leBytes128 (word128OfBytesLE ss0 16) = ss0 := by
          rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
              Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
          simp only [List.drop_zero,
            show (ss0.drop 16).take 16 = ss0.drop 16 from List.take_of_length_le (by simp [hss0_len])]
          exact List.take_append_drop 16 ss0
        rw [hss0_pair]
        have hu_928 : ptsTo (rb.sp + 0x928#64) .full ss0 ⊢
            |==> (ptsToUninit (rb.sp + 0x928#64) 24 ∗ ptsToUninit (rb.sp + 0x940#64) 8) := by
          have hu := ptsTo_uninit_of_full (rb.sp + 0x928#64) ss0
          rw [hss0_len, ptsToUninit_split2 (rb.sp + 0x928#64) 24 8 (by decide)] at hu
          simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hu
        have hrev_be : ptsTo (rb.sp + 0x8a0#64) .full (leBytes64 (rev64 rb.x22)) =
            ptsTo (rb.sp + 0x8a0#64) .full (u64ToBeBytes rb.x22) := by
          rw [leBytes64_rev64_eq_u64ToBeBytes]
        have hl_scka : sckaKeyInfoPrefix.length = 33 := by decide
        have hl_u64be : (u64ToBeBytes rb.x22).length = 8 := by simp [u64ToBeBytes]
        have htot41 : sckaKeyInfoPrefix.length + (u64ToBeBytes rb.x22).length = 41 := by
          rw [hl_scka, hl_u64be]
        have htot41_max : sckaKeyInfoPrefix.length + (u64ToBeBytes rb.x22).length ≤ MAX_MALLOC_REQ := by
          rw [htot41]; decide
        have hpa_c2 : optAllocPhysCost (sckaKeyInfoPrefix.length + (u64ToBeBytes rb.x22).length) ≤
            pa - mallocPhysCost 32 := by rw [htot41]; omega
        have hsa_c2 : optAllocSlotsCost (sckaKeyInfoPrefix.length + (u64ToBeBytes rb.x22).length) ≤
            sa - mallocSlotsCost 32 := by rw [htot41]; omega
        sep_rw [hu_928, Entails.of_eq hrev_be]
        have hc2 := deps.slice_concat2_ok (rb.sp + 0x928#64) (rb.sp + 0x4e0#64)
          (pl.atomAddr sckaLabelAtom.id) (rb.sp + 0x8a0#64)
          .full .discarded .full sckaKeyInfoPrefix (u64ToBeBytes rb.x22)
          (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
        sym_call hc2
        try rw [htot41]
        try rw [hl_scka]
        try rw [hl_u64be]
        let info := sckaKeyInfoPrefix ++ u64ToBeBytes rb.x22
        have hl_info : info.length = 41 := by dsimp [info]; simp [hl_scka, hl_u64be]
        rw [spqrByteVecOwn_eq m.Block (rb.sp + 0x928#64) .full info]
        refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun infoCap => ?_
        rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro infoPtr
        rw [sepConj_assoc]; apply Reaches.pure_left
        rintro ⟨_, hinfo_le, hinfo_lt, hinfo_nz, hinfo_bnd⟩
        have hinfo0 : infoCap ≠ 0 := by omega
        simp only [hinfo0, hl_info, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        have h930_pair := u64_pair_eq_ptsTo16 (rb.sp + 0x930#64) infoPtr 41#64
        have h18_u64 := (u64_pair_eq_ptsTo16 (rb.sp + 0x18#64) rb.x28 (BitVec.ofNat 64 decCap)).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h930_pair h18_u64
        have hu_4e0_back :
            (ptsToU64 (rb.sp + 0x4e0#64) .full (pl.atomAddr sckaLabelAtom.id) ∗
             ptsToU64 (rb.sp + 0x4e8#64) .full 33#64 ∗
             ptsToU64 (rb.sp + 0x4f0#64) .full (rb.sp + 0x8a0#64) ∗
             ptsToU64 (rb.sp + 0x4f8#64) .full 8#64 ∗
             ptsToUninit (rb.sp + 0x500#64) 16) ⊢
              |==> ptsToUninit (rb.sp + 0x4e0#64) 48 := by
          change (ptsTo _ .full _ ∗ ptsTo _ .full _ ∗ ptsTo _ .full _ ∗ ptsTo _ .full _ ∗ _) ⊢ _
          sep_rw [ptsTo_uninit_of_full (rb.sp + 0x4e0#64) (leBytes64 (pl.atomAddr sckaLabelAtom.id)),
            ptsTo_uninit_of_full (rb.sp + 0x4e8#64) (leBytes64 33#64),
            ptsTo_uninit_of_full (rb.sp + 0x4f0#64) (leBytes64 (rb.sp + 0x8a0#64)),
            ptsTo_uninit_of_full (rb.sp + 0x4f8#64) (leBytes64 8#64)]
          simp only [Carbon.Pure.leBytes64_length]
          have m1 := (ptsToUninit_add (addr := rb.sp + 0x4f8#64) (by decide : 8 + 16 ≤ 2 ^ 64)).symm
          have m2 := (ptsToUninit_add (addr := rb.sp + 0x4f0#64) (by decide : 8 + 24 ≤ 2 ^ 64)).symm
          have m3 := (ptsToUninit_add (addr := rb.sp + 0x4e8#64) (by decide : 8 + 32 ≤ 2 ^ 64)).symm
          have m4 := (ptsToUninit_add (addr := rb.sp + 0x4e0#64) (by decide : 8 + 40 ≤ 2 ^ 64)).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at m1 m2 m3 m4
          sep_rw [Entails.of_eq m1, Entails.of_eq m2, Entails.of_eq m3, Entails.of_eq m4]
          exact bupd_intro _
        have hu_8a0_24 :
            (ptsTo (rb.sp + 0x8a0#64) .full (u64ToBeBytes rb.x22) ∗ ptsToUninit (rb.sp + 0x8a8#64) 16) ⊢
              |==> ptsToUninit (rb.sp + 0x8a0#64) 24 := by
          have hu := ptsTo_uninit_of_full (rb.sp + 0x8a0#64) (u64ToBeBytes rb.x22)
          rw [hl_u64be] at hu; sep_rw [hu]
          have hm := (ptsToUninit_add (addr := rb.sp + 0x8a0#64) (by decide : 8 + 16 ≤ 2 ^ 64)).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
          sep_rw [Entails.of_eq hm]; exact bupd_intro _
        sep_rw [Entails.of_eq h930_pair, Entails.of_eq h18_u64, hu_4e0_back, hu_8a0_24]
        refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_23c hrb_23c => ?_
        have hsp_23c : rb_23c.sp = rb.sp := by rw [hrb_23c]
        refine ek_ct2_from_23c_reaches hcode hctx hpl deps rb_23c stackRem
          (pa - mallocPhysCost 32 - optAllocPhysCost 41)
          (sa - mallocSlotsCost 32 - optAllocSlotsCost 41)
          rb.x19 rb.x21 infoPtr rb.x28 macPtr ct1Ptr rb_ss0.x0 rb.x25
          decCap infoCap dkCap ct1Cap rb.x22 auth ss0 info ct1Vec.toList ct2Vec.toList mac sets res
          (by rw [hsp_23c]; exact hsp) (by rw [hsp_23c]; exact hsp_bnd)
          hst_upper hst_alz hst_hk hst_au hst_re
          (by omega) (by omega) hroot_max hout_bnd hsalt_bnd hctl_bnd
          (by rw [hrb_23c]) (by rw [hrb_23c]) (by rw [hrb_23c]) (by rw [hrb_23c])
          (by rw [hrb_23c]) (by rw [hrb_23c, hrb_ss0]) (by rw [hrb_23c]) (by rw [hrb_23c])
          hss0_len hl_info hct1_len hct2_len hmac_le hsets
          ⟨by omega, hinfo_lt, hinfo_nz, hinfo_bnd⟩
          hct1_cap
          ⟨by omega, hdk_lt, hdk_nz⟩
          hdec_cap hmac_ptr hss0_nz (by simpa using hss0_bnd) hct2_nz
          herr hok
          (by rw [hsp_23c, hrb_ss0]; dsimp only [ss0, info];
              unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
        intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
        rw [hsp_23c]
        have m4e0 := (ptsToUninit_add (addr := rb.sp + 0x4e0#64) (by decide : 48 + 912 ≤ 2 ^ 64)).symm
        have m8a0 := (ptsToUninit_add (addr := rb.sp + 0x8a0#64) (by decide : 24 + 104 ≤ 2 ^ 64)).symm
        have m928 := (ptsToUninit_add (addr := rb.sp + 0x928#64) (by decide : 24 + 8 ≤ 2 ^ 64)).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at m4e0 m8a0 m928
        sep_rw [Entails.of_eq m4e0, Entails.of_eq m8a0, Entails.of_eq m928]
        refine Reaches.mono_pre (by sep_cancel)
          (hk rb_end pa_end sa_end (by omega) (by omega) (spSimdEq_trans ?_ hsp_end))
        repeat cases ‹Carbon.CalleeSavedPreserved _ _›
        constructor <;> simp only [*]

/-! ## 2. Entry Copy + `ct1` `memcpy` (`0x128..0x198`) -/

set_option maxHeartbeats 400000 in
/-- Steps `0x128..0x5e0` of `EkSentCt1Received::recv_ct2_chunk`. -/
theorem ek_ct2_from_128_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx pre frame : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) (stackRem pa sa : Nat)
    (outPtr selfPtr decPtr macPtr ct2Ptr : BitVec 64)
    (decCap : Nat)
    (ep : Epoch) (auth : Authenticator)
    (dkVec : List.Vector (BitVec 8) 2400)
    (ct1Vec : List.Vector (BitVec 8) 960)
    (ct2Vec : List.Vector (BitVec 8) 128)
    (mac : List (BitVec 8))
    (sets : List SortedSetPt)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : rb.sp.toNat + 0x960 ≤ 2 ^ 64)
    (hst : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.allocZeroedSN
      (Nat.max deps.deallocSN (Nat.max (112 + deps.reallocSN)
        (Nat.max deps.decapsSN (Nat.max deps.concat2SN
          (Nat.max deps.hkdfSN (Nat.max deps.authUpdateSN
            (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))))))))) ≤ stackRem)
    (hpa_need : mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
      deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
      optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32 ≤ pa)
    (hsa_need : mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
      deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
      optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32 ≤ sa)
    (hroot_max : auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ)
    (hout_bnd : outPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x1f8 ≤ 2 ^ 64)
    (hscka_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 48)
    (hsalt_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 48)
    (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 48)
    (hx0 : rb.x0 = ct2Ptr) (hx19 : rb.x19 = outPtr) (hx21 : rb.x21 = decPtr)
    (hx22 : rb.x22 = ep) (hx23 : rb.x23 = BitVec.ofNat 64 mac.length)
    (hx24 : rb.x24 = selfPtr) (hx27 : rb.x27 = BitVec.ofNat 64 decCap)
    (hx29 : rb.x29 = rb.sp + 0x960#64)
    (hmac_le : mac.length ≤ 32) (hsets : sets.length = 16)
    (hdec_cap : decCap < 2 ^ 63 ∧ (decCap ≠ 0 → decPtr ≠ 0#64) ∧
      (decCap ≠ 0 → decPtr.toNat + decCap ≤ 2 ^ 64) ∧ 128 + mac.length ≤ decCap)
    (hmac_ptr : mac.length ≠ 0 → macPtr ≠ 0#64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hct2_nz : ct2Ptr ≠ 0#64) (hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64)
    (herr :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32
      (compare_prefix mac computedMac != 0#8) = true →
        res = .error (.err .macVerifyFailed))
    (hok :
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := auth.update F ep ss
      let computedMac := (hmacWith F auth'.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32
      (compare_prefix mac computedMac != 0#8) = false →
        ep ≠ BitVec.allOnes 64 ∧
        res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩)))
    (hpull : pre ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackRem ∗
      ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsToUninit outPtr 0x1f8 ∗
      AuthenticatorOwn m.Block selfPtr .full auth ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full dkVec.toList ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full ct1Vec.toList ∗
      ptsToU64 (selfPtr + 0x60#64) .full ep ∗
      ptsToUninit (selfPtr + 0x68#64) 0x190 ∗
      ptsToUninit rb.sp 8 ∗
      ptsToU64 (rb.sp + 8#64) .full (BitVec.ofNat 64 (128 + mac.length)) ∗
      ptsToUninit (rb.sp + 0x10#64) 8 ∗
      ptsToUninit (rb.sp + 0x18#64) 16 ∗
      ptsToUninit (rb.sp + 0x28#64) 8 ∗
      ptsToU64 (rb.sp + 0x30#64) .full macPtr ∗
      ptsToUninit (rb.sp + 0x38#64) 8 ∗
      SortedSetSliceOwn m.Block (rb.sp + 0x48#64) .full sets ∗
      ptsToUninit (rb.sp + 0x1f0#64) 32 ∗
      ptsToUninit (rb.sp + 0x210#64) 48 ∗
      ptsToUninit (rb.sp + 0x240#64) 64 ∗
      ptsToUninit (rb.sp + 0x480#64) 16 ∗
      ptsToUninit (rb.sp + 0x490#64) 48 ∗
      ptsToUninit (rb.sp + 0x4c0#64) 24 ∗
      ptsToUninit (rb.sp + 0x4e0#64) 960 ∗
      ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
      ptsToUninit (rb.sp + 0x928#64) 32 ∗
      ptsToUninit ct2Ptr 128 ∗ m.Block ct2Ptr 128 ∗
      ptsTo macPtr .full mac ∗
      (if mac.length = 0 then emp
       else ptsToUninit (macPtr + BitVec.ofNat 64 mac.length) 0 ∗ m.Block macPtr mac.length) ∗
      ptsTo decPtr .full ct2Vec.toList ∗
      ptsToUninit (decPtr + 128#64) (decCap - 128) ∗ m.Block decPtr decCap ∗
      m.Heap pa sa ∗ frame)
    (hk : ∀ (rb_end : MachineRegs) (pa_end sa_end : Nat),
      pa - (mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 +
        deps.authUpdatePhysNeed auth + maxUpTo reallocPhysCost 2174 +
        optAllocPhysCost 1131 + deps.hmacPhysNeed + mallocPhysCost 32) ≤ pa_end →
      sa - (mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 +
        deps.authUpdateSlotsNeed auth + maxUpTo reallocSlotsCost 2174 +
        optAllocSlotsCost 1131 + deps.hmacSlotsNeed + mallocSlotsCost 32) ≤ sa_end →
      SpSimdEq rb rb_end →
      Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x5e0#64)
        (ctx ∗ regsOwn rb_end ∗ StackBelow rb.sp stackRem ∗
          EkSentCt1RecvCt2ResOwn (F := F) m.Block outPtr .full res ∗
          ptsToUninit selfPtr 0x1f8 ∗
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
          ptsToUninit (rb.sp + 0x4e0#64) 960 ∗
          ptsToUninit (rb.sp + 0x8a0#64) 128 ∗
          ptsToUninit (rb.sp + 0x928#64) 32 ∗
          m.Heap pa_end sa_end ∗ frame) post) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x128#64) pre post := by
  have hven_194 := hpl.ven_ek_sent_ct1 0x194 (by decide)
  have hcode_ra :
      (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_la :
      (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗
        ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
        CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by
    simp only [sepConj_assoc]; exact hcode_ra
  subst hx0 hx19 hx21 hx22 hx24
  let ct2Ptr := rb.x0
  let outPtr := rb.x19
  let decPtr := rb.x21
  let ep := rb.x22
  let selfPtr := rb.x24
  have hst_upper : Nat.max 16 (Nat.max deps.allocSN (Nat.max deps.deallocSN
      (Nat.max deps.concat3SN (Nat.max deps.hmacSN deps.dropSortedSet16SN)))) ≤ stackRem := by
    simp only [Nat.max_le] at hst ⊢
    exact ⟨hst.1, hst.2.1, hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1,
      hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2⟩
  have hst_al : deps.allocSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.1
  have hst_alz : deps.allocZeroedSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.1
  have hst_re : 112 + deps.reallocSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.1
  have hst_dc : deps.decapsSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.2.1
  have hst_c2 : deps.concat2SN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.2.2.1
  have hst_hk : deps.hkdfSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.2.2.2.1
  have hst_au : deps.authUpdateSN ≤ stackRem := by simp only [Nat.max_le] at hst; exact hst.2.2.2.2.2.2.2.2.1
  refine Reaches.mono_pre hpull ?_
  refine reaches_reloc_pull selfPtr (relocatable_authenticatorOwn m.Block auth)
    (by dsimp [selfPtr]; omega) (by sep_cancel; exact Entails.rfl) fun authBs Hauth hauth_len hauth_rec => ?_
  rw [spqrByteVecOwn_eq m.Block (selfPtr + 0x30#64) .full dkVec.toList]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun dkCap => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro dkPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hdk_le, hdk_lt, hdk_nz, hdk_bnd⟩
  have hdk_len : dkVec.toList.length = 2400 := dkVec.2
  have hdk0 : dkCap ≠ 0 := by omega
  simp only [hdk0, hdk_len, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  rw [spqrByteVecOwn_eq m.Block (selfPtr + 0x48#64) .full ct1Vec.toList]
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun ct1Cap => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro ct1Ptr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hct1_le, hct1_lt, hct1_nz, hct1_bnd⟩
  have hct1_len : ct1Vec.toList.length = 960 := ct1Vec.2
  have hct10 : ct1Cap ≠ 0 := by omega
  simp only [hct10, hct1_len, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  have hdk_pair := u64_pair_eq_ptsTo16 (selfPtr + 0x30#64) (BitVec.ofNat 64 dkCap) dkPtr
  have hct1_pair := u64_pair_eq_ptsTo16 (selfPtr + 0x48#64) (BitVec.ofNat 64 ct1Cap) ct1Ptr
  have ha_split := ptsTo_48_split_add selfPtr 0#64 hauth_len
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hdk_pair hct1_pair ha_split
  rw [ptsTo_128_split decPtr hct2_len,
      ptsToUninit_split2 ct2Ptr 64 64 (by decide),
      ptsToUninit_split2 ct2Ptr 32 32 (by decide),
      ptsToUninit_split2 (ct2Ptr + 64#64) 32 32 (by decide),
      ha_split,
      ptsToUninit_split2 (rb.sp + 0x490#64) 32 16 (by decide),
      ptsToUninit_split2 (rb.sp + 0x490#64) 16 16 (by decide),
      ptsToUninit_split2 (rb.sp + 0x4c0#64) 16 8 (by decide)]
  sep_rw [Entails.of_eq hdk_pair, Entails.of_eq hct1_pair]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 1
  rw [hx23, hx27, hx29]
  sym_steps 21
  repeat rw [word128_readSlice32_0]
  repeat rw [word128_readSlice32_16]
  simp only [Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen,
    Carbon.word128OfBytesLE_leBytes128]
  sym_branch hbr_960
  · have hct2_at_ptr := ptsTo_128_quad_eq rb.x0 hct2_len
    have hct2_at_dec := (ptsTo_128_split rb.x21 hct2_len).symm
    have h4c0_back :
        ptsTo (rb.sp + 0x4c0#64) .full (leBytes128 (ct1Ptr ++ BitVec.ofNat 64 ct1Cap)) =
          (ptsToU64 (rb.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
           ptsToU64 (rb.sp + 0x4c8#64) .full ct1Ptr) := by
      rw [Carbon.Pure.leBytes128_append]
      have h := (u64_pair_eq_ptsTo16 (rb.sp + 0x4c0#64) (BitVec.ofNat 64 ct1Cap) ct1Ptr).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have h490_auth :
        (ptsTo (rb.sp + 0x490#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
         ptsTo (rb.sp + 0x4a0#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo (rb.sp + 0x4b0#64) .full (leBytes128 (word128OfBytesLE authBs 32))) =
          ptsTo (rb.sp + 0x490#64) .full authBs := by
      have hs := (ptsTo_48_split_add (rb.sp + 0x490#64) 0#64 hauth_len).symm
      simpa only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using hs
    have hsp_490_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x490) (n2 := 48) (by omega)
    sep_rw [Entails.of_eq hct2_at_ptr, Entails.of_eq hct2_at_dec, Entails.of_eq h4c0_back,
      Entails.of_eq h490_auth, hauth_rec (rb.sp + 0x490#64) hsp_490_bnd]
    have ha_self := (ptsTo_48_split_add selfPtr 0#64 hauth_len).symm
    simp only [BitVec.add_zero, BitVec.reduceAdd] at ha_self
    sep_rw [Entails.of_eq ha_self]
    have hu_self :
        (ptsTo selfPtr .full authBs ∗
         ptsTo (selfPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 dkCap) ++ leBytes64 dkPtr) ∗
         ptsToU64 (selfPtr + 64#64) .full 2400#64 ∗
         ptsTo (selfPtr + 72#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr) ∗
         ptsToU64 (selfPtr + 88#64) .full 960#64 ∗
         ptsToU64 (selfPtr + 96#64) .full ep ∗
         ptsToUninit (selfPtr + 104#64) 400) ⊢
          |==> ptsToUninit selfPtr 0x1f8 := by
      change (ptsTo selfPtr .full authBs ∗ ptsTo _ .full _ ∗ ptsTo _ .full _ ∗
        ptsTo _ .full _ ∗ ptsTo _ .full _ ∗ ptsTo _ .full _ ∗ _) ⊢ _
      sep_rw [ptsTo_uninit_of_full selfPtr authBs,
        ptsTo_uninit_of_full (selfPtr + 48#64) (leBytes64 (BitVec.ofNat 64 dkCap) ++ leBytes64 dkPtr),
        ptsTo_uninit_of_full (selfPtr + 64#64) (leBytes64 2400#64),
        ptsTo_uninit_of_full (selfPtr + 72#64) (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Ptr),
        ptsTo_uninit_of_full (selfPtr + 88#64) (leBytes64 960#64),
        ptsTo_uninit_of_full (selfPtr + 96#64) (leBytes64 ep)]
      simp only [hauth_len, List.length_append, Carbon.Pure.leBytes64_length]
      have m1 := (ptsToUninit_add (addr := selfPtr + 96#64) (by decide : 8 + 400 ≤ 2 ^ 64)).symm
      have m2 := (ptsToUninit_add (addr := selfPtr + 88#64) (by decide : 8 + 408 ≤ 2 ^ 64)).symm
      have m3 := (ptsToUninit_add (addr := selfPtr + 72#64) (by decide : 16 + 416 ≤ 2 ^ 64)).symm
      have m4 := (ptsToUninit_add (addr := selfPtr + 64#64) (by decide : 8 + 432 ≤ 2 ^ 64)).symm
      have m5 := (ptsToUninit_add (addr := selfPtr + 48#64) (by decide : 16 + 440 ≤ 2 ^ 64)).symm
      have m6 := (ptsToUninit_add (addr := selfPtr) (by decide : 48 + 456 ≤ 2 ^ 64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at m1 m2 m3 m4 m5 m6
      sep_rw [Entails.of_eq m1, Entails.of_eq m2, Entails.of_eq m3,
        Entails.of_eq m4, Entails.of_eq m5, Entails.of_eq m6]
      exact bupd_intro _
    have hu_dec :
        (ptsTo decPtr .full ct2Vec.toList ∗
         ptsToUninit (decPtr + 128#64) (decCap - 128) ∗ m.Block decPtr decCap) ⊢
          |==> (if decCap = 0 then emp else ptsToUninit decPtr decCap ∗ m.Block decPtr decCap) := by
      have hd0 : decCap ≠ 0 := by omega
      simp only [hd0, ↓reduceIte]
      have h := reclaim_byteVec_buf m (bs := ct2Vec.toList) (bufPtr := decPtr) (cap := decCap)
        (by omega) hdec_cap.1
      simpa only [hct2_len] using h
    sep_rw [hu_self, hu_dec]
    sym_steps 4
    simp only [movw_960]
    have hsp_4e0_bnd := add_ofNat_bound (ptr := rb.sp) (n1 := 0x4e0) (n2 := 960) (by omega)
    have hpure_mc_ct1 := memcpy_pure ct1Vec.toList (rb.sp + 0x4e0#64) ct1Ptr 960#64 960
      rfl hct1_len hsp_4e0_bnd (by omega)
    sym_call (deps.memcpy_ok .full ct1Vec.toList)
    refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb_198 hrb_198 => ?_
    have hsp_198 : rb_198.sp = rb.sp := by rw [hrb_198]
    refine ek_ct2_from_198_reaches hcode hctx hpl deps rb_198 stackRem pa sa
      outPtr decPtr dkPtr macPtr ct1Ptr ct2Ptr decCap dkCap ct1Cap ep auth dkVec ct1Vec ct2Vec mac sets res
      (by rw [hsp_198]; exact hsp) (by rw [hsp_198]; exact hsp_bnd)
      hst_upper hst_al hst_alz hst_re hst_dc hst_c2 hst_hk hst_au
      hpa_need hsa_need hroot_max hout_bnd hscka_bnd hsalt_bnd hctl_bnd
      (by rw [hrb_198]) (by rw [hrb_198]) (by rw [hrb_198]) (by rw [hrb_198])
      (by rw [hrb_198]) (by rw [hrb_198]) (by rw [hrb_198])
      (by rw [hrb_198]) (by rw [hrb_198])
      hmac_le hsets
      ⟨by omega, hdk_lt, hdk_nz, hdk_bnd⟩
      ⟨by omega, hct1_lt, hct1_nz, hct1_bnd⟩
      ⟨hdec_cap.1, hdec_cap.2.1⟩ hmac_ptr hct2_nz herr hok
      (by rw [hsp_198]; unfold ptsToU64; sep_cancel; exact Entails.rfl) ?_
    intro rb_end pa_end sa_end hpa_end hsa_end hsp_end
    rw [hsp_198]
    refine Reaches.mono_pre (by sep_cancel)
      (hk rb_end pa_end sa_end hpa_end hsa_end (spSimdEq_trans ?_ hsp_end))
    repeat cases ‹Carbon.CalleeSavedPreserved _ _›
    constructor <;> simp only [*]

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Mid
