/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid2
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` `Some(hdrFull)` Allocation Path (`ChunkedRecvNoHdrSome`)

Allocation and dispatch continuation at `0x0fc..0x140` and `0x2e8..0x2fc` into `0x140` (`no_hdr_mid_140_reaches`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrSome

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsTo_uninit_of_full
  sepConj_mono_right pure_sepConj_intro_left
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem compare_prefix spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement optAllocPhysCost optAllocSlotsCost hdrLabelAtom noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (recv_hdr_chunk_some_props SimdEq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecBufOwn_split reaches_bupd_tail readSlice_vecHdr_8
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill (
  self_56_400_bupd_uninit full_frame_bupd_610
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid (no_hdr_mid_140_reaches)

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : Prop} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) post := by
  have hpulled : (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ R) := by
    sep_perm
  exact Reaches.mono_pre hpulled (Reaches.pure_left hk)


theorem no_hdr_some_fc_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr sp0 hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder)
    (hdrFull decInitBs : List (BitVec 8))
    (pa2 sa2 stackCap : Nat)
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic)
    (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hpts : dec'.ptsNeeded = self.receiving_hdr.ptsNeeded)
    (hdec : dec'.decodedMessage = .ok (some hdrFull))
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hdecInit_len : decInitBs.length = 0x190)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hpa2 :
      optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed ≤ pa2)
    (hsa2 :
      optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed ≤ sa2)
    (hsn_mc : 16 ≤ stackCap)
    (hsn_alloc : deps.allocSN ≤ stackCap)
    (hsn_cat3 : deps.concat3SN ≤ stackCap)
    (hsn_hmac : deps.hmacSN ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx22 : rb.x22 = BitVec.ofNat 64 (hdrFull.length - 64))
    (hx24 : rb.x24 = ep) (hx26 : rb.x26 = BitVec.ofNat 64 hdrFull.length)
    (hcont : ∀ (rb' : MachineRegs) (pa' sa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa2 - (optAllocPhysCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocPhysCost 64 + mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa' →
      sa2 - (optAllocSlotsCost (2 * self.receiving_hdr.ptsNeeded - 64) +
        mallocSlotsCost 64 + mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          ptsToUninit selfPtr 0x1c8 ∗
          ptsToUninit sp0 0x610 ∗
          m.Heap pa' sa' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsTo selfPtr .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (selfPtr + 0x30#64) .full (leBytes64 self.uc.epoch) ∗
        ptsTo (selfPtr + 0x38#64) .full decInitBs ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x1e8#64) .full (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa2 sa2 ∗ R)
      post := by
  have hven104 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x104 = none := hpl.ven_no_hdr 0x104 (by decide)
  have hven114 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x114 = none := hpl.ven_no_hdr 0x114 (by decide)
  have hven128 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x128 = none := hpl.ven_no_hdr 0x128 (by decide)
  have hven12c : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x12c = none := hpl.ven_no_hdr 0x12c (by decide)
  have hven138 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x138 = none := hpl.ven_no_hdr 0x138 (by decide)
  have hven2ec : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x2ec = none := hpl.ven_no_hdr 0x2ec (by decide)
  have hven2f8 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x2f8 = none := hpl.ven_no_hdr 0x2f8 (by decide)
  obtain ⟨hhf_2n, hhf_ge64, hhf_le96, hmac_len_eq, hmac_le32, hhdr64, hhf_eq, hm_lt32, hok_eq0, herr_eq⟩ :=
    recv_hdr_chunk_some_props self ep chunk dec' hdrFull hpan hep hadd hpts hdec
  let hdr := hdrFull.take 64
  let mac := hdrFull.drop 64
  have hok_eq :
      CryptoVerification.LibsignalSpqrV1.compare_prefix mac
        ((CryptoGames.HMAC.hmacWith F self.uc.auth.macKey
          (Authenticator.hdrLabel ++ CryptoGames.HMAC.toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
        self.recv_hdr_chunk ep chunk = ChunkedRecvNoHdrEnd.doneRes F self.uc.auth hdr ep := by
    intro hc; subst hep; exact hok_eq0 hc
  -- Convert `selfPtr` (`0x1c8` B) and `sp0 + 0x1e8` (`24` B after `ldr x21, [sp, #0x1f0]`) to `ptsToUninit`:
  have hb_self := self_56_400_bupd_uninit selfPtr self.uc.epoch
    (rfl : (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
      vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length).length = 48) hdecInit_len
  apply reaches_perm_tail
  · refine reaches_bupd_tail
      (StackBelow sp0 stackCap ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsTo sp0 .full (leBytes64 0#64) ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x1e8#64) .full (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa2 sa2 ∗ R)
      hb_self ?_
    have hv_hf_len : (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length).length = 24 := rfl
    have hrb_sp : rb = { rb with sp := sp0, x29 := sp0 + 0x610#64 } := by
      cases rb; dsimp only at hsp hx29; subst hsp hx29; rfl
    rw [hrb_sp]
    sym_steps to 0x100
    have hx21_hf :
        word64OfBytesLE (readSlice (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) 8 8) 0 =
          hdrFullPtr :=
      readSlice_vecHdr_8 hdrFullCap hdrFullPtr hdrFull.length
    -- Convert `ptsTo (sp0 + 0x1e8) .full (vecHdrBytes ...)` to `ptsToUninit (sp0 + 0x1e8) 24`:
    have hb_1e8 :
        ptsTo (sp0 + 0x1e8#64) .full (vecHdrBytes hdrFullCap hdrFullPtr hdrFull.length) ⊢
          |==> ptsToUninit (sp0 + 0x1e8#64) 24 :=
      ptsTo_uninit_of_full _ _
    apply reaches_perm_tail
    · refine reaches_bupd_tail
        (StackBelow sp0 stackCap ∗
          ptsToUninit selfPtr 0x1c8 ∗
          ptsToUninit outPtr 0x1e0 ∗
          ptsTo sp0 .full (leBytes64 0#64) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗
          ptsToUninit (sp0 + 0x10#64) 8 ∗
          ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
          ptsTo (sp0 + 0x20#64) .full
            (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
              vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
          ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
          PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
          ptsToUninit (sp0 + 0x200#64) 0x190 ∗
          ptsToUninit (sp0 + 0x390#64) 0x50 ∗
          ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
          ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
          ptsToUninit (sp0 + 0x600#64) 16 ∗
          SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
          SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
          SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
          m.Heap pa2 sa2 ∗ R)
        hb_1e8 ?_
      have hx22_mac : rb.x22 = BitVec.ofNat 64 mac.length := by
        rw [hx22]; congr 1; exact hmac_len_eq.symm
      have h2n_sub : 2 * self.receiving_hdr.ptsNeeded - 64 = mac.length := by
        dsimp only [mac]; omega
      -- Shared continuation from `0x4dc` (re-merging `ptsToUninit sp0 0x610`):
      let contMid (pa3 sa3 : Nat)
          (hpa3 : pa2 - optAllocPhysCost mac.length - mallocPhysCost 64 ≤ pa3)
          (hsa3 : sa2 - optAllocSlotsCost mac.length - mallocSlotsCost 64 ≤ sa3) :
          ∀ (rb' : MachineRegs) (pa' sa' : Nat),
            rb'.sp = sp0 →
            SimdEq rb rb' →
            pa3 - (mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa' →
            sa3 - (mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa' →
            Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
              (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
                NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
                NoHdrExitStackOwn sp0 ∗
                ptsToUninit (sp0 + 0x50#64) 8 ∗
                ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
                m.Heap pa' sa' ∗
                (ptsToUninit selfPtr 0x1c8 ∗
                  ptsTo sp0 .full (leBytes64 0#64) ∗
                  ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
                  ptsToUninit (sp0 + 0x1e8#64) 24 ∗
                  ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
                  ptsToUninit (sp0 + 0x600#64) 16 ∗ R))
              post := by
        intro rb' pa' sa' hsp' hsimd' hpa' hsa'
        apply reaches_perm_tail
        · refine reaches_bupd_tail
            (StackBelow sp0 stackCap ∗
              NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
              ptsToUninit selfPtr 0x1c8 ∗
              m.Heap pa' sa' ∗ R)
            (full_frame_bupd_610 sp0 (leBytes64_len 0#64) (leBytes64_len ep)) ?_
          apply reaches_perm_tail
          · exact hcont rb' pa' sa' hsp' hsimd'
              (by rw [h2n_sub]; omega) (by rw [h2n_sub]; omega)
          · sep_perm
        · sep_perm
      by_cases hm0 : mac.length = 0
      · -- `mac.length = 0` -> `0x100: cbz x22, 0x2e8` taken!
        have hx22_0 : rb.x22 = 0#64 := by simp [hx22_mac, hm0]
        have hopt_p0 : optAllocPhysCost mac.length = 0 := by simp [optAllocPhysCost, hm0]
        have hopt_s0 : optAllocSlotsCost mac.length = 0 := by simp [optAllocSlotsCost, hm0]
        sym_branch hbr_m0
        · sym_steps to 0x2ec
          sym_call deps.shim_ok
          have hs_s1 := (SimdEq.refl rb).step_cs hcs
          sym_steps to 0x2f8
          have halloc64 := deps.alloc_ok pa2 sa2
          have hpure_a64 :
              1 ≤ (64#64 : BitVec 64).toNat ∧
              (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
              mallocPhysCost (64#64 : BitVec 64).toNat ≤ pa2 ∧
              mallocSlotsCost (64#64 : BitVec 64).toNat ≤ sa2 :=
            ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide,
              by change mallocPhysCost 64 ≤ pa2; omega,
              by change mallocSlotsCost 64 ≤ sa2; omega⟩
          sym_call halloc64
          have hs_a64 := hs_s1.step_cs hcs
          refine reaches_pull_pure fun ⟨hhdr_nz, _, _, hhdr_bnd⟩ => ?_
          sym_branch hbr_hdr_nz
          · -- `cbnz x0, 0x140` taken!
            have hm_emp :
                (if mac.length = 0 then emp else ptsTo 1#64 .full mac ∗ m.Block 1#64 mac.length) =
                  emp := by simp [hm0]
            apply reaches_perm_tail
            · apply no_hdr_mid_140_reaches hpl hcode hro_hdr deps
                outPtr sp0 _ 1#64 hdrFullPtr rootPtr macKeyPtr
                rootCap macKeyCap hdrFullCap self ep chunk hdr mac hdrFull dec'
                (pa2 - mallocPhysCost 64) (sa2 - mallocSlotsCost 64) stackCap
                hep hout_bnd hsp_al hsp_bnd hhdr64 hhdr_nz hhdr_bnd hhf_eq
                hmac_len_eq hmac_le32 (by decide) (Or.inl hm0) hhf_ge64
                hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd
                hhf_le hhf_cap hhf_nz hhf_bnd
                (by rw [h2n_sub, hopt_p0] at hpa2; omega)
                (by rw [h2n_sub, hopt_s0] at hsa2; omega)
                hsn_mc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq
                (ptsToUninit selfPtr 0x1c8 ∗
                  ptsTo sp0 .full (leBytes64 0#64) ∗
                  ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
                  ptsToUninit (sp0 + 0x1e8#64) 24 ∗
                  ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
                  ptsToUninit (sp0 + 0x600#64) 16 ∗ R)
              · rfl
              · rfl
              · rfl
              · exact hx19
              · exact hx20
              · exact hx21_hf
              · exact hx22_mac
              · rfl
              · exact hx24
              · exact hx26
              · intro rb' pa' sa' hsp' hsimd' hpa' hsa'
                exact contMid (pa2 - mallocPhysCost 64) (sa2 - mallocSlotsCost 64)
                  (by rw [hopt_p0]; omega) (by rw [hopt_s0]; omega)
                  rb' pa' sa' hsp' (hs_a64.step_simd hsimd') hpa' hsa'
            · rw [hm_emp]
              sep_perm
          · exfalso; exact hhdr_nz (bne_eq_false_iff_eq.mp hbr_hdr_nz)
        · exfalso; rw [hx22_0] at hbr_m0; simp at hbr_m0
      · -- `1 ≤ mac.length ≤ 32` -> `0x100: cbz x22, 0x2e8` NOT taken!
        have hm_pos : 1 ≤ mac.length := by omega
        have hx22_nz : rb.x22 ≠ 0#64 := by
          rw [hx22_mac]; intro hz
          have hto := congrArg BitVec.toNat hz
          rw [toNat_ofNat_lt (by omega)] at hto
          change mac.length = 0 at hto; omega
        have hopt_pm : optAllocPhysCost mac.length = mallocPhysCost mac.length := by
          simp [optAllocPhysCost, hm0]
        have hopt_sm : optAllocSlotsCost mac.length = mallocSlotsCost mac.length := by
          simp [optAllocSlotsCost, hm0]
        sym_branch hbr_m0
        · exfalso; exact hx22_nz (beq_iff_eq.mp hbr_m0)
        · sym_call deps.shim_ok
          have hs_s1 := (SimdEq.refl rb).step_cs hcs
          sym_steps to 0x114
          have hx0_nat : rb.x22.toNat = mac.length := by
            rw [hx22_mac, toNat_ofNat_lt (by omega)]
          have halloc_m := deps.alloc_ok pa2 sa2
          have hpure_am :
              1 ≤ rb.x22.toNat ∧
              rb.x22.toNat ≤ MAX_MALLOC_REQ ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ rb.x22.toNat ∧
              mallocPhysCost rb.x22.toNat ≤ pa2 ∧
              mallocSlotsCost rb.x22.toNat ≤ sa2 := by
            rw [hx0_nat]
            refine ⟨hm_pos, ?_, by decide, hm_pos, ?_, ?_⟩
            · unfold MAX_MALLOC_REQ; omega
            · rw [h2n_sub, hopt_pm] at hpa2; omega
            · rw [h2n_sub, hopt_sm] at hsa2; omega
          sym_call halloc_m
          have hs_am := hs_s1.step_cs hcs
          refine reaches_pull_pure fun ⟨hmac_nz, _, _, hmac_bnd⟩ => ?_
          rw [hx0_nat] at hmac_bnd ⊢
          sym_branch hbr_m_oom
          · exfalso; exact hmac_nz (beq_iff_eq.mp hbr_m_oom)
          · -- `0x11c..0x128: bl memcpy(macPtr, hdrFullPtr + 64, mac.length)`:
            rw [spqrByteVecBufOwn_split m.Block hhf_le]
            have hhf_split :
                ptsTo hdrFullPtr .full hdrFull =
                  (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac) := by
              rw [hhf_eq, ptsTo_append (by rw [hhdr64]; omega), hhdr64]
            rw [hhf_split]
            sym_steps to 0x128
            rw [hx21_hf]
            have hmc_mac := deps.memcpy_ok .full mac
            have hpure_mcm :
                rb.x22.toNat = mac.length ∧
                (hdrFullPtr + 64#64).toNat + mac.length ≤ 2 ^ 64 :=
              ⟨hx0_nat, add_ofNat_bound (n1 := 64) (n2 := mac.length) (by omega)⟩
            sym_call hmc_mac
            have hs_mc := hs_am.step_cs hcs
            -- Re-pack `SpqrByteVecBufOwn` on `hdrFull`:
            have hfold_hf :
                (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac ∗
                  if hdrFullCap = 0 then emp
                  else ptsToUninit (hdrFullPtr + BitVec.ofNat 64 hdrFull.length)
                      (hdrFullCap - hdrFull.length) ∗
                    m.Block hdrFullPtr hdrFullCap) =
                SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull := by
              rw [← Carbon.sepConj_assoc, ← hhf_split]
              exact (spqrByteVecBufOwn_split m.Block hhf_le).symm
            sym_call deps.shim_ok
            have hs_s2 := hs_mc.step_cs hcs
            sym_steps to 0x138
            have halloc64 := deps.alloc_ok (pa2 - mallocPhysCost mac.length)
              (sa2 - mallocSlotsCost mac.length)
            have hpure_a64 :
                1 ≤ (64#64 : BitVec 64).toNat ∧
                (64#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
                (1#64 : BitVec 64).toNat ≤ 16 ∧
                (1#64 : BitVec 64).toNat ≤ (64#64 : BitVec 64).toNat ∧
                mallocPhysCost (64#64 : BitVec 64).toNat ≤ pa2 - mallocPhysCost mac.length ∧
                mallocSlotsCost (64#64 : BitVec 64).toNat ≤ sa2 - mallocSlotsCost mac.length := by
              refine ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, ?_, ?_⟩
              · change mallocPhysCost 64 ≤ _; rw [h2n_sub, hopt_pm] at hpa2; omega
              · change mallocSlotsCost 64 ≤ _; rw [h2n_sub, hopt_sm] at hsa2; omega
            sym_call halloc64
            have hs_a64 := hs_s2.step_cs hcs
            refine reaches_pull_pure fun ⟨hhdr_nz, _, _, hhdr_bnd⟩ => ?_
            sym_branch hbr_h_oom
            · exfalso; exact hhdr_nz (beq_iff_eq.mp hbr_h_oom)
            · apply reaches_perm_tail
              · apply no_hdr_mid_140_reaches hpl hcode hro_hdr deps
                  outPtr sp0 _ _ hdrFullPtr rootPtr macKeyPtr
                  rootCap macKeyCap hdrFullCap self ep chunk hdr mac hdrFull dec'
                  (pa2 - mallocPhysCost mac.length - mallocPhysCost 64)
                  (sa2 - mallocSlotsCost mac.length - mallocSlotsCost 64) stackCap
                  hep hout_bnd hsp_al hsp_bnd hhdr64 hhdr_nz hhdr_bnd hhf_eq
                  hmac_len_eq hmac_le32 hmac_nz (Or.inr hmac_bnd) hhf_ge64
                  hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd
                  hhf_le hhf_cap hhf_nz hhf_bnd
                  (by rw [h2n_sub, hopt_pm] at hpa2; omega)
                  (by rw [h2n_sub, hopt_sm] at hsa2; omega)
                  hsn_mc hsn_cat3 hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq
                  (ptsToUninit selfPtr 0x1c8 ∗
                    ptsTo sp0 .full (leBytes64 0#64) ∗
                    ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
                    ptsToUninit (sp0 + 0x1e8#64) 24 ∗
                    ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
                    ptsToUninit (sp0 + 0x600#64) 16 ∗ R)
                · rfl
                · rfl
                · rfl
                · exact hx19
                · exact hx20
                · rfl
                · exact hx22_mac
                · rfl
                · exact hx24
                · exact hx26
                · intro rb' pa' sa' hsp' hsimd' hpa' hsa'
                  exact contMid
                    (pa2 - mallocPhysCost mac.length - mallocPhysCost 64)
                    (sa2 - mallocSlotsCost mac.length - mallocSlotsCost 64)
                    (by rw [hopt_pm]) (by rw [hopt_sm])
                    rb' pa' sa' hsp' (hs_a64.step_simd hsimd') hpa' hsa'
              · have hite_m : ∀ {P : SepProp}, (if mac.length = 0 then emp else P) = P := by
                  intro P; simp [hm0]
                rw [hite_m]
                sep_rw [Entails.of_eq hfold_hf]
                sep_cancel
    · sep_perm
  · sep_perm


end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrSome
