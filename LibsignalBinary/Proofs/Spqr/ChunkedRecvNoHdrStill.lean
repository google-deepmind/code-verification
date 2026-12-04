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
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` `StillReceiving` Branch (`ChunkedRecvNoHdrStill`)

Frame-cleanup lemmas and `0x0b4..0x0e8` (`None` -> `Ok(.stillReceiving)`) continuation for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsToUninit_remerge_eq ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro
  pure_sepConj_intro_left
  bupd_intro bupd_frame_l bupd_frame_r goal_bupd_trans
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedNoHeaderReceivedOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (reaches_materialize_4th)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement DecoderRecvWf noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (leBytes128_word128_readSlice16 SimdEq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes vecHdrBytes_length SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecOwn_pack reaches_bupd_tail
)

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

@[expose] def stillRes (F : ShaCompress)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived (spqrAuthApi F))
    (dec' : PolyDecoder) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk
        spqrPolyApi (spqrAuthApi F)) :=
  .ok (.stillReceiving { uc := uc, receiving_hdr := dec' })

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl


private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem bupd_sep {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ (Q1 ∗ P2) _
    (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2))

theorem auth48_copy_merge {auth48 : List (BitVec 8)} (hlen : auth48.length = 48)
    (ptr : BitVec 64) (_hbnd : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full
        (leBytes128 (word128OfBytesLE (readSlice auth48 0 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice auth48 0 32) 16)) ∗
      ptsTo (ptr + 32#64) .full
        (leBytes128 (word128OfBytesLE (readSlice auth48 32 16) 0))) =
      ptsTo ptr .full auth48 := by
  have hr0 : (readSlice auth48 0 32).length = 32 := by unfold readSlice; simp [hlen]
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128_readSlice16 (by omega)]
  simp only [List.drop_zero]
  have ht0 : ((readSlice auth48 0 32).drop 16).take 16 = (readSlice auth48 0 32).drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hr0])
  rw [ht0, List.take_append_drop]
  have hs0 : readSlice auth48 0 32 = auth48.take 32 := by unfold readSlice; simp
  have h16 : readSlice auth48 32 16 = auth48.drop 32 := by
    unfold readSlice
    exact List.take_of_length_le (by rw [List.length_drop, hlen])
  rw [hs0, h16]
  have ht32 : (auth48.take 32).length = 32 := List.length_take_of_le (by omega)
  conv_rhs => rw [← List.take_append_drop 32 auth48]
  rw [ptsTo_append (by rw [ht32, List.length_drop, hlen]; omega), ht32]

theorem self_56_400_bupd_uninit (selfPtr : BitVec 64)
    {auth48 decInitBs : List (BitVec 8)} (ep : Epoch)
    (ha : auth48.length = 48) (hd : decInitBs.length = 0x190) :
    (ptsTo selfPtr .full auth48 ∗
      ptsTo (selfPtr + 0x30#64) .full (leBytes64 ep) ∗
      ptsTo (selfPtr + 0x38#64) .full decInitBs) ⊢
      |==> ptsToUninit selfPtr 0x1c8 := by
  have u1 : ptsTo selfPtr .full auth48 ⊢ |==> ptsToUninit selfPtr 48 := by
    rw [← ha]; exact ptsTo_uninit_of_full _ _
  have u2 : ptsTo (selfPtr + 0x30#64) .full (leBytes64 ep) ⊢
      |==> ptsToUninit (selfPtr + 0x30#64) 8 := by
    simpa [leBytes64_len] using ptsTo_uninit_of_full _ (leBytes64 ep)
  have u3 : ptsTo (selfPtr + 0x38#64) .full decInitBs ⊢
      |==> ptsToUninit (selfPtr + 0x38#64) 0x190 := by
    rw [← hd]; exact ptsTo_uninit_of_full _ _
  have hb := bupd_sep u1 (bupd_sep u2 u3)
  have hm :
      (ptsToUninit selfPtr 48 ∗ ptsToUninit (selfPtr + 0x30#64) 8 ∗
        ptsToUninit (selfPtr + 0x38#64) 0x190) =
      ptsToUninit selfPtr 0x1c8 := by
    conv_rhs =>
      rw [show (0x1c8 : Nat) = 48 + (8 + 400) from rfl]
      rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hm] at hb; exact hb

theorem full_frame_bupd_610 (sp0 : BitVec 64) {b0 b18 : List (BitVec 8)}
    (h0 : b0.length = 8) (h18 : b18.length = 8) :
    (ptsTo sp0 .full b0 ∗
      NoHdrExitStackOwn sp0 ∗
      ptsTo (sp0 + 0x18#64) .full b18 ∗
      ptsToUninit (sp0 + 0x50#64) 8 ∗
      ptsToUninit (sp0 + 0x1e8#64) 24 ∗
      ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
      ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
      ptsToUninit (sp0 + 0x600#64) 16) ⊢
      |==> ptsToUninit sp0 0x610 := by
  unfold NoHdrExitStackOwn
  have u0 : ptsTo sp0 .full b0 ⊢ |==> ptsToUninit sp0 8 := by
    rw [← h0]; exact ptsTo_uninit_of_full _ _
  have u18 : ptsTo (sp0 + 0x18#64) .full b18 ⊢ |==> ptsToUninit (sp0 + 0x18#64) 8 := by
    rw [← h18]; exact ptsTo_uninit_of_full _ _
  have hord :
      (ptsTo sp0 .full b0 ∗
        (ptsToUninit (sp0 + 0x8#64) 8 ∗
          ptsToUninit (sp0 + 0x10#64) 8 ∗
          ptsToUninit (sp0 + 0x20#64) 48 ∗
          ptsToUninit (sp0 + 0x58#64) 0x190 ∗
          ptsToUninit (sp0 + 0x200#64) 0x190 ∗
          ptsToUninit (sp0 + 0x390#64) 0x50) ∗
        ptsTo (sp0 + 0x18#64) .full b18 ∗
        ptsToUninit (sp0 + 0x50#64) 8 ∗
        ptsToUninit (sp0 + 0x1e8#64) 24 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16) ⊢
      (ptsTo sp0 .full b0 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x18#64) .full b18 ∗
        ptsToUninit (sp0 + 0x20#64) 48 ∗
        ptsToUninit (sp0 + 0x50#64) 8 ∗
        ptsToUninit (sp0 + 0x58#64) 0x190 ∗
        ptsToUninit (sp0 + 0x1e8#64) 24 ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16) := by
    sep_perm
  have hb := Entails.trans hord
    (bupd_sep u0 (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
      (bupd_sep u18 (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
        (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
          (bupd_sep (bupd_intro _) (bupd_sep (bupd_intro _)
            (bupd_sep (bupd_intro _) (bupd_intro _)))))))))))))
  have hm :
      (ptsToUninit sp0 8 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsToUninit (sp0 + 0x18#64) 8 ∗
        ptsToUninit (sp0 + 0x20#64) 48 ∗
        ptsToUninit (sp0 + 0x50#64) 8 ∗
        ptsToUninit (sp0 + 0x58#64) 0x190 ∗
        ptsToUninit (sp0 + 0x1e8#64) 24 ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16) =
      ptsToUninit sp0 0x610 := by
    conv_rhs =>
      rw [show (0x610 : Nat) =
        8 + (8 + (8 + (8 + (48 + (8 + (400 + (24 + (400 + (80 + (456 + (88 + 16))))))))))) from rfl]
      repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hm] at hb; exact hb


private theorem out_still_pack {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (outPtr rootPtr macKeyPtr : BitVec 64) (rootCap macKeyCap : Nat)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived (spqrAuthApi F))
    (dec' : PolyDecoder) {dec'Bs tail16 : List (BitVec 8)} {Hdec' : SepProp}
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (htail16 : tail16.length = 16)
    (hwf' : DecoderRecvWf dec')
    (hr_le : uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hdec'_len : dec'Bs.length = 0x190)
    (hdec'_rec : ∀ dst : BitVec 64, dst.toNat + 0x190 ≤ 2 ^ 64 →
      (ptsTo dst .full dec'Bs ∗ Hdec') ⊢ PolyDecoderOwn block dst .full dec') :
    (ptsTo outPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (outPtr + 8#64) .full
        ((vecHdrBytes rootCap rootPtr uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ++
          leBytes64 uc.epoch ++ dec'Bs) ∗
      ptsTo (outPtr + 0x1d0#64) .full tail16 ∗
      SpqrByteVecBufOwn block rootCap rootPtr uc.auth.rootKey ∗
      SpqrByteVecBufOwn block macKeyCap macKeyPtr uc.auth.macKey ∗
      Hdec') ⊢
      NoHdrRecvHdrResOwn block outPtr .full (stillRes F uc dec') := by
  unfold NoHdrRecvHdrResOwn stillRes UnchunkedNoHeaderReceivedOwn AuthenticatorOwn
  apply Entails.trans _ (sepExists_intro _ tail16)
  refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail16, hwf'⟩)
  have hsplit :
      ptsTo (outPtr + 8#64) .full
        ((vecHdrBytes rootCap rootPtr uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ++
          leBytes64 uc.epoch ++ dec'Bs) =
      (ptsTo (outPtr + 8#64) .full (vecHdrBytes rootCap rootPtr uc.auth.rootKey.length) ∗
        ptsTo (outPtr + 0x20#64) .full (vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ∗
        ptsToU64 (outPtr + 0x38#64) .full uc.epoch ∗
        ptsTo (outPtr + 0x40#64) .full dec'Bs) := by
    unfold ptsToU64
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by rw [vecHdrBytes_length, List.length_append, List.length_append,
          vecHdrBytes_length, leBytes64_len, hdec'_len]; decide),
        ptsTo_append (by rw [vecHdrBytes_length, List.length_append, leBytes64_len, hdec'_len]; decide),
        ptsTo_append (by rw [leBytes64_len, hdec'_len]; decide),
        vecHdrBytes_length, vecHdrBytes_length, leBytes64_len]
    simp only [BitVec.add_assoc]; rfl
  rw [hsplit]
  have hp_r := spqrByteVecOwn_pack block (outPtr + 8#64) rootCap rootPtr uc.auth.rootKey
    (add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)) hr_le hr_cap hr_nz hr_bnd
  have hp_m := spqrByteVecOwn_pack block (outPtr + 0x20#64) macKeyCap macKeyPtr uc.auth.macKey
    (add_ofNat_bound (n1 := 0x20) (n2 := 24) (by omega)) hm_le hm_cap hm_nz hm_bnd
  have hp_d := hdec'_rec (outPtr + 0x40#64) (add_ofNat_bound (n1 := 0x40) (n2 := 0x190) (by omega))
  have hu64_niche :
      ptsTo outPtr .full (leBytes64 vecNoneNicheWord) =
        ptsToU64 outPtr .full vecNoneNicheWord := rfl
  rw [hu64_niche]
  have hb8_38 : (outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 0x38) (by omega)
  have hb8_30 : (outPtr + 8#64).toNat + 0x30 ≤ 2 ^ 64 := by omega
  have hord_out :
      (ptsToU64 outPtr .full vecNoneNicheWord ∗
        (ptsTo (outPtr + 8#64) .full (vecHdrBytes rootCap rootPtr uc.auth.rootKey.length) ∗
          ptsTo (outPtr + 0x20#64) .full (vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ∗
          ptsToU64 (outPtr + 0x38#64) .full uc.epoch ∗
          ptsTo (outPtr + 0x40#64) .full dec'Bs) ∗
        ptsTo (outPtr + 0x1d0#64) .full tail16 ∗
        SpqrByteVecBufOwn block rootCap rootPtr uc.auth.rootKey ∗
        SpqrByteVecBufOwn block macKeyCap macKeyPtr uc.auth.macKey ∗
        Hdec') ⊢
      (ptsToU64 outPtr .full vecNoneNicheWord ∗
        (ptsTo (outPtr + 8#64) .full (vecHdrBytes rootCap rootPtr uc.auth.rootKey.length) ∗
          SpqrByteVecBufOwn block rootCap rootPtr uc.auth.rootKey) ∗
        (ptsTo (outPtr + 0x20#64) .full (vecHdrBytes macKeyCap macKeyPtr uc.auth.macKey.length) ∗
          SpqrByteVecBufOwn block macKeyCap macKeyPtr uc.auth.macKey) ∗
        ptsToU64 (outPtr + 0x38#64) .full uc.epoch ∗
        (ptsTo (outPtr + 0x40#64) .full dec'Bs ∗ Hdec') ∗
        ptsTo (outPtr + 0x1d0#64) .full tail16) := by
    sep_perm
  refine Entails.trans hord_out ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hp_r
    (sepConj_mono hp_m (sepConj_mono_right _ (sepConj_mono_left _ hp_d))))) ?_
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro_left hb8_38)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (sepConj_mono_left _ (pure_intro_left hb8_30))))
  dsimp only
  rw [show (outPtr + 8#64) + 24#64 = outPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (outPtr + 8#64) + 0x30#64 = outPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
  sep_perm

/-! ## 3. `StillReceiving` Path (`0x0b4..0x0f8` -> `0x4dc`) -/

theorem no_hdr_still_b4_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr sp0 rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder)
    (decInitBs tail16Opt : List (BitVec 8))
    (pa2 sa2 stackCap : Nat)
    (hres_eq : self.recv_hdr_chunk ep chunk = stillRes F self.uc dec')
    (hwf' : DecoderRecvWf dec')
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x1c8 ≤ 2 ^ 64)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hdecInit_len : decInitBs.length = 0x190) (htail16Opt_len : tail16Opt.length = 16)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hsn_mc : 16 ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0)
    (hx19 : rb.x19 = outPtr) (hx21 : rb.x21 = selfPtr) (hx22 : rb.x22 = sp0 + 0x390#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp0 →
      SimdEq rb rb' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          ptsToUninit selfPtr 0x1c8 ∗
          ptsToUninit sp0 0x610 ∗
          m.Heap pa2 sa2 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0xb4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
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
        ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
        ptsTo (sp0 + 0x1f0#64) .full tail16Opt ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x3e0#64) 0x1c8 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit (sp0 + 0x600#64) 16 ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        m.Heap pa2 sa2 ∗ R)
      post := by
  have hven_c4 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0xc4 = none := hpl.ven_no_hdr 0xc4 (by decide)
  have hven_f4 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0xf4 = none := hpl.ven_no_hdr 0xf4 (by decide)
  set auth48 :=
    vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
      vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  -- Relocate `PolyDecoderOwn` at `sp0 + 0x58` into `dec'Bs` (`0x190` B) + `Hdec'`:
  refine reaches_reloc_4th (relocatable_polyDecoderOwn m.Block dec')
    (add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega))
    fun dec'Bs Hdec' hdec'_len hdec'_rec => ?_
  -- Carve `outPtr` (`8 + 0x1c8 + 16`) and `sp0 + 0x3e0` (`32 + 16 + 8 + 0x190`):
  have hout_split :
      ptsToUninit outPtr 0x1e0 =
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 0x1c8 ∗
          ptsToUninit (outPtr + 0x1d0#64) 16) := by
    conv_lhs => rw [show (0x1e0 : Nat) = 8 + (456 + 16) from rfl]
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h3e0_split :
      ptsToUninit (sp0 + 0x3e0#64) 0x1c8 =
        (ptsToUninit (sp0 + 0x3e0#64) 32 ∗ ptsToUninit (sp0 + 0x400#64) 16 ∗
          ptsToUninit (sp0 + 0x410#64) 8 ∗ ptsToUninit (sp0 + 0x418#64) 0x190) := by
    conv_lhs => rw [show (0x1c8 : Nat) = 32 + (16 + (8 + 400)) from rfl]
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hout_split, h3e0_split]
  apply reaches_perm_tail
  case hperm =>
    sep_rw [show (StackBelow sp0 stackCap ∗ ptsToUninit (outPtr + 0x1d0#64) 16) ⊢
      (StackBelow sp0 stackCap ∗ ptsToUninit (outPtr + 0x1d0#64) 16) from Entails.rfl]
    exact Entails.rfl
  · refine reaches_materialize_4th (outPtr + 0x1d0#64) 16 fun tail16 htail16 => ?_
    have hrb_eq : rb = { rb with sp := sp0, x19 := outPtr, x21 := selfPtr, x22 := sp0 + 0x390#64 } := by
      cases rb; dsimp only at hsp hx19 hx21 hx22; subst hsp hx19 hx21 hx22; rfl
    rw [hrb_eq]
    sym_steps to 0xc4
    have h418_bnd : (sp0 + 0x418#64).toNat + 0x190 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x418) (n2 := 0x190) (by omega)
    have h58_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
    have hmc1 := deps.memcpy_ok .full dec'Bs
    have hpure_mc1 :
        (400#64 : BitVec 64).toNat = dec'Bs.length ∧
        (sp0 + 0x418#64).toNat + dec'Bs.length ≤ 2 ^ 64 ∧
        (sp0 + 0x58#64).toNat + dec'Bs.length ≤ 2 ^ 64 :=
      ⟨hdec'_len.symm, by omega, by omega⟩
    sym_call hmc1
    let hc_mc1 := hcs
    have _ : auth48.length = 48 := hauth48_len
    sym_steps to 0xf4
    try rw [show ~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0) = vecNoneNicheWord from rfl]
    try rw [show (~~~(0#64 : BitVec 64)) = vecNoneNicheWord from rfl]
    try rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord from rfl]
    -- Merge `[sp0 + 0x3e0 .. sp0 + 0x5a8)` into `ptsTo (sp0 + 0x3e0#64) .full (auth48 ++ leBytes64 self.uc.epoch ++ dec'Bs)`:
    have h3e0_48 := auth48_copy_merge hauth48_len (sp0 + 0x3e0#64)
      (add_ofNat_bound (n1 := 0x3e0) (n2 := 48) (by omega))
    simp only [BitVec.add_assoc] at h3e0_48
    let full456 := (auth48 ++ leBytes64 self.uc.epoch) ++ dec'Bs
    have hfull456_len : full456.length = 0x1c8 := by
      dsimp only [full456]
      rw [List.length_append, List.length_append, hauth48_len, leBytes64_len, hdec'_len]
    have h3e0_merge :
        (ptsTo (sp0 + 0x3e0#64) .full auth48 ∗
          ptsTo (sp0 + 0x410#64) .full (leBytes64 self.uc.epoch) ∗
          ptsTo (sp0 + 0x418#64) .full dec'Bs) =
        ptsTo (sp0 + 0x3e0#64) .full full456 := by
      dsimp only [full456]
      conv_rhs =>
        rw [ptsTo_append (by rw [List.length_append, hauth48_len, leBytes64_len, hdec'_len]; decide),
            ptsTo_append (by rw [hauth48_len, leBytes64_len]; decide)]
      rw [hauth48_len, List.length_append, hauth48_len, leBytes64_len]
      rw [Carbon.sepConj_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hout8_bnd : (outPtr + 8#64).toNat + 0x1c8 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega)
    have h3e0_bnd : (sp0 + 0x3e0#64).toNat + 0x1c8 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x3e0) (n2 := 0x1c8) (by omega)
    apply reaches_perm_tail
    case hperm =>
      sep_rw [Entails.of_eq h3e0_48, Entails.of_eq h3e0_merge]
      exact Entails.rfl
    · have hmc2 := deps.memcpy_ok .full full456
      have hpure_mc2 :
          (456#64 : BitVec 64).toNat = full456.length ∧
          (outPtr + 8#64).toNat + full456.length ≤ 2 ^ 64 ∧
          (sp0 + 0x3e0#64).toNat + full456.length ≤ 2 ^ 64 :=
        ⟨hfull456_len.symm, by omega, by omega⟩
      sym_call hmc2
      let hc_mc2 := hcs
      -- Step `0x0f8: b 0x4dc`, pack `NoHdrRecvHdrResOwn`, and convert `selfPtr` + `sp0` frame to `ptsToUninit`:
      sym_steps 1
      rw [hres_eq] at hcont
      have hpack_still := out_still_pack (F := F) m.Block outPtr rootPtr macKeyPtr
        rootCap macKeyCap self.uc dec' hout_bnd htail16 hwf'
        hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hdec'_len hdec'_rec
      have hb_self := self_56_400_bupd_uninit selfPtr self.uc.epoch hauth48_len hdecInit_len
      have hb_stk :
          (ptsTo sp0 .full (leBytes64 0#64) ∗
            ptsToUninit (sp0 + 0x8#64) 8 ∗
            ptsToUninit (sp0 + 0x10#64) 8 ∗
            ptsTo (sp0 + 0x18#64) .full (leBytes64 ep) ∗
            ptsTo (sp0 + 0x20#64) .full auth48 ∗
            ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
            ptsTo (sp0 + 0x58#64) .full dec'Bs ∗
            ptsToU64 (sp0 + 0x1e8#64) .full vecNoneNicheWord ∗
            ptsTo (sp0 + 0x1f0#64) .full tail16Opt ∗
            ptsToUninit (sp0 + 0x200#64) 0x190 ∗
            ptsToUninit (sp0 + 0x390#64) 0x50 ∗
            ptsTo (sp0 + 0x3e0#64) .full full456 ∗
            ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
            ptsToUninit (sp0 + 0x600#64) 16) ⊢
          |==> ptsToUninit sp0 0x610 := by
        unfold ptsToU64
        have u20 : ptsTo (sp0 + 0x20#64) .full auth48 ⊢ |==> ptsToUninit (sp0 + 0x20#64) 48 := by
          rw [← hauth48_len]; exact ptsTo_uninit_of_full _ _
        have u50 : ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ⊢
            |==> ptsToUninit (sp0 + 0x50#64) 8 := by
          simpa [leBytes64_len] using ptsTo_uninit_of_full _ (leBytes64 self.uc.epoch)
        have u58 : ptsTo (sp0 + 0x58#64) .full dec'Bs ⊢
            |==> ptsToUninit (sp0 + 0x58#64) 0x190 := by
          rw [← hdec'_len]; exact ptsTo_uninit_of_full _ _
        have u1e8 : (ptsTo (sp0 + 0x1e8#64) .full (leBytes64 vecNoneNicheWord) ∗
            ptsTo (sp0 + 0x1f0#64) .full tail16Opt) ⊢
            |==> ptsToUninit (sp0 + 0x1e8#64) 24 := by
          have ua : ptsTo (sp0 + 0x1e8#64) .full (leBytes64 vecNoneNicheWord) ⊢
              |==> ptsToUninit (sp0 + 0x1e8#64) 8 := by
            simpa [leBytes64_len] using ptsTo_uninit_of_full _ (leBytes64 vecNoneNicheWord)
          have ub : ptsTo (sp0 + 0x1f0#64) .full tail16Opt ⊢
              |==> ptsToUninit (sp0 + 0x1f0#64) 16 := by
            rw [← htail16Opt_len]; exact ptsTo_uninit_of_full _ _
          have h1 := bupd_sep ua ub
          have hm1 : (ptsToUninit (sp0 + 0x1e8#64) 8 ∗ ptsToUninit (sp0 + 0x1f0#64) 16) =
              ptsToUninit (sp0 + 0x1e8#64) 24 := by
            conv_rhs => rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide)]
            simp only [BitVec.add_assoc]; rfl
          rw [hm1] at h1; exact h1
        have u3e0 : ptsTo (sp0 + 0x3e0#64) .full full456 ⊢
            |==> ptsToUninit (sp0 + 0x3e0#64) 0x1c8 := by
          rw [← hfull456_len]; exact ptsTo_uninit_of_full _ _
        sep_rw [u20, u50, u58, u1e8, u3e0]
        refine Entails.trans ?_ (full_frame_bupd_610 sp0 (leBytes64_len 0#64) (leBytes64_len ep))
        unfold NoHdrExitStackOwn; sep_perm
      apply reaches_perm_tail
      · refine reaches_bupd_tail
          (StackBelow sp0 stackCap ∗
            NoHdrRecvHdrResOwn m.Block outPtr .full (stillRes F self.uc dec') ∗
            m.Heap pa2 sa2 ∗ R)
          (bupd_sep hb_self hb_stk) ?_
        apply reaches_perm_tail
        · apply hcont _
          · rfl
          · exact (((SimdEq.refl rb).step_cs hc_mc1).step_cs hc_mc2).trans_rfl
        · sep_perm
      · dsimp only [full456, auth48]
        sep_rw [hpack_still]
        sep_cancel

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrStill
