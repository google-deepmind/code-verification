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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` `Ok(Done)` Path (`ChunkedRecvNoHdrEnd`)

Proves the `Ok(.done)` exit (`0x4fc..0x584` -> `0x4dc`) of `noHdrRecvHdrChunkAtom` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.Pure (readSlice writeSlice writeSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch PolyDecoder Authenticator MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord AuthenticatorOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedHeaderReceivedOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  ekDec ekDec_wf ekDecBytes ekDecBytes_length ekDecBytes_head_split
  align16_orr_nine
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 byte_zext_trunc_readSlice1
  done_auth_shuffle_eq ptsTo_ekDecBytes_entails_polyDecoderOwn SimdEq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes vecHdrBytes_length SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecOwn_pack reaches_bupd_tail
  readSlice_auth48_0 cap_cmn_one_false
  no_hdr_cleanup_4c0_reaches no_hdr_cleanup_4b0_reaches stack5_bupd_exit
)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem leBytes128_len (w : BitVec 128) : (leBytes128 w).length = 16 := rfl

attribute [local irreducible] ekDecBytes

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

private theorem ws_len {bs patch : List (BitVec 8)} {off n : Nat}
    (hbs : bs.length = n) (hle : off + patch.length ≤ n) :
    (writeSlice bs off patch).length = n := by
  rw [writeSlice_length (by omega)]; exact hbs

/-! ## 5. `Ok(.done)` Outcome Path (`0x4fc..0x584` -> `0x4dc`) -/

/-- Typed `Ok(.done)` outcome value avoiding higher-order `PolyApi`/`AuthApi` projection search. -/
@[expose] def doneRes (F : ShaCompress) (auth : Authenticator) (hdr : List (BitVec 8))
    (ep : Epoch) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk
        spqrPolyApi (spqrAuthApi F)) :=
  .ok (.done { uc := { epoch := ep, auth := auth, hdr := hdr }, receiving_ek := ekDec })

private theorem out_done_pack {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (outPtr hdrPtr rootPtr macKeyPtr : BitVec 64) (ep : Epoch)
    (rootCap macKeyCap : Nat) (auth : Authenticator) (hdr pad7Ek : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hpad7_ek : pad7Ek.length = 7) :
    (ptsTo outPtr .full
        (vecHdrBytes rootCap rootPtr auth.rootKey.length ++
          vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
      ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗
      ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64 ++ leBytes64 ep) ∗
      ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗
      ptsTo (outPtr + 0x58#64) .full [2#8] ∗
      ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9) ∗
      SpqrByteVecBufOwn block rootCap rootPtr auth.rootKey ∗
      SpqrByteVecBufOwn block macKeyCap macKeyPtr auth.macKey ∗
      ptsTo hdrPtr .full hdr ∗ block hdrPtr 64) ⊢
      NoHdrRecvHdrResOwn block outPtr .full (doneRes F auth hdr ep) := by
  unfold NoHdrRecvHdrResOwn UnchunkedHeaderReceivedOwn AuthenticatorOwn
  refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, ekDec_wf⟩)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_intro_left (by omega)))
  -- Split `auth48` into `24 + 24`
  have hauth_split :
      ptsTo outPtr .full
        (vecHdrBytes rootCap rootPtr auth.rootKey.length ++
          vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) =
      (ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length) ∗
        ptsTo (outPtr + 24#64) .full (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length)) := by
    rw [ptsTo_append (by rw [vecHdrBytes_length, vecHdrBytes_length]; decide)]; rfl
  -- Split `outPtr + 0x40` (`16` B) into `8 + 8` and merge `outPtr + 0x30` (`24` B)
  have h40_split :
      ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64 ++ leBytes64 ep) =
      (ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64) ∗
        ptsToU64 (outPtr + 0x48#64) .full ep) := by
    unfold ptsToU64
    rw [ptsTo_append (by rw [leBytes64_len, leBytes64_len]; decide)]
    simp only [leBytes64_len, BitVec.add_assoc]; rfl
  have hhdr_hdr_merge :
      (ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗
        ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64)) =
      ptsTo (outPtr + 0x30#64) .full (vecHdrBytes 64 hdrPtr hdr.length) := by
    conv_rhs =>
      rw [hhdr64]
      unfold vecHdrBytes
      rw [ptsTo_append (by rw [List.length_append, leBytes64_len, leBytes64_len]; decide)]
    simp only [List.length_append, leBytes64_len, BitVec.add_assoc]; rfl
  have hhdr_buf :
      (ptsTo hdrPtr .full hdr ∗ block hdrPtr 64) =
      SpqrByteVecBufOwn block 64 hdrPtr hdr := by
    unfold SpqrByteVecBufOwn
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hhdr64, Nat.sub_self, ptsToUninit_zero,
      Carbon.emp_sepConj]
  -- Merge `outPtr + 0x50` (`8 + 1 + 391 = 400` B) into `ekDecBytes pad7Ek`
  have hek_merge :
      (ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗
        ptsTo (outPtr + 0x58#64) .full [2#8] ∗
        ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9)) =
      ptsTo (outPtr + 0x50#64) .full (ekDecBytes pad7Ek) := by
    have hd9_len : ((ekDecBytes pad7Ek).drop 9).length = 391 := by
      rw [List.length_drop, ekDecBytes_length hpad7_ek]
    conv_rhs => rw [← ekDecBytes_head_split]
    rw [ptsTo_append (by rw [List.length_append, hd9_len]; decide),
        ptsTo_append (by rw [hd9_len]; decide)]
    change _ = (ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗
      (ptsTo ((outPtr + 0x50#64) + 8#64) .full [2#8] ∗
        ptsTo (((outPtr + 0x50#64) + 8#64) + 1#64) .full ((ekDecBytes pad7Ek).drop 9)))
    simp only [BitVec.add_assoc]; rfl
  rw [hauth_split, h40_split]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo outPtr .full (vecHdrBytes rootCap rootPtr auth.rootKey.length) ∗
      SpqrByteVecBufOwn block rootCap rootPtr auth.rootKey) ∗
    (ptsTo (outPtr + 24#64) .full (vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
      SpqrByteVecBufOwn block macKeyCap macKeyPtr auth.macKey) ∗
    ((ptsTo (outPtr + 0x30#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗
        ptsTo (outPtr + 0x40#64) .full (leBytes64 64#64)) ∗
      (ptsTo hdrPtr .full hdr ∗ block hdrPtr 64)) ∗
    ptsToU64 (outPtr + 0x48#64) .full ep ∗
    (ptsTo (outPtr + 0x50#64) .full (leBytes64 0#64) ∗
      ptsTo (outPtr + 0x58#64) .full [2#8] ∗
      ptsTo (outPtr + 0x59#64) .full ((ekDecBytes pad7Ek).drop 9))) ?_
  rw [hhdr_hdr_merge, hhdr_buf, hek_merge]
  have hp_root := spqrByteVecOwn_pack block outPtr rootCap rootPtr auth.rootKey
    (by omega) hr_le hr_cap hr_nz hr_bnd
  have hp_mac := spqrByteVecOwn_pack block (outPtr + 24#64) macKeyCap macKeyPtr auth.macKey
    (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hm_le hm_cap hm_nz hm_bnd
  have hp_hdr := spqrByteVecOwn_pack block (outPtr + 0x30#64) 64 hdrPtr hdr
    (add_ofNat_bound (n1 := 0x30) (n2 := 24) (by omega)) (by omega) (by decide) hhdr_nz hhdr_bnd
  have hp_ek := ptsTo_ekDecBytes_entails_polyDecoderOwn block (outPtr + 0x50#64)
    (add_ofNat_bound (n1 := 0x50) (n2 := 0x190) (by omega)) hpad7_ek
  refine Entails.trans (sepConj_mono hp_root
    (sepConj_mono hp_mac (sepConj_mono hp_hdr (sepConj_mono Entails.rfl hp_ek)))) ?_
  refine Entails.trans ?_ (sepConj_mono_left _
    (sepConj_mono_left _ (pure_intro_left (by omega))))
  sep_perm

private theorem no_hdr_done_580_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr sp0 macPtr hdrFullPtr macKeyPtr : BitVec 64)
    (ep : Epoch) (hdrFullCap : Nat)
    (auth : Authenticator) (hdr mac hdrFull auth48 scratch80' : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hsp_al : sp0.toNat % 16 = 0)
    (hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64)
    (hauth48_len : auth48.length = 48) (hscr'_len : scratch80'.length = 0x50)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx21 : rb.x21 = hdrFullPtr) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = macPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
          NoHdrExitStackOwn sp0 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x580#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        m.Heap pa sa ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full auth48 ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsTo (sp0 + 0x390#64) .full scratch80' ∗ R)
      post := by
  by_cases hm0 : mac.length = 0
  · have hx22_0 : rb.x22 = 0#64 := by simp [hx22, hm0]
    simp only [hm0, ↓reduceIte]
    sym_branch hbr_m
    · exfalso; rw [hx22_0] at hbr_m; simp at hbr_m
    · sym_steps 1
      apply reaches_perm_tail
      · apply no_hdr_cleanup_4c0_reaches hpl hcode deps sp0 hdrFullPtr hdrFullCap hdrFull
          dec' pa sa stackCap hsp_al hdec_bnd hhf_le hhf_cap hhf_nz hhf_bnd
          hsn_dealloc hsn_drop
          (NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
            ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
            ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
            ptsTo (sp0 + 0x20#64) .full auth48 ∗
            ptsToUninit (sp0 + 0x200#64) 0x190 ∗
            ptsTo (sp0 + 0x390#64) .full scratch80' ∗ R)
        · exact hsp
        · exact hx20
        · exact hx21
        · intro rb2 pa' hsp2 hsimd2 hpa'
          apply reaches_perm_tail
          · refine reaches_bupd_tail
              (StackBelow sp0 stackCap ∗
                NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
                m.Heap pa' sa ∗ R)
              (stack5_bupd_exit sp0 (b8 := leBytes64 macKeyPtr) (b10 := leBytes64 hdrFullPtr)
                (b20 := auth48) rfl rfl hauth48_len hscr'_len) ?_
            apply reaches_perm_tail
            · exact hcont rb2 pa' hsp2 ((SimdEq.refl rb).step_simd hsimd2) hpa'
            · sep_perm
          · sep_perm
      · sep_perm
  · have hx22_nz : rb.x22 ≠ 0#64 := by
      rw [hx22]; intro hz
      have hto := congrArg BitVec.toNat hz
      rw [toNat_ofNat_lt (by omega)] at hto
      change mac.length = 0 at hto; omega
    simp only [hm0, ↓reduceIte]
    sym_branch hbr_m
    · apply reaches_perm_tail
      · apply no_hdr_cleanup_4b0_reaches hpl hcode deps sp0 macPtr hdrFullPtr mac hdrFull hdrFullCap
          dec' pa sa stackCap hsp_al hdec_bnd hmac_nz hhf_le hhf_cap hhf_nz hhf_bnd
          hsn_dealloc hsn_drop
          (NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
            ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
            ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
            ptsTo (sp0 + 0x20#64) .full auth48 ∗
            ptsToUninit (sp0 + 0x200#64) 0x190 ∗
            ptsTo (sp0 + 0x390#64) .full scratch80' ∗ R)
        · exact hsp
        · exact hx23
        · exact hx20
        · exact hx21
        · intro rb2 pa' hsp2 hsimd2 hpa'
          apply reaches_perm_tail
          · refine reaches_bupd_tail
              (StackBelow sp0 stackCap ∗
                NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
                m.Heap pa' sa ∗ R)
              (stack5_bupd_exit sp0 (b8 := leBytes64 macKeyPtr) (b10 := leBytes64 hdrFullPtr)
                (b20 := auth48) rfl rfl hauth48_len hscr'_len) ?_
            apply reaches_perm_tail
            · exact hcont rb2 pa' hsp2 ((SimdEq.refl rb).step_simd hsimd2) hpa'
            · sep_perm
          · sep_perm
      · sep_perm
    · exfalso; exact hx22_nz (bne_eq_false_iff_eq.mp hbr_m)

/-- `Ok(.done)` exit path (`0x4fc..0x584` -> `0x4dc`): checks `rootCap ≠ vecNoneNicheWord`, writes
`UnchunkedHeaderReceivedOwn` (`auth`, `hdr`, `ep`) and `PolyDecoderOwn` (`ekDec`) to `outPtr`,
and runs shared `mac` / `hdrFull` / `dec'` cleanup to `0x4dc`. -/
theorem no_hdr_done_4fc_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (ep : Epoch) (rootCap macKeyCap hdrFullCap : Nat)
    (auth : Authenticator) (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa sa stackCap : Nat)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hmac_le : mac.length ≤ 32) (hmac_nz : macPtr ≠ 0#64)
    (hr_le : auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_le : auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hsn_mc : 16 ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = macPtr) (hx24 : rb.x24 = ep) (hx25 : rb.x25 = hdrPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa ≤ pa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
          NoHdrExitStackOwn sp0 ∗ m.Heap pa' sa ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsTo outPtr .full outInit480 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr auth.macKey.length) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
        ptsTo (sp0 + 0x390#64) .full scratch80 ∗
        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa sa ∗ R)
      post := by
  have hven57c : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x57c = none := hpl.ven_no_hdr 0x57c (by decide)
  let auth48 :=
    vecHdrBytes rootCap rootPtr auth.rootKey.length ++
      vecHdrBytes macKeyCap macKeyPtr auth.macKey.length
  have hauth48_len : auth48.length = 48 := rfl
  have hdec_bnd : (sp0 + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x58) (n2 := 0x190) (by omega)
  -- Split `outInit480` into `48 + 432` and carve `432 = 16 + 16 + 8 + 1 + 391`:
  set out48 := outInit480.take 48
  have hout48_len : out48.length = 48 := List.length_take_of_le (by omega)
  have hout_split : ptsTo outPtr .full outInit480 =
      (ptsTo outPtr .full out48 ∗
        ptsTo (outPtr + 0x30#64) .full (outInit480.drop 48)) := by
    dsimp only [out48]
    conv_lhs => rw [← List.take_append_drop 48 outInit480]
    rw [ptsTo_append (by rw [hout48_len, List.length_drop, hout_len]; omega), hout48_len]
  have hout_tail_bupd :
      ptsTo (outPtr + 0x30#64) .full (outInit480.drop 48) ⊢
        |==> (ptsToUninit (outPtr + 0x30#64) 16 ∗
          ptsToUninit (outPtr + 0x40#64) 16 ∗
          ptsToUninit (outPtr + 0x50#64) 8 ∗
          ptsToUninit (outPtr + 0x58#64) 1 ∗
          ptsToUninit (outPtr + 0x59#64) 391) := by
    have hd432 : (outInit480.drop 48).length = 432 := by rw [List.length_drop, hout_len]
    have hb := ptsTo_uninit_of_full (outPtr + 0x30#64) (outInit480.drop 48)
    rw [hd432] at hb
    have hsplit432 :
        ptsToUninit (outPtr + 0x30#64) 432 =
          (ptsToUninit (outPtr + 0x30#64) 16 ∗
            ptsToUninit (outPtr + 0x40#64) 16 ∗
            ptsToUninit (outPtr + 0x50#64) 8 ∗
            ptsToUninit (outPtr + 0x58#64) 1 ∗
            ptsToUninit (outPtr + 0x59#64) 391) := by
      change ptsToUninit (outPtr + 0x30#64) (16 + (16 + (8 + (1 + 391)))) = _
      rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]
      rfl
    rw [← hsplit432]; exact hb
  rw [hout_split]
  apply reaches_perm_tail
  · refine reaches_bupd_tail
      (StackBelow sp0 stackCap ∗
        ptsTo outPtr .full out48 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full auth48 ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
        ptsTo (sp0 + 0x390#64) .full scratch80 ∗
        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa sa ∗ R)
      hout_tail_bupd ?_
    have hrb_eq : rb = { rb with sp := sp0, x19 := outPtr, x24 := ep, x25 := hdrPtr } := by
      cases rb; dsimp only at hsp hx19 hx24 hx25; subst hsp hx19 hx24 hx25; rfl
    rw [hrb_eq]
    sym_steps to 0x520
    set s1 := writeSlice scratch80 _ _; have hs1 : s1.length = 80 := ws_len hscr_len (by simp)
    sym_steps to 0x524
    -- At `0x524: b.eq 0x478` (`cmn x9, #1`)
    have hx9_rcap :
        word64OfBytesLE (readSlice auth48 0 8) 0 = BitVec.ofNat 64 rootCap :=
      readSlice_auth48_0 rootCap rootPtr auth.rootKey.length _
    obtain ⟨hrc_ne_niche, hrc_add1_nz⟩ := cap_cmn_one_false hr_cap
    sym_branch hbr_niche
    · exfalso
      rw [hx9_rcap] at hbr_niche
      simp [vecNoneNicheWord] at hbr_niche hrc_ne_niche hrc_add1_nz
      try exact hrc_ne_niche hbr_niche
      try exact hrc_add1_nz hbr_niche
    · -- Step `0x528..0x540`, rewrite `(sp0 + 0x20#64) ||| 9#64 = sp0 + 0x29#64`, then step `0x544..0x578`:
      have hsp20_al16 : (sp0 + 0x20#64).toNat % 16 = 0 := by
        have hadd : (sp0 + 0x20#64).toNat = sp0.toNat + 32 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 32 < 2 ^ 64; omega)]
          rfl
        omega
      have horr9 : (sp0 + 0x20#64) ||| 9#64 = sp0 + 0x29#64 := by
        rw [align16_orr_nine hsp20_al16, BitVec.add_assoc]; rfl
      sym_steps to 0x538
      set o1 := writeSlice out48 _ _; have ho1 : o1.length = 48 := ws_len hout48_len (by simp)
      sym_steps to 0x544
      simp only [horr9, show BitVec.zeroExtend 64 (BitVec.truncate 32 9#64) = 9#64 from rfl]
      set o2 := writeSlice o1 _ _; have ho2 : o2.length = 48 := ws_len ho1 (by simp)
      sym_steps to 0x550
      set o3 := writeSlice o2 _ _; have ho3 : o3.length = 48 := ws_len ho2 (by simp)
      sym_steps to 0x568
      set o4 := writeSlice o3 _ _; have ho4 : o4.length = 48 := ws_len ho3 (by simp)
      sym_steps to 0x57c
      dsimp only [o1, o2, o3, o4, s1]
      -- Now at `0x57c: bl memcpy(outPtr + 0x59, sp0 + 0x209, 391)`!
      simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 391#64) = 391#64 from rfl]
      -- Simplify the 5 `outAuth48` writes into `auth48` using `done_auth_shuffle_eq`:
      have hshuf :
          writeSlice
            (writeSlice
              (writeSlice
                (writeSlice
                  (writeSlice out48 0
                    (leBytes64 (word64OfBytesLE (readSlice auth48 0 8) 0)))
                  32 (leBytes128 (word128OfBytesLE (readSlice auth48 32 16) 0)))
                8 ([((((readSlice auth48 8 1).getD 0 0#8).zeroExtend 64).truncate 8)]))
              9 (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0)))
            24 (leBytes64 (word64OfBytesLE (readSlice auth48 24 8) 0)) = auth48 := by
        rw [leBytes64_word64_readSlice8 (by omega),
            leBytes128_word128_readSlice16 (by omega),
            byte_zext_trunc_readSlice1 (by omega),
            leBytes128_word128_readSlice16 (by omega),
            leBytes64_word64_readSlice8 (by omega)]
        exact done_auth_shuffle_eq hauth48_len hout48_len
      rw [hshuf]
      -- Split `ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek)` into `9 + 391`:
      have hek_len : (ekDecBytes pad7Ek).length = 400 := ekDecBytes_length hpad7_ek
      have hek9_split : ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) =
          (ptsTo (sp0 + 0x200#64) .full ((ekDecBytes pad7Ek).take 9) ∗
            ptsTo (sp0 + 0x209#64) .full ((ekDecBytes pad7Ek).drop 9)) := by
        conv_lhs => rw [← List.take_append_drop 9 (ekDecBytes pad7Ek)]
        have ht9 : ((ekDecBytes pad7Ek).take 9).length = 9 := List.length_take_of_le (by omega)
        rw [ptsTo_append (by rw [ht9, List.length_drop, hek_len]; decide), ht9]
        simp only [BitVec.add_assoc]; rfl
      rw [hek9_split]
      let scratch80' :=
        writeSlice
          (writeSlice scratch80 32
            (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0) ++
              leBytes128 (word128OfBytesLE (readSlice auth48 25 16) 0)))
          63 (leBytes64 (word64OfBytesLE (readSlice auth48 40 8) 0))
      have hscr'_len : scratch80'.length = 0x50 := by
        dsimp only [scratch80']
        have hw1 :
            (writeSlice scratch80 32
              (leBytes128 (word128OfBytesLE (readSlice auth48 9 16) 0) ++
                leBytes128 (word128OfBytesLE (readSlice auth48 25 16) 0))).length = 0x50 := by
          rw [writeSlice_length (by rw [hscr_len, List.length_append, leBytes128_len, leBytes128_len]; decide)]
          exact hscr_len
        rw [writeSlice_length (by rw [hw1, leBytes64_len]; decide)]; exact hw1
      have hd391 : ((ekDecBytes pad7Ek).drop 9).length = 391 := by
        rw [List.length_drop, hek_len]
      have hdst_bnd : (outPtr + 0x59#64).toNat + 391 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x59) (n2 := 391) (by omega)
      have hsrc_bnd : (sp0 + 0x209#64).toNat + 391 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x209) (n2 := 391) (by omega)
      have hmc := deps.memcpy_ok .full ((ekDecBytes pad7Ek).drop 9)
      have hpure_mc :
          outPtr + 0x59#64 = outPtr + 0x59#64 ∧
          sp0 + 0x209#64 = sp0 + 0x209#64 ∧
          (391#64 : BitVec 64).toNat = ((ekDecBytes pad7Ek).drop 9).length ∧
          (outPtr + 0x59#64).toNat + ((ekDecBytes pad7Ek).drop 9).length ≤ 2 ^ 64 ∧
          (sp0 + 0x209#64).toNat + ((ekDecBytes pad7Ek).drop 9).length ≤ 2 ^ 64 :=
        ⟨rfl, rfl, hd391.symm, by omega, by omega⟩
      sym_call hmc
      let hc_mc := hcs
      have hpack := out_done_pack (F := F) m.Block outPtr hdrPtr rootPtr macKeyPtr ep
        rootCap macKeyCap auth hdr pad7Ek hout_bnd hhdr64 hhdr_nz hhdr_bnd
        hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd hpad7_ek
      simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 from rfl]
      have hek_uninit :
          (ptsTo (sp0 + 0x200#64) .full ((ekDecBytes pad7Ek).take 9) ∗
            ptsTo (sp0 + 0x209#64) .full ((ekDecBytes pad7Ek).drop 9)) ⊢
            |==> ptsToUninit (sp0 + 0x200#64) 0x190 := by
        rw [← hek9_split]
        have hb := ptsTo_uninit_of_full (sp0 + 0x200#64) (ekDecBytes pad7Ek)
        rw [hek_len] at hb; exact hb
      apply reaches_perm_tail
      · refine reaches_bupd_tail
          (StackBelow sp0 stackCap ∗
            NoHdrRecvHdrResOwn m.Block outPtr .full (doneRes F auth hdr ep) ∗
            (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
            SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
            PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
            m.Heap pa sa ∗
            ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
            ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
            ptsTo (sp0 + 0x20#64) .full auth48 ∗
            ptsTo (sp0 + 0x390#64) .full scratch80' ∗ R)
          hek_uninit ?_
        -- Now at `0x580: cbnz x22, 0x4b0; 0x584: b 0x4c0`!
        apply reaches_perm_tail
        · apply no_hdr_done_580_reaches hpl hcode deps outPtr sp0 macPtr hdrFullPtr macKeyPtr
            ep hdrFullCap auth hdr mac hdrFull auth48 scratch80' dec' pa sa stackCap
            hsp_al hdec_bnd hauth48_len hscr'_len hmac_le hmac_nz
            hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop R
          · rfl
          · exact hx20
          · rfl
          · exact hx22
          · exact hx23
          · intro rb2 pa' hsp2 hsimd2 hpa'
            exact hcont rb2 pa' hsp2 (((SimdEq.refl rb).step_cs hc_mc).step_simd hsimd2) hpa'
        · sep_perm
      · sep_rw [hpack]; sep_cancel
  · sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd
