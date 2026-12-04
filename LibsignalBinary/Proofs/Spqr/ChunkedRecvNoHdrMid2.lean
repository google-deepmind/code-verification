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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrErr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Tail-Mid `0x27c..0x434` (`ChunkedRecvNoHdrMid2`)

Proves `0x27c..0x434` of `noHdrRecvHdrChunkAtom` (`libcrux_hmac::hmac`, `concatVec` dealloc,
constant-time MAC compare, `is_non_zero`, `cmacVec` dealloc, and outcome dispatch to `Ok(.done)`
vs `Err(.macVerifyFailed)`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
  bupd_frame_l bupd_frame_r goal_bupd_trans
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem
  compare_prefix spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement hdrLabelAtom noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  ekDecBytes compare_prefix_eq_xorOrBytes xorOrBytes SimdEq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (
  reaches_perm_tail no_hdr_compare_reaches
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes vecHdrBytes_length SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecOwn_unpack spqrByteVecBufOwn_split spqrByteVecBufOwn_dealloc_bupd
  reaches_bupd_tail readSlice_vecHdr_0 readSlice_vecHdr_8
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrErr (no_hdr_err_434_reaches)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd (doneRes no_hdr_done_4fc_reaches)

attribute [local irreducible] ekDecBytes

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

/-- Typed `Err(.macVerifyFailed)` outcome value avoiding higher-order `PolyApi`/`AuthApi` search. -/
@[expose] def errMacRes (F : ShaCompress) :
    CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceivedRecvChunk
        spqrPolyApi (spqrAuthApi F)) :=
  .error (.err .macVerifyFailed)

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem bupd_sep {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ (Q1 ∗ P2) _
    (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2))

private theorem reaches_unpack_call_exists2 {α β : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {rb : MachineRegs} {sb : SepProp}
    {φ : α → β → Prop} {Q : α → β → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (a : α) (b : β), φ a b → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ Q a b ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ Q a b) ∗ R) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ sb ∗ (∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ Q a b) ∗ R) ⊢
        ∃ₛ (a : α) (b : β), ⌜φ a b⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ Q a b ∗ R) := by
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    apply sepExists_elim; intro a
    apply sepExists_elim; intro b
    apply Entails.trans _ (sepExists_intro _ a)
    apply Entails.trans _ (sepExists_intro _ b)
    sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun a => Reaches.exists_left fun b => Reaches.pure_left (hk a b))

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {sb : SepProp} {φ : Prop} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) post := by
  have hpulled : (ctx ∗ regsOwn rb ∗ sb ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ sb ∗ R) := by
    sep_perm
  exact Reaches.mono_pre hpulled (Reaches.pure_left hk)

private theorem readSlice_vecHdr_8_pair (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 0 = ptr ∧
      word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 8 = BitVec.ofNat 64 len := by
  have hr :
      readSlice (vecHdrBytes cap ptr len) 8 16 =
        leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len) := by
    unfold vecHdrBytes readSlice
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [leBytes64_len]),
        List.drop_eq_nil_of_le (by rw [leBytes64_len]), List.nil_append,
        List.take_of_length_le (by rw [List.length_append, leBytes64_len, leBytes64_len])]
  rw [hr]
  exact ⟨Carbon.word64OfBytesLE_append_leBytes64_zero _ _,
    (Carbon.word64OfBytesLE_append_leBytes64_eight ptr _).trans
      (Carbon.word64OfBytesLE_leBytes64 _)⟩

private theorem tst_w_ff_eq_zero {c : BitVec 8}
    (h : BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c)) &&&
        1095216660735#64) = 0#32) :
    c = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun v => v.getLsbD i) h
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  have hm : (1095216660735#64).getLsbD i = true := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simpa only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
    hi, h32, h64, hm, decide_true, Bool.true_and, Bool.false_or, Bool.and_true] using hbit

private theorem u64x3_bupd_uninit24 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have u0 : ptsTo p .full (leBytes64 w0) ⊢ |==> ptsToUninit p 8 := by
    simpa [leBytes64_len] using ptsTo_uninit_of_full p (leBytes64 w0)
  have u1 : ptsTo (p + 8#64) .full (leBytes64 w1) ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [leBytes64_len] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 w1)
  have u2 : ptsTo (p + 16#64) .full (leBytes64 w2) ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [leBytes64_len] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 w2)
  have hb := bupd_sep u0 (bupd_sep u1 u2)
  have hmerge :
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) =
        ptsToUninit p 24 := by
    conv_rhs =>
      change ptsToUninit p (8 + (8 + 8))
      rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hmerge] at hb; exact hb

private theorem temp_slots_bupd_uninit (sp0 : BitVec 64)
    {b50 b5a8 b5b0 b5c8 b5e0 b5e8 b5f0 b5f8 : List (BitVec 8)}
    (h50 : b50.length = 8) (h5a8 : b5a8.length = 8) (h5b0 : b5b0.length = 24)
    (h5c8 : b5c8.length = 24) (h5e0 : b5e0.length = 8) (h5e8 : b5e8.length = 8)
    (h5f0 : b5f0.length = 8) (h5f8 : b5f8.length = 8) :
    (ptsTo (sp0 + 0x50#64) .full b50 ∗
      ptsTo (sp0 + 0x5a8#64) .full b5a8 ∗
      ptsTo (sp0 + 0x5b0#64) .full b5b0 ∗
      ptsTo (sp0 + 0x5c8#64) .full b5c8 ∗
      ptsTo (sp0 + 0x5e0#64) .full b5e0 ∗
      ptsTo (sp0 + 0x5e8#64) .full b5e8 ∗
      ptsTo (sp0 + 0x5f0#64) .full b5f0 ∗
      ptsTo (sp0 + 0x5f8#64) .full b5f8) ⊢
      |==> (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58) := by
  have u50 : ptsTo (sp0 + 0x50#64) .full b50 ⊢ |==> ptsToUninit (sp0 + 0x50#64) 8 := by
    rw [← h50]; exact ptsTo_uninit_of_full _ _
  have u5a8 : ptsTo (sp0 + 0x5a8#64) .full b5a8 ⊢ |==> ptsToUninit (sp0 + 0x5a8#64) 8 := by
    rw [← h5a8]; exact ptsTo_uninit_of_full _ _
  have u5b0 : ptsTo (sp0 + 0x5b0#64) .full b5b0 ⊢ |==> ptsToUninit (sp0 + 0x5b0#64) 24 := by
    rw [← h5b0]; exact ptsTo_uninit_of_full _ _
  have u5c8 : ptsTo (sp0 + 0x5c8#64) .full b5c8 ⊢ |==> ptsToUninit (sp0 + 0x5c8#64) 24 := by
    rw [← h5c8]; exact ptsTo_uninit_of_full _ _
  have u5e0 : ptsTo (sp0 + 0x5e0#64) .full b5e0 ⊢ |==> ptsToUninit (sp0 + 0x5e0#64) 8 := by
    rw [← h5e0]; exact ptsTo_uninit_of_full _ _
  have u5e8 : ptsTo (sp0 + 0x5e8#64) .full b5e8 ⊢ |==> ptsToUninit (sp0 + 0x5e8#64) 8 := by
    rw [← h5e8]; exact ptsTo_uninit_of_full _ _
  have u5f0 : ptsTo (sp0 + 0x5f0#64) .full b5f0 ⊢ |==> ptsToUninit (sp0 + 0x5f0#64) 8 := by
    rw [← h5f0]; exact ptsTo_uninit_of_full _ _
  have u5f8 : ptsTo (sp0 + 0x5f8#64) .full b5f8 ⊢ |==> ptsToUninit (sp0 + 0x5f8#64) 8 := by
    rw [← h5f8]; exact ptsTo_uninit_of_full _ _
  have hb := bupd_sep u50
    (bupd_sep u5a8 (bupd_sep u5b0 (bupd_sep u5c8 (bupd_sep u5e0 (bupd_sep u5e8 (bupd_sep u5f0 u5f8))))))
  have hmerge88 :
      (ptsToUninit (sp0 + 0x5a8#64) 8 ∗
        ptsToUninit (sp0 + 0x5b0#64) 24 ∗
        ptsToUninit (sp0 + 0x5c8#64) 24 ∗
        ptsToUninit (sp0 + 0x5e0#64) 8 ∗
        ptsToUninit (sp0 + 0x5e8#64) 8 ∗
        ptsToUninit (sp0 + 0x5f0#64) 8 ∗
        ptsToUninit (sp0 + 0x5f8#64) 8) =
        ptsToUninit (sp0 + 0x5a8#64) 0x58 := by
    conv_rhs =>
      change ptsToUninit (sp0 + 0x5a8#64) (8 + (24 + (24 + (8 + (8 + (8 + 8))))))
      rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hmerge88] at hb; exact hb

/-- Unpack `SpqrByteVecOwn` at position 3 of a `Reaches` precondition. -/
private theorem reaches_unpack_vec_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
          SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest)
        post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest) post := by
  have hpulled :
      (ctx ∗ regsOwn rb ∗ SpqrByteVecOwn block hdrPtr .full bs ∗ Rest) ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          ptsTo hdrPtr .full (vecHdrBytes cap bufPtr bs.length) ∗
          SpqrByteVecBufOwn block cap bufPtr bs ∗ Rest) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (spqrByteVecOwn_unpack block hdrPtr bs)))) ?_
    simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro bufPtr
    apply Entails.trans _ (sepExists_intro _ cap)
    apply Entails.trans _ (sepExists_intro _ bufPtr)
    sep_perm
  exact Reaches.mono_pre hpulled
    (Reaches.exists_left fun cap => Reaches.exists_left fun bufPtr =>
      Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5)

/-! ## Block `0x27c..0x434` (`hmac`, `compare`, `is_non_zero`, & Outcome Dispatch) -/

theorem no_hdr_mid_27c_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (hdr mac hdrFull outInit480 scratch80 pad7Ek : List (BitVec 8))
    (dec' : PolyDecoder) (pa1 sa1 stackCap : Nat)
    ( hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64) (hout_len : outInit480.length = 0x1e0)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hscr_len : scratch80.length = 0x50) (hpad7_ek : pad7Ek.length = 7)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hmac_eq : mac.length = hdrFull.length - 64) (hmac_le : mac.length ≤ 32)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hhf_ge : 64 ≤ hdrFull.length)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_lt32 : self.uc.auth.macKey.length < 2 ^ 32)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hpa_hmac : deps.hmacPhysNeed ≤ pa1) (hsa_hmac : deps.hmacSlotsNeed ≤ sa1)
    (hsn_mc : 16 ≤ stackCap)
    (hsn_hmac : deps.hmacSN ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    (hok_eq :
      compare_prefix mac ((hmacWith F self.uc.auth.macKey
        (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
        self.recv_hdr_chunk ep chunk = doneRes F self.uc.auth hdr ep)
    (herr_eq :
      compare_prefix mac ((hmacWith F self.uc.auth.macKey
        (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) ≠ 0#8 →
        self.recv_hdr_chunk ep chunk = errMacRes F)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx21 : rb.x21 = macPtr) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 self.uc.auth.macKey.length)
    (hx24 : rb.x24 = ep) (hx25 : rb.x25 = hdrPtr)
    (hx26 : rb.x26 = BitVec.ofNat 64 hdrFull.length) (hx27 : rb.x27 = macKeyPtr)
    (hcont : ∀ (rb' : MachineRegs) (pa' sa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa1 - deps.hmacPhysNeed ≤ pa' →
      sa1 - deps.hmacSlotsNeed ≤ sa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          NoHdrExitStackOwn sp0 ∗
          ptsToUninit (sp0 + 0x50#64) 8 ∗
          ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
          m.Heap pa' sa' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x27c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsTo outPtr .full outInit480 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
        ptsTo (sp0 + 0x390#64) .full scratch80 ∗
        ptsTo (sp0 + 0x5a8#64) .full (leBytes64 ep) ∗
        SpqrByteVecOwn m.Block (sp0 + 0x5b0#64) .full
          (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) ∗
        ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗
        ptsToU64 (sp0 + 0x5d0#64) .full 33#64 ∗
        ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64) ∗
        ptsToU64 (sp0 + 0x5e0#64) .full 8#64 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr ∗
        ptsToU64 (sp0 + 0x5f0#64) .full 64#64 ∗
        ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep) ∗
        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa1 sa1 ∗ R)
      post := by
  have hven2a0 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x2a0 = none := hpl.ven_no_hdr 0x2a0 (by decide)
  have hven2b4 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x2b4 = none := hpl.ven_no_hdr 0x2b4 (by decide)
  have hven410 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x410 = none := hpl.ven_no_hdr 0x410 (by decide)
  have hven428 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x428 = none := hpl.ven_no_hdr 0x428 (by decide)
  let macData := Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr
  have hmacData_len : macData.length = 105 := by
    dsimp only [macData]
    have hlbl : Authenticator.hdrLabel.length = 33 := by decide
    have hbe : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
    rw [List.length_append, List.length_append, hlbl, hbe, hhdr64]
  let tailNoMac : SepProp :=
    ptsTo outPtr .full outInit480 ∗
      ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
      ptsTo (sp0 + 0x20#64) .full
        (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
          vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
      ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
      PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
      ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
      ptsTo (sp0 + 0x390#64) .full scratch80 ∗
      ptsTo (sp0 + 0x5a8#64) .full (leBytes64 ep) ∗
      ptsToU64 (sp0 + 0x5e0#64) .full 8#64 ∗
      ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr ∗
      ptsToU64 (sp0 + 0x5f0#64) .full 64#64 ∗
      ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep) ∗
      ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
      SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
      SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
      SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull
  let tailBase : SepProp :=
    (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
      tailNoMac
  apply reaches_perm_tail
  · refine reaches_unpack_vec_3rd m.Block (sp0 + 0x5b0#64) macData
      (StackBelow sp0 stackCap ∗ ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗
        ptsToU64 (sp0 + 0x5d0#64) .full 33#64 ∗
        ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64) ∗
        tailBase ∗ m.Heap pa1 sa1 ∗ R)
      fun concatCap concatPtr _ hcat_le hcat_cap hcat_nz hcat_bnd => ?_
    have hv_cat_len : (vecHdrBytes concatCap concatPtr macData.length).length = 24 := rfl
    have hu64_bupd :
        (ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗
          ptsToU64 (sp0 + 0x5d0#64) .full 33#64 ∗
          ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64)) ⊢
          |==> ptsToUninit (sp0 + 0x5c8#64) 24 := by
      have hb := u64x3_bupd_uninit24 (sp0 + 0x5c8#64)
        (pl.atomAddr hdrLabelAtom.id) 33#64 (sp0 + 0x5f8#64)
      simp only [BitVec.add_assoc] at hb; exact hb
    apply reaches_perm_tail
    · refine reaches_bupd_tail
        (StackBelow sp0 stackCap ∗
          ptsTo (sp0 + 0x5b0#64) .full (vecHdrBytes concatCap concatPtr macData.length) ∗
          SpqrByteVecBufOwn m.Block concatCap concatPtr macData ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ tailBase ∗ m.Heap pa1 sa1 ∗ R)
        hu64_bupd ?_
      dsimp only [tailBase, tailNoMac]
      rw [spqrByteVecBufOwn_split m.Block hcat_le, spqrByteVecBufOwn_split m.Block hm_le]
      have hrb_eq :
          rb = { rb with sp := sp0, x29 := sp0 + 0x610#64,
                         x23 := BitVec.ofNat 64 self.uc.auth.macKey.length, x27 := macKeyPtr } := by
        cases rb; dsimp only at hsp hx29 hx23 hx27; subst hsp hx29 hx23 hx27; rfl
      rw [hrb_eq]
      sym_steps to 0x2a0
      obtain ⟨hcat_ptr, hcat_len⟩ := readSlice_vecHdr_8_pair concatCap concatPtr macData.length
      have h5c8_al8 : (sp0 + 0x5c8#64).toNat % 8 = 0 := by
        have hadd : (sp0 + 0x5c8#64).toNat = sp0.toNat + 0x5c8 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sp0.toNat + 1480 < 2 ^ 64; omega)]; rfl
        omega
      have h5c8_bnd : (sp0 + 0x5c8#64).toNat + 24 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x5c8) (n2 := 24) (by omega)
      have hhmac := deps.hmac_ok (sp0 + 0x5c8#64) macKeyPtr concatPtr .full .full
        self.uc.auth.macKey macData pa1 sa1
      have h5c8_sub : sp0 + 0x610#64 + (-0x48#64 : BitVec 64) = sp0 + 0x5c8#64 := by
        rw [BitVec.add_assoc]; rfl
      simp only [BitVec.sub_eq_add_neg, h5c8_sub, hcat_ptr, hcat_len]
      have hpure_hmac :
          (0#64 : BitVec 64).truncate 8 = 0#8 ∧
          self.uc.auth.macKey.length < 2 ^ 32 ∧ macData.length < 2 ^ 32 ∧
          macKeyPtr.toNat + self.uc.auth.macKey.length ≤ 2 ^ 64 ∧
          concatPtr.toNat + macData.length ≤ 2 ^ 64 ∧
          (sp0 + 0x5c8#64).toNat % 8 = 0 ∧ (sp0 + 0x5c8#64).toNat + 24 ≤ 2 ^ 64 ∧
          deps.hmacPhysNeed ≤ pa1 ∧ deps.hmacSlotsNeed ≤ sa1 :=
        ⟨rfl, hm_lt32, by omega, by omega, by omega, h5c8_al8, h5c8_bnd, hpa_hmac, hsa_hmac⟩
      sym_call hhmac
      have hsimd_h := (SimdEq.refl rb).step_cs hcs
      refine reaches_unpack_call_exists2 fun paH saH ⟨hpaH, hsaH⟩ => ?_
      have hfold_cat :
          (ptsTo concatPtr .full macData ∗
            if concatCap = 0 then emp
            else ptsToUninit (concatPtr + BitVec.ofNat 64 macData.length) (concatCap - macData.length) ∗
              m.Block concatPtr concatCap) =
          SpqrByteVecBufOwn m.Block concatCap concatPtr macData :=
        (spqrByteVecBufOwn_split m.Block hcat_le).symm
      have hfold_mk :
          (ptsTo macKeyPtr .full self.uc.auth.macKey ∗
            if macKeyCap = 0 then emp
            else ptsToUninit (macKeyPtr + BitVec.ofNat 64 self.uc.auth.macKey.length)
                (macKeyCap - self.uc.auth.macKey.length) ∗
              m.Block macKeyPtr macKeyCap) =
          SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey :=
        (spqrByteVecBufOwn_split m.Block hm_le).symm
      have hcat_nz_cap : concatCap ≠ 0 := by omega
      have hcat_cap_bv_nz : BitVec.ofNat 64 concatCap ≠ 0#64 := by
        intro hz
        have hto := congrArg BitVec.toNat hz
        rw [toNat_ofNat_lt (by omega)] at hto
        change concatCap = 0 at hto; omega
      sym_steps to 0x2a8
      have hx1_cat :
          word64OfBytesLE (readSlice (vecHdrBytes concatCap concatPtr macData.length) 0 8) 0 =
            BitVec.ofNat 64 concatCap :=
        readSlice_vecHdr_0 concatCap concatPtr macData.length
      sym_branch hbr_cat
      · exfalso; rw [hx1_cat] at hbr_cat; exact hcat_cap_bv_nz (beq_iff_eq.mp hbr_cat)
      · apply reaches_perm_tail
        · refine reaches_bupd_tail
            (StackBelow sp0 stackCap ∗
              SpqrByteVecOwn m.Block (sp0 + 0x5c8#64) .full
                ((hmacWith F self.uc.auth.macKey macData).take 32) ∗
              ptsTo (sp0 + 0x5b0#64) .full (vecHdrBytes concatCap concatPtr macData.length) ∗
              ptsTo outPtr .full outInit480 ∗
              ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
              ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
              ptsTo (sp0 + 0x20#64) .full
                (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
                  vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
              ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
              PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
              ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
              ptsTo (sp0 + 0x390#64) .full scratch80 ∗
              ptsTo (sp0 + 0x5a8#64) .full (leBytes64 ep) ∗
              ptsToU64 (sp0 + 0x5e0#64) .full 8#64 ∗
              ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr ∗
              ptsToU64 (sp0 + 0x5f0#64) .full 64#64 ∗
              ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep) ∗
              ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
              (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
              SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
              SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
              SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
              m.Heap paH saH ∗ R)
            (spqrByteVecBufOwn_dealloc_bupd m.Block hcat_nz_cap hcat_le hcat_bnd) ?_
          sym_steps to 0x2b4
          rw [hx1_cat]
          have hfree_cat := deps.dealloc_no_refund_ok concatPtr concatCap paH saH
          have hpure_fcat : concatPtr = concatPtr ∧ concatPtr ≠ 0#64 := ⟨rfl, hcat_nz⟩
          sym_call hfree_cat
          have hsimd_fc := hsimd_h.step_cs hcs
          let cmac := (hmacWith F self.uc.auth.macKey macData).take 32
          have hcmac_len : cmac.length = 32 := by
            dsimp only [cmac]; simp [CryptoVerification.LibsignalSpqrV1.length_hmacWith]
          apply reaches_perm_tail
          · refine reaches_unpack_vec_3rd m.Block (sp0 + 0x5c8#64) cmac
              (StackBelow sp0 stackCap ∗
                ptsTo (sp0 + 0x5b0#64) .full (vecHdrBytes concatCap concatPtr macData.length) ∗
                ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
                tailBase ∗ m.Heap paH saH ∗ R)
              fun cmacCap cmacPtr _ hcm_le hcm_cap hcm_nz hcm_bnd => ?_
            dsimp only [tailBase, tailNoMac]
            have hv_cm_len : (vecHdrBytes cmacCap cmacPtr cmac.length).length = 24 := rfl
            rw [spqrByteVecBufOwn_split m.Block hcm_le]
            sym_steps to 0x2c0
            have hx28_cmac :
                word64OfBytesLE (readSlice (vecHdrBytes cmacCap cmacPtr cmac.length) 8 8) 0 = cmacPtr :=
              readSlice_vecHdr_8 cmacCap cmacPtr cmac.length
            have h5c8_split :
                ptsTo (sp0 + 0x5c8#64) .full (vecHdrBytes cmacCap cmacPtr cmac.length) =
                  (ptsTo (sp0 + 0x5c8#64) .full (leBytes64 (BitVec.ofNat 64 cmacCap) ++ leBytes64 cmacPtr) ∗
                    ptsTo ((sp0 + 0x610#64) - 0x38#64) .full (leBytes64 32#64)) := by
              rw [hcmac_len]; unfold vecHdrBytes
              rw [ptsTo_append (by rw [List.length_append, leBytes64_len, leBytes64_len, leBytes64_len]; decide)]
              have hsub38 : (sp0 + 0x610#64) - 0x38#64 = (sp0 + 0x5c8#64) + 16#64 := by
                rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl
              rw [hsub38]
              simp only [List.length_append, leBytes64_len]
            rw [h5c8_split]
            have hmac_split_if :
                (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) =
                  ((if mac.length = 0 then emp else ptsTo macPtr .full mac) ∗
                    (if mac.length = 0 then emp else m.Block macPtr mac.length)) := by
              by_cases hm0 : mac.length = 0 <;> simp [hm0]
            rw [hmac_split_if]
            let cmpFrame : SepProp :=
              StackBelow sp0 stackCap ∗
                ptsTo (sp0 + 0x5c8#64) .full (leBytes64 (BitVec.ofNat 64 cmacCap) ++ leBytes64 cmacPtr) ∗
                (if cmacCap = 0 then emp
                  else ptsToUninit (cmacPtr + BitVec.ofNat 64 cmac.length) (cmacCap - cmac.length) ∗
                    m.Block cmacPtr cmacCap) ∗
                (if mac.length = 0 then emp else m.Block macPtr mac.length) ∗
                ptsTo (sp0 + 0x5b0#64) .full (vecHdrBytes concatCap concatPtr macData.length) ∗
                ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
                tailNoMac ∗ m.Heap paH saH ∗ R
            apply reaches_perm_tail
            · apply no_hdr_compare_reaches hcode mac cmac hmac_le hcmac_len macPtr cmacPtr
                hmac_bnd (by omega) _ ?hx22 ?hx26 ?hx23 ?hx28 cmpFrame post
              case hx22 => exact hx22
              case hx26 => exact hx26.trans (congrArg (BitVec.ofNat 64) (by omega))
              case hx23 => exact hx21
              case hx28 => exact hx28_cmac
              intro rb_cmp hcs_cmp hx0_cmp
              have hsimd_cmp := hsimd_fc.step_cs hcs_cmp
              have hrb_cmp :
                  rb_cmp = { rb_cmp with
                    sp := sp0, x19 := rb.x19, x20 := rb.x20, x22 := rb.x22,
                    x23 := macPtr, x24 := rb.x24, x25 := rb.x25,
                    x28 := cmacPtr, x29 := sp0 + 0x610#64 } := by
                have hsp' := hcs_cmp.sp_eq
                have hx19' := hcs_cmp.x19_eq
                have hx20' := hcs_cmp.x20_eq
                have hx22' := hcs_cmp.x22_eq
                have hx23' : rb_cmp.x23 = macPtr := hcs_cmp.x23_eq.trans hx21
                have hx24' := hcs_cmp.x24_eq
                have hx25' := hcs_cmp.x25_eq
                have hx28' : rb_cmp.x28 = cmacPtr := hcs_cmp.x28_eq.trans hx28_cmac
                have hx29' := hcs_cmp.x29_eq
                dsimp only at hsp' hx19' hx20' hx22' hx24' hx25' hx29'
                cases rb_cmp
                dsimp only at hsp' hx19' hx20' hx22' hx23' hx24' hx25' hx28' hx29'
                subst hsp' hx19' hx20' hx22' hx23' hx24' hx25' hx28' hx29'
                rfl
              have hx0_cmp' :
                  ({ rb_cmp with
                      sp := sp0, x19 := rb.x19, x20 := rb.x20, x22 := rb.x22,
                      x23 := macPtr, x24 := rb.x24, x25 := rb.x25,
                      x28 := cmacPtr, x29 := sp0 + 0x610#64 } : MachineRegs).x0.truncate 8 =
                    xorOrBytes mac cmac 0#8 := hx0_cmp
              rw [hrb_cmp]
              dsimp only [cmpFrame, tailNoMac]
              sym_call deps.is_non_zero_ok
              have hsimd_inz := hsimd_cmp.step_cs hcs
              refine reaches_pull_pure fun hx0_inz => ?_
              have hx0_cp := hx0_inz.trans (by rw [hx0_cmp', ← compare_prefix_eq_xorOrBytes])
              rw [hx0_cp]
              have hcm_nz_cap : cmacCap ≠ 0 := by omega
              have hcm_cap_bv_nz : BitVec.ofNat 64 cmacCap ≠ 0#64 := by
                intro hz
                have hto := congrArg BitVec.toNat hz
                rw [toNat_ofNat_lt (by omega)] at hto
                change cmacCap = 0 at hto; omega
              apply reaches_perm_tail
              case hperm =>
                sep_rw [Entails.of_eq h5c8_split.symm, Entails.of_eq hmac_split_if.symm]
                exact Entails.rfl
              · have _ : (vecHdrBytes cmacCap cmacPtr cmac.length).length = 24 := hv_cm_len
                sym_steps to 0x41c
                have hx1_cm :
                    word64OfBytesLE (readSlice (vecHdrBytes cmacCap cmacPtr cmac.length) 0 8) 0 =
                      BitVec.ofNat 64 cmacCap :=
                  readSlice_vecHdr_0 cmacCap cmacPtr cmac.length
                sym_branch hbr_cm
                · exfalso; rw [hx1_cm] at hbr_cm; exact hcm_cap_bv_nz (beq_iff_eq.mp hbr_cm)
                · apply reaches_perm_tail
                  · refine reaches_bupd_tail
                      (StackBelow sp0 stackCap ∗
                        ptsTo outPtr .full outInit480 ∗
                        ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
                        ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
                        ptsTo (sp0 + 0x20#64) .full
                          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
                            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
                        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
                        ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
                        ptsTo (sp0 + 0x390#64) .full scratch80 ∗
                        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
                        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
                        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
                        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
                        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
                        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
                        ptsTo (sp0 + 0x5a8#64) .full (leBytes64 ep) ∗
                        ptsTo (sp0 + 0x5b0#64) .full (vecHdrBytes concatCap concatPtr macData.length) ∗
                        ptsTo (sp0 + 0x5c8#64) .full (vecHdrBytes cmacCap cmacPtr cmac.length) ∗
                        ptsTo (sp0 + 0x5e0#64) .full (leBytes64 8#64) ∗
                        ptsTo (sp0 + 0x5e8#64) .full (leBytes64 hdrPtr) ∗
                        ptsTo (sp0 + 0x5f0#64) .full (leBytes64 64#64) ∗
                        ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep) ∗
                        m.Heap paH saH ∗ R)
                      (spqrByteVecBufOwn_dealloc_bupd m.Block hcm_nz_cap hcm_le hcm_bnd) ?_
                    sym_steps to 0x428
                    rw [hx1_cm]
                    have hfree_cm := deps.dealloc_no_refund_ok cmacPtr cmacCap paH saH
                    have hpure_fcm : cmacPtr = cmacPtr ∧ cmacPtr ≠ 0#64 := ⟨rfl, hcm_nz⟩
                    sym_call hfree_cm
                    have hsimd_fcm := hsimd_inz.step_cs hcs
                    have hbe8_len : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
                    apply reaches_perm_tail
                    · refine reaches_bupd_tail
                        (StackBelow sp0 stackCap ∗
                          ptsTo outPtr .full outInit480 ∗
                          ptsTo (sp0 + 0x8#64) .full (leBytes64 macKeyPtr) ∗
                          ptsTo (sp0 + 0x10#64) .full (leBytes64 hdrFullPtr) ∗
                          ptsTo (sp0 + 0x20#64) .full
                            (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
                              vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
                          PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
                          ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗
                          ptsTo (sp0 + 0x390#64) .full scratch80 ∗
                          ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64 ∗
                          (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
                          SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
                          SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
                          SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
                          m.Heap paH saH ∗ R)
                        (temp_slots_bupd_uninit sp0
                          (leBytes64_len self.uc.epoch) (leBytes64_len ep)
                          (vecHdrBytes_length concatCap concatPtr macData.length)
                          (vecHdrBytes_length cmacCap cmacPtr cmac.length)
                          (leBytes64_len 8#64) (leBytes64_len hdrPtr) (leBytes64_len 64#64)
                          hbe8_len) ?_
                      sym_steps to 0x430
                      by_cases hcmp0 : compare_prefix mac cmac = 0#8
                      · sym_branch hbr_res
                        · rw [hok_eq hcmp0] at hcont
                          apply reaches_perm_tail
                          · apply no_hdr_done_4fc_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr
                              hdrFullPtr rootPtr macKeyPtr ep rootCap macKeyCap hdrFullCap
                              self.uc.auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec'
                              paH saH stackCap hout_bnd hout_len hsp_al (by omega) hscr_len hpad7_ek
                              hhdr64 hhdr_nz hhdr_bnd hmac_le hmac_nz
                              hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
                              hhf_le hhf_cap hhf_nz hhf_bnd hsn_mc hsn_dealloc hsn_drop
                              (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ R)
                            · rfl
                            · exact hx19
                            · exact hx20
                            · exact hx22
                            · rfl
                            · exact hx24
                            · exact hx25
                            · intro rb_fin pa_fin hsp_fin hsimd_fin hpa_fin
                              apply reaches_perm_tail
                              · exact hcont rb_fin pa_fin saH hsp_fin
                                  (hsimd_fcm.step_simd hsimd_fin)
                                  (Nat.le_trans hpaH hpa_fin) hsaH
                              · sep_perm
                          · sep_perm
                        · exfalso
                          rw [hcmp0] at hbr_res
                          simp at hbr_res
                      · sym_branch hbr_res
                        · exfalso
                          exact hcmp0 (tst_w_ff_eq_zero (beq_iff_eq.mp hbr_res))
                        · rw [herr_eq hcmp0] at hcont
                          apply reaches_perm_tail
                          · apply no_hdr_err_434_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr
                              hdrFullPtr rootPtr macKeyPtr rootCap macKeyCap hdrFullCap
                              self.uc.auth hdr mac hdrFull outInit480 scratch80 pad7Ek dec'
                              paH saH stackCap hout_bnd hout_len hsp_al (by omega) hscr_len hpad7_ek
                              hhdr64 hhdr_nz hmac_le hmac_nz
                              hr_le hr_cap hr_nz hr_bnd hm_le hm_cap hm_nz hm_bnd
                              hhf_le hhf_cap hhf_nz hhf_bnd hsn_dealloc hsn_drop
                              (ptsToUninit (sp0 + 0x50#64) 8 ∗ ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗ R)
                            · rfl
                            · exact hx19
                            · exact hx20
                            · exact hx22
                            · rfl
                            · exact hx25
                            · intro rb_fin pa_fin hsp_fin hsimd_fin hpa_fin
                              apply reaches_perm_tail
                              · exact hcont rb_fin pa_fin saH hsp_fin
                                  (hsimd_fcm.step_simd hsimd_fin)
                                  (Nat.le_trans hpaH hpa_fin) hsaH
                              · sep_perm
                          · sep_perm
                    · sep_perm
                  · have hfold_cm :
                        (ptsTo cmacPtr .full cmac ∗
                          if cmacCap = 0 then emp
                          else ptsToUninit (cmacPtr + BitVec.ofNat 64 cmac.length)
                              (cmacCap - cmac.length) ∗
                            m.Block cmacPtr cmacCap) =
                        SpqrByteVecBufOwn m.Block cmacCap cmacPtr cmac :=
                      (spqrByteVecBufOwn_split m.Block hcm_le).symm
                    rw [← hfold_cm]; sep_perm
            · dsimp only [cmpFrame, tailNoMac]; sep_perm
          · dsimp only [tailBase, tailNoMac]; sep_perm
        · rw [← hfold_cat, ← hfold_mk]; sep_perm
    · sep_perm
  · dsimp only [tailBase, tailNoMac]; sep_perm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid2
