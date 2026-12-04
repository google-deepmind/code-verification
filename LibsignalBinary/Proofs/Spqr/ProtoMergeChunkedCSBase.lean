/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import

/-!
# Shared Non-Inlined `chunked::*` `message::merge` Helpers (`ProtoMergeChunkedCSBase`)

Shared 128-byte stack-frame, `.rodata.cst16` 16-byte niche constant, `Option` niche
split/open/close/default-init, and nested sub-message `LoopBudget` lemmas for non-inlined
`pqrpb::v1_state::chunked::{Ct1Sampled, Ct1Acknowledged, Ct1Received, EkSentCt1Received}`
merge proofs in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails emp pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pers_dup bupd_frame_r
  ptsTo ptsTo_append ptsToU64 ptsToUninit ptsToUninit_add ptsTo_uninit_of_full
  length_leBytes64 Reaches)
open Carbon.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_bounds)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeKey_length_lt mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedCt1SentPBOwn UnchunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (roData_ptsTo_full mergeMessage_suffix mergePhysNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget loopBudget_step_err mergeLoopBin_limit_le_of_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (spFrame_errOff)

/-! ## 1. `.rodata.cst16` Niche Constant & 128-Byte Stack Frame Helpers -/

@[expose] def cst16NicheBytes : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 vecNoneNicheWord

theorem cst16NicheBytes_length : cst16NicheBytes.length = 16 := by
  dsimp [cst16NicheBytes]; rw [List.length_append, length_leBytes64, length_leBytes64]

theorem leBytes128_cst16NicheBytes :
    leBytes128 (word128OfBytesLE cst16NicheBytes 0) = cst16NicheBytes := by
  dsimp only [cst16NicheBytes]
  rw [← Carbon.Pure.leBytes128_append vecNoneNicheWord 0#64, Carbon.word128OfBytesLE_leBytes128]

theorem reaches_with_cst16_niche {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat % 16 = 0 →
      (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded cst16NicheBytes ∗ R) post)
    (hbytes : atom.bytes = cst16NicheBytes := by decide)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hal16 : atom.align.max 1 = 16 := by decide)
    (hsz16 : atom.size = 16 := by decide) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hro_pts : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded cst16NicheBytes := by
    refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
    have hb := roDataAtomLoaded_bounds atom pl
    rw [hal16, hsz16] at hb
    have hr := roData_ptsTo_full (atom := atom) (pl := pl) hnorel hlen
    rw [hbytes] at hr
    exact sepConj_mono hb hr
  have hdup : (ctx ∗ R) ⊢
      ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded cst16NicheBytes ∗ R) :=
    Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro hro_pts)))) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left fun ⟨hal, hb48⟩ => hk hal (by omega))

theorem spFrame128_bounds {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : 128 ≤ sp.toNat) :
    (sp - 128#64).toNat % 16 = 0 ∧ (sp - 128#64).toNat + 128 ≤ 2 ^ 64 ∧
      (sp - 128#64).toNat + 16 ≤ 2 ^ 64 ∧ ((sp - 128#64) + 16#64).toNat % 16 = 0 ∧
      ((sp - 128#64) + 16#64).toNat + 48 ≤ 2 ^ 64 ∧ ((sp - 128#64) + 16#64).toNat + 16 ≤ 2 ^ 64 ∧
      ((sp - 128#64) + 16#64).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 128#64).toNat = sp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp)]; rfl
  have herr := spFrame_errOff 128 16 hsp0 hsp
  exact ⟨by omega, by omega, by omega, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

theorem uninit64_split (spFrame : BitVec 64) :
    ptsToUninit spFrame 64 = (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) :=
  ptsToUninit_add (addr := spFrame) (m := 16) (n := 48) (by decide)

theorem uninit64_join (spFrame : BitVec 64) :
    (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) = ptsToUninit spFrame 64 :=
  (uninit64_split spFrame).symm

theorem errOff16_uninit_tail (spFrame : BitVec 64) (n : Nat) :
    ptsToUninit ((spFrame + 16#64) + BitVec.ofNat 64 n) (48 - n) =
      ptsToUninit (spFrame + BitVec.ofNat 64 (16 + n)) (48 - n) := by
  have h : (spFrame + 16#64) + BitVec.ofNat 64 n = spFrame + BitVec.ofNat 64 (16 + n) := by
    rw [BitVec.add_assoc, show 16#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 16 + BitVec.ofNat 64 n from rfl,
        ← BitVec.ofNat_add]
  rw [h]

theorem errOff16_box_to_uninit (spFrame boxPtr : BitVec 64) :
    (ptsToU64 (spFrame + 16#64) .full boxPtr ∗ ptsToUninit ((spFrame + 16#64) + 8#64) 40) ⊢
      |==> ptsToUninit (spFrame + 16#64) 48 := by
  have hu8 := ptsTo_uninit_of_full (spFrame + 16#64) (leBytes64 boxPtr)
  rw [length_leBytes64] at hu8
  rw [ptsToUninit_add (addr := spFrame + 16#64) (m := 8) (n := 40) (by decide)]
  exact Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _)

theorem reaches_uninit16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spFrame : BitVec 64)
    (hsplit : P ⊢ ptsTo spFrame .full cst16NicheBytes ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spFrame 16 ∗ R) post) :
    Reaches onExit pc P post := by
  have hu := ptsTo_uninit_of_full spFrame cst16NicheBytes
  rw [cst16NicheBytes_length] at hu
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) hk

/-! ## 2. Generic Sub-Message `LoopBudget` Lemmas (`k_sub < k`) -/

theorem sub_msg_need_le {M SubM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {C E k k_sub pa curPhys limit depth depth' : Nat}
    {m0 curM : M} {subInit : SubM} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType}
    (hk : k_sub < k) (hgt : limit < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_imp : ∀ e, mergeMessage subMf wt_f subInit rest depth' = .error e →
      mf curM tag wt_f rest depth' = .error e)
    (hok_imp : ∀ s' rest', mergeMessage subMf wt_f subInit rest depth' = .ok (s', rest') →
      ∃ nextM, mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hb : LoopBudget mf C E k pa m0 bs0 depth curM cur limit depth' curPhys) :
    mergePhysNeed subMf C E k_sub wt_f subInit rest depth' ≤ curPhys := by
  have hlt_dv := decodeKey_length_lt hdk
  unfold mergePhysNeed
  rcases hsub : mergeMessage subMf wt_f subInit rest depth' with esub | ⟨s', rest'⟩
  · dsimp only
    have hstep := loopBudget_step_err hgt hdk (herr_imp esub hsub) hb
    have hke : (k_sub + 1) * E ≤ (k + 1) * E := Nat.mul_le_mul_right E (by omega)
    omega
  · dsimp only
    obtain ⟨nextM, hmf_ok⟩ := hok_imp s' rest' hsub
    obtain ⟨_, _⟩ := mergeMessage_suffix hsub
    unfold LoopBudget at hb
    have hle_not : ¬ (cur.length ≤ limit) := by omega
    obtain ⟨fuel', hfuel_eq⟩ : ∃ fuel', cur.length - limit = fuel' + 1 := ⟨cur.length - limit - 1, by omega⟩
    have hbin : mergeLoopBin mf (cur.length - limit) curM cur limit depth' =
        mergeLoopBin mf fuel' nextM rest' limit depth' := by
      rw [hfuel_eq]
      conv => lhs; unfold mergeLoopBin
      simp only [hle_not, ↓reduceIte, hdk, Except.toOption, hmf_ok]
    rw [hbin] at hb
    rcases hrem : mergeLoopBin mf fuel' nextM rest' limit depth' with _ | mFinal
    · rw [hrem] at hb; dsimp only at hb
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length by omega); omega
    · rw [hrem] at hb; dsimp only at hb
      have hlim_le := mergeLoopBin_limit_le_of_some hrem
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length - limit by omega); omega

theorem sub_msg_err_rem {M SubM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {C E k k_sub pa curPhys pa' limit depth depth' : Nat}
    {m0 curM : M} {subInit : SubM} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {esub : DecodeErr}
    (hk : k_sub < k) (hgt : limit < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsub : mergeMessage subMf wt_f subInit rest depth' = .error esub)
    (herr_f : mf curM tag wt_f rest depth' = .error esub)
    (hpa_sub : curPhys - mergePhysNeed subMf C E k_sub wt_f subInit rest depth' ≤ pa')
    (hb : LoopBudget mf C E k pa m0 bs0 depth curM cur limit depth' curPhys) :
    E ≤ pa' ∧ pa - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth ≤ pa' - E := by
  have hstep := loopBudget_step_err hgt hdk herr_f hb
  unfold mergePhysNeed at hpa_sub; rw [hsub] at hpa_sub; dsimp only at hpa_sub
  have hke : (k_sub + 1) * E + E ≤ (k + 1) * E := by
    have := Nat.mul_le_mul_right E (show k_sub + 2 ≤ k + 1 by omega)
    rw [Nat.succ_mul] at this; exact this
  exact ⟨by omega, by omega⟩

/-! ## 3. `SpqrByteVecOwn` / `SpqrNestedByteVecOwn` Open/Close & `Option` Niche Initializers -/

@[expose] def SpqrByteVecCapRest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

theorem spqrByteVecOwn_open (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        SpqrByteVecCapRest block hdrPtr bs cap bufPtr := by
  unfold SpqrByteVecOwn SpqrByteVecCapRest
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap, hne, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  refine pure_sepConj_intro_left hcap ?_
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
    ⟨hb, hlen, hne, hbuf⟩
  sep_frame

theorem spqrByteVecOwn_close (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) (hcap : cap < 2 ^ 63) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ SpqrByteVecCapRest block hdrPtr bs cap bufPtr) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  rw [sepConj_comm]; unfold SpqrByteVecCapRest SpqrByteVecOwn; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hne, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hb, hlen, hcap, hne, hbuf⟩ (by sep_perm)

@[expose] def SpqrNestedByteVecCapRest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
  (if cap = 0 then emp
   else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
     block bufPtr (cap * 24))

theorem spqrNestedByteVecOwn_open (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block hdrPtr .full vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        SpqrNestedByteVecCapRest block hdrPtr vecs cap bufPtr := by
  unfold SpqrNestedByteVecOwn SpqrNestedByteVecCapRest
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  refine pure_sepConj_intro_left (by omega : cap < 2 ^ 63) ?_
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64 :=
    ⟨hb, hlen, hcap24, hne, hal, hbuf⟩
  sep_frame

theorem spqrNestedByteVecOwn_close (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      SpqrNestedByteVecCapRest block hdrPtr vecs cap bufPtr) ⊢
      SpqrNestedByteVecOwn block hdrPtr .full vecs := by
  rw [sepConj_comm]; unfold SpqrNestedByteVecCapRest SpqrNestedByteVecOwn; simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hb, hlen, hcap24, hne, hal, hbuf⟩ (by sep_perm)

private theorem niche_prefix_to_uninit (ptr : BitVec 64) (tail : List (BitVec 8))
    (k tailLen : Nat) (htail : tail.length = tailLen) (hk : k ≤ tailLen)
    (hok : 8 + tailLen ≤ 2 ^ 64) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr (8 + k) ∗
        ptsTo (ptr + BitVec.ofNat 64 (8 + k)) .full (tail.drop k)) := by
  have htk_len : (tail.take k).length = k := by simp [htail, hk]
  have hdr_len : (tail.drop k).length = tailLen - k := by simp [htail]
  have hsplit := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take k) (bs2 := tail.drop k) (by rw [htk_len, hdr_len]; omega)
  rw [List.take_append_drop, htk_len,
      show (ptr + 8#64) + BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (8 + k) by
        rw [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 k = BitVec.ofNat 64 8 + BitVec.ofNat 64 k from rfl,
            ← BitVec.ofNat_add]] at hsplit
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take k)
    (by rw [length_leBytes64, htk_len]; omega)).symm
  rw [length_leBytes64] at hjoin
  have hu := ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take k)
  rw [List.length_append, length_leBytes64, htk_len] at hu
  rw [hsplit, ← sepConj_assoc]
  exact Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq hjoin) hu)) (bupd_frame_r _ _)

theorem reaches_optPolyDec_none_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 32)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ pad7 : List (BitVec 8), pad7.length = 7 →
      Reaches onExit pc
        ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 1 ∗
          ptsTo (ptr + 33#64) .full pad7) ∗ R) post) :
    Reaches onExit pc P post := by
  have hu := niche_prefix_to_uninit ptr tail 25 32 htail (by decide) (by decide)
  have h33 : ptsToUninit ptr 33 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 1) := by
    rw [ptsToUninit_add (addr := ptr) (m := 32) (n := 1) (by decide),
        ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide), sepConj_assoc]
  change (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 33 ∗ ptsTo (ptr + 33#64) .full (tail.drop 25)) at hu
  rw [h33] at hu
  refine Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (hk (tail.drop 25) (by simp [htail]))

theorem reaches_optPolyEnc_none_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 48)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ pad4 : List (BitVec 8), pad4.length = 4 →
      Reaches onExit pc
        ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16 ∗
          ptsToUninit (ptr + 48#64) 4 ∗ ptsTo (ptr + 52#64) .full pad4) ∗ R) post) :
    Reaches onExit pc P post := by
  have hu := niche_prefix_to_uninit ptr tail 44 48 htail (by decide) (by decide)
  have h52 : ptsToUninit ptr 52 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16 ∗
        ptsToUninit (ptr + 48#64) 4) := by
    rw [ptsToUninit_add (addr := ptr) (m := 48) (n := 4) (by decide),
        ptsToUninit_add (addr := ptr) (m := 32) (n := 16) (by decide),
        ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
    simp only [sepConj_assoc]
  change (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 52 ∗ ptsTo (ptr + 52#64) .full (tail.drop 44)) at hu
  rw [h52] at hu
  refine Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (hk (tail.drop 44) (by simp [htail]))

theorem reaches_optUcCt1Sent_none_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 120)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ tail40 : List (BitVec 8), tail40.length = 40 →
      Reaches onExit pc
        ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 16 ∗
          ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 16 ∗
          ptsTo (ptr + 0x50#64) .full tail40 ∗ ptsToUninit (ptr + 0x78#64) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  have hu := niche_prefix_to_uninit ptr tail 72 120 htail (by decide) (by decide)
  change (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 80 ∗ ptsTo (ptr + 0x50#64) .full (tail.drop 72)) at hu
  have h80 : ptsToUninit ptr 80 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 16 ∗
        ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 16) := by
    rw [ptsToUninit_add (addr := ptr) (m := 64) (n := 16) (by decide),
        ptsToUninit_add (addr := ptr) (m := 48) (n := 16) (by decide),
        ptsToUninit_add (addr := ptr) (m := 32) (n := 16) (by decide),
        ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
    simp only [sepConj_assoc]
  have hdr48 : (tail.drop 72).length = 48 := by simp [htail]
  have ht40_len : ((tail.drop 72).take 40).length = 40 := by simp [hdr48]
  have ht8_len : ((tail.drop 72).drop 40).length = 8 := by simp [htail]
  have hsp48 := ptsTo_append (addr := ptr + 0x50#64) (dq := .full)
    (bs1 := (tail.drop 72).take 40) (bs2 := (tail.drop 72).drop 40)
    (by rw [ht40_len, ht8_len]; decide)
  rw [List.take_append_drop, ht40_len,
      show (ptr + 0x50#64) + 40#64 = ptr + 0x78#64 by rw [BitVec.add_assoc]; rfl] at hsp48
  have hu8 := ptsTo_uninit_of_full (ptr + 0x78#64) ((tail.drop 72).drop 40)
  rw [ht8_len] at hu8
  rw [h80, hsp48] at hu
  refine Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ptr + 0x78#64) .full ((tail.drop 72).drop 40) ∗ _)
    (Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (hk ((tail.drop 72).take 40) ht40_len)

theorem ucCt1SentPBOwn_default_of_stps (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x40#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 0x50#64) .full tail40 ∗
     ptsToU64 (ptr + 0x78#64) .full 0#64) ⊢
      UnchunkedCt1SentPBOwn block ptr .full default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp10 := ptsTo_append (addr := ptr + 0x10#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hp10
  have hp20 := ptsTo_append (addr := ptr + 0x20#64) (dq := .full) (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x20#64) + 8#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hp20
  have hp30 := ptsTo_append (addr := ptr + 0x30#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl] at hp30
  have hp40 := ptsTo_append (addr := ptr + 0x40#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 0x40#64) + 8#64 = ptr + 0x48#64 by rw [BitVec.add_assoc]; rfl] at hp40
  dsimp only [cst16NicheBytes]
  rw [hp0, hp10, hp20, hp30, hp40]
  have hv0 := spqrByteVecOwn_empty_of_hdr block ptr (by omega)
  have hv18 := spqrByteVecOwn_empty_of_hdr block (ptr + 0x18#64)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv18
  have hv30 := spqrByteVecOwn_empty_of_hdr block (ptr + 0x30#64)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by rw [BitVec.add_assoc]; rfl] at hv30
  have hauth : (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x48#64) + 8#64 = ptr + 0x50#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left
      ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UnchunkedCt1SentPBOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsToU64 (ptr + 0x20#64) .full 1#64 ∗ ptsToU64 (ptr + 0x28#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 1#64 ∗ ptsToU64 (ptr + 0x40#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail40) ∗
    ptsToU64 (ptr + 0x78#64) .full 0#64) ?_
  exact sepConj_mono hv0 (sepConj_mono hv18 (sepConj_mono hv30 (sepConj_mono_left _ hauth)))

theorem reaches_optUcEkSentCt1Recv_none_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 96)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ tail40 : List (BitVec 8), tail40.length = 40 →
      Reaches onExit pc
        ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 8 ∗
          ptsToUninit (ptr + 0x28#64) 16 ∗ ptsTo (ptr + 0x38#64) .full tail40 ∗
          ptsToUninit (ptr + 0x60#64) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  have hu := niche_prefix_to_uninit ptr tail 48 96 htail (by decide) (by decide)
  change (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 56 ∗ ptsTo (ptr + 0x38#64) .full (tail.drop 48)) at hu
  have h56 : ptsToUninit ptr 56 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 8 ∗
        ptsToUninit (ptr + 0x28#64) 16) := by
    rw [ptsToUninit_add (addr := ptr) (m := 40) (n := 16) (by decide),
        ptsToUninit_add (addr := ptr) (m := 32) (n := 8) (by decide),
        ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
    simp only [sepConj_assoc]
  have hdr48 : (tail.drop 48).length = 48 := by simp [htail]
  have ht40_len : ((tail.drop 48).take 40).length = 40 := by simp [hdr48]
  have ht8_len : ((tail.drop 48).drop 40).length = 8 := by simp [htail]
  have hsp48 := ptsTo_append (addr := ptr + 0x38#64) (dq := .full)
    (bs1 := (tail.drop 48).take 40) (bs2 := (tail.drop 48).drop 40)
    (by rw [ht40_len, ht8_len]; decide)
  rw [List.take_append_drop, ht40_len,
      show (ptr + 0x38#64) + 40#64 = ptr + 0x60#64 by rw [BitVec.add_assoc]; rfl] at hsp48
  have hu8 := ptsTo_uninit_of_full (ptr + 0x60#64) ((tail.drop 48).drop 40)
  rw [ht8_len] at hu8
  rw [h56, hsp48] at hu
  refine Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ptr + 0x60#64) .full ((tail.drop 48).drop 40) ∗ _)
    (Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (hk ((tail.drop 48).take 40) ht40_len)

theorem ucEkSentCt1RecvPBOwn_default_of_stps (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsToU64 (ptr + 0x20#64) .full 1#64 ∗
     ptsTo (ptr + 0x28#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 0x38#64) .full tail40 ∗
     ptsToU64 (ptr + 0x60#64) .full 0#64) ⊢
      UnchunkedEkSentCt1ReceivedPBOwn block ptr .full default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp10 := ptsTo_append (addr := ptr + 0x10#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hp10
  have hp28 := ptsTo_append (addr := ptr + 0x28#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 0x28#64) + 8#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hp28
  dsimp only [cst16NicheBytes]
  rw [hp0, hp10, hp28]
  have hv0 := spqrByteVecOwn_empty_of_hdr block ptr (by omega)
  have hv18 := spqrByteVecOwn_empty_of_hdr block (ptr + 0x18#64)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv18
  have hauth : (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left
      ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UnchunkedEkSentCt1ReceivedPBOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsToU64 (ptr + 0x20#64) .full 1#64 ∗ ptsToU64 (ptr + 0x28#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full tail40) ∗
    ptsToU64 (ptr + 0x60#64) .full 0#64) ?_
  exact sepConj_mono hv0 (sepConj_mono hv18 (sepConj_mono_left _ hauth))

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
