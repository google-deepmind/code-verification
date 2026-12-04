/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` Inner Loops (`PolyCodecEncFromPbLoop`)

Proves `UninitSizes`, `polys_hdr_shuffle_eq`, and the big-endian `GF16` inner loops for `points`
(`0x178..0x1b8`) and `polys` (`0x4f8..0x528`) in `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (
  readSlice writeSlice readSlice_length writeSlice_length leBytes64_word64OfBytesLE
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 u16FromBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderFromPbAtom gf16ListLeBytes_nil gf16ListLeBytes_cons gf16ListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  bytesToGF16Val bytesToGF16Val_length bytesToGF16Val_take_step
  mono_rest add_ofNat_bound bv_add_ofNat_add
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans
  pair2_split rev16_pair_be16
)

/-! ## 1. Mixed-Size Uninitialized Stack Grid & Unaligned 24-Byte Header Shuffle -/

@[expose] def UninitSizes (p : BitVec 64) : List Nat → SepProp
  | [] => emp
  | sz :: rest => ptsToUninit p sz ∗ UninitSizes (p + BitVec.ofNat 64 sz) rest

theorem uninit_to_sizes :
    ∀ (szs : List Nat) (p : BitVec 64), szs.sum < 2 ^ 64 →
      ptsToUninit p szs.sum = UninitSizes p szs
  | [], _, _ => by simp [UninitSizes, ptsToUninit_zero]
  | sz :: rest, p, h => by
    simp only [List.sum_cons] at h ⊢
    rw [ptsToUninit_add (addr := p) (m := sz) (n := rest.sum) (by omega),
      uninit_to_sizes rest _ (by omega)]; rfl

private theorem leBytes64_w64_slice {bs : List (BitVec 8)} {off : Nat} (hb : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hrl := readSlice_length hb
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (h : off + len ≤ bs.length) (hi : i < len) {hi' : i < (readSlice bs off len).length} :
    (readSlice bs off len)[i]'hi' = bs[off + i]'(by omega) := by
  simp only [readSlice, List.getElem_take, List.getElem_drop]

private theorem getElem_writeSlice {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) (hi : i < bs.length)
    {hi' : i < (writeSlice bs off patch).length} :
    (writeSlice bs off patch)[i]'hi' =
      if h1 : i < off then bs[i]
      else if h2 : i < off + patch.length then patch[i - off]'(by omega) else bs[i] := by
  dsimp only [writeSlice] at hi' ⊢
  have h1a := List.getElem_append (l₁ := bs.take off) (l₂ := patch ++ bs.drop (off + patch.length))
    (i := i) (by simp only [List.append_assoc] at hi'; exact hi')
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  have heq_app : (bs.take off ++ patch ++ bs.drop (off + patch.length))[i]'hi' =
      (bs.take off ++ (patch ++ bs.drop (off + patch.length)))[i]'(by
        simpa only [List.append_assoc] using hi') := by congr 1; exact List.append_assoc _ _ _
  rw [heq_app, h1a]; by_cases h1 : i < off
  · have h1' : i < (bs.take off).length := by omega
    simp only [h1, h1', ↓reduceDIte, List.getElem_take]
  · have h1' : ¬ i < (bs.take off).length := by omega
    simp only [h1, h1', ↓reduceDIte, List.getElem_append]; by_cases h2 : i < off + patch.length
    · have h2' : i - (bs.take off).length < patch.length := by omega
      simp only [h2, h2', ↓reduceDIte]; congr 1; omega
    · have h2' : ¬ i - (bs.take off).length < patch.length := by omega
      simp only [h2, h2', ↓reduceDIte, List.getElem_drop]; congr 1; omega

private theorem getElem_writeSlice_lt {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) (hlt : i < off)
    {hi' : i < (writeSlice bs off patch).length} :
    (writeSlice bs off patch)[i]'hi' = bs[i]'(by omega) := by
  rw [getElem_writeSlice hw (by omega)]; simp only [hlt, ↓reduceDIte]

private theorem getElem_writeSlice_mid {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) (hge : ¬ i < off) (hlt : i < off + patch.length)
    {hi' : i < (writeSlice bs off patch).length} :
    (writeSlice bs off patch)[i]'hi' = patch[i - off]'(by omega) := by
  rw [getElem_writeSlice hw (by omega)]; simp only [hge, hlt, ↓reduceDIte]

theorem polys_hdr_shuffle_eq (capW bufPtr lenW : BitVec 64)
    (scratch32 oldSlot24 : List (BitVec 8))
    (hscr : scratch32.length = 32) (hold : oldSlot24.length = 24) :
    let hdrBs := leBytes64 capW ++ leBytes64 bufPtr ++ leBytes64 lenW
    let b8 := (readSlice hdrBs 8 1)[0]'(by
      rw [readSlice_length (show 8 + 1 ≤ (leBytes64 capW ++ leBytes64 bufPtr ++ leBytes64 lenW).length
        by simp)]; decide)
    let s1 := writeSlice scratch32 0 (leBytes64 (word64OfBytesLE (readSlice hdrBs 9 8) 0))
    let s2 := writeSlice s1 7 (leBytes64 (word64OfBytesLE (readSlice hdrBs 16 8) 0))
    let s3 := writeSlice s2 16 (leBytes64 (word64OfBytesLE (readSlice s2 0 8) 0))
    let s4 := writeSlice s3 23 (leBytes64 (word64OfBytesLE (readSlice s2 7 8) 0))
    let d1 := writeSlice oldSlot24 0 (leBytes64 capW)
    let d2 := writeSlice d1 8 [b8]
    let d3 := writeSlice d2 9 (leBytes64 (word64OfBytesLE (readSlice s4 16 8) 0))
    let d4 := writeSlice d3 16 (leBytes64 (word64OfBytesLE (readSlice s4 23 8) 0))
    s4.length = 32 ∧ d4 = hdrBs := by
  intro hdrBs b8 s1 s2 s3 s4 d1 d2 d3 d4
  have hhdr : hdrBs.length = 24 := by dsimp only [hdrBs]; simp
  have hs1 : s1.length = 32 := (writeSlice_length (by rw [hscr]; simp)).trans hscr
  have hs2 : s2.length = 32 := (writeSlice_length (by rw [hs1]; simp)).trans hs1
  have hs3 : s3.length = 32 := (writeSlice_length (by rw [hs2]; simp)).trans hs2
  have hs4 : s4.length = 32 := (writeSlice_length (by rw [hs3]; simp)).trans hs3
  have hd1 : d1.length = 24 := (writeSlice_length (by rw [hold]; simp)).trans hold
  have hd2 : d2.length = 24 := (writeSlice_length (by rw [hd1]; simp)).trans hd1
  have hd3 : d3.length = 24 := (writeSlice_length (by rw [hd2]; simp)).trans hd2
  have hd4 : d4.length = 24 := (writeSlice_length (by rw [hd3]; simp)).trans hd3
  refine ⟨hs4, List.ext_getElem (hd4.trans hhdr.symm) fun i hi _ => ?_⟩
  dsimp only [d4]; simp only [leBytes64_w64_slice (bs := s4) (off := 23) (by omega)]
  by_cases hi16 : i < 16
  · rw [getElem_writeSlice_lt (by rw [readSlice_length (by omega)]; omega) hi16]
    dsimp only [d3]; simp only [leBytes64_w64_slice (bs := s4) (off := 16) (by omega)]
    by_cases hi9 : i < 9
    · rw [getElem_writeSlice_lt (by rw [readSlice_length (by omega)]; omega) hi9]
      dsimp only [d2]; by_cases hi8 : i < 8
      · rw [getElem_writeSlice_lt (by simp; omega) hi8]; dsimp only [d1]
        rw [getElem_writeSlice_mid (by simp; omega) (by omega) (by simp; omega)]
        have hhdr_elem : hdrBs[i] = (leBytes64 capW)[i]'(by simp; exact hi8) := by
          dsimp only [hdrBs]; rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; exact hi8)]
        simp only [Nat.sub_zero, hhdr_elem]
      · rw [getElem_writeSlice_mid (by simp; omega) hi8 (by simp; omega)]
        have hi_eq8 : i = 8 := by omega
        subst hi_eq8; dsimp only [b8]
        simpa using getElem_readSlice (bs := hdrBs) (off := 8) (len := 1) (i := 0) (by omega) (by decide)
    · rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) hi9
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      dsimp only [s4]; simp only [leBytes64_w64_slice (bs := s2) (off := 7) (by omega)]
      rw [getElem_writeSlice_lt (by rw [readSlice_length (by omega)]; omega) (by omega)]
      dsimp only [s3]; simp only [leBytes64_w64_slice (bs := s2) (off := 0) (by omega)]
      rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) (by omega)
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      dsimp only [s2]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 16) (by omega)]
      rw [getElem_writeSlice_lt (by rw [readSlice_length (by omega)]; omega) (by omega)]
      dsimp only [s1]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 9) (by omega)]
      rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) (by omega)
          (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
      congr 1; omega
  · rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) hi16
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    dsimp only [s4]; simp only [leBytes64_w64_slice (bs := s2) (off := 7) (by omega)]
    rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) (by omega)
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    dsimp only [s2]; simp only [leBytes64_w64_slice (bs := hdrBs) (off := 16) (by omega)]
    rw [getElem_writeSlice_mid (by rw [readSlice_length (by omega)]; omega) (by omega)
        (by rw [readSlice_length (by omega)]; omega), getElem_readSlice (by omega) (by omega)]
    congr 1; omega

/-! ## 2. Big-Endian `GF16` Deserialization Inner Loops (`0x178..0x1b8` & `0x4f8..0x528`) -/

set_option maxHeartbeats 350000 in
/-- Inner loop (`0x178..0x1b8`) decoding `pts_i` (`length = 2 * k_tot`, `cap = 2 * k_tot`) into
`[spFrame + 0x1c8 .. +0x1e0]`. Note `grow_one` at `0x1ac` is unreachable (`k < 2 * k_tot`). -/
theorem enc_pts_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (spFrame inSlot srcBuf newBuf : BitVec 64)
    (pts_i : List (BitVec 8)) (k_tot : Nat) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hlen : pts_i.length = 2 * k_tot) (hk_lt63 : 4 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (hnew_bnd : newBuf.toNat + 4 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (frameR : SepProp) (rb_cur : MachineRegs),
      k + (rem + 1) = k_tot →
      rb_cur.x8 = newBuf → rb_cur.x19 = BitVec.ofNat 64 (2 * k_tot) →
      rb_cur.x20 = inSlot → rb_cur.x23 = BitVec.ofNat 64 (2 * k) →
      rb_cur.x28 = BitVec.ofNat 64 (k + 1) → rb_cur.sp = spFrame →
      SimdCalleeSaved rb rb_cur →
      (∀ rb_done : MachineRegs,
        rb_done.x21 = rb_cur.x21 → rb_done.x24 = rb_cur.x24 → rb_done.x25 = rb_cur.x25 →
        rb_done.x26 = rb_cur.x26 → rb_done.sp = spFrame → SimdCalleeSaved rb rb_done →
        Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x1b8)
          (ctx ∗ regsOwn rb_done ∗
            ptsToU64 (inSlot + 8#64) .full srcBuf ∗
            ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
            ptsToU64 (spFrame + 0x1c8#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
            ptsToU64 (spFrame + 0x1d0#64) .full newBuf ∗
            ptsToU64 (spFrame + 0x1d8#64) .full (BitVec.ofNat 64 k_tot) ∗
            ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) ∗
            ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot) ∗
            frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x178)
        (ctx ∗ regsOwn rb_cur ∗
          ptsToU64 (inSlot + 8#64) .full srcBuf ∗
          ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i.drop (2 * k)) ∗
          ptsToU64 (spFrame + 0x1c8#64) .full (BitVec.ofNat 64 (2 * k_tot)) ∗
          ptsToU64 (spFrame + 0x1d0#64) .full newBuf ∗
          ptsToU64 (spFrame + 0x1d8#64) .full lenWord ∗
          ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * k)))) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) ((2 * k_tot - k) * 2) ∗
          frameR) postGoal := by
  intro rem; induction rem with
  | zero =>
    intro k lenWord frameR rb_cur hk_eq hx8 hx19 hx20 hx23 hx28 hsp_c hsimd hdone
    have hb0_lt : 2 * k < pts_i.length := by omega
    have hb1_lt : 2 * k + 1 < pts_i.length := by omega
    have hdrop_eq : pts_i.drop (2 * k) = pts_i[2 * k] :: pts_i[2 * k + 1] :: [] := by
      have h1 := List.drop_eq_getElem_cons hb0_lt
      have h2 := List.drop_eq_getElem_cons hb1_lt
      have h3 : pts_i.drop (2 * k + 2) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2, h3]
    have hsrc_cur_bnd : (srcBuf + BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 2 * k) (n2 := 2) (by omega)
    have huninit_split : ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) ((2 * k_tot - k) * 2) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) 2 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k_tot)) (2 * k_tot)) := by
      rw [show (2 * k_tot - k) * 2 = 2 + 2 * k_tot by omega,
        ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (2 * k)) (m := 2) (n := 2 * k_tot) (by omega),
        bv_add_ofNat_add, show 2 * k + 2 = 2 * k_tot by omega]
    have hrb_norm : rb_cur = { rb_cur with
        x8 := newBuf, x19 := BitVec.ofNat 64 (2 * k_tot), x20 := inSlot,
        x23 := BitVec.ofNat 64 (2 * k), x28 := BitVec.ofNat 64 (k + 1), sp := spFrame } := by
      cases rb_cur; simp at hx8 hx19 hx20 hx23 hx28 hsp_c
      subst hx8 hx19 hx20 hx23 hx28 hsp_c; rfl
    rw [hrb_norm, hdrop_eq, pair2_split _ _ _ [] (by simpa using hsrc_cur_bnd), huninit_split]
    clear hrb_norm
    sym_steps; sym_branch hbhs1
    · exfalso
      rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs1; omega
    · sym_steps; sym_branch hbhs2
      · exfalso
        rw [show BitVec.ofNat 64 (2 * k) + 1#64 = BitVec.ofNat 64 (2 * k + 1) by rw [← BitVec.ofNat_add],
          decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs2; omega
      · sym_steps; sym_branch hbne_cap
        · sym_steps
          simp only [rev16_pair_be16, show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * k_tot) by
            rw [← BitVec.ofNat_add]; congr 1; omega]
          sym_branch hbhs_end
          · have hmerge_dst : (ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * k)))) ∗
                ptsToU16 (newBuf + BitVec.ofNat 64 (2 * k)) .full
                  (u16FromBeBytes pts_i[2 * k] pts_i[2 * k + 1])) ⊢
                ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val pts_i)) := by
              apply Entails.of_eq; unfold ptsToU16
              have hfull : pts_i.take (2 * (k + 1)) = pts_i := List.take_of_length_le (by omega)
              conv_rhs => rw [← hfull]
              rw [bytesToGF16Val_take_step pts_i k (by omega), gf16ListLeBytes_append,
                gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
              dsimp only [GF16.new]
              have hpre_len : (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * k)))).length = 2 * k := by
                rw [gf16ListLeBytes_length,
                  bytesToGF16Val_length _ (by rw [List.length_take_of_le (by omega)]; omega),
                  List.length_take_of_le (by omega)]; omega
              rw [ptsTo_append (by simp [hpre_len]; omega), hpre_len]
            have hk1_eq : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k_tot := congrArg (BitVec.ofNat 64) hk_eq
            refine mono_rest (hdone _ rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            rw [hdrop_eq, pair2_split _ _ _ [] (by simpa using hsrc_cur_bnd), ← hk1_eq]
            sep_rw [hmerge_dst]; unfold ptsToU64; sep_perm
          · exfalso; simp at hbhs_end
        · exfalso
          rw [bne_eq_false_iff_eq, show BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k by
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel]] at hbne_cap
          have ht := congrArg BitVec.toNat hbne_cap
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at ht; omega
  | succ rem' ih =>
    intro k lenWord frameR rb_cur hk_eq hx8 hx19 hx20 hx23 hx28 hsp_c hsimd hdone
    have hb0_lt : 2 * k < pts_i.length := by omega
    have hb1_lt : 2 * k + 1 < pts_i.length := by omega
    have hdrop_eq : pts_i.drop (2 * k) =
        pts_i[2 * k] :: pts_i[2 * k + 1] :: pts_i.drop (2 * (k + 1)) := by
      have h1 := List.drop_eq_getElem_cons hb0_lt
      have h2 := List.drop_eq_getElem_cons hb1_lt
      rw [h1, h2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have hsrc_cur_bnd : (srcBuf + BitVec.ofNat 64 (2 * k)).toNat + (pts_i.drop (2 * k)).length ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 2 * k) (n2 := (pts_i.drop (2 * k)).length) (by simp [hlen]; omega)
    have huninit_split : ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) ((2 * k_tot - k) * 2) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) 2 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) ((2 * k_tot - (k + 1)) * 2)) := by
      rw [show (2 * k_tot - k) * 2 = 2 + (2 * k_tot - (k + 1)) * 2 by omega,
        ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (2 * k)) (m := 2) (by omega),
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hrb_norm : rb_cur = { rb_cur with
        x8 := newBuf, x19 := BitVec.ofNat 64 (2 * k_tot), x20 := inSlot,
        x23 := BitVec.ofNat 64 (2 * k), x28 := BitVec.ofNat 64 (k + 1), sp := spFrame } := by
      cases rb_cur; simp at hx8 hx19 hx20 hx23 hx28 hsp_c
      subst hx8 hx19 hx20 hx23 hx28 hsp_c; rfl
    rw [hrb_norm, hdrop_eq, pair2_split _ _ _ _ (by rwa [← hdrop_eq]), huninit_split]
    clear hrb_norm
    sym_steps; sym_branch hbhs1
    · exfalso
      rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs1; omega
    · sym_steps; sym_branch hbhs2
      · exfalso
        rw [show BitVec.ofNat 64 (2 * k) + 1#64 = BitVec.ofNat 64 (2 * k + 1) by rw [← BitVec.ofNat_add],
          decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs2; omega
      · sym_steps; sym_branch hbne_cap
        · sym_steps
          simp only [rev16_pair_be16,
            show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) by
              rw [← BitVec.ofNat_add, ← Nat.mul_succ],
            show BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 ((k + 1) + 1) by
              rw [← BitVec.ofNat_add]]
          sym_branch hbhs_end
          · exfalso
            rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs_end; omega
          · have hmerge_dst : (ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * k)))) ∗
                ptsToU16 (newBuf + BitVec.ofNat 64 (2 * k)) .full
                  (u16FromBeBytes pts_i[2 * k] pts_i[2 * k + 1])) ⊢
                ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * (k + 1))))) := by
              apply Entails.of_eq; unfold ptsToU16
              rw [bytesToGF16Val_take_step pts_i k (by omega), gf16ListLeBytes_append,
                gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
              dsimp only [GF16.new]
              have hpre_len : (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * k)))).length = 2 * k := by
                rw [gf16ListLeBytes_length,
                  bytesToGF16Val_length _ (by rw [List.length_take_of_le (by omega)]; omega),
                  List.length_take_of_le (by omega)]; omega
              rw [ptsTo_append (by simp [hpre_len]; omega), hpre_len]
            have hsrc_next : (srcBuf + BitVec.ofNat 64 (2 * k)) + 2#64 =
                srcBuf + BitVec.ofNat 64 (2 * (k + 1)) := by
              rw [bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
            refine mono_rest ?_ (by
              rw [hsrc_next]; sep_rw [hmerge_dst]
              unfold ptsToU64
              sep_perm : _ ⊢ ptsTo (inSlot + 8#64) .full (leBytes64 srcBuf) ∗
                ptsTo (inSlot + 16#64) .full (leBytes64 (BitVec.ofNat 64 (2 * k_tot))) ∗
                ptsTo (srcBuf + BitVec.ofNat 64 (2 * (k + 1))) .full (pts_i.drop (2 * (k + 1))) ∗
                ptsTo (spFrame + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 (2 * k_tot))) ∗
                ptsTo (spFrame + 0x1d0#64) .full (leBytes64 newBuf) ∗
                ptsTo (spFrame + 0x1d8#64) .full (leBytes64 (BitVec.ofNat 64 (k + 1))) ∗
                ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (pts_i.take (2 * (k + 1))))) ∗
                ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) ((2 * k_tot - (k + 1)) * 2) ∗
                (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i[2 * k + 1] ++ pts_i[2 * k]) ∗
                  frameR))
            refine ih (k + 1) (BitVec.ofNat 64 (k + 1))
              (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (pts_i[2 * k + 1] ++ pts_i[2 * k]) ∗ frameR)
              _ (by omega) rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq) ?_
            intro rb_done hd21 hd24 hd25 hd26 hdsp hdsimd
            refine mono_rest (hdone rb_done hd21 hd24 hd25 hd26 hdsp hdsimd) ?_
            rw [hdrop_eq, pair2_split _ _ _ _ (by rwa [← hdrop_eq]), hsrc_next]; sep_perm
        · exfalso
          rw [bne_eq_false_iff_eq, show BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k by
            rw [BitVec.ofNat_add, BitVec.add_sub_cancel]] at hbne_cap
          have ht := congrArg BitVec.toNat hbne_cap
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at ht; omega

set_option maxHeartbeats 350000 in
/-- Inner loop (`0x4f8..0x528`) decoding `polyBytes` (`length = 2 * k_tot`, `cap = k_tot`) into
`[spFrame + 0x380 .. +0x398]` (`x29 = spFrame + 0x3a0`). Note `grow_one` at `0x51c` is unreachable. -/
theorem enc_polys_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (spFrame srcBuf newBuf : BitVec 64)
    (polyBytes : List (BitVec 8)) (k_tot : Nat) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hlen : polyBytes.length = 2 * k_tot) (hk_lt63 : 2 * k_tot < 2 ^ 63)
    (hsrc_bnd : srcBuf.toNat + 2 * k_tot ≤ 2 ^ 64)
    (hnew_bnd : newBuf.toNat + 2 * k_tot ≤ 2 ^ 64) :
    ∀ (rem k : Nat) (lenWord : BitVec 64) (frameR : SepProp) (rb_cur : MachineRegs),
      k + (rem + 1) = k_tot →
      rb_cur.x0 = newBuf → rb_cur.x19 = srcBuf →
      rb_cur.x21 = BitVec.ofNat 64 (2 * k_tot) → rb_cur.x26 = BitVec.ofNat 64 (2 * k) →
      rb_cur.x27 = BitVec.ofNat 64 (k + 1) → rb_cur.x29 = spFrame + 0x3a0#64 →
      rb_cur.sp = spFrame → SimdCalleeSaved rb rb_cur →
      (∀ rb_done : MachineRegs,
        rb_done.x20 = rb_cur.x20 → rb_done.x22 = rb_cur.x22 →
        rb_done.x23 = rb_cur.x23 → rb_done.x24 = rb_cur.x24 →
        rb_done.x28 = rb_cur.x28 → rb_done.x29 = spFrame + 0x3a0#64 →
        rb_done.sp = spFrame → SimdCalleeSaved rb rb_done →
        Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x528)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (polyBytes.drop (2 * k)) ∗
            ptsToU64 (spFrame + 0x380#64) .full (BitVec.ofNat 64 k_tot) ∗
            ptsToU64 (spFrame + 0x388#64) .full newBuf ∗
            ptsToU64 (spFrame + 0x390#64) .full (BitVec.ofNat 64 k_tot) ∗
            ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) ∗
            frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x4f8)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (2 * k)) .full (polyBytes.drop (2 * k)) ∗
          ptsToU64 (spFrame + 0x380#64) .full (BitVec.ofNat 64 k_tot) ∗
          ptsToU64 (spFrame + 0x388#64) .full newBuf ∗
          ptsToU64 (spFrame + 0x390#64) .full lenWord ∗
          ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * k)))) ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) ((k_tot - k) * 2) ∗
          frameR) postGoal := by
  intro rem; induction rem with
  | zero =>
    intro k lenWord frameR rb_cur hk_eq hx0 hx19 hx21 hx26 hx27 hx29 hsp_c hsimd hdone
    have hb0_lt : 2 * k < polyBytes.length := by omega
    have hb1_lt : 2 * k + 1 < polyBytes.length := by omega
    have hdrop_eq : polyBytes.drop (2 * k) = polyBytes[2 * k] :: polyBytes[2 * k + 1] :: [] := by
      have h1 := List.drop_eq_getElem_cons hb0_lt
      have h2 := List.drop_eq_getElem_cons hb1_lt
      have h3 : polyBytes.drop (2 * k + 2) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2, h3]
    have hsrc_cur_bnd : (srcBuf + BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 2 * k) (n2 := 2) (by omega)
    have huninit_eq : (k_tot - k) * 2 = 2 := by omega
    have hrb_norm : rb_cur = { rb_cur with
        x0 := newBuf, x19 := srcBuf, x21 := BitVec.ofNat 64 (2 * k_tot),
        x26 := BitVec.ofNat 64 (2 * k), x27 := BitVec.ofNat 64 (k + 1),
        x29 := spFrame + 0x3a0#64, sp := spFrame } := by
      cases rb_cur; simp at hx0 hx19 hx21 hx26 hx27 hx29 hsp_c
      subst hx0 hx19 hx21 hx26 hx27 hx29 hsp_c; rfl
    rw [hrb_norm, hdrop_eq, pair2_split _ _ _ [] (by simpa using hsrc_cur_bnd), huninit_eq]
    clear hrb_norm
    sym_steps; sym_branch hbhs1
    · exfalso
      rw [show BitVec.ofNat 64 (2 * k) + 1#64 = BitVec.ofNat 64 (2 * k + 1) by rw [← BitVec.ofNat_add],
        decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs1; omega
    · sym_steps; sym_branch hbne_cap
      · sym_steps
        simp only [rev16_pair_be16,
          show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * k_tot) by
            rw [← BitVec.ofNat_add]; congr 1; omega]
        sym_branch hbhs_end
        · have hmerge_dst : (ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * k)))) ∗
              ptsToU16 (newBuf + BitVec.ofNat 64 (2 * k)) .full
                (u16FromBeBytes polyBytes[2 * k] polyBytes[2 * k + 1])) ⊢
              ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val polyBytes)) := by
            apply Entails.of_eq; unfold ptsToU16
            have hfull : polyBytes.take (2 * (k + 1)) = polyBytes := List.take_of_length_le (by omega)
            conv_rhs => rw [← hfull]
            rw [bytesToGF16Val_take_step polyBytes k (by omega), gf16ListLeBytes_append,
              gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
            dsimp only [GF16.new]
            have hpre_len : (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * k)))).length = 2 * k := by
              rw [gf16ListLeBytes_length,
                bytesToGF16Val_length _ (by rw [List.length_take_of_le (by omega)]; omega),
                List.length_take_of_le (by omega)]; omega
            rw [ptsTo_append (by simp [hpre_len]; omega), hpre_len]
          have hk1_eq : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k_tot := congrArg (BitVec.ofNat 64) hk_eq
          refine mono_rest (hdone _ rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
          rw [hdrop_eq, pair2_split _ _ _ [] (by simpa using hsrc_cur_bnd), ← hk1_eq]
          sep_rw [hmerge_dst]; unfold ptsToU64; sep_perm
        · exfalso; simp at hbhs_end
      · exfalso
        rw [bne_eq_false_iff_eq, show BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]] at hbne_cap
        have ht := congrArg BitVec.toNat hbne_cap
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; omega
  | succ rem' ih =>
    intro k lenWord frameR rb_cur hk_eq hx0 hx19 hx21 hx26 hx27 hx29 hsp_c hsimd hdone
    have hb0_lt : 2 * k < polyBytes.length := by omega
    have hb1_lt : 2 * k + 1 < polyBytes.length := by omega
    have hdrop_eq : polyBytes.drop (2 * k) =
        polyBytes[2 * k] :: polyBytes[2 * k + 1] :: polyBytes.drop (2 * (k + 1)) := by
      have h1 := List.drop_eq_getElem_cons hb0_lt
      have h2 := List.drop_eq_getElem_cons hb1_lt
      rw [h1, h2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have hsrc_cur_bnd : (srcBuf + BitVec.ofNat 64 (2 * k)).toNat + (polyBytes.drop (2 * k)).length ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 2 * k) (n2 := (polyBytes.drop (2 * k)).length) (by simp [hlen]; omega)
    have huninit_split : ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) ((k_tot - k) * 2) =
        (ptsToUninit (newBuf + BitVec.ofNat 64 (2 * k)) 2 ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) ((k_tot - (k + 1)) * 2)) := by
      rw [show (k_tot - k) * 2 = 2 + (k_tot - (k + 1)) * 2 by omega,
        ptsToUninit_add (addr := newBuf + BitVec.ofNat 64 (2 * k)) (m := 2) (by omega),
        bv_add_ofNat_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    have hrb_norm : rb_cur = { rb_cur with
        x0 := newBuf, x19 := srcBuf, x21 := BitVec.ofNat 64 (2 * k_tot),
        x26 := BitVec.ofNat 64 (2 * k), x27 := BitVec.ofNat 64 (k + 1),
        x29 := spFrame + 0x3a0#64, sp := spFrame } := by
      cases rb_cur; simp at hx0 hx19 hx21 hx26 hx27 hx29 hsp_c
      subst hx0 hx19 hx21 hx26 hx27 hx29 hsp_c; rfl
    rw [hrb_norm, hdrop_eq, pair2_split _ _ _ _ (by rwa [← hdrop_eq]), huninit_split]
    clear hrb_norm
    sym_steps; sym_branch hbhs1
    · exfalso
      rw [show BitVec.ofNat 64 (2 * k) + 1#64 = BitVec.ofNat 64 (2 * k + 1) by rw [← BitVec.ofNat_add],
        decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs1; omega
    · sym_steps; sym_branch hbne_cap
      · sym_steps
        simp only [rev16_pair_be16,
          show BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) by
            rw [← BitVec.ofNat_add, ← Nat.mul_succ],
          show BitVec.ofNat 64 (k + 1) + 1#64 = BitVec.ofNat 64 ((k + 1) + 1) by
            rw [← BitVec.ofNat_add]]
        sym_branch hbhs_end
        · exfalso
          rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbhs_end; omega
        · have hmerge_dst : (ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * k)))) ∗
              ptsToU16 (newBuf + BitVec.ofNat 64 (2 * k)) .full
                (u16FromBeBytes polyBytes[2 * k] polyBytes[2 * k + 1])) ⊢
              ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * (k + 1))))) := by
            apply Entails.of_eq; unfold ptsToU16
            rw [bytesToGF16Val_take_step polyBytes k (by omega), gf16ListLeBytes_append,
              gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]
            dsimp only [GF16.new]
            have hpre_len : (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * k)))).length = 2 * k := by
              rw [gf16ListLeBytes_length,
                bytesToGF16Val_length _ (by rw [List.length_take_of_le (by omega)]; omega),
                List.length_take_of_le (by omega)]; omega
            rw [ptsTo_append (by simp [hpre_len]; omega), hpre_len]
          have hsrc_next : (srcBuf + BitVec.ofNat 64 (2 * k)) + 2#64 =
              srcBuf + BitVec.ofNat 64 (2 * (k + 1)) := by
            rw [bv_add_ofNat_add, ← Nat.mul_succ]
          refine mono_rest ?_ (by
            rw [hsrc_next]; sep_rw [hmerge_dst]
            unfold ptsToU64
            sep_perm : _ ⊢ ptsTo (srcBuf + BitVec.ofNat 64 (2 * (k + 1))) .full (polyBytes.drop (2 * (k + 1))) ∗
              ptsTo (spFrame + 0x380#64) .full (leBytes64 (BitVec.ofNat 64 k_tot)) ∗
              ptsTo (spFrame + 0x388#64) .full (leBytes64 newBuf) ∗
              ptsTo (spFrame + 0x390#64) .full (leBytes64 (BitVec.ofNat 64 (k + 1))) ∗
              ptsTo newBuf .full (gf16ListLeBytes (bytesToGF16Val (polyBytes.take (2 * (k + 1))))) ∗
              ptsToUninit (newBuf + BitVec.ofNat 64 (2 * (k + 1))) ((k_tot - (k + 1)) * 2) ∗
              (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (polyBytes[2 * k + 1] ++ polyBytes[2 * k]) ∗
                frameR))
          refine ih (k + 1) (BitVec.ofNat 64 (k + 1))
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (2 * k)) .full (polyBytes[2 * k + 1] ++ polyBytes[2 * k]) ∗ frameR)
            _ (by omega) rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq) ?_
          intro rb_done hd20 hd22 hd23 hd24 hd28 hd29 hdsp hdsimd
          refine mono_rest (hdone rb_done hd20 hd22 hd23 hd24 hd28 hd29 hdsp hdsimd) ?_
          rw [hdrop_eq, pair2_split _ _ _ _ (by rwa [← hdrop_eq]), hsrc_next]; sep_perm
      · exfalso
        rw [bne_eq_false_iff_eq, show BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k by
          rw [BitVec.ofNat_add, BitVec.add_sub_cancel]] at hbne_cap
        have ht := congrArg BitVec.toNat hbne_cap
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; omega

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop
