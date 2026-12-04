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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` Inner Loops (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase`)

Shared `Gf16VecSliceOwn` definitions, `REV16` halfword serialization lemmas, and both inner `GF16`
serialization loops (`.polys` at `0xf8 .. 0x124 -> 0x158` and `.points` at `0x200 .. 0x22c -> 0x254`)
for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn Reaches
  emp_sepConj sepExists_intro pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Poly Point PolyEncoder u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SpqrByteVecOwn gf16ListLeBytes gf16ListLeBytes_length
  PolyOwn PointOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom gf16ListLeBytes_cons gf16ListLeBytes_nil
  leBytes16_rev16_eq_u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement FlatVecSliceOwn cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  mono_rest flatMap_u16ToBeBytes_length
)

/-! ## 1. Shared `PolyEncoder::into_pb` Definitions & `REV16` Helpers -/

/-- Byte lengths `2 * len` allocated by `PolyEncoder::into_pb` across the 16 `Point`s or `Poly`s. -/
@[expose] def encIntoPbReqs (enc : PolyEncoder) : List Nat :=
  match enc.s with
  | .points pts => pts.map (fun pt => pt.value.length * 2)
  | .polys polys => polys.map (fun p => p.coefficients.length * 2)

/-- Placement obligations for `PolyEncoder::into_pb` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure EncIntoPbPlacement (pl : LinkPlacement) : Prop extends SpqrDropPlacement pl where
  ven_enc_into_pb : ∀ off ∈ ([0x2c, 0x38, 0x44, 0x50, 0xd8, 0xe4, 0x1dc, 0x1e8, 0x28c] : List Nat),
    pl.veneerAt polyEncoderIntoPbAtom.id off = none := by decide

/-- Uniform 24-byte-stride slice of `Vec<GF16>` headers (`elemSize = 2, align = 2`). -/
@[expose] def Gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) : List (List GF16) → SepProp
  | [] => emp
  | xs :: rest =>
    SpqrFlatVecOwn block 2 2 basePtr .full (gf16ListLeBytes xs) ∗
    Gf16VecSliceOwn block (basePtr + 24#64) rest

theorem polySliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      Gf16VecSliceOwn block basePtr (polys.map Poly.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons p ps ih =>
    simp only [PolySliceOwn, List.map_cons, Gf16VecSliceOwn, PolyOwn, ih (basePtr + 24#64)]

theorem pointSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      Gf16VecSliceOwn block basePtr (pts.map Point.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons p ps ih =>
    simp only [PointSliceOwn, List.map_cons, Gf16VecSliceOwn, PointOwn, ih (basePtr + 24#64)]

theorem flatVecSliceOwn_eq_gf16VecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (xss : List (List GF16)) :
    FlatVecSliceOwn block 2 2 basePtr (xss.map gf16ListLeBytes) =
      Gf16VecSliceOwn block basePtr xss := by
  induction xss generalizing basePtr with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.map_cons, FlatVecSliceOwn, Gf16VecSliceOwn, ih (basePtr + 24#64)]

/-- Big-endian byte serialization of `List GF16`. -/
@[expose] def gf16SerializeBe (xs : List GF16) : List (BitVec 8) :=
  xs.flatMap (fun g => u16ToBeBytes g.value)

theorem leBytes16_rev16_w32_eq (g : GF16) :
    leBytes16 ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      u16ToBeBytes g.value := by
  have ht :
      ((((Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
        (Arm64.rev16_64 (g.value.zeroExtend 64)).truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16
    simp [BitVec.truncate_eq_setWidth, hi16, show i < 64 by omega]
  have hv : (g.value.zeroExtend 64).truncate 16 = g.value := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi16
    simp [BitVec.truncate_eq_setWidth, hi16]
  rw [ht, leBytes16_rev16_eq_u16ToBeBytes, hv]

theorem leBytes16_rev16_w32_raw_eq (g : GF16) :
    leBytes16
      ((((Arm64.rev16_64
          (((g.value.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16) =
      u16ToBeBytes g.value := by
  have hz : ((g.value.zeroExtend 64).truncate 32).zeroExtend 64 = g.value.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    by_cases hi16 : i < 16
    · simp [BitVec.truncate_eq_setWidth, hi64, hi16]
    · simp [BitVec.truncate_eq_setWidth, hi64, BitVec.getLsbD_of_ge g.value i (by omega)]
  rw [hz, leBytes16_rev16_w32_eq]

private theorem gf16_rem_not_le_one {j rem : Nat} (hlt : (j + rem + 1) * 2 < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 ((j + rem + 1) * 2) - BitVec.ofNat 64 (j * 2) ≤ 1#64) := by
  have heq : BitVec.ofNat 64 ((j + rem + 1) * 2) - BitVec.ofNat 64 (j * 2) =
      BitVec.ofNat 64 ((rem + 1) * 2) := by
    rw [show (j + rem + 1) * 2 = j * 2 + (rem + 1) * 2 by omega,
      BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j * 2)), BitVec.add_sub_cancel]
  rw [heq, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (rem + 1) * 2 < 2 ^ 64)]
  change ¬ ((rem + 1) * 2 ≤ 1)
  omega

private theorem gf16_cnt_sub1 (r : Nat) :
    BitVec.ofNat 64 (r + 2) - 1#64 = BitVec.ofNat 64 (r + 1) := by
  change BitVec.ofNat 64 ((r + 1) + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (r + 1)
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem gf16_off_add2 (base : BitVec 64) (j : Nat) :
    base + BitVec.ofNat 64 (j * 2) + 2#64 = base + BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [BitVec.add_assoc, show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem gf16_x1_next (j : Nat) :
    BitVec.ofNat 64 (j * 2) + 2#64 = BitVec.ofNat 64 ((j + 1) * 2) := by
  rw [show (j + 1) * 2 = j * 2 + 2 by omega, BitVec.ofNat_add]

private theorem gf16_total_idx (j r : Nat) : (j + 1) + r + 1 = j + (r + 1) + 1 := by omega

/-! ## 2. `.polys` Inner `GF16` Loop (`0xf8 .. 0x124 -> 0x158`) -/

set_option maxHeartbeats 300000 in
/-- Inner `GF16` `REV16` serialization loop (`0xf8 .. 0x124 -> 0x158`) of `PolyEncoder::into_pb` (`.polys`). -/
theorem enc_polys_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 2) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf →
      rb_cur.x1 = BitVec.ofNat 64 (j * 2) →
      rb_cur.x19 = selfPtr →
      rb_cur.x20 = outPtr →
      rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k →
      rb_cur.x24 = spFrame →
      rb_cur.x25 = 24#64 →
      rb_cur.x26 = 1#64 →
      rb_cur.x27 = BitVec.ofNat 64 (rest.length + 1) →
      rb_cur.x28 = srcBuf + BitVec.ofNat 64 (j * 2) →
      rb_cur.x29 = spFrame + 0x80#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
            x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k, x24 := spFrame,
            x25 := 24#64, x26 := 1#64, x27 := rb_done.x27, x28 := rb_done.x28,
            x29 := spFrame + 0x80#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x158)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x68#64) .full
              (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗
            frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0xf8)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x68#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x78#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗
          frameR)
        postGoal := by
  intro rest
  induction rest with
  | nil =>
    intro g j frameR rb_cur hlt63 _hsrc_bnd _hdst_bnd
      hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlt63 hx27 ⊢
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2),
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
        x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
        x27 := 1#64, x28 := srcBuf + BitVec.ofNat 64 (j * 2),
        x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq
    have hnot_ls := gf16_rem_not_le_one (j := j) (rem := 0) (by omega)
    have hsrc_one :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    rw [hsrc_one]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps to 0x158
      subst hgs
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [hsrc_one, gf16_x1_next j]
      simp only [gf16SerializeBe, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      try rw [leBytes16_rev16_w32_raw_eq]
      try rw [leBytes16_rev16_w32_eq]
      sep_perm
  | cons g' rest' ih =>
    intro g j frameR rb_cur hlt63 hsrc_bnd hdst_bnd
      hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hx27 ⊢
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2),
        x19 := selfPtr, x20 := outPtr, x22 := baseSlicePtr,
        x23 := BitVec.ofNat 64 k, x24 := spFrame, x25 := 24#64, x26 := 1#64,
        x27 := BitVec.ofNat 64 (rest'.length + 2),
        x28 := srcBuf + BitVec.ofNat 64 (j * 2),
        x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp_eq
    have hnot_ls := gf16_rem_not_le_one (j := j) (rem := rest'.length + 1) hlt63
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: g' :: rest')) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
            ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest'))) := by
      rw [gf16ListLeBytes_cons]
      have hl1 : (leBytes16 g.value).length = 2 := rfl
      have hl2 := gf16ListLeBytes_length (g' :: rest')
      simp only [List.length_cons] at hl2
      rw [ptsTo_append (by rw [hl1, hl2]; clear hdone ih; omega),
        hl1, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 srcBuf j]
      rfl
    have hdst_split :
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 2) * 2) =
          (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗
            ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 2) * 2 = 2 + (rest'.length + 1) * 2 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega),
        show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
    have hsub1 := gf16_cnt_sub1 rest'.length
    have hx28_next := gf16_off_add2 srcBuf j
    have hx1_next := gf16_x1_next j
    have hidx := gf16_total_idx j rest'.length
    rw [hsrc_split, hdst_split]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps
      sym_branch hbne
      · subst hcnt hgs
        have hlt_ih : ((j + 1) + rest'.length + 1) * 2 < 2 ^ 63 := by rwa [hidx]
        have hsrc_ih : srcBuf.toNat + ((j + 1) + rest'.length + 1) * 2 ≤ 2 ^ 64 := by rwa [hidx]
        have hdst_ih : innerBuf.toNat + ((j + 1) + rest'.length + 1) * 2 ≤ 2 ^ 64 := by rwa [hidx]
        apply mono_rest
        · apply (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗
              frameR))
          · exact hlt_ih
          · exact hsrc_ih
          · exact hdst_ih
          · rfl
          · exact hx1_next
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hsub1
          · exact hx28_next
          · rfl
          · rfl
          · intro rb_done hcs_done
            refine mono_rest
              (hdone rb_done (by
                cases hcs_done
                constructor <;> first | rfl | simp only [*])) ?_
            have hdst_merge :
                (ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗
                  ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full
                    (gf16SerializeBe (g' :: rest'))) =
                  ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full
                    (gf16SerializeBe (g :: g' :: rest')) := by
              unfold gf16SerializeBe
              rw [List.flatMap_cons (x := g)]
              have hl1 : (u16ToBeBytes g.value).length = 2 := rfl
              have hl2 := flatMap_u16ToBeBytes_length (g' :: rest')
              simp only [List.length_cons] at hl2
              rw [ptsTo_append (by rw [hl1, hl2]; clear hdone ih; omega),
                hl1, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
            rw [hidx, hsrc_split]
            sep_rw [Entails.of_eq hdst_merge]
            sep_perm
        · rw [hidx, hx1_next]
          try rw [leBytes16_rev16_w32_raw_eq]
          try rw [leBytes16_rev16_w32_eq]
          sep_perm
      · exfalso
        subst hcnt
        have hne0 : BitVec.ofNat 64 (rest'.length + 1) ≠ 0#64 := by
          intro h0
          have := (cap_ofNat64_eq_zero_iff (by clear hdone ih; omega : rest'.length + 1 < 2 ^ 63)).mp
            (beq_iff_eq.mpr h0)
          clear hdone ih; omega
        have hne_sub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 ≠ 0#64 := by rwa [hsub1]
        have hne1 : BitVec.ofNat 64 (rest'.length + 2) ≠ 1#64 := by
          intro heq; apply hne_sub; rw [heq]; rfl
        simp only [bne_eq_false_iff_eq] at hbne
        exact absurd hbne hne1

/-! ## 3. `.points` Inner `GF16` Loop (`0x200 .. 0x22c -> 0x254`) -/

set_option maxHeartbeats 300000 in
/-- Inner `GF16` `REV16` serialization loop (`0x200 .. 0x22c -> 0x254`) of `PolyEncoder::into_pb` (`.points`). -/
theorem enc_pts_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr outPtr baseSlicePtr srcBuf innerBuf spFrame : BitVec 64) (k : Nat)
    (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rest : List GF16) (g : GF16) (j : Nat) (frameR : SepProp) (rb_cur : MachineRegs),
      ((j + rest.length + 1) * 2) < 2 ^ 63 →
      srcBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      innerBuf.toNat + (j + rest.length + 1) * 2 ≤ 2 ^ 64 →
      rb_cur.x0 = innerBuf →
      rb_cur.x1 = BitVec.ofNat 64 (j * 2) →
      rb_cur.x19 = selfPtr →
      rb_cur.x20 = outPtr →
      rb_cur.x21 = srcBuf + BitVec.ofNat 64 (j * 2) →
      rb_cur.x22 = baseSlicePtr →
      rb_cur.x23 = BitVec.ofNat 64 k →
      rb_cur.x24 = 24#64 →
      rb_cur.x25 = 1#64 →
      rb_cur.x26 = BitVec.ofNat 64 (rest.length + 1) →
      rb_cur.x29 = spFrame + 0x80#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := selfPtr, x20 := outPtr, x21 := rb_done.x21,
            x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k,
            x24 := 24#64, x25 := 1#64, x26 := rb_done.x26, x27 := rb_done.x27,
            x29 := spFrame + 0x80#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x254)
          (ctx ∗ regsOwn rb_done ∗
            ptsTo (spFrame + 0x38#64) .full
              (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
            ptsToU64 (spFrame + 0x48#64) .full (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ∗
            ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
            ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (gf16SerializeBe (g :: rest)) ∗
            frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x200)
        (ctx ∗ regsOwn rb_cur ∗
          ptsTo (spFrame + 0x38#64) .full
            (leBytes64 (BitVec.ofNat 64 ((j + rest.length + 1) * 2)) ++ leBytes64 innerBuf) ∗
          ptsToU64 (spFrame + 0x48#64) .full (BitVec.ofNat 64 (j * 2)) ∗
          ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: rest)) ∗
          ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest.length + 1) * 2) ∗
          frameR)
        postGoal := by
  intro rest
  induction rest with
  | nil =>
    intro g j frameR rb_cur hlt63 _hsrc_bnd _hdst_bnd
      hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq hdone
    dsimp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlt63 hx26 ⊢
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2),
        x19 := selfPtr, x20 := outPtr, x21 := srcBuf + BitVec.ofNat 64 (j * 2),
        x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k, x24 := 24#64, x25 := 1#64,
        x26 := 1#64, x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq
    have hnot_ls := gf16_rem_not_le_one (j := j) (rem := 0) (by omega)
    have hsrc_one :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes [g]) =
          ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value := by
      rw [gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; rfl
    rw [hsrc_one]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps to 0x254
      subst hgs
      refine mono_rest (hdone _ (by constructor <;> rfl)) ?_
      rw [hsrc_one, gf16_x1_next j]
      simp only [gf16SerializeBe, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      try rw [leBytes16_rev16_w32_raw_eq]
      try rw [leBytes16_rev16_w32_eq]
      sep_perm
  | cons g' rest' ih =>
    intro g j frameR rb_cur hlt63 hsrc_bnd hdst_bnd
      hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq hdone
    dsimp only [List.length_cons] at hlt63 hsrc_bnd hdst_bnd hx26 ⊢
    have hrb_eq : rb_cur = { rb_cur with
        x0 := innerBuf, x1 := BitVec.ofNat 64 (j * 2),
        x19 := selfPtr, x20 := outPtr, x21 := srcBuf + BitVec.ofNat 64 (j * 2),
        x22 := baseSlicePtr, x23 := BitVec.ofNat 64 k, x24 := 24#64, x25 := 1#64,
        x26 := BitVec.ofNat 64 (rest'.length + 2),
        x29 := spFrame + 0x80#64, sp := spFrame } := by
      cases rb_cur; dsimp only at *
      subst hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx29 hsp_eq
    have hnot_ls := gf16_rem_not_le_one (j := j) (rem := rest'.length + 1) hlt63
    have hsrc_split :
        ptsTo (srcBuf + BitVec.ofNat 64 (j * 2)) .full (gf16ListLeBytes (g :: g' :: rest')) =
          (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
            ptsTo (srcBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full (gf16ListLeBytes (g' :: rest'))) := by
      rw [gf16ListLeBytes_cons]
      have hl1 : (leBytes16 g.value).length = 2 := rfl
      have hl2 := gf16ListLeBytes_length (g' :: rest')
      simp only [List.length_cons] at hl2
      rw [ptsTo_append (by rw [hl1, hl2]; clear hdone ih; omega),
        hl1, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 srcBuf j]
      rfl
    have hdst_split :
        ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) ((rest'.length + 2) * 2) =
          (ptsToUninit (innerBuf + BitVec.ofNat 64 (j * 2)) 2 ∗
            ptsToUninit (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) ((rest'.length + 1) * 2)) := by
      rw [show (rest'.length + 2) * 2 = 2 + (rest'.length + 1) * 2 by clear hdone ih; omega,
        ptsToUninit_add (by clear hdone ih; omega),
        show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
    have hsub1 := gf16_cnt_sub1 rest'.length
    have hx21_next := gf16_off_add2 srcBuf j
    have hx1_next := gf16_x1_next j
    have hidx := gf16_total_idx j rest'.length
    rw [hsrc_split, hdst_split]
    generalize hgs : srcBuf + BitVec.ofNat 64 (j * 2) = gSlot
    generalize hcnt : BitVec.ofNat 64 (rest'.length + 2) = cnt
    sym_steps
    sym_branch hls
    · exfalso; simp at hls; exact hnot_ls hls
    · sym_steps
      sym_branch hbne
      · subst hcnt hgs
        have hlt_ih : ((j + 1) + rest'.length + 1) * 2 < 2 ^ 63 := by rwa [hidx]
        have hsrc_ih : srcBuf.toNat + ((j + 1) + rest'.length + 1) * 2 ≤ 2 ^ 64 := by rwa [hidx]
        have hdst_ih : innerBuf.toNat + ((j + 1) + rest'.length + 1) * 2 ≤ 2 ^ 64 := by rwa [hidx]
        apply mono_rest
        · apply (ih g' (j + 1)
            (ptsToU16 (srcBuf + BitVec.ofNat 64 (j * 2)) .full g.value ∗
              ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗
              frameR))
          · exact hlt_ih
          · exact hsrc_ih
          · exact hdst_ih
          · rfl
          · exact hx1_next
          · rfl
          · rfl
          · exact hx21_next
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hsub1
          · rfl
          · rfl
          · intro rb_done hcs_done
            refine mono_rest
              (hdone rb_done (by
                cases hcs_done
                constructor <;> first | rfl | simp only [*])) ?_
            have hdst_merge :
                (ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full (u16ToBeBytes g.value) ∗
                  ptsTo (innerBuf + BitVec.ofNat 64 ((j + 1) * 2)) .full
                    (gf16SerializeBe (g' :: rest'))) =
                  ptsTo (innerBuf + BitVec.ofNat 64 (j * 2)) .full
                    (gf16SerializeBe (g :: g' :: rest')) := by
              unfold gf16SerializeBe
              rw [List.flatMap_cons (x := g)]
              have hl1 : (u16ToBeBytes g.value).length = 2 := rfl
              have hl2 := flatMap_u16ToBeBytes_length (g' :: rest')
              simp only [List.length_cons] at hl2
              rw [ptsTo_append (by rw [hl1, hl2]; clear hdone ih; omega),
                hl1, show BitVec.ofNat 64 2 = 2#64 from rfl, gf16_off_add2 innerBuf j]
            rw [hidx, hsrc_split]
            sep_rw [Entails.of_eq hdst_merge]
            sep_perm
        · rw [hidx, hx1_next]
          try rw [leBytes16_rev16_w32_raw_eq]
          try rw [leBytes16_rev16_w32_eq]
          sep_perm
      · exfalso
        subst hcnt
        have hne0 : BitVec.ofNat 64 (rest'.length + 1) ≠ 0#64 := by
          intro h0
          have := (cap_ofNat64_eq_zero_iff (by clear hdone ih; omega : rest'.length + 1 < 2 ^ 63)).mp
            (beq_iff_eq.mpr h0)
          clear hdone ih; omega
        have hne_sub : BitVec.ofNat 64 (rest'.length + 2) - 1#64 ≠ 0#64 := by rwa [hsub1]
        have hne1 : BitVec.ofNat 64 (rest'.length + 2) ≠ 1#64 := by
          intro heq; apply hne_sub; rw [heq]; rfl
        simp only [bne_eq_false_iff_eq] at hbne
        exact absurd hbne hne1

/-! ## 4. Shared Outer-Slot Folding Lemmas -/

theorem fold_out_byteVec_empty (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗
      ptsToU64 (slotPtr + 8#64) .full 1#64 ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block slotPtr .full [] := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte]
  refine pure_sepConj_intro_left
    ⟨hbnd, Nat.le_refl 0, by decide, by decide, by change 1 + 0 ≤ 2 ^ 64; decide⟩
    (by sep_perm)

theorem fold_out_byteVec_nonempty (block : BitVec 64 → Nat → SepProp)
    (slotPtr innerBuf : BitVec 64) (xs : List GF16)
    (hbnd : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hreq_ne0 : xs.length * 2 ≠ 0) (hlt63 : xs.length * 2 < 2 ^ 63)
    (hne_in : innerBuf ≠ 0#64) (hbnd_in : innerBuf.toNat + xs.length * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 (xs.length * 2)) ∗
      ptsToU64 (slotPtr + 8#64) .full innerBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 (xs.length * 2)) ∗
      ptsTo innerBuf .full (gf16SerializeBe xs) ∗
      block innerBuf (xs.length * 2)) ⊢
      SpqrByteVecOwn block slotPtr .full (gf16SerializeBe xs) := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ (xs.length * 2))
  refine Entails.trans ?_ (sepExists_intro _ innerBuf)
  have hfl_len := flatMap_u16ToBeBytes_length xs
  change (gf16SerializeBe xs).length = xs.length * 2 at hfl_len
  rw [hfl_len]
  simp only [hreq_ne0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  refine pure_sepConj_intro_left ⟨hbnd, Nat.le_refl _, hlt63, hne_in, hbnd_in⟩ (by sep_perm)

theorem fold_src_gf16Vec_empty (block : BitVec 64 → Nat → SepProp)
    (slotPtr srcBuf : BitVec 64) (cap_s : Nat) (xs : List GF16)
    (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64) (hn0 : xs.length = 0)
    (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * 2 < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % 2 = 0)
    (hbnd : srcBuf.toNat + cap_s * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗
      ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
      (if cap_s = 0 then emp
       else ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
         ptsToUninit (srcBuf + BitVec.ofNat 64 (0 * 2)) ((cap_s - 0) * 2) ∗
         block srcBuf (cap_s * 2))) ⊢
      SpqrFlatVecOwn block 2 2 slotPtr .full (gf16ListLeBytes xs) := by
  unfold SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap_s)
  refine Entails.trans ?_ (sepExists_intro _ srcBuf)
  rw [gf16ListLeBytes_length, hn0]
  simp only [Nat.zero_mul, Nat.zero_div, ↓reduceIte]
  refine pure_sepConj_intro_left
    ⟨hhdr, trivial, Nat.zero_le _, hcap63, hreq63, hne, hal, hbnd⟩ (by sep_perm)

theorem fold_src_gf16Vec_nonempty (block : BitVec 64 → Nat → SepProp)
    (slotPtr srcBuf : BitVec 64) (cap_s : Nat) (xs : List GF16)
    (hhdr : slotPtr.toNat + 24 ≤ 2 ^ 64) (hcap_ne : cap_s ≠ 0)
    (hle : xs.length ≤ cap_s) (hcap63 : cap_s < 2 ^ 63) (hreq63 : cap_s * 2 < 2 ^ 63)
    (hne : srcBuf ≠ 0#64) (hal : srcBuf.toNat % 2 = 0)
    (hbnd : srcBuf.toNat + cap_s * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap_s) ∗
      ptsToU64 (slotPtr + 8#64) .full srcBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
      ptsTo srcBuf .full (gf16ListLeBytes xs) ∗
      ptsToUninit (srcBuf + BitVec.ofNat 64 (xs.length * 2)) ((cap_s - xs.length) * 2) ∗
      block srcBuf (cap_s * 2)) ⊢
      SpqrFlatVecOwn block 2 2 slotPtr .full (gf16ListLeBytes xs) := by
  unfold SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap_s)
  refine Entails.trans ?_ (sepExists_intro _ srcBuf)
  have hgl_len := gf16ListLeBytes_length xs
  have hgl_div : (gf16ListLeBytes xs).length / 2 = xs.length := by rw [hgl_len]; omega
  rw [hgl_div]
  simp only [hcap_ne, ↓reduceIte]
  refine pure_sepConj_intro_left
    ⟨hhdr, hgl_len, hle, hcap63, hreq63, hne, hal, hbnd⟩ (by sep_perm)

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase
