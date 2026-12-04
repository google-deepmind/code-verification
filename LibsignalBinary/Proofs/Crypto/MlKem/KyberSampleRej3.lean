/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 `rej_sample` `n`-Chunk Inner Loops & Clamping Algebra (`KyberSampleRej3`)

Proves the `n`-chunk inner loops (`rejInner_chunks_ok`, `rejInnerDec2_chunks_ok`) over `subAtom 1000`
and `subAtom 1001`, defines outer/clamping sub-atoms (`subAtom 1002..1009`), and provides slot bundles
and `csel` counter-clamping equivalences (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (parseRej12Candidates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  parseRej12Chunk24 parseRej12Chunk24_length_le_16
  packHalfwordsLE packHalfwordsLE_replicate_zero
  rejWriteCandidates rejWriteCandidates_length
  rejChunkStepPure rejChunksFoldPure clampSampled
  RejSlotRawInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom subAtom shiftPl
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerSegAtom rejInnerDec2SegAtom RejInnerKeep bind_regs_code
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej1 (rejChunk24_seg_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2 (rejChunk24_dec2_seg_ok)

/-! ## 1. Outer `rej_sample` Wrapper & Clamping Sub-Atoms (`subAtom 1002..1009`) -/

@[expose] def rejWrapEnc1Atom : CodeAtom :=
  subAtom 1002 (slice_atom_bytes% kyberEncapsNeonAtom 0x25d0 0x334)
theorem rejWrapEnc1Atom_len : rejWrapEnc1Atom.bytes.length = 0x334 := by decide +kernel
theorem rejWrapEnc1Atom_eq :
    rejWrapEnc1Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x25d0).take 0x334 := by decide +kernel

@[expose] def rejWrapEnc2Atom : CodeAtom :=
  subAtom 1003 (slice_atom_bytes% kyberEncapsNeonAtom 0x3370 0x334)
theorem rejWrapEnc2Atom_len : rejWrapEnc2Atom.bytes.length = 0x334 := by decide +kernel
theorem rejWrapEnc2Atom_eq :
    rejWrapEnc2Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x3370).take 0x334 := by decide +kernel

@[expose] def rejWrapDec1Atom : CodeAtom :=
  subAtom 1004 (slice_atom_bytes% kyberDecapsNeonAtom 0x5f40 0x334)
theorem rejWrapDec1Atom_len : rejWrapDec1Atom.bytes.length = 0x334 := by decide +kernel
theorem rejWrapDec1Atom_eq :
    rejWrapDec1Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x5f40).take 0x334 := by decide +kernel

@[expose] def rejWrapDec2Atom : CodeAtom :=
  subAtom 1005 (slice_atom_bytes% kyberDecapsNeonAtom 0x6ce0 0x334)
theorem rejWrapDec2Atom_len : rejWrapDec2Atom.bytes.length = 0x334 := by decide +kernel
theorem rejWrapDec2Atom_eq :
    rejWrapDec2Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x6ce0).take 0x334 := by decide +kernel

@[expose] def rejClampEnc1Atom : CodeAtom :=
  subAtom 1006 (slice_atom_bytes% kyberEncapsNeonAtom 0x2904 0xb8)
theorem rejClampEnc1Atom_len : rejClampEnc1Atom.bytes.length = 0xb8 := by decide +kernel
theorem rejClampEnc1Atom_norel : rejClampEnc1Atom.relocs = [] := rfl
theorem rejClampEnc1Atom_align : Nat.max rejClampEnc1Atom.align 4 % 4 = 0 := rfl
theorem rejClampEnc1Atom_eq :
    rejClampEnc1Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x2904).take 0xb8 := by decide +kernel

@[expose] def rejClampEnc2Atom : CodeAtom :=
  subAtom 1007 (slice_atom_bytes% kyberEncapsNeonAtom 0x36a4 0xdc)
theorem rejClampEnc2Atom_len : rejClampEnc2Atom.bytes.length = 0xdc := by decide +kernel
theorem rejClampEnc2Atom_norel : rejClampEnc2Atom.relocs = [] := rfl
theorem rejClampEnc2Atom_align : Nat.max rejClampEnc2Atom.align 4 % 4 = 0 := rfl
theorem rejClampEnc2Atom_eq :
    rejClampEnc2Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x36a4).take 0xdc := by decide +kernel

@[expose] def rejClampDec1Atom : CodeAtom :=
  subAtom 1008 (slice_atom_bytes% kyberDecapsNeonAtom 0x6274 0xb8)
theorem rejClampDec1Atom_len : rejClampDec1Atom.bytes.length = 0xb8 := by decide +kernel
theorem rejClampDec1Atom_norel : rejClampDec1Atom.relocs = [] := rfl
theorem rejClampDec1Atom_align : Nat.max rejClampDec1Atom.align 4 % 4 = 0 := rfl
theorem rejClampDec1Atom_eq :
    rejClampDec1Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x6274).take 0xb8 := by decide +kernel

@[expose] def rejClampDec2Atom : CodeAtom :=
  subAtom 1009 (slice_atom_bytes% kyberDecapsNeonAtom 0x7014 0xdc)
theorem rejClampDec2Atom_len : rejClampDec2Atom.bytes.length = 0xdc := by decide +kernel
theorem rejClampDec2Atom_norel : rejClampDec2Atom.relocs = [] := rfl
theorem rejClampDec2Atom_align : Nat.max rejClampDec2Atom.align 4 % 4 = 0 := rfl
theorem rejClampDec2Atom_eq :
    rejClampDec2Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x7014).take 0xdc := by decide +kernel

theorem reaches_subslice_code {onExit : ProcessOutcome → Prop}
    {parentAtom sub : CodeAtom} {pl : LinkPlacement} {start : Nat}
    (hsub : CodeAtomLoaded parentAtom pl ⊢
      CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    {pc : BitVec 64} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        (Rest ∗ CodeAtomLoaded parentAtom pl)) post) :
    Reaches onExit pc (CodeAtomLoaded parentAtom pl ∗ Rest) post := by
  refine Carbon.Reaches.mono_pre ?_ hstep
  rw [Carbon.pers_dup (CodeAtomLoaded parentAtom pl)]
  exact (Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _ hsub)).trans (by sep_perm)

/-! ## 2. Pure `n`-Chunk Fold, Slot Bundles, & Clamping Arithmetic -/

@[expose] def rejChunksTailPure (buf : List (BitVec 8)) (done m sampled : Nat)
    (hws : List (BitVec 16)) : Nat × List (BitVec 16) :=
  match m with
  | 0 => (sampled, hws)
  | m' + 1 =>
    let res := rejChunkStepPure sampled hws ((buf.drop (24 * done)).take 24)
    rejChunksTailPure buf (done + 1) m' res.1 res.2

private theorem rejChunksTailPure_succ (buf : List (BitVec 8)) (done m sampled : Nat)
    (hws : List (BitVec 16)) :
    rejChunksTailPure buf done (m + 1) sampled hws =
      let res := rejChunkStepPure sampled hws ((buf.drop (24 * done)).take 24)
      rejChunksTailPure buf (done + 1) m res.1 res.2 := rfl

private theorem rejChunksTailPure_append (buf : List (BitVec 8)) (done m sampled : Nat)
    (hws : List (BitVec 16)) :
    rejChunksTailPure buf done (m + 1) sampled hws =
      let res := rejChunksTailPure buf done m sampled hws
      rejChunkStepPure res.1 res.2 ((buf.drop (24 * (done + m))).take 24) := by
  induction m generalizing done sampled hws with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [rejChunksTailPure_succ]
    dsimp only
    rw [ih (done + 1), show done + 1 + k = done + (k + 1) by omega]
    rfl

theorem rejChunksTailPure_eq_fold (buf : List (BitVec 8)) (n sampled : Nat)
    (hws : List (BitVec 16)) :
    rejChunksTailPure buf 0 n sampled hws = rejChunksFoldPure buf n sampled hws := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rejChunksTailPure_append, Nat.zero_add, ih]
    unfold rejChunksFoldPure
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rejSlotRawInv_sampled_le_271 {cands : List Nat} {sampled : Nat} {hws : List (BitVec 16)}
    (h : RejSlotRawInv cands sampled hws) : sampled ≤ 271 := by
  rcases h.2.1 with ⟨hlt, _⟩ | ⟨_, hle, _⟩ <;> omega

theorem bv64_uge256 {s : Nat} (hs : s ≤ 271) (h : 0x100#64 ≤ BitVec.ofNat 64 s) : 256 ≤ s := by
  rw [BitVec.le_def] at h; change 256 ≤ (BitVec.ofNat 64 s).toNat at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h

theorem bv64_ult256 {s : Nat} (hs : s ≤ 271) (h : ¬ (0x100#64 ≤ BitVec.ofNat 64 s)) : s < 256 := by
  rw [BitVec.le_def] at h; change ¬ (256 ≤ (BitVec.ofNat 64 s).toNat) at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

theorem bv64_csel_clamp {s : Nat} (hs : s ≤ 271) :
    (if 0xff#64 < BitVec.ofNat 64 s then 256#64 else BitVec.ofNat 64 s) =
      BitVec.ofNat 64 (clampSampled s) := by
  unfold clampSampled
  have hiff : (0xff#64 < BitVec.ofNat 64 s) ↔ (255 < s) := by
    rw [BitVec.lt_def]; change 255 < (BitVec.ofNat 64 s).toNat ↔ 255 < s
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s
  · have hc : 0xff#64 < BitVec.ofNat 64 s := hiff.mpr h
    simp only [hc, h, ↓reduceIte]
  · have hnc : ¬ (0xff#64 < BitVec.ofNat 64 s) := fun hc => h (hiff.mp hc)
    simp only [hnc, h, ↓reduceIte]

theorem bv64_csel_clamp_decide {s : Nat} (hs : s ≤ 271) :
    (if decide (0xff#64 < BitVec.ofNat 64 s) = true then 256#64 else BitVec.ofNat 64 s) =
      BitVec.ofNat 64 (clampSampled s) := by
  simp only [decide_eq_true_eq]; exact bv64_csel_clamp hs

theorem bv64_lt256_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (BitVec.ofNat 64 s < 0x100#64) ↔ clampSampled s < 256 := by
  unfold clampSampled
  rw [BitVec.lt_def]; change (BitVec.ofNat 64 s).toNat < 256 ↔ (if 255 < s then 256 else s) < 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_lt256_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (BitVec.ofNat 64 s < 0x100#64) ↔ clampSampled s = 256 := by
  rw [bv64_lt256_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_hi255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (0xff#64 < BitVec.ofNat 64 s) ↔ clampSampled s = 256 := by
  unfold clampSampled
  rw [BitVec.lt_def]; change 255 < (BitVec.ofNat 64 s).toNat ↔ (if 255 < s then 256 else s) = 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_hi255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (0xff#64 < BitVec.ofNat 64 s) ↔ clampSampled s < 256 := by
  rw [bv64_hi255_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_le255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (BitVec.ofNat 64 s ≤ 0xff#64) ↔ clampSampled s < 256 := by
  unfold clampSampled
  rw [BitVec.le_def]; change (BitVec.ofNat 64 s).toNat ≤ 255 ↔ (if 255 < s then 256 else s) < 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_le255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (BitVec.ofNat 64 s ≤ 0xff#64) ↔ clampSampled s = 256 := by
  rw [bv64_le255_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

@[expose] def cnts4 (cntPtr : BitVec 64) (s0 s1 s2 s3 : Nat) : SepProp :=
  ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 s0)) ∗
  ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
  ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
  ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3))

@[expose] def slots4 (slotBase : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) : SepProp :=
  ptsTo slotBase .full (packHalfwordsLE h0) ∗
  ptsTo (slotBase + 544#64) .full (packHalfwordsLE h1) ∗
  ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
  ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3)

@[expose] def sqz4 (sqzBase : BitVec 64) (stride : Nat) (dq : Dfrac)
    (b0 b1 b2 b3 : List (BitVec 8)) : SepProp :=
  ptsTo sqzBase dq b0 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 stride) dq b1 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 (2 * stride)) dq b2 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 (3 * stride)) dq b3

theorem cnts4_zero_of_q0 {cntPtr : BitVec 64} (hbnd : cntPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo (cntPtr + 16#64) .full (leBytes128 0#128) ∗
     ptsTo cntPtr .full (leBytes128 0#128)) = cnts4 cntPtr 0 0 0 0 := by
  have heq : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide +kernel
  have hl8 : (leBytes64 0#64).length = 8 := rfl
  have hb16 : (cntPtr + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have had24 : (cntPtr + 16#64) + 8#64 = cntPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [heq, ptsTo_append (by rw [hl8]; omega), ptsTo_append (by rw [hl8]; omega), hl8, had24]
  unfold cnts4; sep_perm

theorem slots4_zero_of_zeros2176 {slotBase : BitVec 64} (hbnd : slotBase.toNat + 2176 ≤ 2 ^ 64) :
    ptsTo slotBase .full (List.replicate 2176 0#8) =
      slots4 slotBase (List.replicate 272 0#16) (List.replicate 272 0#16)
        (List.replicate 272 0#16) (List.replicate 272 0#16) := by
  have hz544 : packHalfwordsLE (List.replicate 272 0#16) = List.replicate 544 0#8 :=
    packHalfwordsLE_replicate_zero 272
  have hrep : List.replicate 2176 0#8 =
      List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++
        (List.replicate 544 0#8 ++ List.replicate 544 0#8)) := by
    simp only [← List.replicate_add]
  have hl : (List.replicate 544 0#8).length = 544 := List.length_replicate
  have hb1 : (slotBase + 544#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hb2 : ((slotBase + 544#64) + 544#64).toNat + 1088 ≤ 2 ^ 64 := by
    rw [BitVec.add_assoc, show (544#64 : BitVec 64) + 544#64 = 1088#64 from rfl,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hrep, ptsTo_append (by rw [List.length_append, List.length_append, hl]; omega), hl,
      ptsTo_append (by rw [List.length_append, hl]; omega), hl,
      ptsTo_append (by rw [hl]; omega), hl, ← hz544]
  have ha2 : (slotBase + 544#64) + 544#64 = slotBase + 1088#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : (slotBase + 1088#64) + 544#64 = slotBase + 1632#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2, ha3]; unfold slots4; sep_perm

/-! ## 3. `n`-Chunk Inner Loop Steppers (`subAtom 1000` & `subAtom 1001`) -/

theorem simd_eta (v : Carbon.SimdRegs) :
    ({ v0 := v.v0, v1 := v.v1, v2 := v.v2, v3 := v.v3, v4 := v.v4, v5 := v.v5, v6 := v.v6, v7 := v.v7,
       v8 := v.v8, v9 := v.v9, v10 := v.v10, v11 := v.v11, v12 := v.v12, v13 := v.v13, v14 := v.v14, v15 := v.v15,
       v16 := v.v16, v17 := v.v17, v18 := v.v18, v19 := v.v19, v20 := v.v20, v21 := v.v21, v22 := v.v22, v23 := v.v23,
       v24 := v.v24, v25 := v.v25, v26 := v.v26, v27 := v.v27, v28 := v.v28, v29 := v.v29, v30 := v.v30, v31 := v.v31 } : Carbon.SimdRegs) = v := by
  cases v; rfl

@[expose] def RejFoldKeep (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x12 = rb.x12 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr ∧ rb'.simd = rb.simd

theorem rejFoldKeep_trans {a b c : MachineRegs} (h1 : RejFoldKeep a b) (h2 : RejFoldKeep b c) :
    RejFoldKeep a c := by
  rcases h1 with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e12,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩
  rcases h2 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f12,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, fsp, ffpsr, fsimd⟩
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6,
    f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f12.trans e12,
    f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23,
    f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28,
    f29.trans e29, f30.trans e30, fsp.trans esp, ffpsr.trans efpsr, fsimd.trans esimd⟩

theorem rejFoldKeep_of_inner {a b : MachineRegs} (h : RejInnerKeep a b) : RejFoldKeep a b := by
  rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _, e12, _, _,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e12,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩

macro "prove_fold_keep" : tactic => `(tactic|
  (unfold RejFoldKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first | rfl | (symm; assumption) | exact simd_eta _))

private theorem bv64_add_comm_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (b + a) := by
  rw [BitVec.add_comm, ← BitVec.ofNat_add]

private theorem buf_cursor_adv24 (bufPtr : BitVec 64) (done : Nat) :
    bufPtr + BitVec.ofNat 64 (24 * done + 11 + 24) =
      (bufPtr + BitVec.ofNat 64 (24 * (done + 1))) + 11#64 := by
  rw [show 24 * done + 11 + 24 = 24 * (done + 1) + 11 by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem bv64_succ2_ne_1 {m' : Nat} (hm : m' + 2 ≤ 21) (h : BitVec.ofNat 64 (m' + 2) = 1#64) :
    False := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  change m' + 2 = 1 at ht; omega

private theorem bv64_succ2_sub1 (m' : Nat) :
    BitVec.ofNat 64 (m' + 2) - 1#64 = BitVec.ofNat 64 (m' + 1) := by
  have h : BitVec.ofNat 64 (m' + 2) = BitVec.ofNat 64 (m' + 1) + 1#64 := by
    rw [← BitVec.ofNat_add]
  rw [h, BitVec.add_sub_cancel]
private theorem rejInner_chunks_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    (hbuf64 : buf.length ≤ 2 ^ 64) (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64) :
    ∀ (m done sampled : Nat) (hws : List (BitVec 16)),
      24 * (done + (m + 1)) ≤ buf.length →
      m + 1 ≤ 21 →
      sampled ≤ 271 →
      hws.length = 272 →
      ∀ {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.x11 = BitVec.ofNat 64 sampled →
        rb.x12 = slotPtr →
        rb.x13 = (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64 →
        rb.x14 = BitVec.ofNat 64 (m + 1) →
        (∀ rb' : MachineRegs, RejFoldKeep rb rb' →
          let res := rejChunksTailPure buf done (m + 1) sampled hws
          rb'.x11 = BitVec.ofNat 64 res.1 →
          Reaches onExit (pl.atomAddr rejInnerSegAtom.id - 44#64)
            (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
              ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) →
        Reaches onExit (pl.atomAddr rejInnerSegAtom.id + 0x10#64)
          (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
            ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  intro m
  induction m with
  | zero =>
    intro done sampled hws hbuf _ hsamp hhws rb R post hx11 hx12 hx13 hx14 hcont
    have hrb : rb = { rb with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := 1#64 } := by
      cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
    rw [hrb]; clear hrb
    sym_step; sym_branch hhs
    · simp only [decide_eq_true_eq] at hhs
      have hge : 256 ≤ sampled := bv64_uge256 hsamp hhs
      have hns : ¬ (sampled < 256) := by omega
      simp only [rejChunksTailPure, rejChunkStepPure, hns, ↓reduceIte] at hcont
      sym_step; sym_step; sym_branch hbeq
      refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
        (hcont rb' (by rw [hrb']; prove_fold_keep) (by rw [hrb']))
      sep_perm
    · simp only [decide_eq_false_iff_not] at hhs
      have hlt : sampled < 256 := bv64_ult256 hsamp hhs
      simp only [rejChunksTailPure, rejChunkStepPure, hlt, ↓reduceIte] at hcont
      have hsp := Carbon.ptsTo_split_slice (base := bufPtr) (dq := dq) (fullBs := buf)
        (off := 24 * done) (width := 24) (by omega) hbuf64
      have hc24 : (Carbon.Pure.readSlice buf (24 * done) 24).length = 24 :=
        Carbon.Pure.readSlice_length (by omega)
      rw [hsp]
      refine bind_regs_code fun rb0 hrb0 => ?_
      have hstep := rejChunk24_seg_ok (onExit := onExit) (pl := pl) (bufPtr := bufPtr + BitVec.ofNat 64 (24 * done))
        (slotPtr := slotPtr) (dq := dq) (pos := sampled) (hws := hws)
        hc24 hhws hlt hslot
        (R := ptsTo bufPtr dq (buf.take (24 * done)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)
        (post := post)
        (rb := rb0) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
        (fun rb1 hk1 hx16_1 => by
          have hk1' : RejInnerKeep rb0 rb1 := hk1
          rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, h11_1, h12_1, h13_1, h14_1,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hrb0] at h11_1 h12_1 h13_1 h14_1; dsimp only at h11_1 h12_1 h13_1 h14_1
          have hrb1 : rb1 = { rb1 with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := 1#64, x16 := BitVec.ofNat 64 (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)).length } := by
            cases rb1; dsimp only at *; subst h11_1 h12_1 h13_1 h14_1 hx16_1; rfl
          have hrecomb :
              (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb1 ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (24 * done)) dq (Carbon.Pure.readSlice buf (24 * done) 24) ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)))) ∗
                (ptsTo bufPtr dq (buf.take (24 * done)) ∗
                 ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)) =
              (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb1 ∗ ptsTo bufPtr dq buf ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((buf.drop (24 * done)).take 24)))) ∗ R) := by
            rw [hsp]; dsimp only [Carbon.Pure.readSlice]; sep_perm
          rw [hrecomb, hrb1]; clear hrb1 hrecomb
          sym_step; sym_step; sym_step; sym_branch hbeq
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcont rb'
              (rejFoldKeep_trans (by rw [hrb0]; prove_fold_keep)
                (rejFoldKeep_trans (rejFoldKeep_of_inner hk1') (by rw [hrb']; prove_fold_keep)))
              (by rw [hrb']; exact bv64_add_comm_ofNat _ _))
          sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm
  | succ m' ih =>
    intro done sampled hws hbuf hm21 hsamp hhws rb R post hx11 hx12 hx13 hx14 hcont
    have hrb : rb = { rb with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := BitVec.ofNat 64 (m' + 2) } := by
      cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
    rw [hrb]; clear hrb
    rw [rejChunksTailPure_succ] at hcont
    sym_step; sym_branch hhs
    · simp only [decide_eq_true_eq] at hhs
      have hge : 256 ≤ sampled := bv64_uge256 hsamp hhs
      have hns : ¬ (sampled < 256) := by omega
      simp only [rejChunkStepPure, hns, ↓reduceIte] at hcont
      sym_step; sym_step; sym_branch hbeq
      · exfalso; exact bv64_succ2_ne_1 hm21 (beq_iff_eq.mp hbeq)
      · refine bind_regs_code fun rbN hrbN => ?_
        have hstep := ih (done + 1) sampled hws (by omega) (by omega) hsamp hhws
          (rb := rbN) (R := R) (post := post)
          (by rw [hrbN]) (by rw [hrbN])
          (by rw [hrbN]; exact buf_cursor_adv24 bufPtr done)
          (by rw [hrbN]; exact bv64_succ2_sub1 m')
          (fun rb' hk' hx11' => hcont rb'
            (rejFoldKeep_trans (by rw [hrbN]; prove_fold_keep) hk') hx11')
        refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm
    · simp only [decide_eq_false_iff_not] at hhs
      have hlt : sampled < 256 := bv64_ult256 hsamp hhs
      simp only [rejChunkStepPure, hlt, ↓reduceIte] at hcont
      have hsp := Carbon.ptsTo_split_slice (base := bufPtr) (dq := dq) (fullBs := buf)
        (off := 24 * done) (width := 24) (by omega) hbuf64
      have hc24 : (Carbon.Pure.readSlice buf (24 * done) 24).length = 24 :=
        Carbon.Pure.readSlice_length (by omega)
      rw [hsp]
      refine bind_regs_code fun rb0 hrb0 => ?_
      have hstep := rejChunk24_seg_ok (onExit := onExit) (pl := pl) (bufPtr := bufPtr + BitVec.ofNat 64 (24 * done))
        (slotPtr := slotPtr) (dq := dq) (pos := sampled) (hws := hws)
        hc24 hhws hlt hslot
        (R := ptsTo bufPtr dq (buf.take (24 * done)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)
        (post := post)
        (rb := rb0) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
        (fun rb1 hk1 hx16_1 => by
          have hk1' : RejInnerKeep rb0 rb1 := hk1
          rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, h11_1, h12_1, h13_1, h14_1,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hrb0] at h11_1 h12_1 h13_1 h14_1; dsimp only at h11_1 h12_1 h13_1 h14_1
          let cs := parseRej12Chunk24 ((buf.drop (24 * done)).take 24)
          have hcs_le : cs.length ≤ 16 := parseRej12Chunk24_length_le_16 _
          have hrb1 : rb1 = { rb1 with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := BitVec.ofNat 64 (m' + 2), x16 := BitVec.ofNat 64 cs.length } := by
            cases rb1; dsimp only [Carbon.Pure.readSlice, cs] at *; subst h11_1 h12_1 h13_1 h14_1 hx16_1; rfl
          have hrecomb :
              (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb1 ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (24 * done)) dq (Carbon.Pure.readSlice buf (24 * done) 24) ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)))) ∗
                (ptsTo bufPtr dq (buf.take (24 * done)) ∗
                 ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)) =
              (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb1 ∗ ptsTo bufPtr dq buf ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs)) ∗ R) := by
            rw [hsp]; dsimp only [Carbon.Pure.readSlice, cs]; sep_perm
          rw [hrecomb, hrb1]; clear hrb1 hrecomb
          sym_step; sym_step; sym_step; sym_branch hbeq
          · exfalso; exact bv64_succ2_ne_1 hm21 (beq_iff_eq.mp hbeq)
          · refine bind_regs_code fun rbN hrbN => ?_
            have hstep2 := ih (done + 1) (sampled + cs.length) (rejWriteCandidates hws sampled cs)
              (by omega) (by omega) (by omega) (by rw [rejWriteCandidates_length, hhws])
              (rb := rbN) (R := R) (post := post)
              (by rw [hrbN]; exact bv64_add_comm_ofNat _ _)
              (by rw [hrbN])
              (by rw [hrbN]; exact buf_cursor_adv24 bufPtr done)
              (by rw [hrbN]; exact bv64_succ2_sub1 m')
              (fun rb' hk' hx11' => hcont rb'
                (rejFoldKeep_trans (by rw [hrb0]; prove_fold_keep)
                  (rejFoldKeep_trans (rejFoldKeep_of_inner hk1')
                    (rejFoldKeep_trans (by rw [hrbN]; prove_fold_keep) hk'))) hx11')
            refine Carbon.Reaches.mono_pre ?_ hstep2; sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm

theorem rejInner_chunks_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {cands : List Nat} {sampled n : Nat} {hws : List (BitVec 16)}
    (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hbuf : 24 * n ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    (hinv : RejSlotRawInv cands sampled hws)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 sampled) (hx12 : rb.x12 = slotPtr)
    (hx13 : rb.x13 = bufPtr + 11#64) (hx14 : rb.x14 = BitVec.ofNat 64 n)
    (hcont : ∀ rb' : MachineRegs, RejFoldKeep rb rb' →
      let res := rejChunksFoldPure buf n sampled hws
      RejSlotRawInv (cands ++ parseRej12Candidates (buf.take (24 * n))) res.1 res.2 →
      rb'.x11 = BitVec.ofNat 64 res.1 →
      Reaches onExit (pl.atomAddr rejInnerSegAtom.id - 44#64)
        (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerSegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : (bufPtr + BitVec.ofNat 64 (24 * 0)) + 11#64 = bufPtr + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact rejInner_chunks_aux hbuf64 hslot m 0 sampled hws
    (by omega) hn21 (rejSlotRawInv_sampled_le_271 hinv) hinv.1
    hx11 hx12 (hx13.trans h0.symm) hx14
    (fun rb' hk' hx11' => by
      rw [rejChunksTailPure_eq_fold] at hx11' ⊢
      exact hcont rb' hk' (hinv.step_chunks buf (m + 1) hbuf) hx11')

private theorem rejInnerDec2_chunks_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    (hbuf64 : buf.length ≤ 2 ^ 64) (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64) :
    ∀ (m done sampled : Nat) (hws : List (BitVec 16)),
      24 * (done + (m + 1)) ≤ buf.length →
      m + 1 ≤ 21 →
      sampled ≤ 271 →
      hws.length = 272 →
      ∀ {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.x11 = BitVec.ofNat 64 sampled →
        rb.x12 = slotPtr →
        rb.x13 = (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64 →
        rb.x14 = BitVec.ofNat 64 (m + 1) →
        (∀ rb' : MachineRegs, RejFoldKeep rb rb' →
          let res := rejChunksTailPure buf done (m + 1) sampled hws
          rb'.x11 = BitVec.ofNat 64 res.1 →
          Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id - 44#64)
            (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
              ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) →
        Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
          (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
            ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  intro m
  induction m with
  | zero =>
    intro done sampled hws hbuf _ hsamp hhws rb R post hx11 hx12 hx13 hx14 hcont
    have hrb : rb = { rb with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := 1#64 } := by
      cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
    rw [hrb]; clear hrb
    sym_step; sym_branch hhs
    · simp only [decide_eq_true_eq] at hhs
      have hge : 256 ≤ sampled := bv64_uge256 hsamp hhs
      have hns : ¬ (sampled < 256) := by omega
      simp only [rejChunksTailPure, rejChunkStepPure, hns, ↓reduceIte] at hcont
      sym_step; sym_step; sym_branch hbeq
      refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
        (hcont rb' (by rw [hrb']; prove_fold_keep) (by rw [hrb']))
      sep_perm
    · simp only [decide_eq_false_iff_not] at hhs
      have hlt : sampled < 256 := bv64_ult256 hsamp hhs
      simp only [rejChunksTailPure, rejChunkStepPure, hlt, ↓reduceIte] at hcont
      have hsp := Carbon.ptsTo_split_slice (base := bufPtr) (dq := dq) (fullBs := buf)
        (off := 24 * done) (width := 24) (by omega) hbuf64
      have hc24 : (Carbon.Pure.readSlice buf (24 * done) 24).length = 24 :=
        Carbon.Pure.readSlice_length (by omega)
      rw [hsp]
      refine bind_regs_code fun rb0 hrb0 => ?_
      have hstep := rejChunk24_dec2_seg_ok (onExit := onExit) (pl := pl) (bufPtr := bufPtr + BitVec.ofNat 64 (24 * done))
        (slotPtr := slotPtr) (dq := dq) (pos := sampled) (hws := hws)
        hc24 hhws hlt hslot
        (R := ptsTo bufPtr dq (buf.take (24 * done)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)
        (post := post)
        (rb := rb0) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
        (fun rb1 hk1 hx16_1 => by
          have hk1' : RejInnerKeep rb0 rb1 := hk1
          rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, h11_1, h12_1, h13_1, h14_1,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hrb0] at h11_1 h12_1 h13_1 h14_1; dsimp only at h11_1 h12_1 h13_1 h14_1
          have hrb1 : rb1 = { rb1 with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := 1#64, x16 := BitVec.ofNat 64 (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)).length } := by
            cases rb1; dsimp only at *; subst h11_1 h12_1 h13_1 h14_1 hx16_1; rfl
          have hrecomb :
              (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb1 ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (24 * done)) dq (Carbon.Pure.readSlice buf (24 * done) 24) ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)))) ∗
                (ptsTo bufPtr dq (buf.take (24 * done)) ∗
                 ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)) =
              (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb1 ∗ ptsTo bufPtr dq buf ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((buf.drop (24 * done)).take 24)))) ∗ R) := by
            rw [hsp]; dsimp only [Carbon.Pure.readSlice]; sep_perm
          rw [hrecomb, hrb1]; clear hrb1 hrecomb
          sym_step; sym_step; sym_step; sym_branch hbeq
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcont rb'
              (rejFoldKeep_trans (by rw [hrb0]; prove_fold_keep)
                (rejFoldKeep_trans (rejFoldKeep_of_inner hk1') (by rw [hrb']; prove_fold_keep)))
              (by rw [hrb']; exact bv64_add_comm_ofNat _ _))
          sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm
  | succ m' ih =>
    intro done sampled hws hbuf hm21 hsamp hhws rb R post hx11 hx12 hx13 hx14 hcont
    have hrb : rb = { rb with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := BitVec.ofNat 64 (m' + 2) } := by
      cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
    rw [hrb]; clear hrb
    rw [rejChunksTailPure_succ] at hcont
    sym_step; sym_branch hhs
    · simp only [decide_eq_true_eq] at hhs
      have hge : 256 ≤ sampled := bv64_uge256 hsamp hhs
      have hns : ¬ (sampled < 256) := by omega
      simp only [rejChunkStepPure, hns, ↓reduceIte] at hcont
      sym_step; sym_step; sym_branch hbeq
      · exfalso; exact bv64_succ2_ne_1 hm21 (beq_iff_eq.mp hbeq)
      · refine bind_regs_code fun rbN hrbN => ?_
        have hstep := ih (done + 1) sampled hws (by omega) (by omega) hsamp hhws
          (rb := rbN) (R := R) (post := post)
          (by rw [hrbN]) (by rw [hrbN])
          (by rw [hrbN]; exact buf_cursor_adv24 bufPtr done)
          (by rw [hrbN]; exact bv64_succ2_sub1 m')
          (fun rb' hk' hx11' => hcont rb'
            (rejFoldKeep_trans (by rw [hrbN]; prove_fold_keep) hk') hx11')
        refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm
    · simp only [decide_eq_false_iff_not] at hhs
      have hlt : sampled < 256 := bv64_ult256 hsamp hhs
      simp only [rejChunkStepPure, hlt, ↓reduceIte] at hcont
      have hsp := Carbon.ptsTo_split_slice (base := bufPtr) (dq := dq) (fullBs := buf)
        (off := 24 * done) (width := 24) (by omega) hbuf64
      have hc24 : (Carbon.Pure.readSlice buf (24 * done) 24).length = 24 :=
        Carbon.Pure.readSlice_length (by omega)
      rw [hsp]
      refine bind_regs_code fun rb0 hrb0 => ?_
      have hstep := rejChunk24_dec2_seg_ok (onExit := onExit) (pl := pl) (bufPtr := bufPtr + BitVec.ofNat 64 (24 * done))
        (slotPtr := slotPtr) (dq := dq) (pos := sampled) (hws := hws)
        hc24 hhws hlt hslot
        (R := ptsTo bufPtr dq (buf.take (24 * done)) ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)
        (post := post)
        (rb := rb0) (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0])
        (fun rb1 hk1 hx16_1 => by
          have hk1' : RejInnerKeep rb0 rb1 := hk1
          rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, h11_1, h12_1, h13_1, h14_1,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          rw [hrb0] at h11_1 h12_1 h13_1 h14_1; dsimp only at h11_1 h12_1 h13_1 h14_1
          let cs := parseRej12Chunk24 ((buf.drop (24 * done)).take 24)
          have hcs_le : cs.length ≤ 16 := parseRej12Chunk24_length_le_16 _
          have hrb1 : rb1 = { rb1 with x11 := BitVec.ofNat 64 sampled, x12 := slotPtr, x13 := (bufPtr + BitVec.ofNat 64 (24 * done)) + 11#64, x14 := BitVec.ofNat 64 (m' + 2), x16 := BitVec.ofNat 64 cs.length } := by
            cases rb1; dsimp only [Carbon.Pure.readSlice, cs] at *; subst h11_1 h12_1 h13_1 h14_1 hx16_1; rfl
          have hrecomb :
              (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb1 ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (24 * done)) dq (Carbon.Pure.readSlice buf (24 * done) 24) ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 (Carbon.Pure.readSlice buf (24 * done) 24)))) ∗
                (ptsTo bufPtr dq (buf.take (24 * done)) ∗
                 ptsTo (bufPtr + BitVec.ofNat 64 (24 * done + 24)) dq (buf.drop (24 * done + 24)) ∗ R)) =
              (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb1 ∗ ptsTo bufPtr dq buf ∗
                ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs)) ∗ R) := by
            rw [hsp]; dsimp only [Carbon.Pure.readSlice, cs]; sep_perm
          rw [hrecomb, hrb1]; clear hrb1 hrecomb
          sym_step; sym_step; sym_step; sym_branch hbeq
          · exfalso; exact bv64_succ2_ne_1 hm21 (beq_iff_eq.mp hbeq)
          · refine bind_regs_code fun rbN hrbN => ?_
            have hstep2 := ih (done + 1) (sampled + cs.length) (rejWriteCandidates hws sampled cs)
              (by omega) (by omega) (by omega) (by rw [rejWriteCandidates_length, hhws])
              (rb := rbN) (R := R) (post := post)
              (by rw [hrbN]; exact bv64_add_comm_ofNat _ _)
              (by rw [hrbN])
              (by rw [hrbN]; exact buf_cursor_adv24 bufPtr done)
              (by rw [hrbN]; exact bv64_succ2_sub1 m')
              (fun rb' hk' hx11' => hcont rb'
                (rejFoldKeep_trans (by rw [hrb0]; prove_fold_keep)
                  (rejFoldKeep_trans (rejFoldKeep_of_inner hk1')
                    (rejFoldKeep_trans (by rw [hrbN]; prove_fold_keep) hk'))) hx11')
            refine Carbon.Reaches.mono_pre ?_ hstep2; sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hstep; sep_perm

theorem rejInnerDec2_chunks_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {cands : List Nat} {sampled n : Nat} {hws : List (BitVec 16)}
    (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hbuf : 24 * n ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    (hinv : RejSlotRawInv cands sampled hws)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 sampled) (hx12 : rb.x12 = slotPtr)
    (hx13 : rb.x13 = bufPtr + 11#64) (hx14 : rb.x14 = BitVec.ofNat 64 n)
    (hcont : ∀ rb' : MachineRegs, RejFoldKeep rb rb' →
      let res := rejChunksFoldPure buf n sampled hws
      RejSlotRawInv (cands ++ parseRej12Candidates (buf.take (24 * n))) res.1 res.2 →
      rb'.x11 = BitVec.ofNat 64 res.1 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id - 44#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : (bufPtr + BitVec.ofNat 64 (24 * 0)) + 11#64 = bufPtr + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact rejInnerDec2_chunks_aux hbuf64 hslot m 0 sampled hws
    (by omega) hn21 (rejSlotRawInv_sampled_le_271 hinv) hinv.1
    hx11 hx12 (hx13.trans h0.symm) hx14
    (fun rb' hk' hx11' => by
      rw [rejChunksTailPure_eq_fold] at hx11' ⊢
      exact hcont rb' hk' (hinv.step_chunks buf (m + 1) hbuf) hx11')

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
