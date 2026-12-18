/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# Phase `P10` (`+0x2980..+0x2ac0`) & Combined `P0..P10` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9P10`)

Steps the 4-bit compression + serialization loop (`P10`), the `128`-byte `sretPtr` writeback, and
combines `step_encaps2_p0_p8` + `Encaps2P9` + `P10` to produce
`ptsTo sretPtr .full (mlkem768Encaps2List es ek)` at `+0x2ac0` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9P10

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length leBytes128_word128OfBytesLE)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs Reaches emp
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (
  Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress
  neonPolyNttMul16 neonInvNttMontgomery16 neonCompressSerialize4 mlkem768Encaps2List
)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom cst16_off3bb0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (neonSerialize4Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (shiftPl dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3bb0Vec poly16ToBytes poly16ToBytes_length
  bytesToPoly16_poly16ToBytes ptsTo512_eq_pairSlots16 serialize4_gpr_pack_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom bind_regs2 drop_pers calleeSaveFrame
  with_roData_ptsTo with_subAtom pairSlots32 pairSlots32_eq_pairSlots pairSlots32_to_ptsToUninit
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB (step_encaps2_p0_p8)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9 (
  segP9 segP10a segP10pre segP10b
  segP9_len segP9_norel segP9_al segP10a_len segP10a_norel segP10a_al
  segP10pre_len segP10pre_norel segP10pre_al segP10b_len segP10b_norel segP10b_al
  subslice_p9 subslice_p10a subslice_p10pre subslice_p10b
  vPolyOf p10_compress_step_eq p10_serialize_pair_eq p10_flatten_eq_compressSerialize4
  bv_mul32_succ bv_mul8_succ step_p9_loop
)

attribute [local irreducible] CodeAtomLoaded RODataAtomLoaded StackBelow calleeSaveFrame

/-! ## 1. Stepping `P10` (`+0x2980 .. +0x2ac0`) -/

@[expose] def outSlots8 : Nat → BitVec 64 → (Nat → List (BitVec 8)) → SepProp
  | 0, _, _ => emp
  | n + 1, base, f => ptsTo base .full (f 0) ∗ outSlots8 n (base + 8#64) (fun i => f (i + 1))

private theorem uninit64_slots8 : ∀ (n : Nat) (base : BitVec 64),
    uninitSlots base 0 8 n =
      match n with
      | 0 => emp
      | k + 1 => ptsToUninit base 8 ∗ uninitSlots (base + 8#64) 0 8 k
  | 0, _ => rfl
  | k + 1, base => by
    dsimp only [uninitSlots]; simp only [BitVec.add_zero]
    have hshift : ∀ (m off : Nat), uninitSlots base (off + 8) 8 m = uninitSlots (base + 8#64) off 8 m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ r ihr =>
        intro off; dsimp only [uninitSlots]
        rw [show base + BitVec.ofNat 64 (off + 8) = (base + 8#64) + BitVec.ofNat 64 off by
              rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 off = BitVec.ofNat 64 (off + 8) by
                rw [← BitVec.ofNat_add, Nat.add_comm]],
            show off + 8 + 8 = (off + 8) + 8 from rfl, ihr (off + 8)]
    rw [hshift k 0]

private theorem flatten_map_len8 :
    ∀ (m : Nat) (g : Nat → List (BitVec 8)), (∀ i < m, (g i).length = 8) →
      (((List.range m).map g).flatten).length = 8 * m
  | 0, _, _ => rfl
  | m + 1, g, hg => by
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.length_append, List.map_map,
        hg 0 (by omega), flatten_map_len8 m (g ∘ Nat.succ) (fun i hi => hg (i + 1) (by omega))]
    omega

private theorem outSlots8_eq_ptsTo_flatten :
    ∀ (n : Nat) (base : BitVec 64) (f : Nat → List (BitVec 8)),
      (∀ i < n, (f i).length = 8) →
      (8 * n ≤ 256) →
      outSlots8 n base f = ptsTo base .full (((List.range n).map f).flatten)
  | 0, _, _, _, _ => by simp [outSlots8]
  | k + 1, base, f, hlen, hbnd => by
    dsimp only [outSlots8]
    rw [outSlots8_eq_ptsTo_flatten k (base + 8#64) (fun i => f (i + 1))
          (fun i hi => hlen (i + 1) (by omega)) (by omega),
        List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    have hl0 : (f 0).length = 8 := hlen 0 (by omega)
    have hrest := flatten_map_len8 k (fun i => f (i + 1)) (fun i hi => hlen (i + 1) (by omega))
    have hfn_eq : f ∘ Nat.succ = (fun i => f (i + 1)) := rfl
    rw [hfn_eq, ptsTo_append (by rw [hl0, hrest]; omega), hl0]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p10_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {vPoly : Poly16} {c : Nat}
    {rb : MachineRegs} {vBase outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (8 * c))
    (hx9 : rb.x9 = (vBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx10 : rb.x10 = outBase)
    (hv0 : rb.simd.v0 = dup8x16 0x000f#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv2 : rb.simd.v2 = dup4x32 0x000ffff0#32) (hv3 : rb.simd.v3 = dup4x32 1664#32)
    (hv4 : rb.simd.v4 = dup4x32 10321340#32) (hv5 : rb.simd.v5 = cst3bb0Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp →
      rb1.x8 = BitVec.ofNat 64 (8 * (c + 1)) →
      rb1.x9 = (vBase + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x10 = outBase → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = dup8x16 0x000f#16 → rb1.simd.v1 = dup8x16 3329#16 →
      rb1.simd.v2 = dup4x32 0x000ffff0#32 → rb1.simd.v3 = dup4x32 1664#32 →
      rb1.simd.v4 = dup4x32 10321340#32 → rb1.simd.v5 = cst3bb0Vec →
      Reaches onExit (pl.atomAddr segP10b.id + 0#64)
        (CodeAtomLoaded segP10b pl ∗ regsOwn rb1 ∗
          ptsTo (vBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn vPoly c).1 ++ leBytes128 (polyPairFn vPoly c).2) ∗
          ptsTo (outBase + BitVec.ofNat 64 (8 * c)) .full
            (neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly c).1)
                                 (neonCompress8h 4 (polyPairFn vPoly c).2)) ∗ R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP10b.id + 0x00d0#64)
        (CodeAtomLoaded segP10b pl ∗ regsOwn rb1 ∗
          ptsTo (vBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (polyPairFn vPoly c).1 ++ leBytes128 (polyPairFn vPoly c).2) ∗
          ptsTo (outBase + BitVec.ofNat 64 (8 * c)) .full
            (neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly c).1)
                                 (neonCompress8h 4 (polyPairFn vPoly c).2)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP10b.id + 0#64)
      (CodeAtomLoaded segP10b pl ∗ regsOwn rb ∗
        ptsTo (vBase + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (polyPairFn vPoly c).1 ++ leBytes128 (polyPairFn vPoly c).2) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (8 * c)) 8 ∗ R) post := by
  generalize hVP : vBase + BitVec.ofNat 64 (32 * c) = vPtr at hx9 hcont_next hcont_done ⊢
  have hrb_ptrs : rb = { rb with
      x8 := BitVec.ofNat 64 (8 * c),
      x9 := vPtr + 16#64,
      x10 := outBase } := by
    cases rb; dsimp only at hx8 hx9 hx10; subst hx8 hx9 hx10; rfl
  have hl_v : (leBytes128 (polyPairFn vPoly c).1 ++ leBytes128 (polyPairFn vPoly c).2).length = 32 := by simp
  have hc0 := p10_compress_step_eq (polyPairFn vPoly c).1
  have hc1 := p10_compress_step_eq (polyPairFn vPoly c).2
  dsimp only at hc0 hc1
  have ⟨hs0, hs1⟩ := p10_serialize_pair_eq (polyPairFn vPoly c).1 (polyPairFn vPoly c).2
  have hpack := serialize4_gpr_pack_eq
    (neonCompress8h 4 (polyPairFn vPoly c).1) (neonCompress8h 4 (polyPairFn vPoly c).2)
  dsimp only at hpack
  have hmask_lo : BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) = 0x000000000000ffff#64 := by decide
  have hmask_hi : ~~~(0x000000000000ffff#64 : BitVec 64) = 0xffffffffffff0000#64 := by decide
  have hshl_trunc (y : BitVec 64) : (y <<< 16).truncate 32 = y.truncate 32 <<< 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
  rw [hrb_ptrs]
  sym_encaps2_seg segP10b segP10b_len segP10b_norel segP10b_al to 0x00cc
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge
      have hc15 : c = 15 := by omega
      subst hc15; simp at hb
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl)
        (by subst hrb1; exact bv_mul8_succ c)
        (by subst hrb1 hVP; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega)
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
        (by subst hrb1; exact hv0) (by subst hrb1; exact hv1) (by subst hrb1; exact hv2)
        (by subst hrb1; exact hv3) (by subst hrb1; exact hv4) (by subst hrb1; exact hv5))
    simp +zetaDelta only [hv0, hv1, hv2, hv3, hv4, hv5, hc0, hc1, hs0, hs1, hmask_lo, hmask_hi, hshl_trunc, hpack]
    sep_frame
  · have hc15 : c = 15 := by
      by_contra hne
      have hlt : c + 1 < 16 := by omega
      have hne_bv : BitVec.ofNat 64 (8 * (c + 1)) ≠ 128#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      rw [bv_mul8_succ] at hb
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
    simp +zetaDelta only [hv0, hv1, hv2, hv3, hv4, hv5, hc0, hc1, hs0, hs1, hmask_lo, hmask_hi, hshl_trunc, hpack]
    sep_frame

private theorem step_p10_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {vPoly : Poly16}
    {rb : MachineRegs} {vBase outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rem c : Nat) (hsum : c + rem = 16) (hrem_pos : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (8 * c))
    (hx9 : rb.x9 = (vBase + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx10 : rb.x10 = outBase)
    (hv0 : rb.simd.v0 = dup8x16 0x000f#16) (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv2 : rb.simd.v2 = dup4x32 0x000ffff0#32) (hv3 : rb.simd.v3 = dup4x32 1664#32)
    (hv4 : rb.simd.v4 = dup4x32 10321340#32) (hv5 : rb.simd.v5 = cst3bb0Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x19 = rb.x19 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP10b.id + 0x00d0#64)
        (CodeAtomLoaded segP10b pl ∗ regsOwn rb1 ∗
          pairSlots32 rem (vBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn vPoly (c + i)) ∗
          outSlots8 rem (outBase + BitVec.ofNat 64 (8 * c))
            (fun i => neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly (c + i)).1)
                                          (neonCompress8h 4 (polyPairFn vPoly (c + i)).2)) ∗ R) post) :
    Reaches onExit (pl.atomAddr segP10b.id + 0#64)
      (CodeAtomLoaded segP10b pl ∗ regsOwn rb ∗
        pairSlots32 rem (vBase + BitVec.ofNat 64 (32 * c)) (fun i => polyPairFn vPoly (c + i)) ∗
        uninitSlots (outBase + BitVec.ofNat 64 (8 * c)) 0 8 rem ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => exact absurd hrem_pos (Nat.lt_irrefl 0)
  | succ k ih =>
    have hc : c < 16 := by omega
    rw [uninit64_slots8 (k + 1)]
    dsimp only [pairSlots32]; simp only [Nat.add_zero]
    refine Reaches.mono_pre (by sep_perm)
      (step_p10_iter (rb := rb) (vPoly := vPoly)
        (R := pairSlots32 k ((vBase + BitVec.ofNat 64 (32 * c)) + 32#64) (fun i => polyPairFn vPoly (c + (i + 1))) ∗
              uninitSlots ((outBase + BitVec.ofNat 64 (8 * c)) + 8#64) 0 8 k ∗ R)
        hc hx8 hx9 hx10 hv0 hv1 hv2 hv3 hv4 hv5
        (fun _ rb1 hsp1 hx8_1 hx9_1 hx10_1 hx19_1 hx24_1 hv0_1 hv1_1 hv2_1 hv3_1 hv4_1 hv5_1 => ?_)
        (fun _ rb1 hsp1 hx19_1 hx24_1 => ?_))
    · have hk_pos : 0 < k := by omega
      have hadd_v : (vBase + BitVec.ofNat 64 (32 * c)) + 32#64 = vBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hadd_o : (outBase + BitVec.ofNat 64 (8 * c)) + 8#64 = outBase + BitVec.ofNat 64 (8 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul8_succ]
      have hfn : (fun i => polyPairFn vPoly (c + (i + 1))) = (fun i => polyPairFn vPoly (c + 1 + i)) := by
        funext i; congr 1; omega
      have hfn_out :
          (fun i => neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly (c + (i + 1))).1)
                                        (neonCompress8h 4 (polyPairFn vPoly (c + (i + 1))).2)) =
          (fun i => neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly (c + 1 + i)).1)
                                        (neonCompress8h 4 (polyPairFn vPoly (c + 1 + i)).2)) := by
        funext i; rw [show c + (i + 1) = c + 1 + i by omega]
      rw [hadd_v, hadd_o, hfn]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1)
          (R := ptsTo (vBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (polyPairFn vPoly c).1 ++ leBytes128 (polyPairFn vPoly c).2) ∗
                ptsTo (outBase + BitVec.ofNat 64 (8 * c)) .full
                  (neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly c).1)
                                       (neonCompress8h 4 (polyPairFn vPoly c).2)) ∗ R)
          (by omega) hk_pos hx8_1 hx9_1 hx10_1 hv0_1 hv1_1 hv2_1 hv3_1 hv4_1 hv5_1
          fun rb2 hsp2 hx19_2 hx24_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) (hx19_2.trans hx19_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
      dsimp only [pairSlots32, outSlots8] at hGoal; simp only [Nat.add_zero] at hGoal
      rw [hadd_v, hadd_o, hfn, hfn_out] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx19_1 hx24_1
      dsimp only [pairSlots32, outSlots8, uninitSlots] at hGoal ⊢; simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

private theorem leBytes128_slice16 {ct2 : List (BitVec 8)} (hlen : ct2.length = 128)
    (off : Nat) (hoff : off + 16 ≤ 128) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice ct2 off 16) 0) =
      AtomSep.Pure.readSlice ct2 off 16 := by
  have hr : (AtomSep.Pure.readSlice ct2 off 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  exact List.take_of_length_le (by omega)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p10_copy_sret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ct2 : List (BitVec 8)}
    {rb : MachineRegs} {sp sretPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hct2_len : ct2.length = 128) (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx19 : rb.x19 = sretPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr segP10b.id + 0x0100#64)
        (CodeAtomLoaded segP10b pl ∗ regsOwn rb1 ∗
          ptsTo (sp + 0x8f0#64) .full ct2 ∗
          ptsTo sretPtr .full ct2 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP10b.id + 0x00d0#64)
      (CodeAtomLoaded segP10b pl ∗ regsOwn rb ∗
        ptsTo (sp + 0x8f0#64) .full ct2 ∗
        ptsToUninit sretPtr 128 ∗ R) post := by
  subst hsp hx19
  have hsret_split : ptsToUninit rb.x19 128 =
      (ptsToUninit rb.x19 32 ∗ ptsToUninit (rb.x19 + 0x20#64) 32 ∗
       ptsToUninit (rb.x19 + 0x40#64) 32 ∗ ptsToUninit (rb.x19 + 0x60#64) 32) := by
    rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [hsret_split]
  sym_encaps2_seg segP10b segP10b_len segP10b_norel segP10b_al to 0x0100
  apply bind_regs2; intro rb1 hrb1
  have hmerge :
      (ptsTo rb.x19 .full (AtomSep.Pure.readSlice ct2 0 16 ++ AtomSep.Pure.readSlice ct2 16 16) ∗
       ptsTo (rb.x19 + 0x20#64) .full (AtomSep.Pure.readSlice ct2 32 16 ++ AtomSep.Pure.readSlice ct2 48 16) ∗
       ptsTo (rb.x19 + 0x40#64) .full (AtomSep.Pure.readSlice ct2 64 16 ++ AtomSep.Pure.readSlice ct2 80 16) ∗
       ptsTo (rb.x19 + 0x60#64) .full (AtomSep.Pure.readSlice ct2 96 16 ++ AtomSep.Pure.readSlice ct2 112 16)) =
      ptsTo rb.x19 .full ct2 := by
    have hsl (k : Nat) (hk : k + 16 ≤ 128) : (AtomSep.Pure.readSlice ct2 k 16).length = 16 :=
      AtomSep.Pure.readSlice_length (by omega)
    let b0 := AtomSep.Pure.readSlice ct2 0 16 ++ AtomSep.Pure.readSlice ct2 16 16
    let b1 := AtomSep.Pure.readSlice ct2 32 16 ++ AtomSep.Pure.readSlice ct2 48 16
    let b2 := AtomSep.Pure.readSlice ct2 64 16 ++ AtomSep.Pure.readSlice ct2 80 16
    let b3 := AtomSep.Pure.readSlice ct2 96 16 ++ AtomSep.Pure.readSlice ct2 112 16
    have hl01 : b0.length = 32 := by dsimp [b0]; rw [List.length_append, hsl 0 (by decide), hsl 16 (by decide)]
    have hl23 : b1.length = 32 := by dsimp [b1]; rw [List.length_append, hsl 32 (by decide), hsl 48 (by decide)]
    have hl45 : b2.length = 32 := by dsimp [b2]; rw [List.length_append, hsl 64 (by decide), hsl 80 (by decide)]
    have hl67 : b3.length = 32 := by dsimp [b3]; rw [List.length_append, hsl 96 (by decide), hsl 112 (by decide)]
    have hct2_eq : ct2 = b0 ++ (b1 ++ (b2 ++ b3)) := by
      dsimp only [b0, b1, b2, b3]
      unfold AtomSep.Pure.readSlice
      have hjoin (m n : Nat) (l : List (BitVec 8)) :
          l.take m ++ (l.drop m).take n = l.take (m + n) := by
        rw [← List.take_append_drop m (l.take (m + n)), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
      rw [List.drop_zero,
          show (ct2.drop 96).take 16 ++ (ct2.drop 112).take 16 = (ct2.drop 96).take 32 by
            rw [show 112 = 96 + 16 from rfl, ← List.drop_drop, hjoin 16 16],
          show (ct2.drop 64).take 16 ++ (ct2.drop 80).take 16 = (ct2.drop 64).take 32 by
            rw [show 80 = 64 + 16 from rfl, ← List.drop_drop, hjoin 16 16],
          show (ct2.drop 64).take 32 ++ (ct2.drop 96).take 32 = (ct2.drop 64).take 64 by
            rw [show 96 = 64 + 32 from rfl, ← List.drop_drop, hjoin 32 32],
          show (ct2.drop 32).take 16 ++ (ct2.drop 48).take 16 = (ct2.drop 32).take 32 by
            rw [show 48 = 32 + 16 from rfl, ← List.drop_drop, hjoin 16 16],
          show (ct2.drop 32).take 32 ++ (ct2.drop 64).take 64 = (ct2.drop 32).take 96 by
            rw [show 64 = 32 + 32 from rfl, ← List.drop_drop, hjoin 32 64],
          hjoin 16 16 ct2, hjoin 32 96 ct2, List.take_of_length_le (by omega)]
    have hp1 : ptsTo rb.x19 .full (b0 ++ (b1 ++ (b2 ++ b3))) =
        (ptsTo rb.x19 .full b0 ∗ ptsTo (rb.x19 + 0x20#64) .full (b1 ++ (b2 ++ b3))) := by
      rw [ptsTo_append (by rw [hl01, List.length_append, hl23, List.length_append, hl45, hl67]; decide),
          hl01, show BitVec.ofNat 64 32 = 0x20#64 from rfl]
    have hp2 : ptsTo (rb.x19 + 0x20#64) .full (b1 ++ (b2 ++ b3)) =
        (ptsTo (rb.x19 + 0x20#64) .full b1 ∗ ptsTo (rb.x19 + 0x40#64) .full (b2 ++ b3)) := by
      rw [ptsTo_append (by rw [hl23, List.length_append, hl45, hl67]; decide),
          hl23, show (rb.x19 + 0x20#64) + BitVec.ofNat 64 32 = rb.x19 + 0x40#64 by rw [BitVec.add_assoc]; rfl]
    have hp3 : ptsTo (rb.x19 + 0x40#64) .full (b2 ++ b3) =
        (ptsTo (rb.x19 + 0x40#64) .full b2 ∗ ptsTo (rb.x19 + 0x60#64) .full b3) := by
      rw [ptsTo_append (by rw [hl45, hl67]; decide),
          hl45, show (rb.x19 + 0x40#64) + BitVec.ofNat 64 32 = rb.x19 + 0x60#64 by rw [BitVec.add_assoc]; rfl]
    change (ptsTo rb.x19 .full b0 ∗ ptsTo (rb.x19 + 0x20#64) .full b1 ∗
            ptsTo (rb.x19 + 0x40#64) .full b2 ∗ ptsTo (rb.x19 + 0x60#64) .full b3) = _
    rw [hct2_eq, hp1, hp2, hp3]
  refine Reaches.mono_pre ?_
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩))
  simp +zetaDelta only [
    leBytes128_slice16 hct2_len 0 (by decide), leBytes128_slice16 hct2_len 16 (by decide),
    leBytes128_slice16 hct2_len 32 (by decide), leBytes128_slice16 hct2_len 48 (by decide),
    leBytes128_slice16 hct2_len 64 (by decide), leBytes128_slice16 hct2_len 80 (by decide),
    leBytes128_slice16 hct2_len 96 (by decide), leBytes128_slice16 hct2_len 112 (by decide)]
  rw [← hmerge]
  sep_frame

/-! ## 2. Combined `P0..P10` (`+0x0000 .. +0x2ac0`) -/

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

private theorem p10_fast_word32_eq {xs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) = w) :
    AsmCore.word32OfBytesLE xs off = w := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem p10_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) :
    xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private meta def evalNatFast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32Fast? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatFast? (ec.getArg! 0) == some 32 then evalNatFast? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatFast? (ec.getArg! 1)
  else none

private meta partial def rewriteFastStepProof (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalBv32Fast? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                  wNat.toUInt32 wArg (rhsC.getArg! 1) then
                return prf
        else if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          let bsExpr := lhsC.getArg! 0; let offExpr := lhsC.getArg! 1
          if !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !offExpr.hasLooseBVars && !rhs.hasLooseBVars &&
             (evalNatFast? offExpr).isSome then
            let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
            let hFast ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) bv32Ty rhs)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.headWord4)
                (Lean.mkApp2 (Lean.mkConst ``AtomSep.Process.fastDropBytes) offExpr bsExpr)) rhs)
            return Lean.mkAppN (Lean.mkConst ``p10_fast_word32_eq) #[bsExpr, offExpr, rhs, hFast]
        else if eqTy.cleanupAnnotations.isConstOf ``Nat && lhsC.isAppOfArity ``List.length 2 then
          let elemTy := (lhsC.getArg! 0).cleanupAnnotations
          let bsExpr := lhsC.getArg! 1
          if elemTy.isAppOfArity ``BitVec 1 && evalNatFast? (elemTy.getArg! 0) == some 8 &&
             !bsExpr.hasLooseBVars && !bsExpr.hasFVar && !rhs.hasLooseBVars then
            if let some nVal := evalNatFast? rhs then
              if nVal > 16 then
                let hFast ← Lean.Meta.mkExpectedTypeHint
                  (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) rhs)
                  (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``AtomSep.Process.fastLenBytes) bsExpr) rhs)
                return Lean.mkAppN (Lean.mkConst ``p10_fast_len_eq) #[bsExpr, rhs, hFast]
    match e with
    | .app f a => return e.updateApp! (← rewriteFastStepProof f) (← rewriteFastStepProof a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteFastStepProof b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteFastStepProof v) (← rewriteFastStepProof b)
    | .mdata _ b => return e.updateMData! (← rewriteFastStepProof b)
    | _ => return e

local syntax (name := p10FastMlkemTac) "fast_mlkem_to " num : tactic

@[local tactic p10FastMlkemTac]
private meta def elabP10FastMlkem : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_mlkem_to $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| mlkem_chunk_steps to $stopStx))
    let rem ← Lean.Elab.Tactic.getGoals
    g.withContext do
      g.assign (← (rewriteFastStepProof (← Lean.instantiateMVars mSeg)).run)
    Lean.Elab.Tactic.setGoals rem
  | _ => Lean.Elab.throwUnsupportedSyntax

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p10_load_3bb0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp)
    (_hal_b0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat % Nat.max cst16_off3bb0Atom.align 1 = 0)
    (_hbnd_b0 : (pl.atomAddr cst16_off3bb0Atom.id).toNat + cst16_off3bb0Atom.size ≤ 2 ^ 48)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x8 = rb.x8 → rb1.x10 = sp + 0xd70#64 →
      rb1.x19 = rb.x19 → rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = rb.simd.v0 → rb1.simd.v1 = rb.simd.v1 → rb1.simd.v2 = rb.simd.v2 →
      rb1.simd.v3 = rb.simd.v3 → rb1.simd.v4 = rb.simd.v4 → rb1.simd.v5 = cst3bb0Vec →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x29b8#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb1 ∗
          ptsTo (pl.atomAddr cst16_off3bb0Atom.id) .discarded cst16_off3bb0Atom.bytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x29ac#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr cst16_off3bb0Atom.id) .discarded cst16_off3bb0Atom.bytes ∗ R) post := by
  have hcstb0_len : cst16_off3bb0Atom.bytes.length = 16 := rfl
  have h3bb0_bytes : word128OfBytesLE cst16_off3bb0Atom.bytes 0 = cst3bb0Vec := by decide
  have hrb_sp : rb = { rb with sp := sp } := by cases rb; subst hsp; rfl
  rw [hrb_sp]
  fast_mlkem_to 0x29b8
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact h3bb0_bytes))

private theorem foldl_set_size {α : Type} (l : List α) (step : Poly16 → α → Poly16)
    (hstep : ∀ arr x, (step arr x).size = arr.size) (init : Poly16) :
    (l.foldl step init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons _ xs ih => rw [List.foldl_cons, ih, hstep]

private theorem stage16_size (len kInit : Nat) (b : Bool) (p : Poly16) :
    (CryptoGames.MLKEM.neonInvNttStage16 len kInit b p).1.size = p.size := by
  unfold CryptoGames.MLKEM.neonInvNttStage16
  suffices ∀ (l : List Nat) (st : Poly16 × Nat),
      (l.foldl (fun (cur, k) blk =>
        ((List.range len).foldl (fun arr off =>
          let j := blk * 2 * len + off
          (arr.set! j (if b then CryptoGames.MLKEM.neonBarrettReduce16 (arr.getD j 0#16 + arr.getD (j + len) 0#16)
                       else arr.getD j 0#16 + arr.getD (j + len) 0#16)).set!
            (j + len) (CryptoGames.MLKEM.neonMontgomeryMul16 (arr.getD (j + len) 0#16 - arr.getD j 0#16)
                         (CryptoGames.MLKEM.zetasTimesMontgomeryR.getD k 0#16))) cur, k - 1)) st).1.size = st.1.size from
    this _ (p, kInit)
  intro l; induction l with
  | nil => intro _; rfl
  | cons _ xs ih =>
    intro ⟨cur, k⟩; rw [List.foldl_cons, ih]; dsimp only
    exact foldl_set_size _ _ (fun arr _ => by simp) cur

private def pSlots16 (base : BitVec 64) (f : Nat → BitVec 128 × BitVec 128) : SepProp :=
  pairSlots32 16 (base + BitVec.ofNat 64 (32 * 0)) (fun i => f (0 + i))

private theorem pSlots16_def (base : BitVec 64) (f : Nat → BitVec 128 × BitVec 128) :
    pSlots16 base f = pairSlots32 16 (base + BitVec.ofNat 64 (32 * 0)) (fun i => f (0 + i)) := rfl

attribute [local irreducible] pSlots16

private theorem pSlots16_to_uninit (base : BitVec 64) (f : Nat → BitVec 128 × BitVec 128)
    (hva : base.toNat + 512 ≤ 2 ^ 64) :
    pSlots16 base f ⊢ AtomSep.bupd (ptsToUninit base 512) := by
  rw [pSlots16_def]
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
  exact pairSlots32_to_ptsToUninit 16 base f hva

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p9_phase {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {inv err2 msgPoly : Poly16} {rb8 : MachineRegs} {sp sretPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hsp_al : sp.toNat % 16 = 0)
    (hsp8 : rb8.sp = sp) (hx19_8 : rb8.x19 = sretPtr) (hx20_8 : rb8.x20 = sp + 0xd70#64)
    (hcont : ∀ rb9 : MachineRegs,
      rb9.sp = sp → rb9.x19 = sretPtr →
      (rb9.x24 = rb8.x24 ∧ rb9.x25 = rb8.x25 ∧ rb9.x26 = rb8.x26 ∧ rb9.x27 = rb8.x27) →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x2980#64)
        (ctx ∗ regsOwn rb9 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          pSlots16 (sp + 0xd70#64) (polyPairFn (vPolyOf inv err2 msgPoly)) ∗
          pSlots16 (sp + 0x6d0#64) (polyPairFn err2) ∗
          pSlots16 (sp + 0x970#64) (polyPairFn msgPoly) ∗
          R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c4#64)
      (ctx ∗ regsOwn rb8 ∗
        ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
        ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
        pSlots16 (sp + 0xd70#64) (polyPairFn inv) ∗
        pSlots16 (sp + 0x6d0#64) (polyPairFn err2) ∗
        pSlots16 (sp + 0x970#64) (polyPairFn msgPoly) ∗
        R) post := by
  refine with_subAtom hcode (subslice_p9 pl) (hstep := ?_)
  have hrb8_eq : rb8 = { rb8 with sp := sp, x20 := sp + 0xd70#64 } := by
    cases rb8; dsimp only at hsp8 hx20_8; subst hsp8 hx20_8; rfl
  rw [hrb8_eq]
  try simp only [AtomSep.sepConj_assoc]
  sym_encaps2_seg segP9 segP9_len segP9_norel segP9_al to 0x0030
  apply bind_regs2; intro rb9_0 hrb9_0
  rw [pSlots16_def (sp + 0xd70#64), pSlots16_def (sp + 0x6d0#64), pSlots16_def (sp + 0x970#64)]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p9_loop (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x28c4#64))
      (rb := rb9_0) (inv := inv) (err2 := err2) (msgPoly := msgPoly)
      (invBase := sp + 0xd70#64) (errBase := sp + 0x6d0#64) (msgBase := sp + 0x970#64)
      16 0 rfl (by decide)
      (by subst hrb9_0; simp only [Nat.mul_zero, BitVec.add_zero]; repeat rw [BitVec.add_assoc]; rfl)
      (by subst hrb9_0; simp only [Nat.mul_zero, BitVec.add_zero]; repeat rw [BitVec.add_assoc]; rfl)
      (by subst hrb9_0; simp only [Nat.mul_zero, BitVec.add_zero]; repeat rw [BitVec.add_assoc]; rfl)
      (by subst hrb9_0; rfl) (by subst hrb9_0; rfl) (by subst hrb9_0; rfl)
      (by subst hrb9_0; rfl) (by subst hrb9_0; rfl) (by subst hrb9_0; rfl) (by subst hrb9_0; rfl)
      fun rb9 hsp9 hx19_9 hx24_9 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x28c4#64)).atomAddr segP9.id + 0x00bc#64 =
      pl.atomAddr encaps2Atom.id + 0x2980#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  rw [← pSlots16_def (sp + 0xd70#64), ← pSlots16_def (sp + 0x6d0#64), ← pSlots16_def (sp + 0x970#64)]
  have hsp9' : rb9.sp = sp := hsp9.trans (by subst hrb9_0; rfl)
  have hx19_9' : rb9.x19 = sretPtr := hx19_9.trans (by subst hrb9_0; exact hx19_8)
  have hx24_9' : rb9.x24 = rb8.x24 ∧ rb9.x25 = rb8.x25 ∧ rb9.x26 = rb8.x26 ∧ rb9.x27 = rb8.x27 :=
    ⟨hx24_9.1.trans (by subst hrb9_0; rfl), hx24_9.2.1.trans (by subst hrb9_0; rfl),
     hx24_9.2.2.1.trans (by subst hrb9_0; rfl), hx24_9.2.2.2.trans (by subst hrb9_0; rfl)⟩
  exact Reaches.mono_pre (by sep_cancel) (hcont rb9 hsp9' hx19_9' hx24_9')

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p10_phase {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {vPoly : Poly16} {rb9 : MachineRegs} {sp sretPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hro_3bb0 : ctx ⊢ RODataAtomLoaded cst16_off3bb0Atom pl)
    (hsp_al : sp.toNat % 16 = 0) (hsp9 : rb9.sp = sp) (hx19_9 : rb9.x19 = sretPtr)
    (hcont : ∀ rb10 : MachineRegs,
      rb10.sp = sp →
      (rb10.x24 = rb9.x24 ∧ rb10.x25 = rb9.x25 ∧ rb10.x26 = rb9.x26 ∧ rb10.x27 = rb9.x27) →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x2ac0#64)
        (ctx ∗ regsOwn rb10 ∗
          pSlots16 (sp + 0xd70#64) (polyPairFn vPoly) ∗
          ptsTo (sp + 0x8f0#64) .full (neonCompressSerialize4 vPoly) ∗
          ptsTo sretPtr .full (neonCompressSerialize4 vPoly) ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x2980#64)
      (ctx ∗ regsOwn rb9 ∗
        pSlots16 (sp + 0xd70#64) (polyPairFn vPoly) ∗
        ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
        ptsToUninit sretPtr 128 ∗ R) post := by
  have hbupd_8f0 : ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ⊢
      AtomSep.bupd (uninitSlots ((sp + 0x8f0#64) + BitVec.ofNat 64 (8 * 0)) 0 8 16) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
    simp only [List.length_replicate, Nat.mul_zero, BitVec.add_zero]
    rw [show (128 : Nat) = 8 * 16 from rfl, ← BitVec.add_zero (sp + 0x8f0#64),
        show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        ptsToUninit_eq_uninitSlots (sp + 0x8f0#64) 0 8 16 (by decide), BitVec.add_zero]
    exact Entails.rfl
  sep_rw [hbupd_8f0]
  refine with_subAtom hcode (subslice_p10a pl) (hstep := ?_)
  try simp only [AtomSep.sepConj_assoc]
  sym_encaps2_seg segP10a segP10a_len segP10a_norel segP10a_al to 0x002c
  apply bind_regs2; intro rb10a hrb10a
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2980#64)).atomAddr segP10a.id + 0x002c#64 =
      pl.atomAddr encaps2Atom.id + 0x29ac#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  refine with_roData_ptsTo cst16_off3bb0Atom hro_3bb0 (hk := fun hal_b0 hbnd_b0 => ?_)
  refine with_codeAtom hcode (hk := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p10_load_3bb0 (by subst hrb10a; exact hsp9) hal_b0 hbnd_b0
      fun rb10p hsp10p hx8_10p hx10_10p hx19_10p hx24_10p
          hv0_10p hv1_10p hv2_10p hv3_10p hv4_10p hv5_10p => ?_)
  refine with_subAtom hcode (subslice_p10pre pl) (hstep := ?_)
  have hrb10p_eq : rb10p = { rb10p with sp := sp, x10 := sp + 0xd70#64 } := by
    cases rb10p; dsimp only at hsp10p hx10_10p; subst hsp10p hx10_10p; rfl
  rw [hrb10p_eq]
  try simp only [AtomSep.sepConj_assoc]
  sym_encaps2_seg segP10pre segP10pre_len segP10pre_norel segP10pre_al to 0x0008
  apply bind_regs2; intro rb10_0 hrb10_0
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29b8#64)).atomAddr segP10pre.id + 0x0008#64 =
      pl.atomAddr encaps2Atom.id + 0x29c0#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  refine with_subAtom hcode (subslice_p10b pl) (hstep := ?_)
  rw [pSlots16_def (sp + 0xd70#64)]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p10_loop (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29c0#64))
      (rb := rb10_0) (vPoly := vPoly) (vBase := sp + 0xd70#64) (outBase := sp + 0x8f0#64)
      16 0 rfl (by decide)
      (by subst hrb10_0; dsimp only; rw [hx8_10p]; subst hrb10a; rfl)
      (by subst hrb10_0; simp only [Nat.mul_zero, BitVec.add_zero]; repeat rw [BitVec.add_assoc]; rfl)
      (by subst hrb10_0; rfl)
      (by subst hrb10_0; dsimp only; rw [hv0_10p]; subst hrb10a; apply congrArg dup8x16; decide)
      (by subst hrb10_0; dsimp only; rw [hv1_10p]; subst hrb10a; apply congrArg dup8x16; decide)
      (by subst hrb10_0; dsimp only; rw [hv2_10p]; subst hrb10a; apply congrArg dup4x32; decide)
      (by subst hrb10_0; dsimp only; rw [hv3_10p]; subst hrb10a; apply congrArg dup4x32; decide)
      (by subst hrb10_0; dsimp only; rw [hv4_10p]; subst hrb10a; apply congrArg dup4x32; decide)
      (by subst hrb10_0; exact hv5_10p)
      fun rb10L hsp10L hx19_10L hx24_10L => ?_)
  rw [← pSlots16_def (sp + 0xd70#64)]
  have hout_fold : outSlots8 16 ((sp + 0x8f0#64) + BitVec.ofNat 64 (8 * 0))
      (fun i => neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly (0 + i)).1)
                                    (neonCompress8h 4 (polyPairFn vPoly (0 + i)).2)) =
      ptsTo (sp + 0x8f0#64) .full (neonCompressSerialize4 vPoly) := by
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [outSlots8_eq_ptsTo_flatten 16 (sp + 0x8f0#64) _ (fun _ _ => rfl) (by decide),
        p10_flatten_eq_compressSerialize4 vPoly]
  sep_rw [hout_fold]
  have hct2_len : (neonCompressSerialize4 vPoly).length = 128 := by simp [neonCompressSerialize4]
  have hx19_pre_copy : rb10L.x19 = sretPtr :=
    hx19_10L.trans (by subst hrb10_0; exact hx19_10p.trans (by subst hrb10a; exact hx19_9))
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p10_copy_sret (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29c0#64))
      hct2_len (hsp10L.trans (by subst hrb10_0; rfl)) hsp_al hx19_pre_copy
      fun rb10 hsp10 hx24_10 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x29c0#64)).atomAddr segP10b.id + 0x0100#64 =
      pl.atomAddr encaps2Atom.id + 0x2ac0#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  have hx24_p10 : rb10.x24 = rb9.x24 ∧ rb10.x25 = rb9.x25 ∧ rb10.x26 = rb9.x26 ∧ rb10.x27 = rb9.x27 :=
    ⟨hx24_10.1.trans (hx24_10L.1.trans (by subst hrb10_0; exact hx24_10p.1.trans (by subst hrb10a; rfl))),
     hx24_10.2.1.trans (hx24_10L.2.1.trans (by subst hrb10_0; exact hx24_10p.2.1.trans (by subst hrb10a; rfl))),
     hx24_10.2.2.1.trans (hx24_10L.2.2.1.trans (by subst hrb10_0; exact hx24_10p.2.2.1.trans (by subst hrb10a; rfl))),
     hx24_10.2.2.2.trans (hx24_10L.2.2.2.trans (by subst hrb10_0; exact hx24_10p.2.2.2.trans (by subst hrb10a; rfl)))⟩
  exact Reaches.mono_pre (by sep_cancel) (hcont rb10 hsp10 hx24_p10)

private theorem encaps2_frame_bupd (sp : BitVec 64)
    (es1536 es32 ct2 : List (BitVec 8))
    (fErr fMsg fV : Nat → BitVec 128 × BitVec 128)
    (hsp_va : sp.toNat + 6128 ≤ 2 ^ 64)
    (hl1536 : es1536.length = 1536) (hl32 : es32.length = 32) (hl128 : ct2.length = 128) :
    (ptsToUninit sp 0x60 ∗
      ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
      ptsToUninit (sp + 0x70#64) 0x40 ∗
      ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
      ptsToUninit (sp + 0xc0#64) 16 ∗
      ptsTo (sp + 0xd0#64) .full es1536 ∗
      pSlots16 (sp + 0x6d0#64) fErr ∗
      ptsTo (sp + 0x8d0#64) .full es32 ∗
      ptsTo (sp + 0x8f0#64) .full ct2 ∗
      pSlots16 (sp + 0x970#64) fMsg ∗
      ptsToUninit (sp + 0xb70#64) 512 ∗
      pSlots16 (sp + 0xd70#64) fV ∗
      ptsToUninit (sp + 0xf70#64) 2048) ⊢ AtomSep.bupd (ptsToUninit sp 6000) := by
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  have hf (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : bs.length = n) :
      ptsTo addr .full bs ⊢ AtomSep.bupd (ptsToUninit addr n) := by
    refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; rw [hn]; exact Entails.rfl
  have hp6d0 := pSlots16_to_uninit (sp + 0x6d0#64) fErr (by rw [hsp_off 0x6d0 (by omega)]; omega)
  have hp970 := pSlots16_to_uninit (sp + 0x970#64) fMsg (by rw [hsp_off 0x970 (by omega)]; omega)
  have hpd70 := pSlots16_to_uninit (sp + 0xd70#64) fV (by rw [hsp_off 0xd70 (by omega)]; omega)
  sep_rw [hf (sp + 0x60#64) (leBytes128 (dup8x16 20159#16)) 16 (leBytes128_length (dup8x16 20159#16))]
  sep_rw [hf (sp + 0xb0#64) (leBytes128 (dup8x16 3329#16)) 16 (leBytes128_length (dup8x16 3329#16))]
  sep_rw [hf (sp + 0xd0#64) es1536 1536 hl1536]
  sep_rw [hp6d0]
  sep_rw [hf (sp + 0x8d0#64) es32 32 hl32]
  sep_rw [hf (sp + 0x8f0#64) ct2 128 hl128]
  sep_rw [hp970]
  sep_rw [hpd70]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hs (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
      ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
    ptsToUninit_add h
  have hsplit : ptsToUninit sp 6000 =
      (ptsToUninit sp 0x60 ∗ ptsToUninit (sp + 0x60#64) 16 ∗ ptsToUninit (sp + 0x70#64) 0x40 ∗
       ptsToUninit (sp + 0xb0#64) 16 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗ ptsToUninit (sp + 0xd0#64) 1536 ∗
       ptsToUninit (sp + 0x6d0#64) 512 ∗ ptsToUninit (sp + 0x8d0#64) 32 ∗ ptsToUninit (sp + 0x8f0#64) 128 ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗ ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsToUninit (sp + 0xf70#64) 2048) := by
    rw [show (6000 : Nat) = 0x60 + 5904 from rfl, hs _ 0x60 5904 (by omega),
        show (5904 : Nat) = 16 + 5888 from rfl, hs _ 16 5888 (by omega),
        show (5888 : Nat) = 0x40 + 5824 from rfl, hs _ 0x40 5824 (by omega),
        show (5824 : Nat) = 16 + 5808 from rfl, hs _ 16 5808 (by omega),
        show (5808 : Nat) = 16 + 5792 from rfl, hs _ 16 5792 (by omega),
        show (5792 : Nat) = 1536 + 4256 from rfl, hs _ 1536 4256 (by omega),
        show (4256 : Nat) = 512 + 3744 from rfl, hs _ 512 3744 (by omega),
        show (3744 : Nat) = 32 + 3712 from rfl, hs _ 32 3712 (by omega),
        show (3712 : Nat) = 128 + 3584 from rfl, hs _ 128 3584 (by omega),
        show (3584 : Nat) = 512 + 3072 from rfl, hs _ 512 3072 (by omega),
        show (3072 : Nat) = 512 + 2560 from rfl, hs _ 512 2560 (by omega),
        show (2560 : Nat) = 512 + 2048 from rfl, hs _ 512 2048 (by omega)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsplit]; sep_cancel

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
attribute [local irreducible] neonInvNttMontgomery16 neonPolyNttMul16 neonCompressSerialize4 in
theorem step_encaps2_p0_p10 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl) (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_3b90 : ctx ⊢ RODataAtomLoaded cst16_off3b90Atom pl)
    (hro_3ba0 : ctx ⊢ RODataAtomLoaded cst16_off3ba0Atom pl)
    (hro_3bb0 : ctx ⊢ RODataAtomLoaded cst16_off3bb0Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none) (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none) (hven3 : pl.veneerAt encaps2Atom.id 0x28c0 = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64; let sp := (spCS - 4096#64) - 0x770#64
      sp.toNat + 6128 ≤ 2 ^ 64 → sp.toNat % 16 = 0 → rb.sp = sp →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x2ac0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗ calleeSaveFrame spCS rb0 ∗
          ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 6000 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsToUninit sretPtr 128 ∗ ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_encaps2_p0_p8 hcode hmc_code hro_3b70 hro_3b80 hro_3b90 hro_3ba0 hro_zetas
      hsym_mc hven0 hven1 hven2 hven3 hsp0_al hcap hesLen hekLen hx8 hx0 hx1
      fun rb8 hsp_va hsp_al hsp8 hx19_8 hx20_8 hx24_8 => ?_)
  dsimp only at hcont
  set spCS := rb0.sp - 128#64
  generalize (spCS - 4096#64) - 0x770#64 = sp at hsp_va hsp_al hsp8 hx20_8 hcont ⊢
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ => bytesToPoly16 ((es.drop (512 * i)).take 512)
  let err2 : Poly16 := bytesToPoly16 ((es.drop 1536).take 512)
  let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
  let dot : Poly16 := (List.range 3).foldl (fun acc j =>
    let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
    Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16) (Array.replicate 256 0#16)
  let inv : Poly16 := neonInvNttMontgomery16 dot
  have hinv_sz : inv.size = 256 := by
    have hdot_sz : dot.size = 256 := by
      have hr3 : List.range 3 = [0, 1, 2] := rfl
      dsimp only [dot]; rw [hr3]; simp
    unfold inv neonInvNttMontgomery16
    simp only [Array.size_map, stage16_size, hdot_sz]
  have hmsg_sz : msgPoly.size = 256 := by simp [msgPoly, decodeAndDecompress, byteDecodeRaw]
  have hes_split_err : ptsTo (sp + 0xd0#64) .full es =
      (ptsTo (sp + 0xd0#64) .full (es.take 1536) ∗
       pSlots16 (sp + 0x6d0#64) (polyPairFn err2) ∗
       ptsTo (sp + 0x8d0#64) .full (es.drop 2048)) := by
    have heq : es = es.take 1536 ++ ((es.drop 1536).take 512 ++ es.drop 2048) := by
      have h1 := List.take_append_drop 512 (es.drop 1536)
      rw [List.drop_drop, show 1536 + 512 = 2048 from rfl] at h1
      rw [h1, List.take_append_drop]
    have hl1 : (es.take 1536).length = 1536 := by simp [hesLen]
    have hl2 : ((es.drop 1536).take 512).length = 512 := by simp [hesLen]
    have hl3 : (es.drop 2048).length = 32 := by simp [hesLen]
    conv_lhs => rw [heq]
    rw [pSlots16_def, ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
        show (sp + 0xd0#64) + BitVec.ofNat 64 1536 = sp + 0x6d0#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_append (by rw [hl2, hl3]; omega), hl2,
        show (sp + 0x6d0#64) + BitVec.ofNat 64 512 = sp + 0x8d0#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo512_eq_pairSlots16 (sp + 0x6d0#64) _ hl2 (by rw [hsp_off 0x6d0 (by omega)]; omega),
        ← pairSlots32_eq_pairSlots]
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rfl
  have hpoly_slots (off : Nat) (hoff : off < 5600) (q : Poly16) (hq : q.size = 256) :
      ptsTo (sp + BitVec.ofNat 64 off) .full (poly16ToBytes q) =
      pSlots16 (sp + BitVec.ofNat 64 off) (polyPairFn q) := by
    rw [pSlots16_def]
    simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    rw [ptsTo512_eq_pairSlots16 _ _ (poly16ToBytes_length q) (by rw [hsp_off off (by omega)]; omega),
        ← pairSlots32_eq_pairSlots]
    simp only [bytesToPoly16_poly16ToBytes hq]; rfl
  have hinv_slots := hpoly_slots 0xd70 (by omega) inv hinv_sz
  have hmsg_slots := hpoly_slots 0x970 (by omega) msgPoly hmsg_sz
  have hct_eq : neonCompressSerialize4 (vPolyOf inv err2 msgPoly) = mlkem768Encaps2List es ek := rfl
  sep_rw [hes_split_err]
  sep_rw [hinv_slots]
  sep_rw [hmsg_slots]
  generalize hVP_def : vPolyOf inv err2 msgPoly = vPoly at hct_eq
  generalize inv = invG at hVP_def hinv_slots ⊢
  generalize err2 = err2G at hVP_def hes_split_err ⊢
  generalize msgPoly = msgPolyG at hVP_def hmsg_slots ⊢
  -- Step P9 (`+0x28c4..+0x2980`) + P10 (`+0x2980..+0x2ac0`)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p9_phase (inv := invG) (err2 := err2G) (msgPoly := msgPolyG)
      hcode hsp_al hsp8 hx19_8 hx20_8 fun rb9 hsp9' hx19_9' hx24_9 => ?_)
  rw [hVP_def]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p10_phase (vPoly := vPoly) hcode hro_3bb0 hsp_al hsp9' hx19_9' fun rb10 hsp10 hx24_p10 => ?_)
  have hct2_len : (mlkem768Encaps2List es ek).length = 128 := by
    rw [← hct_eq]; simp [neonCompressSerialize4]
  rw [hct_eq]
  have hbupd_all := encaps2_frame_bupd sp (es.take 1536) (es.drop 2048) (mlkem768Encaps2List es ek)
    (polyPairFn err2G) (polyPairFn msgPolyG) (polyPairFn vPoly)
    hsp_va (by simp [hesLen]) (by simp [hesLen]) hct2_len
  have hx24_all : rb10.x24 = rb0.x24 ∧ rb10.x25 = rb0.x25 ∧ rb10.x26 = rb0.x26 ∧ rb10.x27 = rb0.x27 :=
    ⟨hx24_p10.1.trans (hx24_9.1.trans hx24_8.1),
     hx24_p10.2.1.trans (hx24_9.2.1.trans hx24_8.2.1),
     hx24_p10.2.2.1.trans (hx24_9.2.2.1.trans hx24_8.2.2.1),
     hx24_p10.2.2.2.trans (hx24_9.2.2.2.trans hx24_8.2.2.2)⟩
  refine AtomSep.Reaches.bupd_left
    (Entails.trans (by sep_perm)
      (Entails.trans
        (sepConj_mono_left
          (ctx ∗ regsOwn rb10 ∗ StackBelow sp (cap - 6128) ∗ calleeSaveFrame spCS rb0 ∗
           ptsTo sretPtr .full (mlkem768Encaps2List es ek) ∗
           ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R)
          hbupd_all)
        (AtomSep.bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm) (hcont rb10 hsp_va hsp_al hsp10 hx24_all)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P9P10
