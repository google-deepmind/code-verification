/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Phases `P1..P3` (`+0x04b8 .. +0x0710`) of `mlkem768::incremental::encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA`)

Verifies the three 16-iteration NEON 12-bit polynomial deserialization loops (`P1`, `P2`, `P3`)
and their three `memcpy` calls (`+0x051c`, `+0x0610`, `+0x070c`) populating `tHat[0..2]` on the
stack at `[sp + 0x0f70 .. 0x1570)` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes128_length)
open Carbon (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  emp ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw)
open LibsignalBinary.Generated.Crypto (cst16_off3b70Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec pairSlots_eq_ptsTo poly16ToBytes poly16ToBytes_length
  deser12HalfVec deser12_chunk_eq_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom encaps2_bytes_len bind_regs2 calleeSaveFrame with_subAtom
  uninitSlots ptsToUninit_eq_uninitSlots zeroSlots16 zeroSlots16_eq_ptsTo
  uninitSlots32 pairSlots32 ptsToUninit_eq_uninitSlots32 pairSlots32_eq_pairSlots pairSlots32_congr
  step_prologue_p0
)

/-! ## 1. Sub-Atom Slices (`P1..P3`) & `ek` 24-Byte Slot Splitting -/

@[expose] def segP1 : Carbon.ObjLink.CodeAtom := subAtom 4 (slice_sub_atom% encaps2Atom 0x04b8 0x0064)
@[expose] def segP2 : Carbon.ObjLink.CodeAtom := subAtom 5 (slice_sub_atom% encaps2Atom 0x0520 0x00f0)
@[expose] def segP3 : Carbon.ObjLink.CodeAtom := subAtom 6 (slice_sub_atom% encaps2Atom 0x0614 0x00f8)

set_option maxRecDepth 4096 in
theorem segP1_len : segP1.bytes.length = 0x0064 := rfl
theorem segP1_norel : segP1.relocs = [] := rfl
theorem segP1_al : Nat.max segP1.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
theorem segP2_len : segP2.bytes.length = 0x00f0 := rfl
theorem segP2_norel : segP2.relocs = [] := rfl
theorem segP2_al : Nat.max segP2.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
theorem segP3_len : segP3.bytes.length = 0x00f8 := rfl
theorem segP3_norel : segP3.relocs = [] := rfl
theorem segP3_al : Nat.max segP3.align 4 % 4 = 0 := rfl

set_option maxRecDepth 65536 in
theorem subslice_p1 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP1 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x04b8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x04b8) (len := 0x0064) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
theorem subslice_p2 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP2 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0520#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0520) (len := 0x00f0) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
theorem subslice_p3 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP3 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0614#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0614) (len := 0x00f8) rfl (hbnd := by rw [encaps2_bytes_len]; decide)

@[expose] def ekSlots24 (dq : Dfrac) (ekSlice : List (BitVec 8)) : Nat → BitVec 64 → Nat → SepProp
  | 0, _, _ => emp
  | rem + 1, ptr, off =>
    ptsTo ptr dq (Carbon.Pure.readSlice ekSlice off 24) ∗
      ekSlots24 dq ekSlice rem (ptr + 24#64) (off + 24)

theorem ptsTo_eq_ekSlots24 (dq : Dfrac) (ekSlice : List (BitVec 8))
    (base : BitVec 64) (hlen : ekSlice.length = 384) :
    ptsTo base dq ekSlice = ekSlots24 dq ekSlice 16 base 0 := by
  have hgen : ∀ (rem off : Nat) (ptr : BitVec 64),
      off + 24 * rem ≤ 384 →
      ptsTo ptr dq (Carbon.Pure.readSlice ekSlice off (24 * rem)) =
        ekSlots24 dq ekSlice rem ptr off := by
    intro rem
    induction rem with
    | zero => intro off ptr _; simp [ekSlots24, Carbon.Pure.readSlice]
    | succ k ih =>
      intro off ptr hoff
      have hmul : 24 * (k + 1) = 24 + 24 * k := by omega
      have hsl : Carbon.Pure.readSlice ekSlice off (24 * (k + 1)) =
          Carbon.Pure.readSlice ekSlice off 24 ++ Carbon.Pure.readSlice ekSlice (off + 24) (24 * k) := by
        unfold Carbon.Pure.readSlice
        rw [hmul, ← List.take_append_drop 24 ((ekSlice.drop off).take (24 + 24 * k)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
            Nat.add_sub_cancel_left]
      have hl1 : (Carbon.Pure.readSlice ekSlice off 24).length = 24 :=
        Carbon.Pure.readSlice_length (by omega)
      have hl2 : (Carbon.Pure.readSlice ekSlice (off + 24) (24 * k)).length = 24 * k :=
        Carbon.Pure.readSlice_length (by omega)
      rw [hsl, ptsTo_append (by omega), hl1, show BitVec.ofNat 64 24 = 24#64 from rfl,
          ih (off + 24) (ptr + 24#64) (by omega)]
      rfl
  have hall : Carbon.Pure.readSlice ekSlice 0 (24 * 16) = ekSlice := by
    unfold Carbon.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by omega)
  conv_lhs => rw [← hall]
  exact hgen 16 0 base (by omega)

private theorem readSlice_nested_24 {ekSlice : List (BitVec 8)} {c sub len : Nat}
    (_hc : c < 16) (_hlen : ekSlice.length = 384) (hsub : sub + len ≤ 24) :
    Carbon.Pure.readSlice (Carbon.Pure.readSlice ekSlice (24 * c) 24) sub len =
      Carbon.Pure.readSlice ekSlice (24 * c + sub) len := by
  unfold Carbon.Pure.readSlice
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem zeroExtend64_zeroExtend128 (w : BitVec 32) :
    (w.zeroExtend 64).zeroExtend 128 = w.zeroExtend 128 := by
  simp [BitVec.zeroExtend]

@[expose] def tHatPairFn (ekSlice : List (BitVec 8)) (c : Nat) : BitVec 128 × BitVec 128 :=
  let tHat : Poly16 := (byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)
  (PolyVec128 tHat ⟨(2 * c) % 32, by omega⟩, PolyVec128 tHat ⟨(2 * c + 1) % 32, by omega⟩)

theorem pairSlots32_tHat_eq_ptsTo (base : BitVec 64) (ekSlice : List (BitVec 8))
    (hva : base.toNat + 512 ≤ 2 ^ 64) :
    pairSlots32 16 base (tHatPairFn ekSlice) =
      ptsTo base .full (poly16ToBytes ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·))) := by
  rw [pairSlots32_eq_pairSlots, pairSlots_eq_ptsTo 16 base _ hva]
  rfl

private theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

/-! ## 2. `P1`, `P2`, and `P3` Loop Iterations & 16-Chunk Induction -/

private theorem step_p1_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    {c : Nat} {rb : MachineRegs} {ekPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384)
    (hx1 : rb.x1 = ekPtr) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx9 : rb.x9 = outBase)
    (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x1 = ekPtr + 24#64 →
      rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) → rb1.x9 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      rb1.simd.v1 = dup4x32 0xfffc0000#32 → rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP1.id + 0#64)
        (CodeAtomLoaded segP1 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x1 = ekPtr + 24#64 →
      rb1.x8 = 0x200#64 → rb1.x9 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP1.id + 0x0048#64)
        (CodeAtomLoaded segP1 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP1.id + 0#64)
      (CodeAtomLoaded segP1 pl ∗ regsOwn rb ∗
        ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  subst hx1 hx9
  have hch_len : (Carbon.Pure.readSlice ekSlice (24 * c) 24).length = 24 :=
    Carbon.Pure.readSlice_length (by omega)
  rw [← hx8]
  sym_encaps2_seg segP1 segP1_len segP1_norel segP1_al to 0x0044
  have hdeser := deser12_chunk_eq_polyVec128 ekSlice c hc hekLen
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have ht1 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c, by omega⟩ =
      (tHatPairFn ekSlice c).1 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod0.symm
  have ht2 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c + 1, by omega⟩ =
      (tHatPairFn ekSlice c).2 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod1.symm
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge
      have hc15 : c = 15 := by omega
      subst hc15
      simp [hx8] at hb
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8, bv_mul32_succ]) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl)
        (by subst hrb1; exact hv1) (by subst hrb1; exact hv3))
    simp +zetaDelta only [hx8, hv1, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame
  · have hc15 : c = 15 := by
      by_contra hne
      have hlt : c + 1 < 16 := by omega
      rw [hx8, bv_mul32_succ] at hb
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8]; subst hc15; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl)
        (by subst hrb1; exact hv3))
    simp +zetaDelta only [hx8, hv1, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame

theorem step_p1_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    (hekLen : ekSlice.length = 384)
    (rem c : Nat) {rb : MachineRegs} {ekCur outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsum : c + rem = 16) (hge : rem ≥ 1)
    (hx1 : rb.x1 = ekCur) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx9 : rb.x9 = outBase)
    (hv1 : rb.simd.v1 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x9 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 → rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP1.id + 0x0048#64)
        (CodeAtomLoaded segP1 pl ∗ regsOwn rb1 ∗
          ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
          pairSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) (fun i => tHatPairFn ekSlice (c + i)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP1.id + 0#64)
      (CodeAtomLoaded segP1 pl ∗ regsOwn rb ∗
        ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
        uninitSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) ∗ R) post := by
  induction rem generalizing c rb ekCur R with
  | zero => exact absurd hge (by omega)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [ekSlots24, uninitSlots32]
    refine Reaches.mono_pre (by sep_perm)
      (step_p1_iter (dqEk := dqEk) (rb := rb)
        (R := ekSlots24 dqEk ekSlice k (ekCur + 24#64) (24 * c + 24) ∗
              uninitSlots32 k ((outBase + BitVec.ofNat 64 (32 * c)) + 32#64) ∗ R)
        hc hekLen hx1 hx8 hx9 hv1 hv3
        (fun _ rb1 hsp1 hx1_1 hx8_1 hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hx30_1 hv1_1 hv3_1 => ?_)
        (fun _ rb1 hsp1 _ _ hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hx30_1 hv3_1 => ?_))
    · have hk_ge : k ≥ 1 := by omega
      have hadd_dst : (outBase + BitVec.ofNat 64 (32 * c)) + 32#64 =
          outBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hoff : 24 * c + 24 = 24 * (c + 1) := by omega
      have hfn : (fun i => tHatPairFn ekSlice (c + (i + 1))) = (fun i => tHatPairFn ekSlice (c + 1 + i)) := by
        funext i; exact congrArg (tHatPairFn ekSlice) (by omega)
      rw [hadd_dst, hoff]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1) (rb := rb1) (ekCur := ekCur + 24#64)
          (R := ptsTo ekCur dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
                ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R)
          (by omega) hk_ge hx1_1 hx8_1 hx9_1 hv1_1 hv3_1
          fun rb2 hsp2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx24_2 hx30_2 hv3_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) hx9_2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1)
        (hx21_2.trans hx21_1) (hx22_2.trans hx22_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
        (hx30_2.trans hx30_1) hv3_2
      dsimp only [ekSlots24, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_dst, hoff, hfn] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hx30_1 hv3_1
      dsimp only [ekSlots24, pairSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

private theorem step_p2_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    {c : Nat} {rb : MachineRegs} {ekPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384)
    (hx22 : rb.x22 = ekPtr) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx23 : rb.x23 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x22 = ekPtr + 24#64 →
      rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) → rb1.x23 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP2.id + 0x0090#64)
        (CodeAtomLoaded segP2 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x22 = ekPtr + 24#64 →
      rb1.x8 = 0x200#64 → rb1.x23 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      Reaches onExit (pl.atomAddr segP2.id + 0x00d8#64)
        (CodeAtomLoaded segP2 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP2.id + 0x0090#64)
      (CodeAtomLoaded segP2 pl ∗ regsOwn rb ∗
        ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  subst hx22 hx23
  have hch_len : (Carbon.Pure.readSlice ekSlice (24 * c) 24).length = 24 :=
    Carbon.Pure.readSlice_length (by omega)
  rw [← hx8]
  sym_encaps2_seg segP2 segP2_len segP2_norel segP2_al to 0x00d4
  have hdeser := deser12_chunk_eq_polyVec128 ekSlice c hc hekLen
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have ht1 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c, by omega⟩ =
      (tHatPairFn ekSlice c).1 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod0.symm
  have ht2 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c + 1, by omega⟩ =
      (tHatPairFn ekSlice c).2 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod1.symm
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge
      have hc15 : c = 15 := by omega
      subst hc15
      simp [hx8] at hb
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8, bv_mul32_succ]) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl)
        (by subst hrb1; exact hv0) (by subst hrb1; exact hv3))
    simp +zetaDelta only [hx8, hv0, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame
  · have hc15 : c = 15 := by
      by_contra hne
      have hlt : c + 1 < 16 := by omega
      rw [hx8, bv_mul32_succ] at hb
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8]; subst hc15; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl))
    simp +zetaDelta only [hx8, hv0, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame

theorem step_p2_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    (hekLen : ekSlice.length = 384)
    (rem c : Nat) {rb : MachineRegs} {ekCur outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsum : c + rem = 16) (hge : rem ≥ 1)
    (hx22 : rb.x22 = ekCur) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx23 : rb.x23 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x23 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      Reaches onExit (pl.atomAddr segP2.id + 0x00d8#64)
        (CodeAtomLoaded segP2 pl ∗ regsOwn rb1 ∗
          ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
          pairSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) (fun i => tHatPairFn ekSlice (c + i)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP2.id + 0x0090#64)
      (CodeAtomLoaded segP2 pl ∗ regsOwn rb ∗
        ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
        uninitSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) ∗ R) post := by
  induction rem generalizing c rb ekCur R with
  | zero => exact absurd hge (by omega)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [ekSlots24, uninitSlots32]
    refine Reaches.mono_pre (by sep_perm)
      (step_p2_iter (dqEk := dqEk) (rb := rb)
        (R := ekSlots24 dqEk ekSlice k (ekCur + 24#64) (24 * c + 24) ∗
              uninitSlots32 k ((outBase + BitVec.ofNat 64 (32 * c)) + 32#64) ∗ R)
        hc hekLen hx22 hx8 hx23 hv0 hv3
        (fun _ rb1 hsp1 hx22_1 hx8_1 hx23_1 hx19_1 hx20_1 hx21_1 hx24_1 hx30_1 hv0_1 hv3_1 => ?_)
        (fun _ rb1 hsp1 _ _ hx23_1 hx19_1 hx20_1 hx21_1 hx24_1 hx30_1 => ?_))
    · have hk_ge : k ≥ 1 := by omega
      have hadd_dst : (outBase + BitVec.ofNat 64 (32 * c)) + 32#64 =
          outBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hoff : 24 * c + 24 = 24 * (c + 1) := by omega
      have hfn : (fun i => tHatPairFn ekSlice (c + (i + 1))) = (fun i => tHatPairFn ekSlice (c + 1 + i)) := by
        funext i; exact congrArg (tHatPairFn ekSlice) (by omega)
      rw [hadd_dst, hoff]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1) (rb := rb1) (ekCur := ekCur + 24#64)
          (R := ptsTo ekCur dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
                ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R)
          (by omega) hk_ge hx22_1 hx8_1 hx23_1 hv0_1 hv3_1
          fun rb2 hsp2 hx23_2 hx19_2 hx20_2 hx21_2 hx24_2 hx30_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) hx23_2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1)
        (hx21_2.trans hx21_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
        (hx30_2.trans hx30_1)
      dsimp only [ekSlots24, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_dst, hoff, hfn] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx23_1 hx19_1 hx20_1 hx21_1 hx24_1 hx30_1
      dsimp only [ekSlots24, pairSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

private theorem step_p3_iter {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    {c : Nat} {rb : MachineRegs} {ekPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hekLen : ekSlice.length = 384)
    (hx9 : rb.x9 = ekPtr) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx21 : rb.x21 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont_next : c + 1 < 16 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x9 = ekPtr + 24#64 →
      rb1.x8 = BitVec.ofNat 64 (32 * (c + 1)) → rb1.x21 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP3.id + 0x0094#64)
        (CodeAtomLoaded segP3 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post)
    (hcont_done : c = 15 → ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x9 = ekPtr + 24#64 →
      rb1.x8 = 0x200#64 → rb1.x21 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      Reaches onExit (pl.atomAddr segP3.id + 0x00dc#64)
        (CodeAtomLoaded segP3 pl ∗ regsOwn rb1 ∗
          ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP3.id + 0x0094#64)
      (CodeAtomLoaded segP3 pl ∗ regsOwn rb ∗
        ptsTo ekPtr dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post := by
  subst hx9 hx21
  have hch_len : (Carbon.Pure.readSlice ekSlice (24 * c) 24).length = 24 :=
    Carbon.Pure.readSlice_length (by omega)
  rw [← hx8]
  sym_encaps2_seg segP3 segP3_len segP3_norel segP3_al to 0x00d8
  have hdeser := deser12_chunk_eq_polyVec128 ekSlice c hc hekLen
  have hmod0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have ht1 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c, by omega⟩ =
      (tHatPairFn ekSlice c).1 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod0.symm
  have ht2 : PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c + 1, by omega⟩ =
      (tHatPairFn ekSlice c).2 := by
    dsimp only [tHatPairFn]; congr 1; ext; exact hmod1.symm
  sym_branch hb
  · have hc_lt : c + 1 < 16 := by
      by_contra hge
      have hc15 : c = 15 := by omega
      subst hc15
      simp [hx8] at hb
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_next hc_lt rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8, bv_mul32_succ]) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl)
        (by subst hrb1; exact hv0) (by subst hrb1; exact hv3))
    simp +zetaDelta only [hx8, hv0, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame
  · have hc15 : c = 15 := by
      by_contra hne
      have hlt : c + 1 < 16 := by omega
      rw [hx8, bv_mul32_succ] at hb
      have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
      exact absurd hb (by simp [hne_bv])
    apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_
      (hcont_done hc15 rb1
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rw [hx8]; subst hc15; rfl) (by subst hrb1; rfl)
        (by subst hrb1; rfl) (by subst hrb1; rfl)
        (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩) (by subst hrb1; rfl))
    simp +zetaDelta only [hx8, hv0, hv3, zeroExtend64_zeroExtend128,
      readSlice_nested_24 hc hekLen (by decide : 0 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 8 + 4 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 12 + 8 ≤ 24),
      readSlice_nested_24 hc hekLen (by decide : 20 + 4 ≤ 24),
      Nat.add_zero]
    rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, ht1, ht2]
    sep_frame

theorem step_p3_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)}
    (hekLen : ekSlice.length = 384)
    (rem c : Nat) {rb : MachineRegs} {ekCur outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsum : c + rem = 16) (hge : rem ≥ 1)
    (hx9 : rb.x9 = ekCur) (hx8 : rb.x8 = BitVec.ofNat 64 (32 * c)) (hx21 : rb.x21 = outBase)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb.sp → rb1.x21 = outBase →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.x30 = rb.x30 →
      Reaches onExit (pl.atomAddr segP3.id + 0x00dc#64)
        (CodeAtomLoaded segP3 pl ∗ regsOwn rb1 ∗
          ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
          pairSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) (fun i => tHatPairFn ekSlice (c + i)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr segP3.id + 0x0094#64)
      (CodeAtomLoaded segP3 pl ∗ regsOwn rb ∗
        ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
        uninitSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) ∗ R) post := by
  induction rem generalizing c rb ekCur R with
  | zero => exact absurd hge (by omega)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [ekSlots24, uninitSlots32]
    refine Reaches.mono_pre (by sep_perm)
      (step_p3_iter (dqEk := dqEk) (rb := rb)
        (R := ekSlots24 dqEk ekSlice k (ekCur + 24#64) (24 * c + 24) ∗
              uninitSlots32 k ((outBase + BitVec.ofNat 64 (32 * c)) + 32#64) ∗ R)
        hc hekLen hx9 hx8 hx21 hv0 hv3
        (fun _ rb1 hsp1 hx9_1 hx8_1 hx21_1 hx19_1 hx20_1 hx24_1 hx30_1 hv0_1 hv3_1 => ?_)
        (fun _ rb1 hsp1 _ _ hx21_1 hx19_1 hx20_1 hx24_1 hx30_1 => ?_))
    · have hk_ge : k ≥ 1 := by omega
      have hadd_dst : (outBase + BitVec.ofNat 64 (32 * c)) + 32#64 =
          outBase + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      have hoff : 24 * c + 24 = 24 * (c + 1) := by omega
      have hfn : (fun i => tHatPairFn ekSlice (c + (i + 1))) = (fun i => tHatPairFn ekSlice (c + 1 + i)) := by
        funext i; exact congrArg (tHatPairFn ekSlice) (by omega)
      rw [hadd_dst, hoff]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1) (rb := rb1) (ekCur := ekCur + 24#64)
          (R := ptsTo ekCur dqEk (Carbon.Pure.readSlice ekSlice (24 * c) 24) ∗
                ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R)
          (by omega) hk_ge hx9_1 hx8_1 hx21_1 hv0_1 hv3_1
          fun rb2 hsp2 hx21_2 hx19_2 hx20_2 hx24_2 hx30_2 => ?_)
      have hGoal := hcont rb2 (hsp2.trans hsp1) hx21_2 (hx19_2.trans hx19_1) (hx20_2.trans hx20_1)
        ⟨hx24_2.1.trans hx24_1.1, hx24_2.2.1.trans hx24_1.2.1,
         hx24_2.2.2.1.trans hx24_1.2.2.1, hx24_2.2.2.2.trans hx24_1.2.2.2⟩
        (hx30_2.trans hx30_1)
      dsimp only [ekSlots24, pairSlots32] at hGoal
      simp only [Nat.add_zero] at hGoal
      rw [hadd_dst, hoff, hfn] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hsp1 hx21_1 hx19_1 hx20_1 hx24_1 hx30_1
      dsimp only [ekSlots24, pairSlots32] at hGoal ⊢
      simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal


end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA
