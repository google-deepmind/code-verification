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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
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
open AtomSep.Pure (leBytes128_length)
open AtomSep (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  emp ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw)
open LibsignalBinary.Generated.Crypto (cst16_off3b70Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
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

@[expose] def segP1 : AtomSep.ObjLink.CodeAtom := subAtom 4 (slice_sub_atom% encaps2Atom 0x04b8 0x0064)
@[expose] def segP2 : AtomSep.ObjLink.CodeAtom := subAtom 5 (slice_sub_atom% encaps2Atom 0x0520 0x00f0)
@[expose] def segP3 : AtomSep.ObjLink.CodeAtom := subAtom 6 (slice_sub_atom% encaps2Atom 0x0614 0x00f8)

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
    ptsTo ptr dq (AtomSep.Pure.readSlice ekSlice off 24) ∗
      ekSlots24 dq ekSlice rem (ptr + 24#64) (off + 24)

theorem ptsTo_eq_ekSlots24 (dq : Dfrac) (ekSlice : List (BitVec 8))
    (base : BitVec 64) (hlen : ekSlice.length = 384) :
    ptsTo base dq ekSlice = ekSlots24 dq ekSlice 16 base 0 := by
  have hgen : ∀ (rem off : Nat) (ptr : BitVec 64),
      off + 24 * rem ≤ 384 →
      ptsTo ptr dq (AtomSep.Pure.readSlice ekSlice off (24 * rem)) =
        ekSlots24 dq ekSlice rem ptr off := by
    intro rem
    induction rem with
    | zero => intro off ptr _; simp [ekSlots24, AtomSep.Pure.readSlice]
    | succ k ih =>
      intro off ptr hoff
      have hmul : 24 * (k + 1) = 24 + 24 * k := by omega
      have hsl : AtomSep.Pure.readSlice ekSlice off (24 * (k + 1)) =
          AtomSep.Pure.readSlice ekSlice off 24 ++ AtomSep.Pure.readSlice ekSlice (off + 24) (24 * k) := by
        unfold AtomSep.Pure.readSlice
        rw [hmul, ← List.take_append_drop 24 ((ekSlice.drop off).take (24 + 24 * k)),
            List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
            Nat.add_sub_cancel_left]
      have hl1 : (AtomSep.Pure.readSlice ekSlice off 24).length = 24 :=
        AtomSep.Pure.readSlice_length (by omega)
      have hl2 : (AtomSep.Pure.readSlice ekSlice (off + 24) (24 * k)).length = 24 * k :=
        AtomSep.Pure.readSlice_length (by omega)
      rw [hsl, ptsTo_append (by omega), hl1, show BitVec.ofNat 64 24 = 24#64 from rfl,
          ih (off + 24) (ptr + 24#64) (by omega)]
      rfl
  have hall : AtomSep.Pure.readSlice ekSlice 0 (24 * 16) = ekSlice := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_zero]; exact List.take_of_length_le (by omega)
  conv_lhs => rw [← hall]
  exact hgen 16 0 base (by omega)

private theorem readSlice_nested_24 {ekSlice : List (BitVec 8)} {c sub len : Nat}
    (_hc : c < 16) (_hlen : ekSlice.length = 384) (hsub : sub + len ≤ 24) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice ekSlice (24 * c) 24) sub len =
      AtomSep.Pure.readSlice ekSlice (24 * c + sub) len := by
  unfold AtomSep.Pure.readSlice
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

/-! ## 2. Unified `P1`, `P2`, and `P3` 16-Chunk Loop Induction -/

private theorem step_deser_loop_gen {onExit : ProcessOutcome → Prop}
    {seg : AtomSep.ObjLink.CodeAtom} {loopOff exitOff : BitVec 64}
    {pl : LinkPlacement} {dqEk : Dfrac} {ekSlice : List (BitVec 8)} {outBase : BitVec 64}
    {post : BitVec 64 → SepProp}
    (Inv : Nat → BitVec 64 → MachineRegs → Prop) (ExitInv : MachineRegs → Prop)
    (hstep : ∀ {c : Nat} {rb : MachineRegs} {ekPtr : BitVec 64} {R : SepProp},
      c < 16 → Inv c ekPtr rb →
      (c + 1 < 16 → ∀ rb1, Inv (c + 1) (ekPtr + 24#64) rb1 →
        Reaches onExit (pl.atomAddr seg.id + loopOff)
          (CodeAtomLoaded seg pl ∗ regsOwn rb1 ∗
            ptsTo ekPtr dqEk (AtomSep.Pure.readSlice ekSlice (24 * c) 24) ∗
            ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R) post) →
      (c = 15 → ∀ rb1, ExitInv rb1 →
        Reaches onExit (pl.atomAddr seg.id + exitOff)
          (CodeAtomLoaded seg pl ∗ regsOwn rb1 ∗
            ptsTo ekPtr dqEk (AtomSep.Pure.readSlice ekSlice (24 * c) 24) ∗
            ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R) post) →
      Reaches onExit (pl.atomAddr seg.id + loopOff)
        (CodeAtomLoaded seg pl ∗ regsOwn rb ∗
          ptsTo ekPtr dqEk (AtomSep.Pure.readSlice ekSlice (24 * c) 24) ∗
          ptsToUninit (outBase + BitVec.ofNat 64 (32 * c)) 32 ∗ R) post)
    (rem c : Nat) {rb : MachineRegs} {ekCur : BitVec 64}
    {R : SepProp}
    (hsum : c + rem = 16) (hge : rem ≥ 1) (hinv : Inv c ekCur rb)
    (hcont : ∀ rb1, ExitInv rb1 →
      Reaches onExit (pl.atomAddr seg.id + exitOff)
        (CodeAtomLoaded seg pl ∗ regsOwn rb1 ∗
          ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
          pairSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) (fun i => tHatPairFn ekSlice (c + i)) ∗
          R) post) :
    Reaches onExit (pl.atomAddr seg.id + loopOff)
      (CodeAtomLoaded seg pl ∗ regsOwn rb ∗
        ekSlots24 dqEk ekSlice rem ekCur (24 * c) ∗
        uninitSlots32 rem (outBase + BitVec.ofNat 64 (32 * c)) ∗ R) post := by
  induction rem generalizing c rb ekCur R with
  | zero => exact absurd hge (by omega)
  | succ k ih =>
    have hc : c < 16 := by omega
    dsimp only [ekSlots24, uninitSlots32]
    refine Reaches.mono_pre (by sep_perm)
      (hstep (rb := rb) (ekPtr := ekCur)
        (R := ekSlots24 dqEk ekSlice k (ekCur + 24#64) (24 * c + 24) ∗
              uninitSlots32 k ((outBase + BitVec.ofNat 64 (32 * c)) + 32#64) ∗ R)
        hc hinv
        (fun _ rb1 hinv1 => ?_) (fun _ rb1 hexit1 => ?_))
    · have hk_ge : k ≥ 1 := by omega
      have hadd_dst : (outBase + BitVec.ofNat 64 (32 * c)) + 32#64 =
          outBase + BitVec.ofNat 64 (32 * (c + 1)) := by rw [BitVec.add_assoc, bv_mul32_succ]
      have hoff : 24 * c + 24 = 24 * (c + 1) := by omega
      have hfn : (fun i => tHatPairFn ekSlice (c + (i + 1))) = (fun i => tHatPairFn ekSlice (c + 1 + i)) := by
        funext i; exact congrArg (tHatPairFn ekSlice) (by omega)
      rw [hadd_dst, hoff]
      refine Reaches.mono_pre (by sep_perm)
        (ih (c + 1) (rb := rb1) (ekCur := ekCur + 24#64)
          (R := ptsTo ekCur dqEk (AtomSep.Pure.readSlice ekSlice (24 * c) 24) ∗
                ptsTo (outBase + BitVec.ofNat 64 (32 * c)) .full
                  (leBytes128 (tHatPairFn ekSlice c).1 ++ leBytes128 (tHatPairFn ekSlice c).2) ∗ R)
          (by omega) hk_ge hinv1 fun rb2 hexit2 => ?_)
      have hGoal := hcont rb2 hexit2
      dsimp only [ekSlots24, pairSlots32] at hGoal; simp only [Nat.add_zero] at hGoal
      rw [hadd_dst, hoff, hfn] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal
    · have hk0 : k = 0 := by omega
      subst hk0
      have hGoal := hcont rb1 hexit1
      dsimp only [ekSlots24, pairSlots32] at hGoal ⊢; simp only [Nat.add_zero] at hGoal
      exact Reaches.mono_pre (by sep_perm) hGoal

private theorem tHatPairFn_eq {ekSlice : List (BitVec 8)} {c : Nat} (hc : c < 16) :
    PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c, by omega⟩ =
      (tHatPairFn ekSlice c).1 ∧
    PolyVec128 ((byteDecodeRaw 12 ekSlice).map (BitVec.ofNat 16 ·)) ⟨2 * c + 1, by omega⟩ =
      (tHatPairFn ekSlice c).2 := by
  refine ⟨?_, ?_⟩ <;> (dsimp only [tHatPairFn]; congr 1; ext; exact (Nat.mod_eq_of_lt (by omega)).symm)

private theorem c_lt_of_ne_512 {c : Nat} {x8 : BitVec 64} (hc : c < 16)
    (hx8 : x8 = BitVec.ofNat 64 (32 * c)) (hb : (x8 + 32#64 != 512#64) = true) : c + 1 < 16 := by
  by_contra hge
  have hc15 : c = 15 := by omega
  subst hc15; rw [hx8] at hb; exact absurd hb (by decide)

private theorem c_eq_15_of_eq_512 {c : Nat} {x8 : BitVec 64} (hc : c < 16)
    (hx8 : x8 = BitVec.ofNat 64 (32 * c)) (hb : (x8 + 32#64 != 512#64) = false) : c = 15 := by
  by_contra hne; rw [hx8, bv_mul32_succ] at hb
  have hne_bv : BitVec.ofNat 64 (32 * (c + 1)) ≠ 512#64 := by
    intro heq; have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega
  exact absurd hb (by simp [hne_bv])

local macro "close_ek_deser_frame " ek:ident hc:ident hekLen:ident hout:term:max hx8:term:max hvMask:term:max hv3:term:max : tactic =>
  `(tactic| (
      have hdeser := deser12_chunk_eq_polyVec128 $ek _ $hc $hekLen
      have htp := tHatPairFn_eq (ekSlice := $ek) $hc
      simp +zetaDelta only [$hout:term, $hx8:term, $hvMask:term, $hv3:term, zeroExtend64_zeroExtend128,
        readSlice_nested_24 $hc $hekLen (by decide : 0 + 8 ≤ 24),
        readSlice_nested_24 $hc $hekLen (by decide : 8 + 4 ≤ 24),
        readSlice_nested_24 $hc $hekLen (by decide : 12 + 8 ≤ 24),
        readSlice_nested_24 $hc $hekLen (by decide : 20 + 4 ≤ 24),
        Nat.add_zero]
      rw [← deser12HalfVec, ← deser12HalfVec, hdeser.1, hdeser.2, htp.1, htp.2]
      sep_frame))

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
  let Keep (r : MachineRegs) : Prop :=
    r.sp = rb.sp ∧ r.x9 = outBase ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
    r.x22 = rb.x22 ∧ r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧
    r.x30 = rb.x30 ∧ r.simd.v3 = cst3b70Vec
  refine step_deser_loop_gen (seg := segP1) (loopOff := 0#64) (exitOff := 0x0048#64)
    (fun k ek r => Keep r ∧ r.x1 = ek ∧ r.x8 = BitVec.ofNat 64 (32 * k) ∧
      r.simd.v1 = dup4x32 0xfffc0000#32) Keep
    ?_ rem c hsum hge
    ⟨⟨rfl, hx9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv3⟩, hx1, hx8, hv1⟩
    (fun rb1 ⟨hsp, h9, h19, h20, h21, h22, h24, h25, h26, h27, h30, hv3'⟩ =>
      hcont rb1 hsp h9 h19 h20 h21 h22 ⟨h24, h25, h26, h27⟩ h30 hv3')
  intro k r ekPtr R' hk ⟨⟨hsp, h9, h19, h20, h21, h22, h24, h25, h26, h27, h30, hv3'⟩, h1, h8, hv1'⟩ hnext hdone
  subst h1; rw [← h9, ← h8]
  have hch_len : (AtomSep.Pure.readSlice ekSlice (24 * k) 24).length = 24 := AtomSep.Pure.readSlice_length (by omega)
  sym_encaps2_seg segP1 segP1_len segP1_norel segP1_al to 0x0044
  sym_branch hb
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hnext (c_lt_of_ne_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨⟨hsp, h9, h19, h20, h21, h22, h24, h25, h26, h27, h30, hv3'⟩, rfl, by rw [h8, bv_mul32_succ], hv1'⟩))
    close_ek_deser_frame ekSlice hk hekLen h9 h8 hv1' hv3'
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hdone (c_eq_15_of_eq_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨hsp, h9, h19, h20, h21, h22, h24, h25, h26, h27, h30, hv3'⟩))
    close_ek_deser_frame ekSlice hk hekLen h9 h8 hv1' hv3'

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
  let Keep (r : MachineRegs) : Prop :=
    r.sp = rb.sp ∧ r.x23 = outBase ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
    r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x30 = rb.x30
  refine step_deser_loop_gen (seg := segP2) (loopOff := 0x0090#64) (exitOff := 0x00d8#64)
    (fun k ek r => Keep r ∧ r.x22 = ek ∧ r.x8 = BitVec.ofNat 64 (32 * k) ∧
      r.simd.v0 = dup4x32 0xfffc0000#32 ∧ r.simd.v3 = cst3b70Vec) Keep
    ?_ rem c hsum hge
    ⟨⟨rfl, hx23, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hx22, hx8, hv0, hv3⟩
    (fun rb1 ⟨hsp, h23, h19, h20, h21, h24, h25, h26, h27, h30⟩ =>
      hcont rb1 hsp h23 h19 h20 h21 ⟨h24, h25, h26, h27⟩ h30)
  intro k r ekPtr R' hk ⟨⟨hsp, h23, h19, h20, h21, h24, h25, h26, h27, h30⟩, h22, h8, hv0', hv3'⟩ hnext hdone
  subst h22; rw [← h23, ← h8]
  have hch_len : (AtomSep.Pure.readSlice ekSlice (24 * k) 24).length = 24 := AtomSep.Pure.readSlice_length (by omega)
  sym_encaps2_seg segP2 segP2_len segP2_norel segP2_al to 0x00d4
  sym_branch hb
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hnext (c_lt_of_ne_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨⟨hsp, h23, h19, h20, h21, h24, h25, h26, h27, h30⟩, rfl, by rw [h8, bv_mul32_succ], hv0', hv3'⟩))
    close_ek_deser_frame ekSlice hk hekLen h23 h8 hv0' hv3'
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hdone (c_eq_15_of_eq_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨hsp, h23, h19, h20, h21, h24, h25, h26, h27, h30⟩))
    close_ek_deser_frame ekSlice hk hekLen h23 h8 hv0' hv3'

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
  let Keep (r : MachineRegs) : Prop :=
    r.sp = rb.sp ∧ r.x21 = outBase ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧
    r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x30 = rb.x30
  refine step_deser_loop_gen (seg := segP3) (loopOff := 0x0094#64) (exitOff := 0x00dc#64)
    (fun k ek r => Keep r ∧ r.x9 = ek ∧ r.x8 = BitVec.ofNat 64 (32 * k) ∧
      r.simd.v0 = dup4x32 0xfffc0000#32 ∧ r.simd.v3 = cst3b70Vec) Keep
    ?_ rem c hsum hge
    ⟨⟨rfl, hx21, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hx9, hx8, hv0, hv3⟩
    (fun rb1 ⟨hsp, h21, h19, h20, h24, h25, h26, h27, h30⟩ =>
      hcont rb1 hsp h21 h19 h20 ⟨h24, h25, h26, h27⟩ h30)
  intro k r ekPtr R' hk ⟨⟨hsp, h21, h19, h20, h24, h25, h26, h27, h30⟩, h9, h8, hv0', hv3'⟩ hnext hdone
  subst h9; rw [← h21, ← h8]
  have hch_len : (AtomSep.Pure.readSlice ekSlice (24 * k) 24).length = 24 := AtomSep.Pure.readSlice_length (by omega)
  sym_encaps2_seg segP3 segP3_len segP3_norel segP3_al to 0x00d8
  sym_branch hb
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hnext (c_lt_of_ne_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨⟨hsp, h21, h19, h20, h24, h25, h26, h27, h30⟩, rfl, by rw [h8, bv_mul32_succ], hv0', hv3'⟩))
    close_ek_deser_frame ekSlice hk hekLen h21 h8 hv0' hv3'
  · apply bind_regs2; intro rb1 hrb1
    refine Reaches.mono_pre ?_ (hdone (c_eq_15_of_eq_512 hk h8 hb) rb1
      (by subst hrb1; exact ⟨hsp, h21, h19, h20, h24, h25, h26, h27, h30⟩))
    close_ek_deser_frame ekSlice hk hekLen h21 h8 hv0' hv3'


end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserA
