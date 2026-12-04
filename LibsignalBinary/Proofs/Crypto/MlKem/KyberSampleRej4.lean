/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 Encaps Outer 4-Lane `rej_sample` Wrapper Steppers (`KyberSampleRej4`)

Proves `rejWrap_enc1_ok` (`21` chunks = `504` B/lane) and `rejWrap_enc2_ok` (`7` chunks = `168` B/lane)
on `subAtom 1002..1003` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4

open Arm64 (leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (parseRej12Candidates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure RejSlotRawInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerSegAtom bind_regs_code
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapEnc1Atom rejWrapEnc1Atom_len
  rejWrapEnc2Atom rejWrapEnc2Atom_len
  reaches_subslice_code cnts4 slots4 sqz4
  simd_eta RejFoldKeep rejInner_chunks_ok
)

@[expose] def RejWrapKeep (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr ∧ rb'.simd = rb.simd

theorem rejWrapKeep_trans {a b c : MachineRegs} (h1 : RejWrapKeep a b) (h2 : RejWrapKeep b c) :
    RejWrapKeep a c := by
  rcases h1 with ⟨e1, e2, e3, e4, e5, e6, e7,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩
  rcases h2 with ⟨f1, f2, f3, f4, f5, f6, f7,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, fsp, ffpsr, fsimd⟩
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7,
    f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22, f23.trans e23,
    f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28,
    f29.trans e29, f30.trans e30, fsp.trans esp, ffpsr.trans efpsr, fsimd.trans esimd⟩

theorem rejWrapKeep_of_fold {a b : MachineRegs} (h : RejFoldKeep a b) : RejWrapKeep a b := by
  rcases h with ⟨e1, e2, e3, e4, e5, e6, e7, _, _, _, _,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩
  exact ⟨e1, e2, e3, e4, e5, e6, e7,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩

macro "prove_wrap_keep" : tactic => `(tactic|
  (unfold RejWrapKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first | rfl | (symm; assumption) | exact simd_eta _))

theorem sqz_cursor_adv (sqzBase : BitVec 64) (stride j : Nat) :
    sqzBase + BitVec.ofNat 64 (stride * j + 11 + stride) =
      (sqzBase + BitVec.ofNat 64 (stride * (j + 1))) + 11#64 := by
  rw [show stride * j + 11 + stride = stride * (j + 1) + 11 by rw [Nat.mul_add, Nat.mul_one]; omega,
      BitVec.ofNat_add, ← BitVec.add_assoc]

theorem shift30_add10 (base : BitVec 64) : (base + 0x30#64) + 0x10#64 = base + 0x40#64 := by
  rw [BitVec.add_assoc]; rfl

theorem shift30_sub2c (base : BitVec 64) :
    (base + 0x30#64) - 44#64 = base + 4#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem slot_j_bnd {slotBase : BitVec 64} (h : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4) :
    (slotBase + BitVec.ofNat 64 j * 544#64).toNat + 544 ≤ 2 ^ 64 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [show BitVec.ofNat 64 0 * 544#64 = 0#64 from rfl, BitVec.add_zero]; omega
  · rw [show BitVec.ofNat 64 1 * 544#64 = 544#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show BitVec.ofNat 64 2 * 544#64 = 1088#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show BitVec.ofNat 64 3 * 544#64 = 1632#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem cnt_j_bnd {cntPtr : BitVec 64} (h : cntPtr.toNat + 32 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4) :
    (cntPtr + (BitVec.ofNat 64 j <<< 3)).toNat + 8 ≤ 2 ^ 64 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [show (BitVec.ofNat 64 0 <<< 3) = 0#64 from rfl, BitVec.add_zero]; omega
  · rw [show (BitVec.ofNat 64 1 <<< 3) = 8#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (BitVec.ofNat 64 2 <<< 3) = 16#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (BitVec.ofNat 64 3 <<< 3) = 24#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem word64_leBytes64 (v : BitVec 64) : word64OfBytesLE (leBytes64 v) 0 = v :=
  Carbon.Pure.word64OfBytesLE_leBytes64 v
private theorem rejWrap_enc1_sub (pl : LinkPlacement) :
    CodeAtomLoaded rejWrapEnc1Atom pl ⊢
      CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapEnc1Atom.id + 0x30#64)) := by
  rw [show rejInnerSegAtom = Ntt1024Base.subAtom 1000 rejInnerSegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    rejWrapEnc1Atom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejWrap_enc1_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 504)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x8 = BitVec.ofNat 64 j)
    (hsqz : rb.x9 = (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64)
    (hcntR : rb.x26 = cntPtr) (hslotR : rb.x19 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 21 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x8 = BitVec.ofNat 64 (j + 1) →
      rb'.x9 = (sqzBase + BitVec.ofNat 64 (504 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr rejWrapEnc1Atom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapEnc1Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with x8 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x26 := cntPtr, x19 := slotBase, x27 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx27; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (rejWrap_enc1_sub pl)
  rw [← shift30_add10]
  have hinner := rejInner_chunks_ok (onExit := onExit) (pl := shiftPl pl (pl.atomAddr rejWrapEnc1Atom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (504 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 21) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded rejWrapEnc1Atom pl)
    (post := post)
    (by rw [hrb0]; try exact word64_leBytes64 _) (by rw [hrb0])
    (by rw [hrb0]; dsimp only; rw [BitVec.ofNat_add, ← BitVec.add_assoc]) (by rw [hrb0]; rfl)
    (fun rb1 hk1 hinv1 hx11_1 => by
      have hk1' : RejFoldKeep rb0 rb1 := hk1
      rcases hk1 with ⟨_, _, _, _, _, _, _, hx8_1, hx9_1, hx10_1, _,
        hx19_1, _, _, hx22_1, _, hx24_1, _, hx26_1, hx27_1, _, _, _, _, _, _⟩
      rw [hrb0] at hx8_1 hx9_1 hx10_1 hx19_1 hx22_1 hx24_1 hx26_1 hx27_1
      dsimp only at hx8_1 hx9_1 hx10_1 hx19_1 hx22_1 hx24_1 hx26_1 hx27_1
      have hdrop :
          (CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapEnc1Atom.id + 0x30#64)) ∗
            regsOwn rb1 ∗ ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 21 s hws).2) ∗
            (ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
              R ∗ CodeAtomLoaded rejWrapEnc1Atom pl)) ⊢
          (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb1 ∗
            ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
            ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 21 s hws).2) ∗ R) :=
        (Carbon.sepConj_elim_right _ _).trans (by sep_perm)
      refine Carbon.Reaches.mono_pre hdrop ?_
      change Reaches onExit ((pl.atomAddr rejWrapEnc1Atom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 j + 1#64, x10 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 21 s hws).1, x26 := cntPtr, x19 := slotBase, x27 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1; try subst hx19_1; try subst hx22_1; try subst hx24_1; try subst hx26_1; subst hx27_1; rfl
      rw [hrb1]; clear hrb1
      have hbtake : buf.take (24 * 21) = buf := List.take_of_length_le (by omega)
      rw [hbtake] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hinner; sep_perm

theorem rejWrap_enc1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (hb0 : b0.length = 504) (hb1 : b1.length = 504)
    (hb2 : b2.length = 504) (hb3 : b3.length = 504)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hlane : rb.x8 = 0#64) (hsqz : rb.x9 = sqzBase + 11#64)
    (hcntR : rb.x26 = cntPtr) (hslotR : rb.x19 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 21 s0 h0
      let r1 := rejChunksFoldPure b1 21 s1 h1
      let r2 := rejChunksFoldPure b2 21 s2 h2
      let r3 := rejChunksFoldPure b3 21 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr rejWrapEnc1Atom.id + 0x334#64)
        (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapEnc1Atom.id)
      (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  rw [← BitVec.add_zero (pl.atomAddr rejWrapEnc1Atom.id)]
  sym_step
  unfold cnts4 sqz4 slots4
  refine bind_regs_code fun rb0 hrb0 => ?_
  let r0 := rejChunksFoldPure b0 21 s0 h0
  let r1 := rejChunksFoldPure b1 21 s1 h1
  let r2 := rejChunksFoldPure b2 21 s2 h2
  have hz_sqz : (sqzBase + BitVec.ofNat 64 (504 * 0)) + 11#64 = sqzBase + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl0 := rejWrap_enc1_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 0 (by omega) hb0 hi0
    (ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
     ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
     ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
     ptsTo (sqzBase + 504#64) dq b1 ∗
     ptsTo (sqzBase + 1008#64) dq b2 ∗
     ptsTo (sqzBase + 1512#64) dq b3 ∗
     ptsTo (slotBase + 544#64) .full (packHalfwordsLE h1) ∗
     ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
     ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
    (post := post)
    (rb := rb0) (by rw [hrb0]; exact hlane) (by rw [hrb0, hz_sqz]; exact hsqz)
    (by rw [hrb0]; exact hcntR) (by rw [hrb0]; exact hslotR) (by rw [hrb0]; exact hx27)
    (fun rb1 hk1 hi0' hl1 hsq1 => by
      have hl1_step := rejWrap_enc1_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 1 (by omega) hb1 hi1
        (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
         ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
         ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
         ptsTo sqzBase dq b0 ∗
         ptsTo (sqzBase + 1008#64) dq b2 ∗
         ptsTo (sqzBase + 1512#64) dq b3 ∗
         ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
         ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
         ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
        (post := post)
        (rb := rb1) hl1 hsq1
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
        (fun rb2 hk2 hi1' hl2 hsq2 => by
          have hk12 := rejWrapKeep_trans hk1 hk2
          have hl2_step := rejWrap_enc1_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 2 (by omega) hb2 hi2
            (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
             ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 r1.1)) ∗
             ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
             ptsTo sqzBase dq b0 ∗
             ptsTo (sqzBase + 504#64) dq b1 ∗
             ptsTo (sqzBase + 1512#64) dq b3 ∗
             ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
             ptsTo (slotBase + 544#64) .full (packHalfwordsLE r1.2) ∗
             ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
            (post := post)
            (rb := rb2) hl2 hsq2
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
            (fun rb3 hk3 hi2' hl3 hsq3 => by
              have hk13 := rejWrapKeep_trans hk12 hk3
              have hl3_step := rejWrap_enc1_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 3 (by omega) hb3 hi3
                (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
                 ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 r1.1)) ∗
                 ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 r2.1)) ∗
                 ptsTo sqzBase dq b0 ∗
                 ptsTo (sqzBase + 504#64) dq b1 ∗
                 ptsTo (sqzBase + 1008#64) dq b2 ∗
                 ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
                 ptsTo (slotBase + 544#64) .full (packHalfwordsLE r1.2) ∗
                 ptsTo (slotBase + 1088#64) .full (packHalfwordsLE r2.2) ∗ R)
                (post := post)
                (rb := rb3) hl3 hsq3
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
                (fun rb4 hk4 hi3' _ _ => by
                  have hk04 := rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_trans hk13 hk4)
                  refine Carbon.Reaches.mono_pre ?_ (hcont rb4 hk04 hi0' hi1' hi2' hi3')
                  unfold cnts4 sqz4 slots4; dsimp only [r0, r1, r2]
                  change (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb4 ∗
                    ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 1512#64) dq b3 ∗
                    ptsTo (slotBase + 1632#64) .full _ ∗ _) ⊢
                    (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb4 ∗
                      (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
                      (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (sqzBase + 1512#64) dq b3) ∗
                      (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R)
                  sep_perm)
              refine Carbon.Reaches.mono_pre ?_ hl3_step
              dsimp only [r0, r1, r2]
              change (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb3 ∗
                ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _) ⊢
                (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb3 ∗
                  ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 1512#64) dq b3 ∗ ptsTo (slotBase + 1632#64) .full _ ∗ _)
              sep_perm)
          refine Carbon.Reaches.mono_pre ?_ hl2_step
          dsimp only [r0, r1]
          change (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb2 ∗
            ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _) ⊢
            (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb2 ∗
              ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _)
          sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hl1_step
      dsimp only [r0]
      have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
      have hz0b : sqzBase + BitVec.ofNat 64 (504 * 0) = sqzBase := BitVec.add_zero sqzBase
      have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
      rw [hz0a, hz0b, hz0c]
      change _ ⊢ (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb1 ∗
        ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hl0
  have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
  have hz0b : sqzBase + BitVec.ofNat 64 (504 * 0) = sqzBase := BitVec.add_zero sqzBase
  have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
  rw [hz0a, hz0b, hz0c]
  change (CodeAtomLoaded rejWrapEnc1Atom pl ∗ regsOwn rb0 ∗
    (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
    (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (sqzBase + 1512#64) dq b3) ∗
    (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R) ⊢ _
  sep_perm

private theorem rejWrap_enc2_sub (pl : LinkPlacement) :
    CodeAtomLoaded rejWrapEnc2Atom pl ⊢
      CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapEnc2Atom.id + 0x30#64)) := by
  rw [show rejInnerSegAtom = Ntt1024Base.subAtom 1000 rejInnerSegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    rejWrapEnc2Atom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejWrap_enc2_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 168)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x10 = BitVec.ofNat 64 j)
    (hsqz : rb.x8 = (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64)
    (hcntR : rb.x26 = cntPtr) (hslotR : rb.x19 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 7 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x10 = BitVec.ofNat 64 (j + 1) →
      rb'.x8 = (sqzBase + BitVec.ofNat 64 (168 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr rejWrapEnc2Atom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapEnc2Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with x10 := BitVec.ofNat 64 j, x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64, x26 := cntPtr, x19 := slotBase, x27 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx27; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (rejWrap_enc2_sub pl)
  rw [← shift30_add10]
  have hinner := rejInner_chunks_ok (onExit := onExit) (pl := shiftPl pl (pl.atomAddr rejWrapEnc2Atom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (168 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 7) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded rejWrapEnc2Atom pl)
    (post := post)
    (by rw [hrb0]; try exact word64_leBytes64 _) (by rw [hrb0])
    (by rw [hrb0]; dsimp only; rw [BitVec.ofNat_add, ← BitVec.add_assoc]) (by rw [hrb0]; rfl)
    (fun rb1 hk1 hinv1 hx11_1 => by
      have hk1' : RejFoldKeep rb0 rb1 := hk1
      rcases hk1 with ⟨_, _, _, _, _, _, _, hx8_1, hx9_1, hx10_1, _,
        hx19_1, _, _, hx22_1, _, hx24_1, _, hx26_1, hx27_1, _, _, _, _, _, _⟩
      rw [hrb0] at hx8_1 hx9_1 hx10_1 hx19_1 hx22_1 hx24_1 hx26_1 hx27_1
      dsimp only at hx8_1 hx9_1 hx10_1 hx19_1 hx22_1 hx24_1 hx26_1 hx27_1
      have hdrop :
          (CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapEnc2Atom.id + 0x30#64)) ∗
            regsOwn rb1 ∗ ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 7 s hws).2) ∗
            (ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
              R ∗ CodeAtomLoaded rejWrapEnc2Atom pl)) ⊢
          (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb1 ∗
            ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
            ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 7 s hws).2) ∗ R) :=
        (Carbon.sepConj_elim_right _ _).trans (by sep_perm)
      refine Carbon.Reaches.mono_pre hdrop ?_
      change Reaches onExit ((pl.atomAddr rejWrapEnc2Atom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x10 := BitVec.ofNat 64 j + 1#64, x9 := BitVec.ofNat 64 j, x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 7 s hws).1, x26 := cntPtr, x19 := slotBase, x27 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1; try subst hx19_1; try subst hx22_1; try subst hx24_1; try subst hx26_1; subst hx27_1; rfl
      rw [hrb1]; clear hrb1
      have hbtake : buf.take (24 * 7) = buf := List.take_of_length_le (by omega)
      rw [hbtake] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hinner; sep_perm

theorem rejWrap_enc2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (hb0 : b0.length = 168) (hb1 : b1.length = 168)
    (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hlane : rb.x10 = 0#64) (hsqz : rb.x8 = sqzBase + 11#64)
    (hcntR : rb.x26 = cntPtr) (hslotR : rb.x19 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 7 s0 h0
      let r1 := rejChunksFoldPure b1 7 s1 h1
      let r2 := rejChunksFoldPure b2 7 s2 h2
      let r3 := rejChunksFoldPure b3 7 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr rejWrapEnc2Atom.id + 0x334#64)
        (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapEnc2Atom.id)
      (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  rw [← BitVec.add_zero (pl.atomAddr rejWrapEnc2Atom.id)]
  sym_step
  unfold cnts4 sqz4 slots4
  refine bind_regs_code fun rb0 hrb0 => ?_
  let r0 := rejChunksFoldPure b0 7 s0 h0
  let r1 := rejChunksFoldPure b1 7 s1 h1
  let r2 := rejChunksFoldPure b2 7 s2 h2
  have hz_sqz : (sqzBase + BitVec.ofNat 64 (168 * 0)) + 11#64 = sqzBase + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl0 := rejWrap_enc2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 0 (by omega) hb0 hi0
    (ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
     ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
     ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
     ptsTo (sqzBase + 168#64) dq b1 ∗
     ptsTo (sqzBase + 336#64) dq b2 ∗
     ptsTo (sqzBase + 504#64) dq b3 ∗
     ptsTo (slotBase + 544#64) .full (packHalfwordsLE h1) ∗
     ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
     ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
    (post := post)
    (rb := rb0) (by rw [hrb0]; exact hlane) (by rw [hrb0, hz_sqz]; exact hsqz)
    (by rw [hrb0]; exact hcntR) (by rw [hrb0]; exact hslotR) (by rw [hrb0]; exact hx27)
    (fun rb1 hk1 hi0' hl1 hsq1 => by
      have hl1_step := rejWrap_enc2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 1 (by omega) hb1 hi1
        (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
         ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
         ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
         ptsTo sqzBase dq b0 ∗
         ptsTo (sqzBase + 336#64) dq b2 ∗
         ptsTo (sqzBase + 504#64) dq b3 ∗
         ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
         ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
         ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
        (post := post)
        (rb := rb1) hl1 hsq1
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
        (fun rb2 hk2 hi1' hl2 hsq2 => by
          have hk12 := rejWrapKeep_trans hk1 hk2
          have hl2_step := rejWrap_enc2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 2 (by omega) hb2 hi2
            (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
             ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 r1.1)) ∗
             ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3)) ∗
             ptsTo sqzBase dq b0 ∗
             ptsTo (sqzBase + 168#64) dq b1 ∗
             ptsTo (sqzBase + 504#64) dq b3 ∗
             ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
             ptsTo (slotBase + 544#64) .full (packHalfwordsLE r1.2) ∗
             ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3) ∗ R)
            (post := post)
            (rb := rb2) hl2 hsq2
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
            (fun rb3 hk3 hi2' hl3 hsq3 => by
              have hk13 := rejWrapKeep_trans hk12 hk3
              have hl3_step := rejWrap_enc2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 3 (by omega) hb3 hi3
                (ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 r0.1)) ∗
                 ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 r1.1)) ∗
                 ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 r2.1)) ∗
                 ptsTo sqzBase dq b0 ∗
                 ptsTo (sqzBase + 168#64) dq b1 ∗
                 ptsTo (sqzBase + 336#64) dq b2 ∗
                 ptsTo slotBase .full (packHalfwordsLE r0.2) ∗
                 ptsTo (slotBase + 544#64) .full (packHalfwordsLE r1.2) ∗
                 ptsTo (slotBase + 1088#64) .full (packHalfwordsLE r2.2) ∗ R)
                (post := post)
                (rb := rb3) hl3 hsq3
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e26.trans (by rw [hrb0]; exact hcntR))
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, e22, _, e24, _, e26, _, _, _, _, _, _, _⟩; exact e19.trans (by rw [hrb0]; exact hslotR))
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e27, _, _, _, _, _, _⟩; exact e27.trans (by rw [hrb0]; exact hx27))
                (fun rb4 hk4 hi3' _ _ => by
                  have hk04 := rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_trans hk13 hk4)
                  refine Carbon.Reaches.mono_pre ?_ (hcont rb4 hk04 hi0' hi1' hi2' hi3')
                  unfold cnts4 sqz4 slots4; dsimp only [r0, r1, r2]
                  change (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb4 ∗
                    ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b3 ∗
                    ptsTo (slotBase + 1632#64) .full _ ∗ _) ⊢
                    (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb4 ∗
                      (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
                      (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 168#64) dq b1 ∗ ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (sqzBase + 504#64) dq b3) ∗
                      (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R)
                  sep_perm)
              refine Carbon.Reaches.mono_pre ?_ hl3_step
              dsimp only [r0, r1, r2]
              change (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb3 ∗
                ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _) ⊢
                (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb3 ∗
                  ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b3 ∗ ptsTo (slotBase + 1632#64) .full _ ∗ _)
              sep_perm)
          refine Carbon.Reaches.mono_pre ?_ hl2_step
          dsimp only [r0, r1]
          change (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb2 ∗
            ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 168#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _) ⊢
            (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb2 ∗
              ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _)
          sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hl1_step
      dsimp only [r0]
      have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
      have hz0b : sqzBase + BitVec.ofNat 64 (168 * 0) = sqzBase := BitVec.add_zero sqzBase
      have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
      rw [hz0a, hz0b, hz0c]
      change _ ⊢ (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb1 ∗
        ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 168#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hl0
  have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
  have hz0b : sqzBase + BitVec.ofNat 64 (168 * 0) = sqzBase := BitVec.add_zero sqzBase
  have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
  rw [hz0a, hz0b, hz0c]
  change (CodeAtomLoaded rejWrapEnc2Atom pl ∗ regsOwn rb0 ∗
    (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
    (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 168#64) dq b1 ∗ ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (sqzBase + 504#64) dq b3) ∗
    (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R) ⊢ _
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
