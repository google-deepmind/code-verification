/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 Decaps Outer 4-Lane `rej_sample` Wrappers & Top Re-Exports (`KyberSampleRej`)

Proves `rejWrap_dec1_ok` (`21` chunks = `504` B/lane) and `rejWrap_dec2_ok` (`7` chunks = `168` B/lane)
on `subAtom 1004..1005` using `step_rejWrap4` and shared inner loop `rejInnerSegAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (parseRej12Candidates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure RejSlotRawInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerSegAtom rejInnerDec2SegAtom bind_regs_code
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejWrapDec1Atom rejWrapDec1Atom_len
  rejWrapDec2Atom rejWrapDec2Atom_len
  reaches_subslice_code cnts4 slots4 sqz4
  RejFoldKeep rejInner_chunks_ok rejInnerDec2_chunks_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (
  RejWrapKeep rejWrapKeep_trans rejWrapKeep_of_fold
  shift30_add10 shift30_sub2c slot_j_bnd cnt_j_bnd word64_leBytes64 step_rejWrap4
)

private theorem rejWrap_dec1_sub (pl : LinkPlacement) :
    CodeAtomLoaded rejWrapDec1Atom pl ⊢
      CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapDec1Atom.id + 0x30#64)) := by
  rw [show rejInnerSegAtom = Ntt1024Base.subAtom 1000 rejInnerSegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    rejWrapDec1Atom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejWrap_dec1_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 504)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x8 = BitVec.ofNat 64 j)
    (hsqz : rb.x9 = (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64)
    (hP : rb.x24 = cntPtr ∧ rb.x22 = slotBase ∧ rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 21 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x8 = BitVec.ofNat 64 (j + 1) →
      rb'.x9 = (sqzBase + BitVec.ofNat 64 (504 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr rejWrapDec1Atom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded rejWrapDec1Atom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapDec1Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapDec1Atom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  rcases hP with ⟨hcntR, hslotR, hx27⟩
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with x8 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x24 := cntPtr, x22 := slotBase, x27 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx27; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (rejWrap_dec1_sub pl)
  rw [← shift30_add10]
  have hinner := rejInner_chunks_ok (onExit := onExit) (pl := shiftPl pl (pl.atomAddr rejWrapDec1Atom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (504 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 21) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded rejWrapDec1Atom pl)
    (post := post)
    (by rw [hrb0]; try exact word64_leBytes64 _) (by rw [hrb0])
    (by rw [hrb0]; dsimp only; rw [BitVec.ofNat_add, ← BitVec.add_assoc]) (by rw [hrb0]; rfl)
    (fun rb1 hk1 hinv1 hx11_1 => by
      have hk1' : RejFoldKeep rb0 rb1 := hk1
      rcases hk1 with ⟨_, _, _, _, _, _, _, hx8_1, hx9_1, hx10_1, _,
        _, _, _, hx22_1, _, hx24_1, _, _, hx27_1, _, _, _, _, _, _⟩
      rw [hrb0] at hx8_1 hx9_1 hx10_1 hx22_1 hx24_1 hx27_1
      dsimp only at hx8_1 hx9_1 hx10_1 hx22_1 hx24_1 hx27_1
      refine AtomSep.Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm)) ?_
      change Reaches onExit ((pl.atomAddr rejWrapDec1Atom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 j + 1#64, x10 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 21 s hws).1, x24 := cntPtr, x22 := slotBase, x27 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1 hx22_1 hx24_1 hx27_1; rfl
      rw [hrb1]; clear hrb1
      rw [List.take_of_length_le (by omega : buf.length ≤ 24 * 21)] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (sym_step; sym_step; sym_step; sym_branch hbeq
         refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre (by sep_perm)
           (hcont rb'
             (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
               (by rw [hrb']; prove_wrap_keep))
             hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))))
  refine AtomSep.Reaches.mono_pre ?_ hinner; sep_perm

theorem rejWrap_dec1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x22 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 21 s0 h0
      let r1 := rejChunksFoldPure b1 21 s1 h1
      let r2 := rejChunksFoldPure b2 21 s2 h2
      let r3 := rejChunksFoldPure b3 21 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr rejWrapDec1Atom.id + 0x334#64)
        (CodeAtomLoaded rejWrapDec1Atom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapDec1Atom.id)
      (CodeAtomLoaded rejWrapDec1Atom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  rw [← BitVec.add_zero (pl.atomAddr rejWrapDec1Atom.id)]
  sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  refine step_rejWrap4 (atom := rejWrapDec1Atom) (nChunks := 21) (stride := 504)
    (laneReg := MachineRegs.x8) (sqzReg := MachineRegs.x9)
    (P := fun r => r.x24 = cntPtr ∧ r.x22 = slotBase ∧ r.x27 = 544#64)
    (fun hk ⟨h1, h2, h3⟩ => ⟨hk.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1, hk.2.2.2.2.2.2.2.2.2.2.1.trans h2, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3⟩)
    (fun j hj => rejWrap_dec1_lane hcnt hslot j hj)
    hb0 hb1 hb2 hb3 hi0 hi1 hi2 hi3
    (by rw [hrb0]; exact hlane) (by rw [hrb0]; exact hsqz)
    ⟨by rw [hrb0]; exact hcntR, by rw [hrb0]; exact hslotR, by rw [hrb0]; exact hx27⟩
    (fun rb' hk' => hcont rb' (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) hk'))

private theorem rejWrap_dec2_sub (pl : LinkPlacement) :
    CodeAtomLoaded rejWrapDec2Atom pl ⊢
      CodeAtomLoaded rejInnerDec2SegAtom (shiftPl pl (pl.atomAddr rejWrapDec2Atom.id + 0x30#64)) := by
  rw [show rejInnerDec2SegAtom = Ntt1024Base.subAtom 1001 rejInnerDec2SegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    rejWrapDec2Atom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejWrap_dec2_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 168)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x10 = BitVec.ofNat 64 j)
    (hsqz : rb.x8 = (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64)
    (hP : rb.x24 = cntPtr ∧ rb.x22 = slotBase ∧ rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 7 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x10 = BitVec.ofNat 64 (j + 1) →
      rb'.x8 = (sqzBase + BitVec.ofNat 64 (168 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr rejWrapDec2Atom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded rejWrapDec2Atom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapDec2Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapDec2Atom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  rcases hP with ⟨hcntR, hslotR, hx27⟩
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with x10 := BitVec.ofNat 64 j, x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64, x24 := cntPtr, x22 := slotBase, x27 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx27; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (rejWrap_dec2_sub pl)
  rw [← shift30_add10]
  have hinner := rejInnerDec2_chunks_ok (onExit := onExit) (pl := shiftPl pl (pl.atomAddr rejWrapDec2Atom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (168 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 7) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded rejWrapDec2Atom pl)
    (post := post)
    (by rw [hrb0]; try exact word64_leBytes64 _) (by rw [hrb0])
    (by rw [hrb0]; dsimp only; rw [BitVec.ofNat_add, ← BitVec.add_assoc]) (by rw [hrb0]; rfl)
    (fun rb1 hk1 hinv1 hx11_1 => by
      have hk1' : RejFoldKeep rb0 rb1 := hk1
      rcases hk1 with ⟨_, _, _, _, _, _, _, hx8_1, hx9_1, hx10_1, _,
        _, _, _, hx22_1, _, hx24_1, _, _, hx27_1, _, _, _, _, _, _⟩
      rw [hrb0] at hx8_1 hx9_1 hx10_1 hx22_1 hx24_1 hx27_1
      dsimp only at hx8_1 hx9_1 hx10_1 hx22_1 hx24_1 hx27_1
      refine AtomSep.Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm)) ?_
      change Reaches onExit ((pl.atomAddr rejWrapDec2Atom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x10 := BitVec.ofNat 64 j + 1#64, x9 := BitVec.ofNat 64 j, x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 7 s hws).1, x24 := cntPtr, x22 := slotBase, x27 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1 hx22_1 hx24_1 hx27_1; rfl
      rw [hrb1]; clear hrb1
      rw [List.take_of_length_le (by omega : buf.length ≤ 24 * 7)] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (sym_step; sym_step; sym_step; sym_branch hbeq
         refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre (by sep_perm)
           (hcont rb'
             (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
               (by rw [hrb']; prove_wrap_keep))
             hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))))
  refine AtomSep.Reaches.mono_pre ?_ hinner; sep_perm

theorem rejWrap_dec2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x22 = slotBase) (hx27 : rb.x27 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 7 s0 h0
      let r1 := rejChunksFoldPure b1 7 s1 h1
      let r2 := rejChunksFoldPure b2 7 s2 h2
      let r3 := rejChunksFoldPure b3 7 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr rejWrapDec2Atom.id + 0x334#64)
        (CodeAtomLoaded rejWrapDec2Atom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapDec2Atom.id)
      (CodeAtomLoaded rejWrapDec2Atom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  rw [← BitVec.add_zero (pl.atomAddr rejWrapDec2Atom.id)]
  sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  refine step_rejWrap4 (atom := rejWrapDec2Atom) (nChunks := 7) (stride := 168)
    (laneReg := MachineRegs.x10) (sqzReg := MachineRegs.x8)
    (P := fun r => r.x24 = cntPtr ∧ r.x22 = slotBase ∧ r.x27 = 544#64)
    (fun hk ⟨h1, h2, h3⟩ => ⟨hk.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1, hk.2.2.2.2.2.2.2.2.2.2.1.trans h2, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3⟩)
    (fun j hj => rejWrap_dec2_lane hcnt hslot j hj)
    hb0 hb1 hb2 hb3 hi0 hi1 hi2 hi3
    (by rw [hrb0]; exact hlane) (by rw [hrb0]; exact hsqz)
    ⟨by rw [hrb0]; exact hcntR, by rw [hrb0]; exact hslotR, by rw [hrb0]; exact hx27⟩
    (fun rb' hk' => hcont rb' (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) hk'))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej
