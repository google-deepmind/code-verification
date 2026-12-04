/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Incremental 168-Byte Rejection Sampling (`KyberKeyGenSampleRej2`)

Discharges `KgSampleRej2Spec` (`+0x2dd4 → +0x30f4` of `kyberKeyGenNeonAtom`):
4-lane × 7-chunk (`168`-byte/lane) incremental rejection-sampling pass inside the `SampleNTT`
refill loop, preserving `RejWrapKeep rb rb'`.

Slices the relocation-free `0x334`-byte window `+0x2dc0..+0x30f4` into a local sub-atom
(`rejWrapKg2Atom`), proves by `decide +kernel` that its `0x304`-byte inner loop (`+0x30..+0x334`,
i.e. `+0x2df0..+0x30f4`) is byte-identical to `KyberSampleRej0.rejInnerSegAtom`, discharges each
lane via `KyberSampleRej3.rejInner_chunks_ok` (`n = 7`), and composes lanes `0..3`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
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
  reaches_subslice_code cnts4 slots4 sqz4 simd_eta RejFoldKeep rejInner_chunks_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (
  RejWrapKeep rejWrapKeep_trans rejWrapKeep_of_fold
  shift30_add10 shift30_sub2c slot_j_bnd cnt_j_bnd
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRej2EntryOff kgRej2ExitOff KgSampleRej2Spec
)

local macro "prove_wrap_keep_kg2" : tactic => `(tactic|
  (unfold RejWrapKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first | rfl | (symm; assumption) | exact simd_eta _))

private def rejWrapKg2Atom : CodeAtom :=
  subAtom 1011 (slice_atom_bytes% kyberKeyGenNeonAtom 0x2dc0 0x334)

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private theorem rejWrapKg2Atom_len : rejWrapKg2Atom.bytes.length = 0x334 := by decide +kernel

private theorem rejWrapKg2Atom_eq :
    rejWrapKg2Atom.bytes = (kyberKeyGenNeonAtom.bytes.drop 0x2dc0).take 0x334 := by
  decide +kernel

private theorem ctx_rejWrapKg2 (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded rejWrapKg2Atom
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64)) := by
  refine (ctx_kyberKeyGenNeon pl).trans ?_
  exact codeAtomLoaded_subslice_noRelocs (idx := 1011) (start := 0x2dc0) (len := 0x334)
    kyberKeyGenNeonAtom_len rejWrapKg2Atom_eq

private theorem rejWrap_kg2_sub (pl : LinkPlacement) :
    CodeAtomLoaded rejWrapKg2Atom pl ⊢
      CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapKg2Atom.id + 0x30#64)) := by
  rw [show rejInnerSegAtom = subAtom 1000 rejInnerSegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    rejWrapKg2Atom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejWrap_kg2_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 168)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x10 = BitVec.ofNat 64 j)
    (hsqz : rb.x8 = (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64)
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x19 = slotBase) (hx23 : rb.x23 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 7 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x10 = BitVec.ofNat 64 (j + 1) →
      rb'.x8 = (sqzBase + BitVec.ofNat 64 (168 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr rejWrapKg2Atom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapKg2Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with
      x10 := BitVec.ofNat 64 j,
      x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64,
      x24 := cntPtr, x19 := slotBase, x23 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx23; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (rejWrap_kg2_sub pl)
  rw [← shift30_add10]
  have hinner := rejInner_chunks_ok
    (onExit := onExit)
    (pl := shiftPl pl (pl.atomAddr rejWrapKg2Atom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (168 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 7) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded rejWrapKg2Atom pl)
    (post := post)
    (by rw [hrb0]) (by rw [hrb0])
    (by rw [hrb0]; dsimp only; rw [BitVec.ofNat_add, ← BitVec.add_assoc]) (by rw [hrb0]; rfl)
    (fun rb1 hk1 hinv1 hx11_1 => by
      have hk1' : RejFoldKeep rb0 rb1 := hk1
      rcases hk1 with ⟨_, _, _, _, _, _, _, hx8_1, hx9_1, hx10_1, _,
        hx19_1, _, _, _, hx23_1, hx24_1, _, _, _, _, _, _, _, _, _⟩
      rw [hrb0] at hx8_1 hx9_1 hx10_1 hx19_1 hx23_1 hx24_1
      dsimp only at hx8_1 hx9_1 hx10_1 hx19_1 hx23_1 hx24_1
      have hdrop :
          (CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr rejWrapKg2Atom.id + 0x30#64)) ∗
            regsOwn rb1 ∗ ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full
              (packHalfwordsLE (rejChunksFoldPure buf 7 s hws).2) ∗
            (ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
              R ∗ CodeAtomLoaded rejWrapKg2Atom pl)) ⊢
          (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb1 ∗
            ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
            ptsTo (sqzBase + BitVec.ofNat 64 (168 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full
              (packHalfwordsLE (rejChunksFoldPure buf 7 s hws).2) ∗ R) :=
        (Carbon.sepConj_elim_right _ _).trans (by sep_perm)
      refine Carbon.Reaches.mono_pre hdrop ?_
      change Reaches onExit ((pl.atomAddr rejWrapKg2Atom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with
          x10 := BitVec.ofNat 64 j + 1#64, x9 := BitVec.ofNat 64 j,
          x8 := (sqzBase + BitVec.ofNat 64 (168 * j)) + 11#64,
          x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 7 s hws).1,
          x24 := cntPtr, x19 := slotBase, x23 := 544#64 } := by
        cases rb1; dsimp only at *
        subst hx8_1 hx9_1 hx10_1 hx11_1 hx19_1 hx23_1 hx24_1; rfl
      rw [hrb1]; clear hrb1
      have hbtake : buf.take (24 * 7) = buf := List.take_of_length_le (by omega)
      rw [hbtake] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans
              (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep_kg2) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep_kg2))
            hinv1 (by rw [hrb']; rfl)
            (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans
              (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep_kg2) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep_kg2))
            hinv1 (by rw [hrb']; rfl)
            (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans
              (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep_kg2) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep_kg2))
            hinv1 (by rw [hrb']; rfl)
            (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans
              (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep_kg2) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep_kg2))
            hinv1 (by rw [hrb']; rfl)
            (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hinner; sep_perm

private theorem rejWrap_kg2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x19 = slotBase) (hx23 : rb.x23 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 7 s0 h0
      let r1 := rejChunksFoldPure b1 7 s1 h1
      let r2 := rejChunksFoldPure b2 7 s2 h2
      let r3 := rejChunksFoldPure b3 7 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr rejWrapKg2Atom.id + 0x334#64)
        (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejWrapKg2Atom.id + 0x14#64)
      (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 168 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  unfold cnts4 sqz4 slots4
  let r0 := rejChunksFoldPure b0 7 s0 h0
  let r1 := rejChunksFoldPure b1 7 s1 h1
  let r2 := rejChunksFoldPure b2 7 s2 h2
  have hz_sqz : (sqzBase + BitVec.ofNat 64 (168 * 0)) + 11#64 = sqzBase + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl0 := rejWrap_kg2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 0 (by omega)
    hb0 hi0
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
    (rb := rb) hlane (by rw [hz_sqz]; exact hsqz) hcntR hslotR hx23
    (fun rb1 hk1 hi0' hl1 hsq1 => by
      have hl1_step := rejWrap_kg2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 1
        (by omega) hb1 hi1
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
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
        (fun rb2 hk2 hi1' hl2 hsq2 => by
          have hk12 := rejWrapKeep_trans hk1 hk2
          have hl2_step := rejWrap_kg2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 2
            (by omega) hb2 hi2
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
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
            (fun rb3 hk3 hi2' hl3 hsq3 => by
              have hk13 := rejWrapKeep_trans hk12 hk3
              have hl3_step := rejWrap_kg2_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 3
                (by omega) hb3 hi3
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
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
                (fun rb4 hk4 hi3' _ _ => by
                  have hk14 := rejWrapKeep_trans hk13 hk4
                  refine Carbon.Reaches.mono_pre ?_ (hcont rb4 hk14 hi0' hi1' hi2' hi3')
                  unfold cnts4 sqz4 slots4; dsimp only [r0, r1, r2]
                  change (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb4 ∗
                    ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b3 ∗
                    ptsTo (slotBase + 1632#64) .full _ ∗ _) ⊢
                    (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb4 ∗
                      (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗
                       ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
                      (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 168#64) dq b1 ∗
                       ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (sqzBase + 504#64) dq b3) ∗
                      (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗
                       ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R)
                  sep_perm)
              refine Carbon.Reaches.mono_pre ?_ hl3_step
              dsimp only [r0, r1, r2]
              change (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb3 ∗
                ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 336#64) dq b2 ∗
                ptsTo (slotBase + 1088#64) .full _ ∗ _) ⊢
                (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb3 ∗
                  ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b3 ∗
                  ptsTo (slotBase + 1632#64) .full _ ∗ _)
              sep_perm)
          refine Carbon.Reaches.mono_pre ?_ hl2_step
          dsimp only [r0, r1]
          change (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb2 ∗
            ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 168#64) dq b1 ∗
            ptsTo (slotBase + 544#64) .full _ ∗ _) ⊢
            (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb2 ∗
              ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 336#64) dq b2 ∗
              ptsTo (slotBase + 1088#64) .full _ ∗ _)
          sep_perm)
      refine Carbon.Reaches.mono_pre ?_ hl1_step
      dsimp only [r0]
      have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
      have hz0b : sqzBase + BitVec.ofNat 64 (168 * 0) = sqzBase := BitVec.add_zero sqzBase
      have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
      rw [hz0a, hz0b, hz0c]
      change _ ⊢ (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb1 ∗
        ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 168#64) dq b1 ∗
        ptsTo (slotBase + 544#64) .full _ ∗ _)
      sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hl0
  have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
  have hz0b : sqzBase + BitVec.ofNat 64 (168 * 0) = sqzBase := BitVec.add_zero sqzBase
  have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
  rw [hz0a, hz0b, hz0c]
  change (CodeAtomLoaded rejWrapKg2Atom pl ∗ regsOwn rb ∗
    (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗
     ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
    (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 168#64) dq b1 ∗
     ptsTo (sqzBase + 336#64) dq b2 ∗ ptsTo (sqzBase + 504#64) dq b3) ∗
    (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗
     ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R) ⊢ _
  sep_perm

/-- Discharges `KgSampleRej2Spec` (`+0x2dd4 → +0x30f4`). -/
theorem kg_sample_rej2_ok : KgSampleRej2Spec := by
  constructor
  intro onExit pl sp dq b0 b1 b2 b3 cands0 cands1 cands2 cands3 s0 s1 s2 s3 hws0 hws1 hws2 hws3
    rb R post _hsp16 hsp_bnd hb0 hb1 hb2 hb3 _hs0 _hs1 _hs2 _hs3 hi0 hi1 hi2 hi3
    _hsp hx10 hx8 hx19 hx23 hx24 hcont
  have hcnt : (sp + 0x61d0#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 0x61d0) % 2 ^ 64 + 32 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hslot : (sp + 0x0950#64).toNat + 2176 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 0x0950) % 2 ^ 64 + 2176 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [Carbon.pers_dup_left (KyberKeyGenLoadedCtx pl)]
  have hdup :
      (KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
        sqz4 (sp + 0x5bd0#64) 168 dq b0 b1 b2 b3 ∗
        slots4 (sp + 0x0950#64) hws0 hws1 hws2 hws3 ∗ R) ⊢
      (CodeAtomLoaded rejWrapKg2Atom
         (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64)) ∗
       regsOwn rb ∗
       cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
       sqz4 (sp + 0x5bd0#64) 168 dq b0 b1 b2 b3 ∗
       slots4 (sp + 0x0950#64) hws0 hws1 hws2 hws3 ∗
       (KyberKeyGenLoadedCtx pl ∗ R)) :=
    (Carbon.sepConj_mono_left _ (ctx_rejWrapKg2 pl)).trans (by sep_perm)
  refine Carbon.Reaches.mono_pre hdup ?_
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2EntryOff =
      (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64)).atomAddr
        rejWrapKg2Atom.id + 0x14#64 by
    change pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dd4#64 =
      (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64) + 0x14#64
    rw [BitVec.add_assoc]; rfl]
  refine rejWrap_kg2_ok
    (pl := shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64))
    hcnt hslot hb0 hb1 hb2 hb3 hi0 hi1 hi2 hi3 hx10 hx8 hx24 hx19 hx23
    fun rb' hk hi0' hi1' hi2' hi3' => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64)).atomAddr
        rejWrapKg2Atom.id + 0x334#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2ExitOff by
    change (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64) + 0x334#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x30f4#64
    rw [BitVec.add_assoc]; rfl]
  refine Carbon.Reaches.mono_pre
    ((Carbon.sepConj_elim_right _ _).trans (by sep_perm))
    (hcont rb' hk hi0' hi1' hi2' hi3')

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2
