/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs

/-!
# Initial 3-Block Vectorized Rejection Sampling (`KyberKeyGenSampleRej1`)

Proves `kg_sample_rej1_ok : KgSampleRej1Spec` (`+0x2034 → +0x2354` of `kyberKeyGenNeonAtom`):
- Carves one `0x334`-byte relocation-free sub-atom `kgRej1WrapAtom` (`+0x2020..+0x2354`) from
  `kyberKeyGenNeonAtom` via a single `decide +kernel` byte equality.
- Its inner `0x304`-byte 24-byte-chunk loop (`+0x2050..+0x2354`, `+0x30..+0x334` inside the
  wrapper) is byte-identical to `KyberSampleRej0.rejInnerSegAtom`, transferring `rejInner_chunks_ok`
  without re-simulating the 193-instruction inner loop.
- Steps the 7-instruction lane preamble and 4-instruction lane footer across lanes `j = 0..3`
  (`21` chunks = `504` B/lane), mirroring `KyberSampleRej`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac MachineRegs Reaches regsOwn ptsTo
  sepConj_mono_left sepConj_elim_right
)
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
  reaches_subslice_code cnts4 slots4 sqz4
  simd_eta RejFoldKeep rejInner_chunks_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (
  RejWrapKeep rejWrapKeep_trans rejWrapKeep_of_fold
  shift30_add10 shift30_sub2c slot_j_bnd cnt_j_bnd
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRej1EntryOff kgRej1ExitOff KgSampleRej1Spec
)

local macro "prove_wrap_keep" : tactic => `(tactic|
  (unfold RejWrapKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first | rfl | (symm; assumption) | exact simd_eta _))

/-! ## 1. `0x334`-Byte Rej1 Wrapper Sub-Atom & Byte-Identity to `rejInnerSegAtom` -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 := by
  decide +kernel

private def kgRej1WrapBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x2020 0x334

private def kgRej1WrapAtom : CodeAtom := subAtom 7101 kgRej1WrapBytes

private theorem kgRej1WrapAtom_len : kgRej1WrapAtom.bytes.length = 0x334 := by decide +kernel

private theorem kgRej1WrapBytes_eq :
    kgRej1WrapBytes = (kyberKeyGenNeonAtom.bytes.drop 0x2020).take 0x334 := by
  decide +kernel

private theorem kgNeon_sub_rej1Wrap (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgRej1WrapAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2020#64)) := by
  rw [show kgRej1WrapAtom = subAtom 7101 kgRej1WrapBytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x2020) (len := 0x334)
    kyberKeyGenNeonAtom_len kgRej1WrapBytes_eq (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem kgRej1Wrap_sub_inner (pl : LinkPlacement) :
    CodeAtomLoaded kgRej1WrapAtom pl ⊢
      CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr kgRej1WrapAtom.id + 0x30#64)) := by
  rw [show rejInnerSegAtom = Ntt1024Base.subAtom 1000 rejInnerSegAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := 0x30) (len := 0x304)
    kgRej1WrapAtom_len (by decide +kernel) (by decide) (by decide) rfl (by decide) rfl

private theorem rejSlotRawInv_init : RejSlotRawInv [] 0 (List.replicate 272 0#16) :=
  ⟨List.length_replicate, Or.inl ⟨by decide, rfl⟩, rfl⟩

private theorem sp_off_len_bound {sp : BitVec 64} (hbnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 0x6400 ∧ 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + off < 2 ^ 64)]
  omega

/-! ## 2. Single-Lane & 4-Lane `21`-Chunk Rejection Sampling -/

private theorem kgRej1Wrap_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 504)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x8 = BitVec.ofNat 64 j)
    (hsqz : rb.x9 = (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64)
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x19 = slotBase) (hx23 : rb.x23 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let res := rejChunksFoldPure buf 21 s hws
      RejSlotRawInv (cands ++ parseRej12Candidates buf) res.1 res.2 →
      rb'.x8 = BitVec.ofNat 64 (j + 1) →
      rb'.x9 = (sqzBase + BitVec.ofNat 64 (504 * (j + 1))) + 11#64 →
      Reaches onExit (pl.atomAddr kgRej1WrapAtom.id + (if j = 3 then 0x334#64 else 0x14#64))
        (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb' ∗
          ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 res.1)) ∗
          ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
          ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgRej1WrapAtom.id + 0x14#64)
      (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb ∗
        ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
        ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
        ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE hws) ∗ R) post := by
  have hcb := cnt_j_bnd hcnt j hj
  have hsb := slot_j_bnd hslot j hj
  have hrb : rb = { rb with x8 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x24 := cntPtr, x19 := slotBase, x23 := 544#64 } := by
    cases rb; dsimp only at *; subst hlane hsqz hcntR hslotR hx23; rfl
  rw [hrb]; clear hrb
  sym_step; sym_step; sym_step; sym_step; sym_step; sym_step; sym_step
  refine bind_regs_code fun rb0 hrb0 => ?_
  apply reaches_subslice_code (kgRej1Wrap_sub_inner pl)
  rw [← shift30_add10]
  have hinner := rejInner_chunks_ok (onExit := onExit) (pl := shiftPl pl (pl.atomAddr kgRej1WrapAtom.id + 0x30#64))
    (bufPtr := sqzBase + BitVec.ofNat 64 (504 * j))
    (slotPtr := slotBase + BitVec.ofNat 64 j * 544#64)
    (dq := dq) (buf := buf) (cands := cands) (sampled := s) (n := 21) (hws := hws)
    (by omega) (by omega) (by omega) (by omega) hsb hinv
    (rb := rb0)
    (R := ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
          R ∗ CodeAtomLoaded kgRej1WrapAtom pl)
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
          (CodeAtomLoaded rejInnerSegAtom (shiftPl pl (pl.atomAddr kgRej1WrapAtom.id + 0x30#64)) ∗
            regsOwn rb1 ∗ ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 21 s hws).2) ∗
            (ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
              R ∗ CodeAtomLoaded kgRej1WrapAtom pl)) ⊢
          (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb1 ∗
            ptsTo (cntPtr + (BitVec.ofNat 64 j <<< 3)) .full (leBytes64 (BitVec.ofNat 64 s)) ∗
            ptsTo (sqzBase + BitVec.ofNat 64 (504 * j)) dq buf ∗
            ptsTo (slotBase + BitVec.ofNat 64 j * 544#64) .full (packHalfwordsLE (rejChunksFoldPure buf 21 s hws).2) ∗ R) :=
        (sepConj_elim_right _ _).trans (by sep_perm)
      refine Reaches.mono_pre hdrop ?_
      change Reaches onExit ((pl.atomAddr kgRej1WrapAtom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 j + 1#64, x10 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 21 s hws).1, x24 := cntPtr, x19 := slotBase, x23 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1 hx19_1 hx23_1 hx24_1; rfl
      rw [hrb1]; clear hrb1
      have hbtake : buf.take (24 * 21) = buf := List.take_of_length_le (by omega)
      rw [hbtake] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm
      · sym_step; sym_step; sym_step; sym_branch hbeq
        refine bind_regs_code fun rb' hrb' => Reaches.mono_pre ?_
          (hcont rb'
            (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
              (by rw [hrb']; prove_wrap_keep))
            hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))
        sep_perm)
  refine Reaches.mono_pre ?_ hinner; sep_perm

private theorem kgRej1Wrap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hcntR : rb.x24 = cntPtr) (hslotR : rb.x19 = slotBase) (hx23 : rb.x23 = 544#64)
    (hcont : ∀ rb' : MachineRegs, RejWrapKeep rb rb' →
      let r0 := rejChunksFoldPure b0 21 s0 h0
      let r1 := rejChunksFoldPure b1 21 s1 h1
      let r2 := rejChunksFoldPure b2 21 s2 h2
      let r3 := rejChunksFoldPure b3 21 s3 h3
      RejSlotRawInv (c0 ++ parseRej12Candidates b0) r0.1 r0.2 →
      RejSlotRawInv (c1 ++ parseRej12Candidates b1) r1.1 r1.2 →
      RejSlotRawInv (c2 ++ parseRej12Candidates b2) r2.1 r2.2 →
      RejSlotRawInv (c3 ++ parseRej12Candidates b3) r3.1 r3.2 →
      Reaches onExit (pl.atomAddr kgRej1WrapAtom.id + 0x334#64)
        (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb' ∗
          cnts4 cntPtr r0.1 r1.1 r2.1 r3.1 ∗
          sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
          slots4 slotBase r0.2 r1.2 r2.2 r3.2 ∗ R) post) :
    Reaches onExit (pl.atomAddr kgRej1WrapAtom.id + 0x14#64)
      (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb ∗
        cnts4 cntPtr s0 s1 s2 s3 ∗
        sqz4 sqzBase 504 dq b0 b1 b2 b3 ∗
        slots4 slotBase h0 h1 h2 h3 ∗ R) post := by
  unfold cnts4 sqz4 slots4
  let r0 := rejChunksFoldPure b0 21 s0 h0
  let r1 := rejChunksFoldPure b1 21 s1 h1
  let r2 := rejChunksFoldPure b2 21 s2 h2
  have hz_sqz : (sqzBase + BitVec.ofNat 64 (504 * 0)) + 11#64 = sqzBase + 11#64 := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl0 := kgRej1Wrap_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 0 (by omega) hb0 hi0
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
    (rb := rb) hlane (by rw [hz_sqz]; exact hsqz) hcntR hslotR hx23
    (fun rb1 hk1 hi0' hl1 hsq1 => by
      have hl1_step := kgRej1Wrap_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 1 (by omega) hb1 hi1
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
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
        (by rcases hk1 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
        (fun rb2 hk2 hi1' hl2 hsq2 => by
          have hk12 := rejWrapKeep_trans hk1 hk2
          have hl2_step := kgRej1Wrap_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 2 (by omega) hb2 hi2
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
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
            (by rcases hk12 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
            (fun rb3 hk3 hi2' hl3 hsq3 => by
              have hk13 := rejWrapKeep_trans hk12 hk3
              have hl3_step := kgRej1Wrap_lane (onExit := onExit) (pl := pl) (dq := dq) hcnt hslot 3 (by omega) hb3 hi3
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
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, e24, _, _, _, _, _, _, _, _, _⟩; exact e24.trans hcntR)
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, e19, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; exact e19.trans hslotR)
                (by rcases hk13 with ⟨_, _, _, _, _, _, _, _, _, _, _, e23, _, _, _, _, _, _, _, _, _, _⟩; exact e23.trans hx23)
                (fun rb4 hk4 hi3' _ _ => by
                  have hk04 := rejWrapKeep_trans hk13 hk4
                  refine Reaches.mono_pre ?_ (hcont rb4 hk04 hi0' hi1' hi2' hi3')
                  unfold cnts4 sqz4 slots4; dsimp only [r0, r1, r2]
                  change (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb4 ∗
                    ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 1512#64) dq b3 ∗
                    ptsTo (slotBase + 1632#64) .full _ ∗ _) ⊢
                    (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb4 ∗
                      (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
                      (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (sqzBase + 1512#64) dq b3) ∗
                      (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R)
                  sep_perm)
              refine Reaches.mono_pre ?_ hl3_step
              dsimp only [r0, r1, r2]
              change (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb3 ∗
                ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _) ⊢
                (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb3 ∗
                  ptsTo (cntPtr + 24#64) .full _ ∗ ptsTo (sqzBase + 1512#64) dq b3 ∗ ptsTo (slotBase + 1632#64) .full _ ∗ _)
              sep_perm)
          refine Reaches.mono_pre ?_ hl2_step
          dsimp only [r0, r1]
          change (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb2 ∗
            ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _) ⊢
            (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb2 ∗
              ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (slotBase + 1088#64) .full _ ∗ _)
          sep_perm)
      refine Reaches.mono_pre ?_ hl1_step
      dsimp only [r0]
      have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
      have hz0b : sqzBase + BitVec.ofNat 64 (504 * 0) = sqzBase := BitVec.add_zero sqzBase
      have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
      rw [hz0a, hz0b, hz0c]
      change _ ⊢ (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb1 ∗
        ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (slotBase + 544#64) .full _ ∗ _)
      sep_perm)
  refine Reaches.mono_pre ?_ hl0
  have hz0a : cntPtr + (BitVec.ofNat 64 0 <<< 3) = cntPtr := BitVec.add_zero cntPtr
  have hz0b : sqzBase + BitVec.ofNat 64 (504 * 0) = sqzBase := BitVec.add_zero sqzBase
  have hz0c : slotBase + BitVec.ofNat 64 0 * 544#64 = slotBase := BitVec.add_zero slotBase
  rw [hz0a, hz0b, hz0c]
  change (CodeAtomLoaded kgRej1WrapAtom pl ∗ regsOwn rb ∗
    (ptsTo cntPtr .full _ ∗ ptsTo (cntPtr + 8#64) .full _ ∗ ptsTo (cntPtr + 16#64) .full _ ∗ ptsTo (cntPtr + 24#64) .full _) ∗
    (ptsTo sqzBase dq b0 ∗ ptsTo (sqzBase + 504#64) dq b1 ∗ ptsTo (sqzBase + 1008#64) dq b2 ∗ ptsTo (sqzBase + 1512#64) dq b3) ∗
    (ptsTo slotBase .full _ ∗ ptsTo (slotBase + 544#64) .full _ ∗ ptsTo (slotBase + 1088#64) .full _ ∗ ptsTo (slotBase + 1632#64) .full _) ∗ R) ⊢ _
  sep_perm

/-! ## 3. Main Theorem (`kg_sample_rej1_ok`) -/

/-- Discharges `KgSampleRej1Spec` (`+0x2034 → +0x2354`). -/
theorem kg_sample_rej1_ok : KgSampleRej1Spec := by
  constructor
  intro onExit pl sp dq b0 b1 b2 b3 rb R post _hsp16 hsp_bnd hb0 hb1 hb2 hb3 _hsp
    hx8 hx9 hx19 hx23 hx24 hcont
  let pl' := shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2020#64)
  have hpc_in : pl.atomAddr kyberKeyGenNeonAtom.id + kgRej1EntryOff =
      pl'.atomAddr kgRej1WrapAtom.id + 0x14#64 := by
    change _ = (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2020#64) + 0x14#64
    rw [BitVec.add_assoc]; rfl
  have hpc_out : pl'.atomAddr kgRej1WrapAtom.id + 0x334#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + kgRej1ExitOff := by
    change (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2020#64) + 0x334#64 = _
    rw [BitVec.add_assoc]; rfl
  rw [hpc_in]
  refine Reaches.dupl_pers ?_
  have hsub : KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kgRej1WrapAtom pl' :=
    (ctx_kyberKeyGenNeon pl).trans (kgNeon_sub_rej1Wrap pl)
  have hcnt_bnd : (sp + 0x61d0#64).toNat + 32 ≤ 2 ^ 64 := sp_off_len_bound hsp_bnd 0x61d0 32
  have hslot_bnd : (sp + 0x0950#64).toNat + 2176 ≤ 2 ^ 64 := sp_off_len_bound hsp_bnd 0x0950 2176
  have hrun := kgRej1Wrap_ok (onExit := onExit) (pl := pl')
    (cntPtr := sp + 0x61d0#64) (slotBase := sp + 0x0950#64) (sqzBase := sp + 0x5250#64) (dq := dq)
    hcnt_bnd hslot_bnd hb0 hb1 hb2 hb3
    rejSlotRawInv_init rejSlotRawInv_init rejSlotRawInv_init rejSlotRawInv_init
    (rb := rb) (R := KyberKeyGenLoadedCtx pl ∗ R) (post := post)
    hx8 hx9 hx24 hx19 hx23
    (fun rb' hkeep hi0 hi1 hi2 hi3 => by
      rw [hpc_out]
      refine Reaches.mono_pre ?_ (hcont rb' hkeep hi0 hi1 hi2 hi3)
      exact (sepConj_elim_right _ _).trans (by sep_perm))
  refine Reaches.mono_pre ?_ hrun
  exact (sepConj_mono_left _ hsub).trans (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1
