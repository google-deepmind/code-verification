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

Proves `kg_sample_rej1_ok : KgSampleRej1Spec` (`+0x2034 → +0x2354` of `kyberKeyGenNeonAtom`)
using `KyberSampleRej4.step_rejWrap4` and shared `rejInnerSegAtom`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs Reaches regsOwn ptsTo
  sepConj_mono_left sepConj_elim_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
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
  reaches_subslice_code RejFoldKeep rejInner_chunks_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (
  RejWrapKeep rejWrapKeep_trans rejWrapKeep_of_fold
  shift30_add10 shift30_sub2c slot_j_bnd cnt_j_bnd step_rejWrap4
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRej1EntryOff kgRej1ExitOff KgSampleRej1Spec
)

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

private theorem kgRej1Wrap_lane {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cntPtr slotBase sqzBase : BitVec 64} {dq : Dfrac}
    (hcnt : cntPtr.toNat + 32 ≤ 2 ^ 64) (hslot : slotBase.toNat + 2176 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 4)
    {buf : List (BitVec 8)} (hbuf : buf.length = 504)
    {cands : List Nat} {s : Nat} {hws : List (BitVec 16)} (hinv : RejSlotRawInv cands s hws)
    {rb : MachineRegs} (R : SepProp) {post : BitVec 64 → SepProp}
    (hlane : rb.x8 = BitVec.ofNat 64 j)
    (hsqz : rb.x9 = (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64)
    (hP : rb.x24 = cntPtr ∧ rb.x19 = slotBase ∧ rb.x23 = 544#64)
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
  rcases hP with ⟨hcntR, hslotR, hx23⟩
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
      refine Reaches.mono_pre ((sepConj_elim_right _ _).trans (by sep_perm)) ?_
      change Reaches onExit ((pl.atomAddr kgRej1WrapAtom.id + 0x30#64) - 44#64) _ post
      rw [shift30_sub2c]
      have hrb1 : rb1 = { rb1 with x8 := BitVec.ofNat 64 j + 1#64, x10 := BitVec.ofNat 64 j, x9 := (sqzBase + BitVec.ofNat 64 (504 * j)) + 11#64, x11 := BitVec.ofNat 64 (rejChunksFoldPure buf 21 s hws).1, x24 := cntPtr, x19 := slotBase, x23 := 544#64 } := by
        cases rb1; dsimp only at *; subst hx8_1 hx9_1 hx10_1 hx11_1 hx19_1 hx23_1 hx24_1; rfl
      rw [hrb1]; clear hrb1
      rw [List.take_of_length_le (by omega : buf.length ≤ 24 * 21)] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (sym_step; sym_step; sym_step; sym_branch hbeq
         refine bind_regs_code fun rb' hrb' => Reaches.mono_pre (by sep_perm)
           (hcont rb'
             (rejWrapKeep_trans (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
               (by rw [hrb']; prove_wrap_keep))
             hinv1 (by rw [hrb']; rfl) (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))))
  refine Reaches.mono_pre ?_ hinner; sep_perm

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
  have hrun := step_rejWrap4 (onExit := onExit) (pl := pl') (atom := kgRej1WrapAtom)
    (cntPtr := sp + 0x61d0#64) (slotBase := sp + 0x0950#64) (sqzBase := sp + 0x5250#64) (dq := dq)
    (nChunks := 21) (stride := 504)
    (laneReg := MachineRegs.x8) (sqzReg := MachineRegs.x9)
    (P := fun r => r.x24 = sp + 0x61d0#64 ∧ r.x19 = sp + 0x0950#64 ∧ r.x23 = 544#64)
    (fun hk ⟨h1, h2, h3⟩ => ⟨hk.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1, hk.2.2.2.2.2.2.2.1.trans h2, hk.2.2.2.2.2.2.2.2.2.2.2.1.trans h3⟩)
    (fun j hj => kgRej1Wrap_lane hcnt_bnd hslot_bnd j hj)
    hb0 hb1 hb2 hb3 rejSlotRawInv_init rejSlotRawInv_init rejSlotRawInv_init rejSlotRawInv_init
    (rb := rb) (R := KyberKeyGenLoadedCtx pl ∗ R) (post := post)
    hx8 hx9 ⟨hx24, hx19, hx23⟩
    (fun rb' hkeep hi0 hi1 hi2 hi3 => by
      rw [hpc_out]
      refine Reaches.mono_pre ?_ (hcont rb' hkeep hi0 hi1 hi2 hi3)
      exact (sepConj_elim_right _ _).trans (by sep_perm))
  refine Reaches.mono_pre ?_ hrun
  exact (sepConj_mono_left _ hsub).trans (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej1
