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

Discharges `KgSampleRej2Spec` (`+0x2dd4 → +0x30f4` of `kyberKeyGenNeonAtom`)
using `KyberSampleRej4.step_rejWrap4` and shared `rejInnerSegAtom`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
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
  kgRej2EntryOff kgRej2ExitOff KgSampleRej2Spec
)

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
    (hP : rb.x24 = cntPtr ∧ rb.x19 = slotBase ∧ rb.x23 = 544#64)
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
  rcases hP with ⟨hcntR, hslotR, hx23⟩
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
      refine AtomSep.Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm)) ?_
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
      rw [List.take_of_length_le (by omega : buf.length ≤ 24 * 7)] at hinv1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (sym_step; sym_step; sym_step; sym_branch hbeq
         refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre (by sep_perm)
           (hcont rb'
             (rejWrapKeep_trans
               (rejWrapKeep_trans (by rw [hrb0]; prove_wrap_keep) (rejWrapKeep_of_fold hk1'))
               (by rw [hrb']; prove_wrap_keep))
             hinv1 (by rw [hrb']; rfl)
             (by rw [hrb']; dsimp only; repeat rw [BitVec.add_assoc]; rfl))))
  refine AtomSep.Reaches.mono_pre ?_ hinner; sep_perm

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
  rw [AtomSep.pers_dup_left (KyberKeyGenLoadedCtx pl)]
  let pl' := shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64)
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2EntryOff = pl'.atomAddr rejWrapKg2Atom.id + 0x14#64 by
    change pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dd4#64 = (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64) + 0x14#64
    rw [BitVec.add_assoc]; rfl]
  have hrun := step_rejWrap4 (onExit := onExit) (pl := pl') (atom := rejWrapKg2Atom)
    (cntPtr := sp + 0x61d0#64) (slotBase := sp + 0x0950#64) (sqzBase := sp + 0x5bd0#64) (dq := dq)
    (nChunks := 7) (stride := 168) (laneReg := MachineRegs.x10) (sqzReg := MachineRegs.x8)
    (P := fun r => r.x24 = sp + 0x61d0#64 ∧ r.x19 = sp + 0x0950#64 ∧ r.x23 = 544#64)
    (fun hk ⟨h1, h2, h3⟩ => ⟨hk.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1, hk.2.2.2.2.2.2.2.1.trans h2, hk.2.2.2.2.2.2.2.2.2.2.2.1.trans h3⟩)
    (fun j hj => rejWrap_kg2_lane hcnt hslot j hj)
    hb0 hb1 hb2 hb3 hi0 hi1 hi2 hi3
    (rb := rb) (R := KyberKeyGenLoadedCtx pl ∗ R) (post := post)
    hx10 hx8 ⟨hx24, hx19, hx23⟩
    fun rb' hk hi0' hi1' hi2' hi3' => by
      rw [show pl'.atomAddr rejWrapKg2Atom.id + 0x334#64 = pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2ExitOff by
        change (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2dc0#64) + 0x334#64 = pl.atomAddr kyberKeyGenNeonAtom.id + 0x30f4#64
        rw [BitVec.add_assoc]; rfl]
      exact AtomSep.Reaches.mono_pre ((AtomSep.sepConj_elim_right _ _).trans (by sep_perm))
        (hcont rb' hk hi0' hi1' hi2' hi3')
  exact AtomSep.Reaches.mono_pre ((AtomSep.sepConj_mono_left _ (ctx_rejWrapKg2 pl)).trans (by sep_perm)) hrun

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2
