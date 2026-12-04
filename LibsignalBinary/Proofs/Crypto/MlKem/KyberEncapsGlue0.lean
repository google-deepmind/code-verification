/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

/-!
# Shared Specs, Wrappers, Prologues, & Epilogues for Kyber-1024 (`KyberEncapsGlue0`)

Defines the AAPCS64 contracts (`kyberEncapsSpec`, `kyberEncapsNeonSpec`, `kyberDecapsSpec`,
`kyberDecapsNeonSpec`), proves the 4-instruction tail-call wrappers (`kyberEncapsAtom`,
`kyberDecapsAtom`), and verifies the shared 160-byte callee-save prologues, 8-page stack probes,
and epilogue `ret` blocks for both `neon::kyber_encapsulate` and `neon::kyber_decapsulate`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0

open Arm64 (leBytes64 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp pers_dup
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_comm sepConj_elim_left
  sepConj_mono sepConj_mono_left sepConj_mono_right stackBelow_alloc stackBelow_free_uninit
  step_atom_tail_jump26_conseq)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RelocSite relocSiteAt
  step_atom_call26_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  kyber1024EncapsVec kyber1024DecapsVec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsAtom kyberEncapsNeonAtom kyberDecapsAtom kyberDecapsNeonAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (
  probe_kyber_encapsulate probe_kyber_decapsulate
)

/-! ## 1. AAPCS64 Specifications & 4-Instruction Tail-Call Wrappers -/

/-- AAPCS64 contract for `mlkem1024::kyber::encapsulate` (`x8 = sretPtr` `1600` B,
    `x0 = pkPtr` `1568` B, `x1 = randPtr` `32` B) under `Kyber1024EncapsTerminates pk.toList`. -/
@[expose] noncomputable def kyberEncapsSpec (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) : AbiSpec where
  stackNeed := 34288
  pre := fun rb =>
    ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
    ptsTo rb.x0 dqPk pk.toList ∗
    ptsTo rb.x1 dqRand rand.toList ∗
    ptsToUninit rb.x8 1600
  post := fun rb _ =>
    ptsTo rb.x0 dqPk pk.toList ∗
    ptsTo rb.x1 dqRand rand.toList ∗
    ptsTo rb.x8 .full
      ((kyber1024EncapsVec pk rand).1.toList ++ (kyber1024EncapsVec pk rand).2.toList)

theorem kyberEncapsSpec_frameX16 (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyberEncapsSpec dqPk dqRand pk rand).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kyberEncapsSpec_frameX30 (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyberEncapsSpec dqPk dqRand pk rand).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Internal AAPCS64 contract for `neon::kyber_encapsulate` (`x0 = sretPtr` `1600` B,
    `x1 = pkPtr` `1568` B, `x2 = randPtr` `32` B). -/
@[expose] noncomputable def kyberEncapsNeonSpec (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) : AbiSpec where
  stackNeed := 34288
  pre := fun rb =>
    ⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
    ptsTo rb.x1 dqPk pk.toList ∗
    ptsTo rb.x2 dqRand rand.toList ∗
    ptsToUninit rb.x0 1600
  post := fun rb _ =>
    ptsTo rb.x1 dqPk pk.toList ∗
    ptsTo rb.x2 dqRand rand.toList ∗
    ptsTo rb.x0 .full
      ((kyber1024EncapsVec pk rand).1.toList ++ (kyber1024EncapsVec pk rand).2.toList)

theorem kyberEncapsNeonSpec_frameX16 (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyberEncapsNeonSpec dqPk dqRand pk rand).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kyberEncapsNeonSpec_frameX30 (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (kyberEncapsNeonSpec dqPk dqRand pk rand).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `mlkem1024::kyber::decapsulate` (`x8 = sretPtr` `32` B,
    `x0 = skPtr` `3168` B, `x1 = ctPtr` `1568` B) under `Kyber1024DecapsTerminates sk.toList`. -/
@[expose] noncomputable def kyberDecapsSpec (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) : AbiSpec where
  stackNeed := 36096
  pre := fun rb =>
    ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
    ptsTo rb.x0 dqSk sk.toList ∗
    ptsTo rb.x1 dqCt ct.toList ∗
    ptsToUninit rb.x8 32
  post := fun rb _ =>
    ptsTo rb.x0 dqSk sk.toList ∗
    ptsTo rb.x1 dqCt ct.toList ∗
    ptsTo rb.x8 .full (kyber1024DecapsVec sk ct).toList

theorem kyberDecapsSpec_frameX16 (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    (kyberDecapsSpec dqSk dqCt sk ct).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kyberDecapsSpec_frameX30 (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    (kyberDecapsSpec dqSk dqCt sk ct).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Internal AAPCS64 contract for `neon::kyber_decapsulate` (`x0 = sretPtr` `32` B,
    `x1 = skPtr` `3168` B, `x2 = ctPtr` `1568` B). -/
@[expose] noncomputable def kyberDecapsNeonSpec (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) : AbiSpec where
  stackNeed := 36096
  pre := fun rb =>
    ⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
    ptsTo rb.x1 dqSk sk.toList ∗
    ptsTo rb.x2 dqCt ct.toList ∗
    ptsToUninit rb.x0 32
  post := fun rb _ =>
    ptsTo rb.x1 dqSk sk.toList ∗
    ptsTo rb.x2 dqCt ct.toList ∗
    ptsTo rb.x0 .full (kyber1024DecapsVec sk ct).toList

theorem kyberDecapsNeonSpec_frameX16 (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    (kyberDecapsNeonSpec dqSk dqCt sk ct).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kyberDecapsNeonSpec_frameX30 (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568) :
    (kyberDecapsNeonSpec dqSk dqCt sk ct).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Reduces `kyberEncapsAtom` (`mov x2, x1; mov x1, x0; mov x0, x8; b neon::kyber_encapsulate`)
    to `kyberEncapsNeonAtom`. -/
theorem kyber_encapsulate_wrapper_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dqPk dqRand : Dfrac)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32)
    (hneon : AbiCallOk onExit (pl.atomAddr kyberEncapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsNeonSpec dqPk dqRand pk rand)) :
    AbiCallOk onExit (pl.atomAddr kyberEncapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberEncapsSpec dqPk dqRand pk rand) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyberEncapsSpec]
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hdup :
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 34288 ∗
        (⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
          ptsTo rb.x0 dqPk pk.toList ∗ ptsTo rb.x1 dqRand rand.toList ∗
          ptsToUninit rb.x8 1600)) ⊢
      (CodeAtomLoaded kyberEncapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        StackBelow rb.sp 34288 ∗
        (⌜Kyber1024EncapsTerminates pk.toList⌝ ∗
          ptsTo rb.x0 dqPk pk.toList ∗ ptsTo rb.x1 dqRand rand.toList ∗
          ptsToUninit rb.x8 1600)) := by
    conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode
  refine Reaches.mono_pre hdup ?_
  sym_steps 3
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      regsOwn { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 } ∗
      StackBelow rb.sp 34288 ∗
      (kyberEncapsNeonSpec dqPk dqRand pk rand).pre
        { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 } ∗ emp)
    (by dsimp only [kyberEncapsNeonSpec]; sep_frame) ?_
  refine step_atom_tail_jump26_conseq
    (atom := kyberEncapsAtom) (off := 0x0c)
    (r := { offset := 0x0c, kind := .jump26, target := .atom kyberEncapsNeonAtom.id 0, addend := 0 })
    (rb0 := rb) (spec := kyberEncapsNeonSpec dqPk dqRand pk rand)
    hcode (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide)
    rfl
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
      d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    hsp (Nat.le_refl 34288)
    (by simpa [LinkPlacement.callTarget, hpl.ven_encaps_wrap, LinkPlacement.targetBase] using hneon)
    fun rb' _ => ?_
  dsimp only [kyberEncapsNeonSpec]
  sep_frame

/-- Reduces `kyberDecapsAtom` (`mov x2, x1; mov x1, x0; mov x0, x8; b neon::kyber_decapsulate`)
    to `kyberDecapsNeonAtom`. -/
theorem kyber_decapsulate_wrapper_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dqSk dqCt : Dfrac)
    (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568)
    (hneon : AbiCallOk onExit (pl.atomAddr kyberDecapsNeonAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsNeonSpec dqSk dqCt sk ct)) :
    AbiCallOk onExit (pl.atomAddr kyberDecapsAtom.id)
      (Kyber1024LoadedCtx pl) (kyberDecapsSpec dqSk dqCt sk ct) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [kyberDecapsSpec]
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hdup :
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 36096 ∗
        (⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
          ptsTo rb.x0 dqSk sk.toList ∗ ptsTo rb.x1 dqCt ct.toList ∗
          ptsToUninit rb.x8 32)) ⊢
      (CodeAtomLoaded kyberDecapsAtom pl ∗ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        StackBelow rb.sp 36096 ∗
        (⌜Kyber1024DecapsTerminates sk.toList⌝ ∗
          ptsTo rb.x0 dqSk sk.toList ∗ ptsTo rb.x1 dqCt ct.toList ∗
          ptsToUninit rb.x8 32)) := by
    conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
    rw [sepConj_assoc]
    exact sepConj_mono_left _ hcode
  refine Reaches.mono_pre hdup ?_
  sym_steps 3
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      regsOwn { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 } ∗
      StackBelow rb.sp 36096 ∗
      (kyberDecapsNeonSpec dqSk dqCt sk ct).pre
        { rb with x0 := rb.x8, x1 := rb.x0, x2 := rb.x1 } ∗ emp)
    (by dsimp only [kyberDecapsNeonSpec]; sep_frame) ?_
  refine step_atom_tail_jump26_conseq
    (atom := kyberDecapsAtom) (off := 0x0c)
    (r := { offset := 0x0c, kind := .jump26, target := .atom kyberDecapsNeonAtom.id 0, addend := 0 })
    (rb0 := rb) (spec := kyberDecapsNeonSpec dqSk dqCt sk ct)
    hcode (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide)
    rfl
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
      d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    hsp (Nat.le_refl 36096)
    (by simpa [LinkPlacement.callTarget, hpl.ven_decaps_wrap, LinkPlacement.targetBase] using hneon)
    fun rb' _ => ?_
  dsimp only [kyberDecapsNeonSpec]
  sep_frame

/-! ## 2. Sub-Atom & `call26` Combinators -/

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post :=
  h r rfl

theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun h => ?_
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

theorem with_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom seg : CodeAtom} {ctx R : SepProp} [SepPersistent ctx]
    {start : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsub : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)))
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R))
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 start) (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [sepConj_assoc]
    exact sepConj_mono_left (ctx ∗ R) (Entails.trans hcode hsub)
  have hpc : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 start := by
    dsimp [shiftPl]; exact BitVec.add_zero _
  rw [← hpc]
  exact Reaches.mono_pre hdup hstep

/-- Framing-friendly `BL` (`call26`) step rule on large `CodeAtom`s (caller passes
    `(hrel := by decide +kernel)` and `(hw0 := by decide +kernel)`). -/
theorem step_call26_kyber {onExit : ProcessOutcome → Prop}
    {ctx P Frame : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {entry : BitVec 64} {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hven : pl.veneerAt atom.id off = none)
    (hent : pl.targetBase r.target = entry)
    (hok : AbiCallOk onExit entry ctx spec)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ P) post := by
  have hct : pl.callTarget atom.id off r.target = entry := by
    simp [LinkPlacement.callTarget, hven, hent]
  have hpre' : (ctx ∗ regsOwn rb ∗ P) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame) :=
    sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hpre)
  refine Reaches.mono_pre hpre' ?_
  refine step_atom_call26_frameX30 hx30 hctx hrel hkind hadd hndef hw0 halign_atom hsp hcap
    (hct.symm ▸ hok) fun rb' hcs => ?_
  rw [Carbon.atomAddr_add_off_add4]
  exact hcont rb' hcs

/-! ## 3. Shared 160-Byte Callee-Save Frame, Prologues, & Epilogues -/

/-- 160-byte (`0xa0`) callee-save spill slot `[sp1 .. sp1 + 0xa0)` saved at `+0x0000..+0x0028`
    and restored at `enc +0xaccc..+0xacf4` / `dec +0xe6b8..+0xe6e0`. -/
@[expose] def calleeSaveSlot160 (sp1 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo sp1 .full
    (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
  ptsTo (sp1 + 0x10#64) .full
    (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
  ptsTo (sp1 + 0x20#64) .full
    (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
  ptsTo (sp1 + 0x30#64) .full
    (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (sp1 + 0x40#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp1 + 0x60#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp1 + 0x70#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp1 + 0x80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp1 + 0x90#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem bv_sub_sub_64 (a b c : BitVec 64) :
    (a - b) - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem merge_ptsTo_16_tail {p : BitVec 64} {off : Nat}
    {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (hbnd : 16 + bs2.length ≤ 160) :
    (ptsTo (p + BitVec.ofNat 64 off) .full bs1 ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) .full bs2) =
    ptsTo (p + BitVec.ofNat 64 off) .full (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := p + BitVec.ofNat 64 off) (dq := .full)
    (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rwa [h1, show (p + BitVec.ofNat 64 off) + BitVec.ofNat 64 16 = p + BitVec.ofNat 64 (off + 16) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h

private theorem merge_ptsTo_head16 {p : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 16) (hbnd : 16 + bs2.length ≤ 160) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 16) .full bs2) =
    ptsTo p .full (bs1 ++ bs2) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rwa [h1] at h

theorem calleeSaveSlot160_to_uninit (sp1 : BitVec 64) (rb0 : MachineRegs) :
    calleeSaveSlot160 sp1 rb0 ⊢ |==> ptsToUninit sp1 160 := by
  dsimp only [calleeSaveSlot160]
  have hp16 : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := fun _ _ => by simp
  conv_lhs =>
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
        show (0x50#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
        show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
        show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
        show (0x90#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_16_tail (hp16 _ _) (by simp)]
    rw [merge_ptsTo_head16 (hp16 _ _) (by simp)]
  refine Entails.trans (ptsTo_uninit_of_full sp1 _) ?_
  simp only [List.length_append, Carbon.Pure.leBytes64_length]
  exact Entails.rfl

@[expose] def segEncPrologue : CodeAtom :=
  subAtom 5000 (slice_atom_bytes% kyberEncapsNeonAtom 0x0000 0x002c)
@[expose] def segEncSubSp : CodeAtom :=
  subAtom 5001 (slice_atom_bytes% kyberEncapsNeonAtom 0x0040 0x0004)
@[expose] def segEncEpilogue : CodeAtom :=
  subAtom 5002 (slice_atom_bytes% kyberEncapsNeonAtom 0xacc4 0x0034)

@[expose] def segDecPrologue : CodeAtom :=
  subAtom 5003 (slice_atom_bytes% kyberDecapsNeonAtom 0x0000 0x002c)
@[expose] def segDecSubSp : CodeAtom :=
  subAtom 5004 (slice_atom_bytes% kyberDecapsNeonAtom 0x0040 0x0004)
@[expose] def segDecEpilogue : CodeAtom :=
  subAtom 5005 (slice_atom_bytes% kyberDecapsNeonAtom 0xe6b0 0x0034)

private theorem subslice_enc_prologue (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncPrologue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0000#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0000) (len := 0x002c)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_enc_subsp (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncSubSp (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0040#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0040) (len := 0x0004)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_enc_epilogue (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xacc4) (len := 0x0034)
    kyberEncapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_dec_prologue (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecPrologue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0000#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0000) (len := 0x002c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_dec_subsp (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecSubSp (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x0040#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0040) (len := 0x0004)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_dec_epilogue (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe6b0) (len := 0x0034)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

/-- Steps `kyberEncapsNeonAtom` `+0x0000 .. +0x0044`: saves callee-saved registers into
    `calleeSaveSlot160 (rb0.sp - 160#64) rb0`, runs the 8-page probe loop, and allocates the
    `32,992`-byte (`0x80e0`) local frame at `spF = ((rb0.sp - 160#64) - 32768#64) - 224#64`. -/
theorem step_encaps_prologue_alloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcont : ∀ rb : MachineRegs,
      let sp1 := rb0.sp - 160#64
      let spF := (sp1 - 32768#64) - 224#64
      34288 ≤ rb0.sp.toNat →
      spF.toNat + 32992 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb.sp = spF →
      rb.x29 = spF + 0x8120#64 →
      rb.x0 = rb0.x0 → rb.x1 = rb0.x1 → rb.x2 = rb0.x2 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
          calleeSaveSlot160 sp1 rb0 ∗
          ptsToUninit spF 0x80e0 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 34288 ∗ R) post := by
  refine Reaches.mono_pre
    (P' := ⌜34288 ≤ rb0.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 34288 ∗ R))
    (by
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
        (sepConj_mono_left R (stackBelow_sp_bound rb0.sp 34288)))) ?_
      sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => ?_
  have hsp0_lt := rb0.sp.isLt
  let sp1 := rb0.sp - 160#64
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  -- Step +0x0000 .. +0x002c on segEncPrologue
  rw [← BitVec.add_zero (pl.atomAddr kyberEncapsNeonAtom.id),
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
  refine with_subAtom hcode (subslice_enc_prologue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncPrologue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0#64)) ∗
      regsOwn rb0 ∗ StackBelow rb0.sp 34288 ∗ ctx ∗ R)
    (by sep_frame) ?_
  sym_stack_alloc 160
  have hcs_split : ptsToUninit (rb0.sp - 160#64) 160 = uninitSlots (rb0.sp - 160#64) 0 16 10 := by
    conv_lhs =>
      rw [show (160 : Nat) = 16 * 10 from rfl, ← BitVec.add_zero (rb0.sp - 160#64),
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact ptsToUninit_eq_uninitSlots (rb0.sp - 160#64) 0 16 10 (by decide)
  sep_rw [hcs_split]
  dsimp only [uninitSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, Carbon.sepConj_emp]
  sym_steps 11
  change Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x2c#64) _ _
  -- Fold calleeSaveSlot160 and run 8-page probe (+0x2c .. +0x40)
  refine Reaches.mono_pre
    (P' := ctx ∗
      regsOwn { rb0 with sp := sp1, x29 := sp1 + 0x40#64 } ∗
      StackBelow sp1 34128 ∗
      (calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [calleeSaveSlot160, sp1]; sep_frame) ?_
  refine probe_kyber_encapsulate hcode hsp1_al (by decide : 32768 ≤ 34128) ?_
  dsimp only
  apply bind_regs; intro rbP hrbP
  let sp2 := sp1 - 32768#64
  have hsp2_nat : sp2.toNat = sp1.toNat - 32768 := by
    dsimp only [sp2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  let spF := sp2 - 224#64
  have hspF_nat : spF.toNat = sp2.toNat - 224 := by
    dsimp only [spF]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hrbP_sp : rbP.sp = sp2 := by subst hrbP; rfl
  change Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x40) _ _
  refine with_subAtom hcode (subslice_enc_subsp pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncSubSp (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x40#64)) ∗
      regsOwn rbP ∗
      StackBelow rbP.sp 1360 ∗
      (ctx ∗ ptsToUninit sp2 32768 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by rw [hrbP_sp]; sep_frame) ?_
  sym_stack_alloc 224
  sym_steps 1
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x40#64)).atomAddr
      segEncSubSp.id + 0x04#64 = pl.atomAddr kyberEncapsNeonAtom.id + 0x0044#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hmerge_frame :
      (ptsToUninit spF 224 ∗ ptsToUninit sp2 32768) = ptsToUninit spF 0x80e0 := by
    have h := (ptsToUninit_add (addr := spF) (m := 224) (n := 32768) (by decide)).symm
    have haddr : spF + 224#64 = sp2 := by
      dsimp only [spF]; rw [BitVec.sub_add_cancel]
    rwa [haddr] at h
  have hx29_eq : sp1 + 0x40#64 = spF + 0x8120#64 := by
    dsimp only [spF, sp2]
    rw [bv_sub_sub_64]
    change sp1 + 0x40#64 = (sp1 - 0x80e0#64) + 0x8120#64
    have : 0x8120#64 = 0x80e0#64 + 0x40#64 := rfl
    rw [this, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [hrbP_sp]
  refine Reaches.mono_pre
    (P' := ptsToUninit spF 0x80e0 ∗
      (ctx ∗ regsOwn { rbP with sp := spF } ∗
        StackBelow spF 1136 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [spF]; sep_rw [hmerge_frame]; sep_frame) ?_
  refine Carbon.Reaches_ptsToUninit_va_bound (by decide : 0 < 0x80e0) fun hva => ?_
  refine Reaches.mono_pre ?_
    (hcont { rbP with sp := spF } hsp0_ge (Nat.le_trans hva (by decide)) hspF_al rfl
      (by subst hrbP; exact hx29_eq) (by subst hrbP; rfl) (by subst hrbP; rfl) (by subst hrbP; rfl))
  sep_frame

/-- Steps `kyberDecapsNeonAtom` `+0x0000 .. +0x0044`: saves callee-saved registers into
    `calleeSaveSlot160 (rb0.sp - 160#64) rb0`, runs the 8-page probe loop, and allocates the
    `34,800`-byte (`0x87f0`) local frame at `spF = ((rb0.sp - 160#64) - 32768#64) - 2032#64`. -/
theorem step_decaps_prologue_alloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcont : ∀ rb : MachineRegs,
      let sp1 := rb0.sp - 160#64
      let spF := (sp1 - 32768#64) - 2032#64
      36096 ≤ rb0.sp.toNat →
      spF.toNat + 34800 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb.sp = spF →
      rb.x29 = spF + 0x8830#64 →
      rb.x0 = rb0.x0 → rb.x1 = rb0.x1 → rb.x2 = rb0.x2 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
          calleeSaveSlot160 sp1 rb0 ∗
          ptsToUninit spF 0x87f0 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 36096 ∗ R) post := by
  refine Reaches.mono_pre
    (P' := ⌜36096 ≤ rb0.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 36096 ∗ R))
    (by
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
        (sepConj_mono_left R (stackBelow_sp_bound rb0.sp 36096)))) ?_
      sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => ?_
  have hsp0_lt := rb0.sp.isLt
  let sp1 := rb0.sp - 160#64
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  rw [← BitVec.add_zero (pl.atomAddr kyberDecapsNeonAtom.id),
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
  refine with_subAtom hcode (subslice_dec_prologue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecPrologue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0#64)) ∗
      regsOwn rb0 ∗ StackBelow rb0.sp 36096 ∗ ctx ∗ R)
    (by sep_frame) ?_
  sym_stack_alloc 160
  have hcs_split : ptsToUninit (rb0.sp - 160#64) 160 = uninitSlots (rb0.sp - 160#64) 0 16 10 := by
    conv_lhs =>
      rw [show (160 : Nat) = 16 * 10 from rfl, ← BitVec.add_zero (rb0.sp - 160#64),
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact ptsToUninit_eq_uninitSlots (rb0.sp - 160#64) 0 16 10 (by decide)
  sep_rw [hcs_split]
  dsimp only [uninitSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, Carbon.sepConj_emp]
  sym_steps 11
  change Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x2c#64) _ _
  refine Reaches.mono_pre
    (P' := ctx ∗
      regsOwn { rb0 with sp := sp1, x29 := sp1 + 0x40#64 } ∗
      StackBelow sp1 35936 ∗
      (calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [calleeSaveSlot160, sp1]; sep_frame) ?_
  refine probe_kyber_decapsulate hcode hsp1_al (by decide : 32768 ≤ 35936) ?_
  dsimp only
  apply bind_regs; intro rbP hrbP
  let sp2 := sp1 - 32768#64
  have hsp2_nat : sp2.toNat = sp1.toNat - 32768 := by
    dsimp only [sp2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  let spF := sp2 - 2032#64
  have hspF_nat : spF.toNat = sp2.toNat - 2032 := by
    dsimp only [spF]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hrbP_sp : rbP.sp = sp2 := by subst hrbP; rfl
  change Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0x40) _ _
  refine with_subAtom hcode (subslice_dec_subsp pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecSubSp (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x40#64)) ∗
      regsOwn rbP ∗
      StackBelow rbP.sp 3168 ∗
      (ctx ∗ ptsToUninit sp2 32768 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by rw [hrbP_sp]; sep_frame) ?_
  sym_stack_alloc 2032
  sym_steps 1
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x40#64)).atomAddr
      segDecSubSp.id + 0x04#64 = pl.atomAddr kyberDecapsNeonAtom.id + 0x0044#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hmerge_frame :
      (ptsToUninit spF 2032 ∗ ptsToUninit sp2 32768) = ptsToUninit spF 0x87f0 := by
    have h := (ptsToUninit_add (addr := spF) (m := 2032) (n := 32768) (by decide)).symm
    have haddr : spF + 2032#64 = sp2 := by
      dsimp only [spF]; rw [BitVec.sub_add_cancel]
    rwa [haddr] at h
  have hx29_eq : sp1 + 0x40#64 = spF + 0x8830#64 := by
    dsimp only [spF, sp2]
    rw [bv_sub_sub_64]
    change sp1 + 0x40#64 = (sp1 - 0x87f0#64) + 0x8830#64
    have : 0x8830#64 = 0x87f0#64 + 0x40#64 := rfl
    rw [this, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [hrbP_sp]
  refine Reaches.mono_pre
    (P' := ptsToUninit spF 0x87f0 ∗
      (ctx ∗ regsOwn { rbP with sp := spF } ∗
        StackBelow spF 1136 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [spF]; sep_rw [hmerge_frame]; sep_frame) ?_
  refine Carbon.Reaches_ptsToUninit_va_bound (by decide : 0 < 0x87f0) fun hva => ?_
  refine Reaches.mono_pre ?_
    (hcont { rbP with sp := spF } hsp0_ge (Nat.le_trans hva (by decide)) hspF_al rfl
      (by subst hrbP; exact hx29_eq) (by subst hrbP; rfl) (by subst hrbP; rfl) (by subst hrbP; rfl))
  sep_frame

/-- Steps `kyberEncapsNeonAtom` `+0xacc4 .. +0xacf8`: deallocates the `32,992`-byte local frame,
    restores all 20 callee-saved registers from `calleeSaveSlot160`, reunites `StackBelow rb0.sp 34288`,
    and executes `ret`. -/
theorem step_encaps_epilogue_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Q : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs}
    (hcode : ctx ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl)
    (hsp0_ge : 34288 ≤ rb0.sp.toNat)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = ((rb0.sp - 160#64) - 32768#64) - 224#64) :
    let sp1 := rb0.sp - 160#64
    let spF := (sp1 - 32768#64) - 224#64
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit spF 0x80e0 ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 34288 ∗ Q) := by
  intro sp1 spF
  have hsp0_lt := rb0.sp.isLt
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  have hspF_eq : spF = sp1 - BitVec.ofNat 64 0x80e0 := by
    dsimp only [spF]; rw [bv_sub_sub_64]; rfl
  have hfree_local :
      (StackBelow spF 1136 ∗ ptsToUninit spF 0x80e0) = StackBelow sp1 34128 := by
    rw [hspF_eq]
    exact stackBelow_free_uninit (sp := sp1) (rem := 1136) (frame := 0x80e0) (by omega)
  have hsp_add : ((rb0.sp - 160#64 - 32768#64) - 224#64) + BitVec.ofNat 64 (32768 + 224) = sp1 := by
    dsimp only [sp1]
    rw [bv_sub_sub_64 (rb0.sp - 160#64)]
    exact BitVec.sub_add_cancel (rb0.sp - 160#64) 0x80e0#64
  have hsp1_add : sp1 + 160#64 = rb0.sp := by
    dsimp only [sp1]; exact BitVec.sub_add_cancel rb0.sp 160#64
  change Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xacc4) _ _
  refine with_subAtom hcode (subslice_enc_epilogue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
      regsOwn rb ∗ StackBelow sp1 34128 ∗ calleeSaveSlot160 sp1 rb0 ∗ ctx ∗ Q)
    (by sep_rw [hfree_local]; sep_frame) ?_
  dsimp only [calleeSaveSlot160]
  sym_steps 2
  rw [hrb_sp, hsp_add]
  sym_steps 10
  rw [hsp1_add]
  apply bind_regs; intro rbE hrbE
  refine Carbon.Reaches.bupd_left
    (Q := ptsToUninit sp1 160 ∗
      (CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
        regsOwn rbE ∗ StackBelow sp1 34128 ∗ ctx ∗ Q))
    ?_ ?_
  · refine Entails.trans
      (by dsimp only [calleeSaveSlot160]; sep_frame :
        _ ⊢ calleeSaveSlot160 sp1 rb0 ∗
          (CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
            regsOwn rbE ∗ StackBelow sp1 34128 ∗ ctx ∗ Q)) ?_
    exact Entails.trans (sepConj_mono_left _ (calleeSaveSlot160_to_uninit sp1 rb0)) (Carbon.bupd_frame_r _ _)
  have hfree_cs : (StackBelow sp1 34128 ∗ ptsToUninit sp1 160) = StackBelow rb0.sp 34288 :=
    stackBelow_free_uninit (sp := rb0.sp) (rem := 34128) (frame := 160) (by omega)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
      regsOwn rbE ∗ StackBelow rb0.sp 34288 ∗ Q)
    (by
      have hreorder :
          (ptsToUninit sp1 160 ∗
            (CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
              regsOwn rbE ∗ StackBelow sp1 34128 ∗ ctx ∗ Q)) ⊢
          (CodeAtomLoaded segEncEpilogue (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64)) ∗
            regsOwn rbE ∗ (StackBelow sp1 34128 ∗ ptsToUninit sp1 160) ∗ Q) := by sep_cancel
      refine Entails.trans hreorder ?_
      rw [hfree_cs]; exact Entails.rfl) ?_
  subst hrbE
  sym_ret

/-- Steps `kyberDecapsNeonAtom` `+0xe6b0 .. +0xe6e4`: deallocates the `34,800`-byte local frame,
    restores all 20 callee-saved registers from `calleeSaveSlot160`, reunites `StackBelow rb0.sp 36096`,
    and executes `ret`. -/
theorem step_decaps_epilogue_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Q : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs}
    (hcode : ctx ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl)
    (hsp0_ge : 36096 ≤ rb0.sp.toNat)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = ((rb0.sp - 160#64) - 32768#64) - 2032#64) :
    let sp1 := rb0.sp - 160#64
    let spF := (sp1 - 32768#64) - 2032#64
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit spF 0x87f0 ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 36096 ∗ Q) := by
  intro sp1 spF
  have hsp0_lt := rb0.sp.isLt
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  have hspF_eq : spF = sp1 - BitVec.ofNat 64 0x87f0 := by
    dsimp only [spF]; rw [bv_sub_sub_64]; rfl
  have hfree_local :
      (StackBelow spF 1136 ∗ ptsToUninit spF 0x87f0) = StackBelow sp1 35936 := by
    rw [hspF_eq]
    exact stackBelow_free_uninit (sp := sp1) (rem := 1136) (frame := 0x87f0) (by omega)
  have hsp_add : ((rb0.sp - 160#64 - 32768#64) - 2032#64) + BitVec.ofNat 64 (32768 + 2032) = sp1 := by
    dsimp only [sp1]
    rw [bv_sub_sub_64 (rb0.sp - 160#64)]
    exact BitVec.sub_add_cancel (rb0.sp - 160#64) 0x87f0#64
  have hsp1_add : sp1 + 160#64 = rb0.sp := by
    dsimp only [sp1]; exact BitVec.sub_add_cancel rb0.sp 160#64
  change Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe6b0) _ _
  refine with_subAtom hcode (subslice_dec_epilogue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
      regsOwn rb ∗ StackBelow sp1 35936 ∗ calleeSaveSlot160 sp1 rb0 ∗ ctx ∗ Q)
    (by sep_rw [hfree_local]; sep_frame) ?_
  dsimp only [calleeSaveSlot160]
  sym_steps 2
  rw [hrb_sp, hsp_add]
  sym_steps 10
  rw [hsp1_add]
  apply bind_regs; intro rbE hrbE
  refine Carbon.Reaches.bupd_left
    (Q := ptsToUninit sp1 160 ∗
      (CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
        regsOwn rbE ∗ StackBelow sp1 35936 ∗ ctx ∗ Q))
    ?_ ?_
  · refine Entails.trans
      (by dsimp only [calleeSaveSlot160]; sep_frame :
        _ ⊢ calleeSaveSlot160 sp1 rb0 ∗
          (CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
            regsOwn rbE ∗ StackBelow sp1 35936 ∗ ctx ∗ Q)) ?_
    exact Entails.trans (sepConj_mono_left _ (calleeSaveSlot160_to_uninit sp1 rb0)) (Carbon.bupd_frame_r _ _)
  have hfree_cs : (StackBelow sp1 35936 ∗ ptsToUninit sp1 160) = StackBelow rb0.sp 36096 :=
    stackBelow_free_uninit (sp := rb0.sp) (rem := 35936) (frame := 160) (by omega)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
      regsOwn rbE ∗ StackBelow rb0.sp 36096 ∗ Q)
    (by
      have hreorder :
          (ptsToUninit sp1 160 ∗
            (CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
              regsOwn rbE ∗ StackBelow sp1 35936 ∗ ctx ∗ Q)) ⊢
          (CodeAtomLoaded segDecEpilogue (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe6b0#64)) ∗
            regsOwn rbE ∗ (StackBelow sp1 35936 ∗ ptsToUninit sp1 160) ∗ Q) := by sep_cancel
      refine Entails.trans hreorder ?_
      rw [hfree_cs]; exact Entails.rfl) ?_
  subst hrbE
  sym_ret

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
