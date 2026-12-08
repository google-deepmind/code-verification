/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

/-!
# `SampleNTT` Divergence Proof for Kyber-1024 Keygen (`KyberKeyGenSampleDiv`)

Establishes `SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym)` whenever
`¬ Kyber1024KeyGenTerminates seed`, proving pure user-space non-termination of
`mlkem1024::kyber::generate_key_pair` on the first diverging column `i₀ < 4`:
- Steps the 3-instruction AAPCS64 wrapper `kyberKeyGenAtom` (`x0=seedPtr, x8=sretPtr` →
  `x0=sretPtr, x1=seedPtr`) and the `0x6400`-byte prologue + 6-page `x9` stack-clash probe
  (`+0x0000 .. +0x0044`) into `kyberKeyGenNeonAtom + 0x0044`.
- Steps header setup + Round-3 `SHA3-512(d)` (`KyberKeyGenSamplePrologue`), terminating prefix
  columns `0 .. i₀ - 1` (`step_kg_col_term` + `step_kg_col_hdr_cont`), and column `i₀`'s initial
  `SampleNTT` pass (`step_kg_col_init3`) into the extra-block refill header `+0x240c`.
- Closes `AtomSep.ExecAt.stop_diverge_loop` oscillating `+0x240c ↔ +0x2458` (`kg_sample_keccak3_ok`'s
  two-point `refill_split`) when `¬ RowTerminates rho i₀`, and absorbs `R` via
  `sampleNttStuckPostKeygen_absorb`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleDiv

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails ExecAt MachineRegs Reaches SepPersistent SepProp StackBelow
  emp pers_dup ptsTo ptsToUninit ptsToUninit_add pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro
  stackBelow_shrink step_atom_jump26 stopAllowed
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)
open LibsignalBinary.Proofs.Crypto.Spec (kyberKeyGenSym)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (
  SampleNttDivergesAtPlKeygen SampleNttStuckPostKeygen sampleNttStuckPostKeygen_absorb
  readBytes_len_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (RowClampedInv)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyberAux (
  RowTerminates exists_first_div_row rowClampedInv_not_all256
  LoopMid reaches_cut_loopMid reaches_back_loopMid rowPerm
)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (step_probe_loop_x9)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs stackBelow_sp_bound with_subAtom calleeSaveSlot160
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenAtom kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGen ctx_kyberKeyGenNeon kgHeaderSep
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  aColSep aColUninit aMatUninit_eq_cols
  kgColBodyOff kgRefillHdrOff kgRefillK6Off
  KgColRegs KgPostSqzRegs kgRowConsts kgScratchUninit kgExtraHdrVState kgExtraHdrSpills
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSamplePrologue (kg_sample_prologue_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3 (kg_sample_keccak3_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRej2 (kg_sample_rej2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleTop (
  step_kg_col_hdr_cont step_kg_col_init3 step_kg_col_term
)

private theorem bv_sub_sub_64 (a b c : BitVec 64) : (a - b) - c = a - (b + c) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem pc_ne_add_4c (base : BitVec 64) (off mid : Nat)
    (hne : BitVec.ofNat 64 mid ≠ BitVec.ofNat 64 off) :
    base + BitVec.ofNat 64 mid ≠ base + BitVec.ofNat 64 off := by bv_omega

private theorem kyberKeyGenNeonAtom_bytes_len :
    kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by decide +kernel

private def segKgPrologue : CodeAtom :=
  subAtom 7000 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0000 0x002c)

private def segKgSubSp : CodeAtom :=
  subAtom 7001 (slice_atom_bytes% kyberKeyGenNeonAtom 0x0040 0x0004)

private theorem subslice_kg_prologue (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgPrologue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0000#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0000) (len := 0x002c)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

private theorem subslice_kg_subsp (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded segKgSubSp (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0040#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0040) (len := 0x0004)
    kyberKeyGenNeonAtom_bytes_len (by decide +kernel) (hrel := by decide +kernel)

set_option maxRecDepth 262144 in
private theorem step_keygen_prologue_alloc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcont : ∀ rb : MachineRegs,
      let sp1 := rb0.sp - 160#64
      let spF := (sp1 - 24576#64) - 864#64
      26736 ≤ rb0.sp.toNat →
      spF.toNat + 0x6400 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb.sp = spF →
      rb.x29 = spF + 0x63a0#64 →
      rb.x0 = rb0.x0 → rb.x1 = rb0.x1 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
          calleeSaveSlot160 sp1 rb0 ∗
          ptsToUninit spF 0x6360 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ R) post := by
  refine Reaches.mono_pre
    (P' := ⌜26736 ≤ rb0.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ R))
    (by
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
        (sepConj_mono_left R (stackBelow_sp_bound rb0.sp 26736)))) ?_
      sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => ?_
  have hsp0_lt := rb0.sp.isLt
  let sp1 := rb0.sp - 160#64
  have hsp1_nat : sp1.toNat = rb0.sp.toNat - 160 := by
    dsimp only [sp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp1_al : sp1.toNat % 16 = 0 := by omega
  rw [← BitVec.add_zero (pl.atomAddr kyberKeyGenNeonAtom.id),
      show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
  refine with_subAtom hcode (subslice_kg_prologue pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgPrologue (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0#64)) ∗
      regsOwn rb0 ∗ StackBelow rb0.sp 26736 ∗ ctx ∗ R)
    (by sep_frame) ?_
  sym_stack_alloc 160
  have hcs_split : ptsToUninit (rb0.sp - 160#64) 160 = uninitSlots (rb0.sp - 160#64) 0 16 10 := by
    conv_lhs =>
      rw [show (160 : Nat) = 16 * 10 from rfl, ← BitVec.add_zero (rb0.sp - 160#64),
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact ptsToUninit_eq_uninitSlots (rb0.sp - 160#64) 0 16 10 (by decide)
  sep_rw [hcs_split]
  dsimp only [uninitSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, AtomSep.sepConj_emp]
  sym_steps 11
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2c#64) _ _
  refine Reaches.mono_pre
    (P' := ctx ∗
      regsOwn { rb0 with sp := sp1, x29 := sp1 + 0x40#64 } ∗
      StackBelow sp1 26576 ∗
      (calleeSaveSlot160 sp1 rb0 ∗ R))
    (by dsimp only [calleeSaveSlot160, sp1]; sep_frame) ?_
  refine step_probe_loop_x9 (off := 0x2c) (nPages := 6#12)
    (rb := { rb0 with sp := sp1, x29 := sp1 + 0x40#64 }) hcode hsp1_al
    (by decide : 4096 * (6#12).toNat ≤ 26576) (hcont := ?_)
  dsimp only
  apply bind_regs; intro rbP hrbP
  let sp2 := sp1 - 24576#64
  have hsp2_nat : sp2.toNat = sp1.toNat - 24576 := by
    dsimp only [sp2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  let spF := sp2 - 864#64
  have hspF_nat : spF.toNat = sp2.toNat - 864 := by
    dsimp only [spF]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hrbP_sp : rbP.sp = sp2 := by subst hrbP; rfl
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 0x40) _ _
  refine with_subAtom hcode (subslice_kg_subsp pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segKgSubSp (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x40#64)) ∗
      regsOwn rbP ∗
      StackBelow rbP.sp 2000 ∗
      (ctx ∗ ptsToUninit sp2 24576 ∗ calleeSaveSlot160 sp1 rb0 ∗ R))
    (by rw [hrbP_sp]; sep_frame) ?_
  sym_stack_alloc 864
  sym_steps 1
  rw [show (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x40#64)).atomAddr
      segKgSubSp.id + 0x04#64 = pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hmerge_frame :
      (ptsToUninit spF 864 ∗ ptsToUninit sp2 24576) = ptsToUninit spF 0x6360 := by
    have h := (ptsToUninit_add (addr := spF) (m := 864) (n := 24576) (by decide)).symm
    have haddr : spF + 864#64 = sp2 := by
      dsimp only [spF]; rw [BitVec.sub_add_cancel]
    rwa [haddr] at h
  have hx29_eq : sp1 + 0x40#64 = spF + 0x63a0#64 := by
    dsimp only [spF, sp2]
    rw [bv_sub_sub_64]
    change sp1 + 0x40#64 = (sp1 - 0x6360#64) + 0x63a0#64
    have : 0x63a0#64 = 0x6360#64 + 0x40#64 := rfl
    rw [this, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hspF_bnd : spF.toNat + 0x6400 ≤ 2 ^ 64 := by omega
  rw [hrbP_sp]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rbP with sp := spF } ∗
      StackBelow spF 1136 ∗ calleeSaveSlot160 sp1 rb0 ∗ ptsToUninit spF 0x6360 ∗ R)
    (by dsimp only [spF]; sep_rw [hmerge_frame]; sep_frame) ?_
  exact hcont { rbP with sp := spF } hsp0_ge hspF_bnd hspF_al rfl
    (by subst hrbP; exact hx29_eq) (by subst hrbP; rfl) (by subst hrbP; rfl)

private theorem step_keygen_wrap_to_0044 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {rb : MachineRegs} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    {stackNeed : Nat} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 26736 ≤ stackNeed)
    (hcont : ∀ rb1 : MachineRegs,
      let sp1 := rb.sp - 160#64
      let spF := (sp1 - 24576#64) - 864#64
      26736 ≤ rb.sp.toNat →
      spF.toNat + 0x6400 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb1.sp = spF →
      rb1.x29 = spF + 0x63a0#64 →
      rb1.x0 = rb.x8 → rb1.x1 = rb.x0 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
          ptsTo rb.x0 dqSeed seed.toList ∗ ptsToUninit spF 0x6360 ∗
          (calleeSaveSlot160 sp1 rb ∗ ptsToUninit rb.x8 4736)) post) :
    Reaches onExit (pl.symAddr kyberKeyGenSym)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList) post := by
  rw [hpl.sym_kyber_keygen]
  have hwrap : KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenAtom pl := ctx_kyberKeyGen pl
  have hneon : KyberKeyGenLoadedCtx pl ⊢ CodeAtomLoaded kyberKeyGenNeonAtom pl :=
    ctx_kyberKeyGenNeon pl
  have hshr : StackBelow rb.sp stackNeed ⊢ StackBelow rb.sp 26736 := stackBelow_shrink hstack
  have hdup :
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList) ⊢
      (CodeAtomLoaded kyberKeyGenAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
        StackBelow rb.sp 26736 ∗ (ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList)) := by
    conv_lhs => rw [pers_dup (KyberKeyGenLoadedCtx pl)]
    sep_rw [hshr]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hwrap)
  refine Reaches.mono_pre hdup ?_
  sym_steps 2
  let rbW : MachineRegs := { rb with x0 := rb.x8, x1 := rb.x0 }
  change Reaches onExit (pl.atomAddr kyberKeyGenAtom.id + BitVec.ofNat 64 0x08) _ _
  refine Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ regsOwn rbW ∗
      (StackBelow rbW.sp 26736 ∗ (ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList)))
    (by dsimp only [rbW]; sep_cancel) ?_
  refine step_atom_jump26 (atom := kyberKeyGenAtom) (off := 0x08)
    (r := { offset := 0x08, kind := .jump26, target := .atom kyberKeyGenNeonAtom.id 0, addend := 0 })
    hwrap (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide) ?_
  rw [show pl.callTarget kyberKeyGenAtom.id 0x08 (.atom kyberKeyGenNeonAtom.id 0) =
      pl.atomAddr kyberKeyGenNeonAtom.id by
    simp [LinkPlacement.callTarget, hpl.ven_wrap_0008, LinkPlacement.targetBase]]
  refine step_keygen_prologue_alloc (rb0 := rbW) hneon hsp
    fun rb1 hge hbnd hal hsp1 hfp1 hx0 hx1 => ?_
  refine Reaches.mono_pre ?_ (hcont rb1 hge hbnd hal hsp1 hfp1 hx0 hx1)
  dsimp only [rbW, calleeSaveSlot160]
  sep_frame

private theorem kyber1024_keygen_execAt_of_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {rb : MachineRegs} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} {stackNeed : Nat}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 26736 ≤ stackNeed)
    (hdiv : ¬ Kyber1024KeyGenTerminates seed)
    {pc_hdr pc_mid : BitVec 64} {Inv : Nat → SepProp}
    (hEntry : ∀ rb1 : MachineRegs,
      let sp1 := rb.sp - 160#64
      let spF := (sp1 - 24576#64) - 864#64
      26736 ≤ rb.sp.toNat →
      spF.toNat + 0x6400 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb1.sp = spF →
      rb1.x29 = spF + 0x63a0#64 →
      rb1.x0 = rb.x8 → rb1.x1 = rb.x0 →
      Reaches (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
          ptsTo rb.x0 dqSeed seed.toList ∗ ptsToUninit spF 0x6360 ∗
          (calleeSaveSlot160 sp1 rb ∗ ptsToUninit rb.x8 4736))
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r : Nat,
      Reaches (fun _ => False) pc_hdr (Inv r)
        (fun pc => ⌜pc = pc_mid⌝ ∗ LoopMid pc_mid pc_hdr (Inv (r + 1))))
    (hne : pc_mid ≠ pc_hdr) :
    (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt onExit (pl.symAddr kyberKeyGenSym) := by
  refine AtomSep.ExecAt.stop_diverge_loop
    (pc_hdr := pc_hdr) (pc_mid := fun _ => pc_mid)
    (Inv := Inv) (Mid := fun r => LoopMid pc_mid pc_hdr (Inv (r + 1)))
    (rb := rb) (ptr := rb.x0) (dq := dqSeed) (bs := seed.toList)
    (by sep_cancel)
    (step_keygen_wrap_to_0044 hpl hsp hstack hEntry)
    hMid
    (fun _ => reaches_back_loopMid)
    (fun _ => hne)
    (fun u hrun hpc hrb hbs hsteps => ?_)
  have hx0 : u.readReg64 .x0 = rb.x0 := by
    rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
  have hseed_eq :
      (⟨u.mem.readBytes (u.readReg64 .x0) 64,
        readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩ : List.Vector (BitVec 8) 64) = seed := by
    apply Subtype.ext
    dsimp only
    rw [hx0]
    rw [seed.toList_length] at hbs
    exact hbs
  exact ⟨hrun, Or.inr ⟨hpc, hseed_eq.symm ▸ hdiv⟩, hsteps⟩

private theorem kyber1024_keygen_sampleNttStuckPost_of_loop
    {pl : LinkPlacement} {rb : MachineRegs} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {stackNeed : Nat}
    (hpl : KyberKeyGenPlacement pl) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 26736 ≤ stackNeed)
    (hdiv : ¬ Kyber1024KeyGenTerminates seed)
    {pc_hdr pc_mid : BitVec 64} {Inv : Nat → SepProp}
    (hEntry : ∀ rb1 : MachineRegs,
      let sp1 := rb.sp - 160#64
      let spF := (sp1 - 24576#64) - 864#64
      26736 ≤ rb.sp.toNat →
      spF.toNat + 0x6400 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 →
      rb1.sp = spF →
      rb1.x29 = spF + 0x63a0#64 →
      rb1.x0 = rb.x8 → rb1.x1 = rb.x0 →
      Reaches (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow spF 1136 ∗
          ptsTo rb.x0 dqSeed seed.toList ∗ ptsToUninit spF 0x6360 ∗
          (calleeSaveSlot160 sp1 rb ∗ ptsToUninit rb.x8 4736))
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r : Nat,
      Reaches (fun _ => False) pc_hdr (Inv r)
        (fun pc => ⌜pc = pc_mid⌝ ∗ LoopMid pc_mid pc_hdr (Inv (r + 1))))
    (hne : pc_mid ≠ pc_hdr) :
    (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) ⊢
      SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym) := by
  let P_entry := KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList
  have hperm :
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) ⊢
      P_entry ∗ R := by
    dsimp only [P_entry]; sep_perm
  refine Entails.trans hperm (Entails.trans (sepConj_mono_left R ?_)
    (sampleNttStuckPostKeygen_absorb pl (pl.symAddr kyberKeyGenSym) R))
  unfold SampleNttStuckPostKeygen
  exact Entails.trans
    (pure_sepConj_intro_left
      (fun _ => kyber1024_keygen_execAt_of_loop hpl hsp hstack hdiv hEntry hMid hne)
      Entails.rfl)
    (sepExists_intro
      (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPlKeygen pl) ∗ Q) ⊢
        ExecAt onExit (pl.symAddr kyberKeyGenSym)⌝ ∗ Q) P_entry)

private theorem split_5210_window (sp : BitVec 64) :
    ptsToUninit (sp + 0x5210#64) 0x1150 =
      (ptsToUninit (sp + 0x5210#64) 0x0040 ∗
       ptsToUninit (sp + 0x5250#64) 2016 ∗
       ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
       ptsToUninit (sp + 0x5bd0#64) 672 ∗
       ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
       ptsToUninit (sp + 0x61d0#64) 32 ∗
       ptsToUninit (sp + 0x61f0#64) 0x0170) := by
  rw [show (0x1150 : Nat) = 0x0040 + (2016 + (0x01a0 + (672 + (0x0360 + (32 + 0x0170))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private def KgLoopInv (pl : LinkPlacement) (sp : BitVec 64)
    (rho : List (BitVec 8)) (c extra : Nat) : SepProp :=
  ∃ₛ (rb : MachineRegs) (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
    ⌜sp.toNat % 16 = 0 ∧ sp.toNat + 0x6400 ≤ 2 ^ 64 ∧
      KgPostSqzRegs pl sp c rb ∧
      kgExtraHdrVState rb (rowPerm rho c extra 0) (rowPerm rho c extra 1)
        (rowPerm rho c extra 2) (rowPerm rho c extra 3) ∧
      RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3⌝ ∗
    (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      kgExtraHdrSpills sp (rowPerm rho c extra 0) (rowPerm rho c extra 1)
        (rowPerm rho c extra 2) (rowPerm rho c extra 3) ∗
      slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x5bd0#64) 672 ∗
      cnts4 (sp + 0x61d0#64) d0 d1 d2 d3)

private theorem kgLoopInv_intro {pl : LinkPlacement} {P : SepProp} {sp : BitVec 64}
    {rho : List (BitVec 8)} {c extra d0 d1 d2 d3 : Nat}
    {h0 h1 h2 h3 : List (BitVec 16)} {rb : MachineRegs}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hps : KgPostSqzRegs pl sp c rb)
    (hv : kgExtraHdrVState rb (rowPerm rho c extra 0) (rowPerm rho c extra 1)
      (rowPerm rho c extra 2) (rowPerm rho c extra 3))
    (hinv : RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3)
    (hmem : P ⊢ KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
      kgExtraHdrSpills sp (rowPerm rho c extra 0) (rowPerm rho c extra 1)
        (rowPerm rho c extra 2) (rowPerm rho c extra 3) ∗
      slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
      ptsToUninit (sp + 0x5bd0#64) 672 ∗
      cnts4 (sp + 0x61d0#64) d0 d1 d2 d3) :
    P ⊢ KgLoopInv pl sp rho c extra := by
  unfold KgLoopInv
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ d0)
  refine Entails.trans ?_ (sepExists_intro _ d1)
  refine Entails.trans ?_ (sepExists_intro _ d2)
  refine Entails.trans ?_ (sepExists_intro _ d3)
  refine Entails.trans ?_ (sepExists_intro _ h0)
  refine Entails.trans ?_ (sepExists_intro _ h1)
  refine Entails.trans ?_ (sepExists_intro _ h2)
  refine Entails.trans ?_ (sepExists_intro _ h3)
  exact pure_sepConj_intro_left ⟨hsp16, hsp_bnd, hps, hv, hinv⟩ hmem

private theorem kg_loop_mid {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
    (hc : c < 4) (hrho : rho.length = 32) (hdiv : ¬ RowTerminates rho c) (extra : Nat) :
    Reaches (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (KgLoopInv pl sp rho c extra)
      (fun pc => ⌜pc = pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off⌝ ∗
        LoopMid (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
          (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
          (KgLoopInv pl sp rho c (extra + 1))) := by
  unfold KgLoopInv
  refine Reaches.exists_left fun rb => Reaches.exists_left fun d0 =>
    Reaches.exists_left fun d1 => Reaches.exists_left fun d2 =>
    Reaches.exists_left fun d3 => Reaches.exists_left fun h0 =>
    Reaches.exists_left fun h1 => Reaches.exists_left fun h2 =>
    Reaches.exists_left fun h3 =>
    Reaches.pure_left fun ⟨hsp16, hsp_bnd, hps, hv, hinv⟩ => ?_
  obtain ⟨_MidV, _MidSpills, hpreK6, hpostK6⟩ := kg_sample_keccak3_ok.refill_split
  refine hpreK6 hsp16 hsp_bnd hps hv
    (R := slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
          ptsToUninit (sp + 0x5bd0#64) 672 ∗
          cnts4 (sp + 0x61d0#64) d0 d1 d2 d3)
    fun rbM hpsM hvM => ?_
  refine reaches_cut_loopMid ?_
  refine Reaches.mono_pre (by sep_perm)
    (hpostK6 hpl kg_sample_rej2_ok hc hrho hsp16 hsp_bnd rfl rfl rfl rfl hpsM hvM hinv
      (R := emp)
      (fun _ _ _ _ _ _ hinv' =>
        False.elim (rowClampedInv_not_all256 hdiv hrho hinv'))
      (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' _hlt' hinv' => ?_))
  refine Reaches.mono_pre ?_
    (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (fun pc => ⌜pc = pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff⌝ ∗
        KgLoopInv pl sp rho c (extra + 1)))
  exact pure_sepConj_intro_left rfl
    (kgLoopInv_intro hsp16 hsp_bnd hps' hv' hinv' (by unfold rowPerm; sep_cancel))

private theorem step_kg_col_enter_div {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
    {rb : MachineRegs} {R : SepProp}
    (hc : c < 4) (hrho : rho.length = 32) (hdiv : ¬ RowTerminates rho c)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcol : KgColRegs pl sp c rb) :
    Reaches (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       kgRowConsts sp rho ∗ kgScratchUninit sp ∗
       ptsToUninit (sp + 0x0950#64) 0x0880 ∗
       ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R)
      (fun pc => ⌜pc = pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff⌝ ∗
        KgLoopInv pl sp rho c 0) := by
  rw [split_5210_window sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_init3 hpl hc hrho hsp16 hsp_bnd hcol
      (R := ptsToUninit (sp + 0x5210#64) 0x0040 ∗
            ptsToUninit (sp + 0x5a30#64) 0x01a0 ∗
            ptsToUninit (sp + 0x5bd0#64) 672 ∗
            ptsToUninit (sp + 0x5e70#64) 0x0360 ∗
            ptsToUninit (sp + 0x61f0#64) 0x0170 ∗ R)
      (fun _ _ _ _ _ _ _ _ hinvD =>
        False.elim (rowClampedInv_not_all256 hdiv hrho hinvD))
      (fun rb' _ d0 d1 d2 d3 h0 h1 h2 h3 _ hps' hv' _hlt' hinv' => ?_))
  refine Reaches.mono_pre ?_
    (Reaches.refl_post (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (fun pc => ⌜pc = pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff⌝ ∗
        KgLoopInv pl sp rho c 0))
  exact pure_sepConj_intro_left rfl
    (kgLoopInv_intro hsp16 hsp_bnd hps' hv' hinv' (by unfold rowPerm; sep_cancel))

private theorem step_kg_samplentt_div {pl : LinkPlacement} (hpl : KyberKeyGenPlacement pl)
    {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64}
    {seed : List.Vector (BitVec 8) 64} {i₀ : Nat}
    (hi₀ : i₀ < 4)
    (hprev : ∀ r < i₀, RowTerminates ((sha3_512List (seed.toList.take 32)).take 32) r)
    (hdiv : ¬ RowTerminates ((sha3_512List (seed.toList.take 32)).take 32) i₀)
    {rb : MachineRegs} {R : SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x63a0#64)
    (hrb_x0 : rb.x0 = outPtr) (hrb_x1 : rb.x1 = seedPtr) :
    Reaches (fun _ => False) (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1136 ∗
       ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x6360 ∗ R)
      (fun pc => ⌜pc = pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff⌝ ∗
        KgLoopInv pl sp ((sha3_512List (seed.toList.take 32)).take 32) i₀ 0) := by
  let g := sha3_512List (seed.toList.take 32)
  let rho := g.take 32
  let sigma := (g.drop 32).take 32
  have hg_len : g.length = 64 := sha3_512List_length _
  have hrho : rho.length = 32 := by simp [rho, hg_len]
  refine kg_sample_prologue_ok.run hpl (keccak_neon_holds hpl.keccak)
    hsp16 hsp_bnd (Nat.le_refl 1136) hrb_sp hrb_fp hrb_x0 hrb_x1 fun rb0 hcol0 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗
        kgRowConsts sp rho ∗ kgScratchUninit sp ∗
        ptsToUninit (sp + 0x0950#64) 0x0880 ∗ ptsToUninit (sp + 0x5210#64) 0x1150 ∗
        aColUninit sp 0 ∗
        (aColUninit sp 1 ∗ aColUninit sp 2 ∗ aColUninit sp 3 ∗
         StackBelow sp 1136 ∗ ptsTo seedPtr dqSeed seed.toList ∗
         kgHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
         ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
         ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
         ptsTo (sp + 0x51f0#64) .full sigma ∗ R) by
      refine Entails.trans (show _ ⊢ ptsToUninit (sp + 0x29d0#64) 0x2000 ∗ _ by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (aMatUninit_eq_cols sp).1) ?_
      sep_perm) ?_
  by_cases hi0 : i₀ = 0
  · subst hi0
    exact step_kg_col_enter_div hpl (by decide) hrho hdiv hsp16 hsp_bnd hcol0
  refine step_kg_col_term hpl 0 (hprev 0 (by omega)) hrho hsp16 hsp_bnd hcol0
    fun rb1 col0 hend1 _ => ?_
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend1 fun rb1' hcol1 => ?_
  by_cases hi1 : i₀ = 1
  · subst hi1
    exact step_kg_col_enter_div hpl (by decide) hrho hdiv hsp16 hsp_bnd hcol1
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_term hpl 1 (hprev 1 (by omega)) hrho hsp16 hsp_bnd hcol1
      (R := aColSep sp 0 .full col0 ∗ aColUninit sp 2 ∗ aColUninit sp 3 ∗
        StackBelow sp 1136 ∗ ptsTo seedPtr dqSeed seed.toList ∗
        kgHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
        ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
        ptsTo (sp + 0x51f0#64) .full sigma ∗ R)
      fun rb2 col1 hend2 _ => ?_)
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend2 fun rb2' hcol2 => ?_
  by_cases hi2 : i₀ = 2
  · subst hi2
    exact step_kg_col_enter_div hpl (by decide) hrho hdiv hsp16 hsp_bnd hcol2
  obtain rfl : i₀ = 3 := by omega
  refine Reaches.mono_pre (by sep_perm)
    (step_kg_col_term hpl 2 (hprev 2 (by decide)) hrho hsp16 hsp_bnd hcol2
      (R := aColSep sp 0 .full col0 ∗ aColSep sp 1 .full col1 ∗ aColUninit sp 3 ∗
        StackBelow sp 1136 ∗ ptsTo seedPtr dqSeed seed.toList ∗
        kgHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
        ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
        ptsTo (sp + 0x51f0#64) .full sigma ∗ R)
      fun rb3 _ hend3 _ => ?_)
  refine step_kg_col_hdr_cont (by decide) hsp16 hsp_bnd hend3 fun rb3' hcol3 => ?_
  exact step_kg_col_enter_div hpl (by decide) hrho hdiv hsp16 hsp_bnd hcol3

/-- Establishes `SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym)` from
`¬ Kyber1024KeyGenTerminates seed` with `26736 ≤ stackNeed`. -/
theorem kyber1024_keygen_sampleNttStuckPost
    {pl : LinkPlacement} {rb : MachineRegs} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {stackNeed : Nat}
    (_hpl : KyberKeyGenPlacement pl)
    (R : SepProp)
    (_hsp : rb.sp.toNat % 16 = 0)
    (_hstack : 26736 ≤ stackNeed)
    (_hdiv : ¬ Kyber1024KeyGenTerminates seed) :
    (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsToUninit rb.x8 4736 ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R) ⊢
      SampleNttStuckPostKeygen pl (pl.symAddr kyberKeyGenSym) := by
  let g := sha3_512List (seed.toList.take 32)
  let rho := g.take 32
  have hg_len : g.length = 64 := sha3_512List_length _
  have hrho : rho.length = 32 := by simp [rho, hg_len]
  obtain ⟨i₀, hi₀, hprev, hnot_col⟩ := exists_first_div_row (rho := rho) _hdiv
  let spF := ((rb.sp - 160#64) - 24576#64) - 864#64
  exact kyber1024_keygen_sampleNttStuckPost_of_loop _hpl R _hsp _hstack _hdiv
    (pc_hdr := pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
    (pc_mid := pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
    (Inv := KgLoopInv pl spF rho i₀)
    (fun rb1 _ hsp_bnd hsp16 hsp1 hfp1 hx0 hx1 =>
      step_kg_samplentt_div _hpl hi₀ hprev hnot_col hsp16 hsp_bnd hsp1 hfp1 hx0 hx1)
    (fun extra => kg_loop_mid _hpl hi₀ hrho hnot_col extra)
    (pc_ne_add_4c (pl.atomAddr kyberKeyGenNeonAtom.id) 0x240c 0x2458 (by decide))

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleDiv
