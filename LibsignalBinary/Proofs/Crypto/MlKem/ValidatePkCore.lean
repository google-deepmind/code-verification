/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops

/-!
# Core AAPCS64 Proof of `mlkem768::incremental::validate_pk_bytes` (`ValidatePkCore`)

Composes `step_prologue_hash` (`ValidatePkSteps`), NEON 12-bit deserialization modulo `3329`
(`+0x00d8 .. +0x0468`), NEON 12-bit re-serialization + `bcmp` (`+0x0468 .. +0x081c`), and
`step_tail_81c` to verify `validate_pk_bytes` against `validatePkBytesSpec`, parameterized by
`KeccakNeonContracts` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkCore

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes128_length)
open Carbon (Dfrac SepProp Entails MachineRegs AbiCallOk Reaches StackBelow regsOwn
  ptsTo ptsTo_append ptsToUninit readSlice_zero_full sepConj_assoc sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec_frameX16 bcmpSpec_frameX30)
open CryptoGames.MLKEM (byteEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (subAtom dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (evalPure_mvni4s_msl16_3 evalPure_dup8h)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (cst3bc0Vec reducePolyModQ validPkBytes_eq_reencoded_decide)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkLoops (segZero8b0 segZeroAb0 segDeser1 segDeser2 segSer0 segSer12
  polyModQBytes polyModQBytes_length enter_subslice_keep_ctx exit_subslice
  step_zero_q2_512 step_zero_ab0_stp step_zero_ser step_deser_loop0 step_deser_neg_loop step_ser_loop)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  segGlue238 segGlue250 segGlue350 segGlue364 segGlue424 segGlue438 segGlue44c
  segGlue560 segGlue57c segGlue58c segGlue6b8 segGlue6c8 segGlue7d8 segGlue7ec segGlue800
  VpkRetPost vpk_code vpk_memcpy_uninit_ok vpk_memset_uninit_ok vpk_bcmp_sym_ok
  sp_off_va sp_uninit_merge ptsTo_to_uninit leBytes128_pair_0 leBytes128_pair_16
  VpkFixedSaved vpkFixedSaved_step vpkFixedSaved_call calleeSave64 uninitChain ptsToUninit_eq_uninitChain
  writeVReg_0 writeVReg_1 step_atom_eval step_tail_81c step_prologue_hash)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  bcmpSpec_frameX16 bcmpSpec_frameX30

attribute [local irreducible] sha3_256List byteEncode reducePolyModQ polyModQBytes

private theorem bubble_regs_r {r : MachineRegs} {A D : SepProp} :
    A ∗ (regsOwn r ∗ D) = regsOwn r ∗ (A ∗ D) := by sep_perm
private theorem bubble_regs_end {r : MachineRegs} {A : SepProp} :
    A ∗ regsOwn r = regsOwn r ∗ A := by sep_perm
private theorem norm_ctx_r {pl : LinkPlacement} {A D : SepProp} :
    A ∗ (ValidatePkLoadedCtx pl ∗ D) = ValidatePkLoadedCtx pl ∗ (A ∗ D) := by sep_perm
private theorem norm_ctx_end {pl : LinkPlacement} {A : SepProp} :
    A ∗ ValidatePkLoadedCtx pl = ValidatePkLoadedCtx pl ∗ A := by sep_perm
private theorem bubble_iff_r {P Q : Prop} {A D : SepProp} :
    A ∗ (⌜P ↔ Q⌝ ∗ D) = ⌜P ↔ Q⌝ ∗ (A ∗ D) := by sep_perm

local macro "norm_vpk_pre" : tactic =>
  `(tactic| (
    try simp only [sepConj_assoc]
    try simp only [bubble_regs_r, bubble_regs_end]
    try simp only [norm_ctx_r, norm_ctx_end]))

private theorem bind_regs_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ (regsOwn rb' ∗ Rest)) post) :
    Reaches onExit pc (C ∗ (regsOwn r ∗ Rest)) post := h r rfl

local macro "bind_vpk_regs" rbId:ident hId:ident : tactic =>
  `(tactic| (norm_vpk_pre; apply bind_regs_r; intro $rbId $hId))

private theorem run_with_vpk_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {Rest SubPre : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc (ValidatePkLoadedCtx pl ∗ SubPre) post)
    (hframe : Rest ⊢ SubPre) :
    Reaches onExit pc (ValidatePkLoadedCtx pl ∗ Rest) post :=
  Reaches.mono_pre (sepConj_mono_right (ValidatePkLoadedCtx pl) hframe) hstep

local macro "run_vpk_glue" idx:num start:num len:num seg:ident nsteps:num : tactic =>
  `(tactic| (
    norm_vpk_pre
    refine enter_subslice_keep_ctx (idx := $idx) (start := $start) (len := $len)
      (bs := ($seg).bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [show subAtom $idx ($seg).bytes = $seg from rfl]; sym_steps $nsteps
    rw [show $seg = subAtom $idx ($seg).bytes from rfl]
    refine exit_subslice (idx := $idx) (start := $start) (len := $len) ?_
    norm_vpk_pre))

local macro "run_vpk_deser_glue" idx:num start:num seg:ident : tactic =>
  `(tactic| (
    norm_vpk_pre
    refine enter_subslice_keep_ctx (idx := $idx) (start := $start) (len := 0x0020)
      (bs := ($seg).bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [show subAtom $idx ($seg).bytes = $seg from rfl]; sym_steps 2
    refine step_atom_eval (Entails.refl _) (evalPure_mvni4s_msl16_3 _ 0#5 _) (hcont := ?_)
    dsimp only [writeVReg_0]
    refine step_atom_eval (Entails.refl _) (evalPure_dup8h _ 8#5 1#5 _) (hcont := ?_)
    rw [show Arm64.Reg.fromZRBits 8#5 = .gpr 8#5 from rfl]
    simp only [writeVReg_1, MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
    sym_steps 4
    rw [show $seg = subAtom $idx ($seg).bytes from rfl]
    refine exit_subslice (idx := $idx) (start := $start) (len := 0x0020) ?_
    norm_vpk_pre))

local macro "run_vpk_ser_glue" idx:num start:num len:num seg:ident n2:num : tactic =>
  `(tactic| (
    norm_vpk_pre
    refine enter_subslice_keep_ctx (idx := $idx) (start := $start) (len := $len)
      (bs := ($seg).bytes) vpk_code (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [show subAtom $idx ($seg).bytes = $seg from rfl]; sym_steps 3
    refine step_atom_eval (Entails.refl _) (evalPure_dup8h _ 9#5 0#5 _) (hcont := ?_)
    rw [show Arm64.Reg.fromZRBits 9#5 = .gpr 9#5 from rfl]
    simp only [writeVReg_0, MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
    sym_steps $n2
    rw [show $seg = subAtom $idx ($seg).bytes from rfl]
    refine exit_subslice (idx := $idx) (start := $start) (len := $len) ?_
    norm_vpk_pre))

/-! ## 1. Deserialization (`+0x00d8 .. +0x0468`) -/

set_option maxHeartbeats 380000 in
set_option maxRecDepth 65536 in
private theorem step_deser_phase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr spCS sp : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek ek0 ek1 ek2 : List (BitVec 8)}
    {rb0 rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hpl : ValidatePkPlacement pl) (hsp_va : sp.toNat + 4784 ≤ 2 ^ 64) (hsp_al : sp.toNat % 16 = 0)
    (hek0 : ek0.length = 384) (hek1 : ek1.length = 384) (hek2 : ek2.length = 384)
    (hrb_sp : rb.sp = sp) (hfs : VpkFixedSaved rb0 rb)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = sp + 0x10#64) (hx19 : rb.x19 = sp + 0x490#64)
    (hx20 : rb.x20 = sp + 0x4b0#64) (hx21 : rb.x21 = sp + 0xab0#64) (hx22 : rb.x22 = sp + 0xab0#64)
    (hv0 : rb.simd.v0 = dup4x32 0xfffc0000#32) (hv1 : rb.simd.v1 = dup8x16 0x0d01#16)
    (hv6 : rb.simd.v6 = cst3bc0Vec)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp → VpkFixedSaved rb0 rb' →
      rb'.x8 = 0#64 → rb'.x9 = (sp + 0x4b0#64) + 0x10#64 → rb'.x10 = sp + 0x10d0#64 →
      rb'.x19 = sp + 0x490#64 → rb'.x20 = sp + 0xab0#64 → rb'.simd.v0 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0468#64)
        (ValidatePkLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
          ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
          ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
          ptsTo (sp + 0x4b0#64) .full (polyModQBytes ek0) ∗
          ptsTo (sp + 0x6b0#64) .full (polyModQBytes ek1) ∗
          ptsTo (sp + 0x8b0#64) .full (polyModQBytes ek2) ∗
          ptsToUninit (sp + 0xab0#64) 384 ∗ ptsToUninit (sp + 0xc30#64) 384 ∗
          ptsToUninit (sp + 0xdb0#64) 384 ∗ ptsToUninit (sp + 0xf30#64) 32 ∗
          ptsToUninit (sp + 0xf50#64) 384 ∗ ptsToUninit (sp + 0x10d0#64) 384 ∗
          ptsToUninit (sp + 0x1250#64) 32) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x00d8#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
        ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
        ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
        ptsToUninit (sp + 0x4b0#64) 512 ∗ ptsToUninit (sp + 0x6b0#64) 512 ∗
        ptsToUninit (sp + 0x8b0#64) 512 ∗ ptsToUninit (sp + 0xab0#64) 512 ∗
        ptsToUninit (sp + 0xcb0#64) 672 ∗ ptsToUninit (sp + 0xf50#64) 384 ∗
        ptsToUninit (sp + 0x10d0#64) 384 ∗ ptsToUninit (sp + 0x1250#64) 32) post := by
  have hva_ab0 := sp_off_va 0xab0 512 hsp_va
  let rbS := { rb with sp := sp }
  rw [show rb = rbS by cases rb; subst hrb_sp; rfl]
  norm_vpk_pre
  refine run_with_vpk_ctx (step_zero_q2_512 (idx := 10) (start := 0x00d8) (off := 0x8b0)
    (seg := segZero8b0) (rb := rbS) vpk_code hsp_al (Or.inl ⟨rfl, rfl⟩) (hcont := ?_)) (by sep_cancel; exact Entails.rfl)
  dsimp only [rbS]
  refine run_with_vpk_ctx (step_zero_q2_512 (idx := 11) (start := 0x0158) (off := 0xab0)
    (seg := segZeroAb0) (rb := rbS) vpk_code hsp_al (Or.inr ⟨rfl, rfl⟩) (hcont := ?_)) (by sep_cancel; exact Entails.rfl)
  dsimp only [rbS]
  refine run_with_vpk_ctx (step_deser_loop0 (rb := rbS) vpk_code hek0 (sp_off_va 0x10 384 hsp_va) hva_ab0
    hx9 hx8 hx22 hv0 hv1 hv6 fun rb1 hlp1 hv6_1 => ?_) (by sep_cancel; exact Entails.rfl)
  have hsp1 : rb1.sp = sp := hlp1.1.sp_eq
  have hfs1 := vpkFixedSaved_step (a := rbS) hfs hlp1.1
  have hx19_1 : rb1.x19 = sp + 0x490#64 := hlp1.1.x19_eq.trans hx19
  have hx20_1 : rb1.x20 = sp + 0x4b0#64 := hlp1.1.x20_eq.trans hx20
  have hx21_1 : rb1.x21 = sp + 0xab0#64 := hlp1.1.x21_eq.trans hx21
  rw [show rb1 = { rb1 with sp := sp } by cases rb1; subst hsp1; rfl]
  run_vpk_glue 20 0x0238 0x0014 segGlue238 5; rw [hv6_1]
  have hven24c := hpl.ven_24c
  have hmc0_p : (polyModQBytes ek0).length = (0x200#64 : BitVec 64).toNat ∧
      (sp + 0x4b0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xab0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨polyModQBytes_length ek0, sp_off_va 0x4b0 512 hsp_va, hva_ab0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full (polyModQBytes ek0))
  have hfs1 := vpkFixedSaved_call hfs1 hcs
  sep_rw [ptsTo_to_uninit (sp + 0xab0#64) _ 512 (polyModQBytes_length ek0)]
  run_vpk_deser_glue 21 0x0250 segGlue250
  bind_vpk_regs rb2 hrb2
  have hsp2 : rb2.sp = sp := by subst hrb2; rfl
  let rb2S := { rb2 with sp := sp }
  rw [show rb2 = rb2S by cases rb2; subst hsp2; rfl]
  refine run_with_vpk_ctx (step_zero_q2_512 (idx := 11) (start := 0x0270) (off := 0xab0)
    (seg := segZeroAb0) (rb := rb2S) vpk_code hsp_al (Or.inr ⟨rfl, rfl⟩) (hcont := ?_)) (by sep_cancel; exact Entails.rfl)
  dsimp only [rb2S]
  have hp190 : (sp + 0x10#64) + 0x180#64 = sp + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  refine run_with_vpk_ctx (step_deser_neg_loop (idx := 15) (start := 0x02f0) (seg := segDeser1)
    (rb := rb2S) (pkBase := sp + 0x10#64) (ekOff := 0x180#64) (outBase := sp + 0xab0#64) (ekSlice := ek1)
    vpk_code (Or.inl ⟨rfl, rfl⟩) rfl (by decide) (by decide) (by decide) (by decide)
    hek1 (by rw [hp190]; exact sp_off_va 0x190 384 hsp_va) hva_ab0
    (by subst hrb2; rfl) (by subst hrb2; dsimp only [rb2S]; decide)
    (by subst hrb2; dsimp only [rb2S]; rw [BitVec.add_assoc]; rfl)
    (by subst hrb2; rfl) (by subst hrb2; dsimp only [rb2S]; decide) (by subst hrb2; rfl)
    fun rb3 hlp3 _ => ?_) (by rw [hp190]; sep_cancel; exact Entails.rfl)
  have hsp3 : rb3.sp = sp := hlp3.1.sp_eq
  have hfs3 := vpkFixedSaved_step (by subst hrb2; exact hfs1 : VpkFixedSaved rb0 rb2S) hlp3.1
  have hx19_3 : rb3.x19 = sp + 0x490#64 := hlp3.1.x19_eq.trans (by subst hrb2; exact hx19_1)
  have hx20_3 : rb3.x20 = sp + 0x4b0#64 := hlp3.1.x20_eq.trans (by subst hrb2; exact hx20_1)
  have hx21_3 : rb3.x21 = sp + 0xab0#64 := hlp3.1.x21_eq.trans (by subst hrb2; exact hx21_1)
  run_vpk_glue 22 0x0350 0x0010 segGlue350 4
  rw [hsp3, hx20_3, show (sp + 0x4b0#64) + 0x200#64 = sp + 0x6b0#64 by rw [BitVec.add_assoc]; rfl]
  have hven360 := hpl.ven_360
  have hmc1_p : (polyModQBytes ek1).length = (0x200#64 : BitVec 64).toNat ∧
      (sp + 0x6b0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xab0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨polyModQBytes_length ek1, sp_off_va 0x6b0 512 hsp_va, hva_ab0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full (polyModQBytes ek1))
  have hfs3 := vpkFixedSaved_call hfs3 hcs
  run_vpk_deser_glue 23 0x0364 segGlue364
  bind_vpk_regs rb4 hrb4
  sep_rw [ptsTo_to_uninit (sp + 0xab0#64) _ 512 (polyModQBytes_length ek1),
    ptsTo_to_uninit sp _ 16 (leBytes128_length cst3bc0Vec)]
  norm_vpk_pre
  refine run_with_vpk_ctx (step_zero_ab0_stp (rb := rb4) (base := sp + 0xab0#64) vpk_code
    (by subst hrb4; exact hx21_3) ?_) (by sep_cancel; exact Entails.rfl)
  have hp310 : (sp + 0x10#64) + 0x300#64 = sp + 0x310#64 := by rw [BitVec.add_assoc]; rfl
  refine run_with_vpk_ctx (step_deser_neg_loop (idx := 16) (start := 0x03c4) (seg := segDeser2)
    (rb := rb4) (pkBase := sp + 0x10#64) (ekOff := 0x300#64) (outBase := sp + 0xab0#64) (ekSlice := ek2)
    vpk_code (Or.inr ⟨rfl, rfl⟩) rfl (by decide) (by decide) (by decide) (by decide)
    hek2 (by rw [hp310]; exact sp_off_va 0x310 384 hsp_va) hva_ab0
    (by subst hrb4; rfl) (by subst hrb4; dsimp only; decide)
    (by subst hrb4; dsimp only; rw [BitVec.add_assoc]; rfl)
    (by subst hrb4; rfl) (by subst hrb4; dsimp only; decide) (by subst hrb4; rfl)
    fun rb5 hlp5 _ => ?_) (by rw [hp310]; sep_cancel; exact Entails.rfl)
  have hsp5 : rb5.sp = sp := hlp5.1.sp_eq.trans (by subst hrb4; rfl)
  have hfs5 := vpkFixedSaved_step (by subst hrb4; exact hfs3) hlp5.1
  have hx19_5 : rb5.x19 = sp + 0x490#64 := hlp5.1.x19_eq.trans (by subst hrb4; exact hx19_3)
  run_vpk_glue 24 0x0424 0x0010 segGlue424 4; rw [hsp5]
  have hven434 := hpl.ven_434
  have hmc2_p : (polyModQBytes ek2).length = (0x200#64 : BitVec 64).toNat ∧
      (sp + 0x8b0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xab0#64).toNat + (0x200#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨polyModQBytes_length ek2, sp_off_va 0x8b0 512 hsp_va, hva_ab0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full (polyModQBytes ek2))
  have hfs5 := vpkFixedSaved_call hfs5 hcs
  sep_rw [ptsTo_to_uninit (sp + 0xab0#64) _ 512 (polyModQBytes_length ek2),
    sp_uninit_merge sp 0xab0 512 672 0xcb0 1184, ← sp_uninit_merge sp 0xab0 384 800 0xc30 1184]
  run_vpk_glue 25 0x0438 0x0010 segGlue438 4
  have hven448 := hpl.ven_448
  have hms_p : (sp + 0xc30#64).toNat + (0x320#64 : BitVec 64).toNat ≤ 2 ^ 64 := sp_off_va 0xc30 800 hsp_va
  sym_call (vpk_memset_uninit_ok hpl)
  have hfs5 := vpkFixedSaved_call hfs5 hcs
  sep_rw [ptsTo_to_uninit (sp + 0xc30#64) _ 800 List.length_replicate,
    ← sp_uninit_merge sp 0xc30 384 416 0xdb0 800, ← sp_uninit_merge sp 0xdb0 384 32 0xf30 416]
  run_vpk_ser_glue 26 0x044c 0x001c segGlue44c 3; bind_vpk_regs rb6 hrb6
  exact flip Reaches.mono_pre (hcont rb6
    (by subst hrb6; rfl) (by subst hrb6; exact hfs5)
    (by subst hrb6; rfl) (by subst hrb6; dsimp only; rw [BitVec.add_assoc]; rfl)
    (by subst hrb6; rfl)
    (by subst hrb6; exact hx19_5) (by subst hrb6; rfl)
    (by subst hrb6; dsimp only; decide)) (by sep_perm)

/-! ## 2. Serialization (`+0x0468 .. +0x081c`), `bcmp`, & Top-Level Contracts -/

set_option maxHeartbeats 380000 in
set_option maxRecDepth 65536 in
private theorem step_ser01_phase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr spCS sp : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek ek0 ek1 ek2 : List (BitVec 8)}
    {rb0 rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hpl : ValidatePkPlacement pl) (hsp_va : sp.toNat + 4784 ≤ 2 ^ 64) (hsp_al : sp.toNat % 16 = 0)
    (hek0 : ek0.length = 384) (hek1 : ek1.length = 384)
    (hrb_sp : rb.sp = sp) (hfs : VpkFixedSaved rb0 rb)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = (sp + 0x4b0#64) + 0x10#64) (hx10 : rb.x10 = sp + 0x10d0#64)
    (hx19 : rb.x19 = sp + 0x490#64) (hx20 : rb.x20 = sp + 0xab0#64) (hv0 : rb.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, rb'.sp = sp → VpkFixedSaved rb0 rb' →
      rb'.x8 = 0#64 → rb'.x9 = (sp + 0x8b0#64) + 0x10#64 → rb'.x19 = sp + 0x490#64 →
      rb'.x21 = sp + 0x10d0#64 → rb'.simd.v0 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr validatePkAtom.id + 0x06e0#64)
        (ValidatePkLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
          ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
          ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
          ptsTo (sp + 0x4b0#64) .full (polyModQBytes ek0) ∗
          ptsTo (sp + 0x6b0#64) .full (polyModQBytes ek1) ∗
          ptsTo (sp + 0x8b0#64) .full (polyModQBytes ek2) ∗
          ptsTo (sp + 0xab0#64) .full (byteEncode 12 (reducePolyModQ ek0)) ∗
          ptsTo (sp + 0xc30#64) .full (byteEncode 12 (reducePolyModQ ek1)) ∗
          ptsToUninit (sp + 0xdb0#64) 384 ∗ ptsToUninit (sp + 0xf30#64) 32 ∗
          ptsToUninit (sp + 0xf50#64) 384 ∗ ptsToUninit (sp + 0x10d0#64) 384 ∗
          ptsToUninit (sp + 0x1250#64) 32) post) :
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x0468#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
        ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
        ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
        ptsTo (sp + 0x4b0#64) .full (polyModQBytes ek0) ∗
        ptsTo (sp + 0x6b0#64) .full (polyModQBytes ek1) ∗
        ptsTo (sp + 0x8b0#64) .full (polyModQBytes ek2) ∗
        ptsToUninit (sp + 0xab0#64) 384 ∗ ptsToUninit (sp + 0xc30#64) 384 ∗
        ptsToUninit (sp + 0xdb0#64) 384 ∗ ptsToUninit (sp + 0xf30#64) 32 ∗
        ptsToUninit (sp + 0xf50#64) 384 ∗ ptsToUninit (sp + 0x10d0#64) 384 ∗
        ptsToUninit (sp + 0x1250#64) 32) post := by
  set ser0 := byteEncode 12 (reducePolyModQ ek0); set ser1 := byteEncode 12 (reducePolyModQ ek1)
  have hser0_l : ser0.length = 384 := by simp [ser0, byteEncode_length]
  have hser1_l : ser1.length = 384 := by simp [ser1, byteEncode_length]
  have hva_f50 := sp_off_va 0xf50 384 hsp_va; have hva_10d0 := sp_off_va 0x10d0 384 hsp_va
  let rbS := { rb with sp := sp }
  rw [show rb = rbS by cases rb; subst hrb_sp; rfl]
  norm_vpk_pre
  refine run_with_vpk_ctx (step_zero_ser (start := 0x0468) (rb := rbS) vpk_code hsp_al (hcont := ?_))
    (by sep_cancel; exact Entails.rfl)
  dsimp only [rbS]
  refine run_with_vpk_ctx (step_ser_loop (idx := 17) (start := 0x04c8) (seg := segSer0) (rb := rbS)
    (inBase := sp + 0x4b0#64) (outBase := sp + 0x10d0#64) (ekSlice := ek0) vpk_code (Or.inl ⟨rfl, hx10⟩)
    rfl (by decide) (by decide) (by decide) (by decide) hek0 (sp_off_va 0x4b0 512 hsp_va) hva_10d0
    hx8 hx9 hv0 fun rb1 hlp1 => ?_) (by sep_cancel; exact Entails.rfl)
  have hsp1 : rb1.sp = sp := hlp1.1.sp_eq
  have hfs1 := vpkFixedSaved_step (a := rbS) hfs hlp1.1
  have hx19_1 : rb1.x19 = sp + 0x490#64 := hlp1.1.x19_eq.trans hx19
  have hx20_1 : rb1.x20 = sp + 0xab0#64 := hlp1.1.x20_eq.trans hx20
  run_vpk_glue 27 0x0560 0x0018 segGlue560 6; rw [hsp1]
  have hven578 := hpl.ven_578
  have hmc_s0a : ser0.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0x10d0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser0_l, hva_f50, hva_10d0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser0)
  have hfs1 := vpkFixedSaved_call hfs1 hcs
  run_vpk_glue 28 0x057c 0x000c segGlue57c 3
  have hven588 := hpl.ven_588
  have hmc_s0b : ser0.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xab0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser0_l, sp_off_va 0xab0 384 hsp_va, hva_f50⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser0)
  have hfs1 := vpkFixedSaved_call hfs1 hcs
  sep_rw [ptsTo_to_uninit (sp + 0xf50#64) ser0 384 hser0_l, ptsTo_to_uninit (sp + 0x10d0#64) ser0 384 hser0_l]
  run_vpk_ser_glue 29 0x058c 0x0018 segGlue58c 2; bind_vpk_regs rb2 hrb2
  have hsp2 : rb2.sp = sp := by subst hrb2; rfl
  let rb2S := { rb2 with sp := sp }
  rw [show rb2 = rb2S by cases rb2; subst hsp2; rfl]
  refine run_with_vpk_ctx (step_zero_ser (start := 0x05a4) (rb := rb2S) vpk_code hsp_al (hcont := ?_))
    (by sep_cancel; exact Entails.rfl)
  dsimp only [rb2S]
  refine run_with_vpk_ctx (step_ser_loop (idx := 18) (start := 0x0604) (seg := segSer12) (rb := rb2S)
    (inBase := sp + 0x6b0#64) (outBase := sp + 0x10d0#64) (ekSlice := ek1) vpk_code
    (Or.inr ⟨rfl, by subst hrb2; rfl⟩) rfl (by decide) (by decide) (by decide) (by decide)
    hek1 (sp_off_va 0x6b0 512 hsp_va) hva_10d0 (by subst hrb2; rfl)
    (by subst hrb2; dsimp only [rb2S]; rw [BitVec.add_assoc]; rfl)
    (by subst hrb2; dsimp only [rb2S]; decide) fun rb3 hlp3 => ?_) (by sep_cancel; exact Entails.rfl)
  have hsp3 : rb3.sp = sp := hlp3.1.sp_eq
  have hfs3 := vpkFixedSaved_step (by subst hrb2; exact hfs1 : VpkFixedSaved rb0 rb2S) hlp3.1
  have hx19_3 : rb3.x19 = sp + 0x490#64 := hlp3.1.x19_eq.trans (by subst hrb2; exact hx19_1)
  have hx20_3 : rb3.x20 = sp + 0xab0#64 := hlp3.1.x20_eq.trans (by subst hrb2; exact hx20_1)
  run_vpk_glue 27 0x069c 0x0018 segGlue560 6; rw [hsp3]
  have hven6b4 := hpl.ven_6b4
  have hmc_s1a : ser1.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0x10d0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser1_l, hva_f50, hva_10d0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser1)
  have hfs3 := vpkFixedSaved_call hfs3 hcs
  run_vpk_glue 30 0x06b8 0x000c segGlue6b8 3
  rw [hx20_3, show (sp + 0xab0#64) + 0x180#64 = sp + 0xc30#64 by rw [BitVec.add_assoc]; rfl]
  have hven6c4 := hpl.ven_6c4
  have hmc_s1b : ser1.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xc30#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser1_l, sp_off_va 0xc30 384 hsp_va, hva_f50⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser1)
  have hfs3 := vpkFixedSaved_call hfs3 hcs
  sep_rw [ptsTo_to_uninit (sp + 0xf50#64) ser1 384 hser1_l, ptsTo_to_uninit (sp + 0x10d0#64) ser1 384 hser1_l]
  run_vpk_ser_glue 31 0x06c8 0x0018 segGlue6c8 2; bind_vpk_regs rb4 hrb4
  exact flip Reaches.mono_pre (hcont rb4
    (by subst hrb4; rfl) (by subst hrb4; exact hfs3)
    (by subst hrb4; rfl) (by subst hrb4; dsimp only; rw [BitVec.add_assoc]; rfl)
    (by subst hrb4; exact hx19_3) (by subst hrb4; rfl)
    (by subst hrb4; dsimp only; decide)) (by sep_perm)

set_option maxHeartbeats 380000 in
set_option maxRecDepth 65536 in
private theorem step_ser2_bcmp_phase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {hdrPtr ekPtr spCS sp : BitVec 64} {dqHdr dqEk : Dfrac} {hdr ek : List (BitVec 8)}
    {rb0 rb : MachineRegs}
    (hpl : ValidatePkPlacement pl) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_ge : 5824 ≤ rb0.sp.toNat)
    (hsp_va : sp.toNat + 4784 ≤ 2 ^ 64) (hsp_al : sp.toNat % 16 = 0)
    (hsp_def : sp = ((rb0.sp - 64#64) - 4096#64) - 0x270#64) (hspCS_def : spCS = rb0.sp - 64#64)
    (hhdr : hdr.length = 64) (hek : ek.length = 1152)
    (hhash : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32)
    (hrb_sp : rb.sp = sp) (hfs : VpkFixedSaved rb0 rb)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = (sp + 0x8b0#64) + 0x10#64)
    (hx19 : rb.x19 = sp + 0x490#64) (hx21 : rb.x21 = sp + 0x10d0#64)
    (hv0 : rb.simd.v0 = dup8x16 0x0d01#16) :
    let ek0 := (ek.drop 0).take 384; let ek1 := (ek.drop 384).take 384; let ek2 := (ek.drop 768).take 384
    Reaches onExit (pl.atomAddr validatePkAtom.id + 0x06e0#64)
      (ValidatePkLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1040 ∗ calleeSave64 spCS rb0 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗ ptsToUninit sp 16 ∗
        ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
        ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32) ∗
        ptsTo (sp + 0x4b0#64) .full (polyModQBytes ek0) ∗
        ptsTo (sp + 0x6b0#64) .full (polyModQBytes ek1) ∗
        ptsTo (sp + 0x8b0#64) .full (polyModQBytes ek2) ∗
        ptsTo (sp + 0xab0#64) .full (byteEncode 12 (reducePolyModQ ek0)) ∗
        ptsTo (sp + 0xc30#64) .full (byteEncode 12 (reducePolyModQ ek1)) ∗
        ptsToUninit (sp + 0xdb0#64) 384 ∗ ptsToUninit (sp + 0xf30#64) 32 ∗
        ptsToUninit (sp + 0xf50#64) 384 ∗ ptsToUninit (sp + 0x10d0#64) 384 ∗
        ptsToUninit (sp + 0x1250#64) 32)
      (VpkRetPost rb0 hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  dsimp only
  set ek0 := (ek.drop 0).take 384; set ek1 := (ek.drop 384).take 384; set ek2 := (ek.drop 768).take 384
  set ser0 := byteEncode 12 (reducePolyModQ ek0)
  set ser1 := byteEncode 12 (reducePolyModQ ek1)
  set ser2 := byteEncode 12 (reducePolyModQ ek2)
  have hek0 : ek0.length = 384 := by simp [ek0, hek]
  have hek1 : ek1.length = 384 := by simp [ek1, hek]
  have hek2 : ek2.length = 384 := by simp [ek2, hek]
  have hser0_l : ser0.length = 384 := by simp [ser0, byteEncode_length]
  have hser1_l : ser1.length = 384 := by simp [ser1, byteEncode_length]
  have hser2_l : ser2.length = 384 := by simp [ser2, byteEncode_length]
  have hva_f50 := sp_off_va 0xf50 384 hsp_va; have hva_10d0 := sp_off_va 0x10d0 384 hsp_va
  let rbS := { rb with sp := sp }
  rw [show rb = rbS by cases rb; subst hrb_sp; rfl]
  norm_vpk_pre
  refine run_with_vpk_ctx (step_zero_ser (start := 0x06e0) (rb := rbS) vpk_code hsp_al (hcont := ?_))
    (by sep_cancel; exact Entails.rfl)
  dsimp only [rbS]
  refine run_with_vpk_ctx (step_ser_loop (idx := 18) (start := 0x0740) (seg := segSer12) (rb := rbS)
    (inBase := sp + 0x8b0#64) (outBase := sp + 0x10d0#64) (ekSlice := ek2) vpk_code
    (Or.inr ⟨rfl, hx21⟩) rfl (by decide) (by decide) (by decide) (by decide)
    hek2 (sp_off_va 0x8b0 512 hsp_va) hva_10d0 hx8 hx9 hv0 fun rb5 hlp5 => ?_) (by sep_cancel; exact Entails.rfl)
  have hsp5 : rb5.sp = sp := hlp5.1.sp_eq
  have hfs5 := vpkFixedSaved_step (a := rbS) hfs hlp5.1
  have hx19_5 : rb5.x19 = sp + 0x490#64 := hlp5.1.x19_eq.trans hx19
  run_vpk_glue 32 0x07d8 0x0010 segGlue7d8 4; rw [hsp5]
  have hven7e8 := hpl.ven_7e8
  have hmc_s2a : ser2.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0x10d0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser2_l, hva_f50, hva_10d0⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser2)
  have hfs5 := vpkFixedSaved_call hfs5 hcs
  run_vpk_glue 33 0x07ec 0x0010 segGlue7ec 4
  have hven7fc := hpl.ven_7fc
  have hmc_s2b : ser2.length = (0x180#64 : BitVec 64).toNat ∧
      (sp + 0xdb0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp + 0xf50#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hser2_l, sp_off_va 0xdb0 384 hsp_va, hva_f50⟩
  sym_call (vpk_memcpy_uninit_ok hpl .full ser2)
  have hfs5 := vpkFixedSaved_call hfs5 hcs
  set t0 := (hdr.take 32).take 16; set t1 := (hdr.take 32).drop 16
  have ht0_l : t0.length = 16 := by simp [t0, hhdr]
  have ht1_l : t1.length = 16 := by simp [t1, hhdr]
  have ht01_l : (t0 ++ t1).length = 32 := by simp [ht0_l, ht1_l]
  have ht_eq : hdr.take 32 = t0 ++ t1 := (List.take_append_drop 16 (hdr.take 32)).symm
  have hf30_merge : (ptsTo (sp + 0xf30#64) .full t0 ∗ ptsTo (sp + 0xf40#64) .full t1) =
      ptsTo (sp + 0xf30#64) .full (hdr.take 32) := by
    rw [ht_eq, ptsTo_append (by simp [ht0_l, ht1_l]), ht0_l, BitVec.add_assoc]; rfl
  have hek_split3 : ek = ek0 ++ ek1 ++ ek2 := by
    have hd2 : (ek.drop 384).drop 384 = ek2 := by
      dsimp only [ek2]; rw [List.drop_drop]; symm; exact List.take_of_length_le (by simp [hek])
    rw [show ek0 = ek.take 384 by simp [ek0], ← hd2, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hbcmp_lhs : (ptsTo (sp + 0x10#64) .full ek0 ∗ ptsTo (sp + 0x190#64) .full ek1 ∗
      ptsTo (sp + 0x310#64) .full ek2 ∗ ptsTo (sp + 0x490#64) .full (hdr.take 32)) =
      ptsTo (sp + 0x10#64) .full (ek ++ hdr.take 32) := by
    conv_rhs => rw [hek_split3]; simp only [List.append_assoc]
    repeat rw [ptsTo_append (by simp [hek0, hek1, hek2, hhdr])]
    simp only [hek0, hek1, hek2, BitVec.add_assoc]; rfl
  have hbcmp_rhs : (ptsTo (sp + 0xab0#64) .full ser0 ∗ ptsTo (sp + 0xc30#64) .full ser1 ∗
      ptsTo (sp + 0xdb0#64) .full ser2 ∗ ptsTo (sp + 0xf30#64) .full (hdr.take 32)) =
      ptsTo (sp + 0xab0#64) .full (ser0 ++ ser1 ++ ser2 ++ hdr.take 32) := by
    simp only [List.append_assoc]
    repeat rw [ptsTo_append (by simp [hser0_l, hser1_l, hser2_l, hhdr])]
    simp only [hser0_l, hser1_l, hser2_l, BitVec.add_assoc]; rfl
  sep_rw [← sp_uninit_merge sp 0xf30 16 16 0xf40 32]
  rw [hx19_5, ht_eq]
  run_vpk_glue 34 0x0800 0x0018 segGlue800 6
  try rw [readSlice_zero_full ht01_l]
  try rw [leBytes128_pair_0 ht0_l ht1_l]
  try rw [leBytes128_pair_16 ht0_l ht1_l]
  rw [← ht_eq]; sep_rw [hf30_merge, hbcmp_lhs, hbcmp_rhs]
  have hven818 := hpl.ven_818
  have hva_10_1184 := sp_off_va 0x10 1184 hsp_va
  have hva_ab0_1184 := sp_off_va 0xab0 1184 hsp_va
  have hhdr32_l : (hdr.take 32).length = 32 := by simp [hhdr]
  sym_call (vpk_bcmp_sym_ok hpl (sp + 0x10#64) (sp + 0xab0#64) .full .full
    (ek ++ hdr.take 32) (ser0 ++ ser1 ++ ser2 ++ hdr.take 32))
  have hfs5 := vpkFixedSaved_call hfs5 hcs
  simp only [bubble_iff_r]
  refine Reaches.pure_left fun hbcmp_eq => ?_
  bind_vpk_regs rbEnd hrbEnd
  sep_rw [ptsTo_to_uninit (sp + 0x10#64) (ek ++ hdr.take 32) 1184 (by simp [hek, hhdr]),
    ptsTo_to_uninit (sp + 0x4b0#64) _ 512 (polyModQBytes_length ek0),
    ptsTo_to_uninit (sp + 0x6b0#64) _ 512 (polyModQBytes_length ek1),
    ptsTo_to_uninit (sp + 0x8b0#64) _ 512 (polyModQBytes_length ek2),
    ptsTo_to_uninit (sp + 0xab0#64) (ser0 ++ ser1 ++ ser2 ++ hdr.take 32) 1184 (by simp [hser0_l, hser1_l, hser2_l, hhdr]),
    ptsTo_to_uninit (sp + 0xf50#64) ser2 384 hser2_l,
    ptsTo_to_uninit (sp + 0x10d0#64) ser2 384 hser2_l]
  have h4720_end := ptsToUninit_eq_uninitChain
    [16, 1184, 512, 512, 512, 1184, 384, 384, 32] sp 4720 rfl (by decide)
  dsimp only [uninitChain] at h4720_end
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h4720_end
  sep_rw [← h4720_end]; subst hsp_def hspCS_def
  refine flip Reaches.mono_pre (step_tail_81c (rb := rbEnd) hsp0_al hsp0_ge
    (by subst hrbEnd; rfl) (by subst hrbEnd; exact hfs5) ?_) (by sep_perm)
  subst hrbEnd; rw [validPkBytes_eq_reencoded_decide hhdr hek hhash, decide_eq_true_eq]
  exact hbcmp_eq

/-- `validatePkAtom` satisfies `validatePkBytesSpec` given `ValidatePkPlacement` and `KeccakNeonContracts`. -/
theorem validate_pk_bytes_core_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (hk : KeccakNeonContracts pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr validatePkAtom.id) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
  refine step_prologue_hash hpl hk hsp0_al fun rb1 hsp0_ge hsp_va hsp_al hhdr hek hhash
      hrb1_sp hfs1 hx8 hx9 hx19 hx20 hx21 hx22 hv0 hv1 hv6 => ?_
  refine step_deser_phase hpl hsp_va hsp_al (by simp [hek]) (by simp [hek]) (by simp [hek])
      hrb1_sp hfs1 hx8 hx9 hx19 hx20 hx21 hx22 hv0 hv1 hv6
      fun rb2 hrb2_sp hfs2 hx8_2 hx9_2 hx10_2 hx19_2 hx20_2 hv0_2 => ?_
  refine step_ser01_phase hpl hsp_va hsp_al (by simp [hek]) (by simp [hek])
      hrb2_sp hfs2 hx8_2 hx9_2 hx10_2 hx19_2 hx20_2 hv0_2
      fun rb3 hrb3_sp hfs3 hx8_3 hx9_3 hx19_3 hx21_3 hv0_3 => ?_
  exact step_ser2_bcmp_phase hpl hsp0_al hsp0_ge hsp_va hsp_al rfl rfl hhdr hek hhash
      hrb3_sp hfs3 hx8_3 hx9_3 hx19_3 hx21_3 hv0_3

/-- Symbol-addressed contract for `mlkem768::incremental::validate_pk_bytes` (`validatePkBytesSym`). -/
theorem validate_pk_bytes_core_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (hk : KeccakNeonContracts pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr validatePkBytesSym) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  rw [hpl.sym_validate_pk_bytes]
  exact validate_pk_bytes_core_atom_ok hpl hk hdrPtr ekPtr dqHdr dqEk hdr ek

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkCore
