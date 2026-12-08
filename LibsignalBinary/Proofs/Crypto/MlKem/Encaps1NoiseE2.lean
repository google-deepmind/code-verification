/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase

/-!
# `encapsulate1` Phase 3 (`e1[0..2]` & `e2` PRF + NEON `cbd2` + Spill, `Encaps1NoiseE2`)

Proves offsets `+0x4bfc .. +0x5c4c` of `encapsulate1SerializedAtom` (`memset`, `SHAKE-256` PRF
for `coins || [3..6]`, `AutoCbdEngine`-backed NEON `cbd2` loops for `e1[0..2]` and `e2`, reverse
spill into `e2SpillSlots`, and `u` zeroing), exporting `step_ser_phase3_e1e2` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Entails Reaches AbiCallOk CalleeSavedPreserved StackBelow
  subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 zeroPoly samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_memset ctx_keccak cbd2CstSlots
  vecSlotsFrom polySlots128 uninitSlots16 ptsToUninit_eq_uninitSlots16 e2RevSlotsFrom e2SpillSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30 keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbdPairsUninit_eq_ptsToUninit
  cbd2CstSlotsEnc cbdScratch25Uninit ptsToUninit_eq_cbdScratch25)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (cbd_e1_loop3_generic)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  cbd2CstSlots_eq_enc cbdPoly32Slots_eq_polySlots128 cbdPairsPts_eq_polySlots128
  sampleVecCbd2_3_getD sp_off_bnd sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp
  oct_128_ptsTo rw_sep_at forget_ptsTo_at forget_zero8_sp forget_polySlots128 forget_cbd2CstSlots
  p3RegionBytes enter_ser_subAtom exit_ser_subAtom k136_1f_target_eq step_p3_call)

/-! ## 1. Shared Phase 3 `bind_regs` & `memset` Wrapper -/

private theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hp : P ⊢ regsOwn r ∗ R1) (hc : let rb' := r; Reaches onExit pc (regsOwn rb' ∗ R1) post) :
    Reaches onExit pc P post := Reaches.mono_pre hp hc

private theorem step_p3_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp dst : BitVec 64} {cap len off : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hsp : sp.toNat % 16 = 0) (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit dst len ∗ R := by
      sep_cancel; exact Entails.refl _)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } := by decide)
    (hge : 0x4bfc ≤ off := by decide) (hbnd : off - 0x4bfc + 4 ≤ 0x1050 := by decide)
    (hw : word32OfBytesLE p3RegionBytes (off - 0x4bfc) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp_eq : rb.sp = sp := by rfl) (hx0 : rb.x0 = dst := by rfl)
    (hx1 : rb.x1.truncate 8 = 0#8 := by rfl) (hx2 : rb.x2.toNat = len := by rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  refine step_p3_call off (rb := rb) (cap := cap) (R := R) memsetUninitSpec_frameX30
    (by rw [hsp_eq]; exact hsp) (Nat.zero_le cap) hven
    (AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)) (fun rb' hcs => ?_) hrel rfl hge hbnd hw ?_
  · dsimp only [memsetUninitSpec]; rw [hsp_eq, hx0, hx1, hx2]
    exact Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R))
      (by sep_frame) (Reaches.pure_left fun _ => hcont rb' hcs)
  · refine hpre.trans ?_; rw [← hsp_eq, ← hx0, ← hx2]; dsimp only [memsetUninitSpec]
    have hp : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx2]; exact hdst_bnd
    sep_frame

/-! ## 2. `e1[0..2]` 3-Iteration AdvSIMD `cbd2` Loop (`+0x4e04 .. +0x54ac`, Sub-Atom `301`) -/

private def e1CbdBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x4e04 0x06a8

private def e1CbdSubAtom : CodeAtom := subAtom 301 e1CbdBytes

mk_cbd_e1_steps step_e1_partA step_e1_partB step_e1_half
  step_e1_copy step_e1_zero
  e1CbdSubAtom e1CbdBytes 301
  cbd2CstSlotsEnc 0x750 cbdScratch25Uninit 0x5c0
  0x10d0 0x36c0 0x8b0 0x6f0 0x6d0 x20 3 2

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_e1_body step_e1_iter
  step_e1_zero step_e1_half step_e1_copy
  e1CbdSubAtom cbd2CstSlotsEnc 0x750 cbdScratch25Uninit 0x5c0
  0x10d0 0x36c0 0x8b0 0x6f0 x20 3 2

private theorem step_e1_cbd2_all {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x8b0#64)
    (hr19 : rb0.x19 = sp + 0x36c0#64) (hr20 : rb0.x20 = sp + 0x10d0#64)
    (hr29 : rb0.x29 = sp + 0x4240#64)
    (hNext : ∀ rbOut : MachineRegs,
      rbOut.sp = sp → rbOut.x26 = rb0.x26 → rbOut.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
          ptsTo (sp + 0x9b0#64) .full prf2 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 (neonCbd2Poly16 prf0)) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 (neonCbd2Poly16 prf1)) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 (neonCbd2Poly16 prf2)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
        ptsTo (sp + 0x9b0#64) .full prf2 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
        ptsToUninit (sp + 0x36c0#64) 512 ∗ ptsToUninit (sp + 0x38c0#64) 512 ∗
        ptsToUninit (sp + 0x3ac0#64) 512 ∗ R) post := by
  have h500 : ptsToUninit (sp + 0x500#64) 0x250 =
      (ptsToUninit (sp + 0x500#64) 0xc0 ∗ cbdScratch25Uninit sp 0x5c0) := by
    rw [sp_uninit_split sp 0x500 0xc0 0x190, ptsToUninit_eq_cbdScratch25 sp 0x5c0]
  rw [h500, cbd2CstSlots_eq_enc sp, ptsToUninit_eq_cbdUninit32 sp 0x10d0,
      cbdPairsUninit_eq_ptsToUninit sp 0x36c0, cbdPairsUninit_eq_ptsToUninit sp 0x38c0,
      cbdPairsUninit_eq_ptsToUninit sp 0x3ac0]
  refine enter_ser_subAtom 301 0x4e04 0x06a8 e1CbdBytes ?_
  refine Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
    (cbd_e1_loop3_generic (code := e1CbdSubAtom) (stagOff := 0x10d0) (dstBase := 0x36c0)
      (prfBase := 0x8b0) (x13A := 0x6f0) (Cst := cbd2CstSlotsEnc sp 0x750)
      (Scratch := cbdScratch25Uninit sp 0x5c0) (R' := Encaps1LoadedCtx pl ∗ ptsToUninit (sp + 0x500#64) 0xc0 ∗ R)
      rb0 hp0 hp1 hp2
      (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
        step_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
      hr8 hr9 fun rb3 => ?_)
  dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine exit_ser_subAtom 301 0x4e04 0x06a8 0x54ac e1CbdBytes rfl ?_
  rw [← ptsToUninit_eq_cbdUninit32 sp 0x10d0, ← cbd2CstSlots_eq_enc sp,
      cbdPairsPts_eq_polySlots128 sp 0x36c0, cbdPairsPts_eq_polySlots128 sp 0x38c0,
      cbdPairsPts_eq_polySlots128 sp 0x3ac0]
  refine Reaches.mono_pre ?_
    (hNext { rb0 with
        x8 := 3#64, x9 := sp + 0xa30#64, x10 := 3#64, x11 := sp + 0x3ac0#64,
        x12 := sp + 0xa30#64, x13 := sp + 0x11d0#64, x14 := sp + 0x6f0#64,
        pstate := rb3.pstate, fpsr := rb3.fpsr, simd := rb3.simd } hrsp rfl hr29)
  rw [h500]; sep_perm

end SubCombineE1

/-! ## 3. `e1` PRF Setup & `step_ser_e1` (`+0x4bfc .. +0x54ac`) -/

private def e1MemsetSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4bfc 0x18
private def e1PrfSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4c18 0xf0
private def e1K5SetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d0c 0x2c
private def e1PrfCopyBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d3c 0xc8

private theorem split_e1_0x8b0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x8b0#64) 0xa20 =
      (ptsToUninit (sp + 0x8b0#64) 8 ∗ ptsToUninit (sp + 0x8b8#64) 8 ∗ ptsToUninit (sp + 0x8c0#64) 8 ∗ ptsToUninit (sp + 0x8c8#64) 8 ∗
       uninitSlots16 sp 0x8d0 22 ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 8 ∗ ptsToUninit (sp + 0x10d8#64) 8 ∗
       ptsToUninit (sp + 0x10e0#64) 8 ∗ ptsToUninit (sp + 0x10e8#64) 8 ∗ ptsToUninit (sp + 0x10f0#64) 96 ∗ ptsToUninit (sp + 0x1150#64) 0x180) := by
  rw [sp_uninit_split sp 0x8b0 8 0xa18, sp_uninit_split sp 0x8b8 8 0xa10, sp_uninit_split sp 0x8c0 8 0xa08, sp_uninit_split sp 0x8c8 8 0xa00,
      sp_uninit_split sp 0x8d0 352 0x8a0, ptsToUninit_eq_uninitSlots16 sp 0x8d0 22 (by decide), sp_uninit_split sp 0xa30 0x6a0 0x200,
      sp_uninit_split sp 0x10d0 8 0x1f8, sp_uninit_split sp 0x10d8 8 0x1f0, sp_uninit_split sp 0x10e0 8 0x1e8, sp_uninit_split sp 0x10e8 8 0x1e0,
      sp_uninit_split sp 0x10f0 96 0x180]

private theorem split_e1_0x3cc0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x3cc0#64) 0x540 =
      (ptsToUninit (sp + 0x3cc0#64) 16 ∗ ptsToUninit (sp + 0x3cd0#64) 16 ∗ ptsToUninit (sp + 0x3ce0#64) 1 ∗ ptsToUninit (sp + 0x3ce1#64) 16 ∗
       ptsToUninit (sp + 0x3cf1#64) 16 ∗ ptsToUninit (sp + 0x3d01#64) 1 ∗ ptsToUninit (sp + 0x3d02#64) 16 ∗ ptsToUninit (sp + 0x3d12#64) 16 ∗
       ptsToUninit (sp + 0x3d22#64) 1 ∗ ptsToUninit (sp + 0x3d23#64) 0x3d ∗ uninitSlots16 sp 0x3d60 8 ∗ ptsToUninit (sp + 0x3de0#64) 0x190 ∗
       uninitSlots16 sp 0x3f70 8 ∗ ptsToUninit (sp + 0x3ff0#64) 0xc0 ∗ uninitSlots16 sp 0x40b0 8 ∗ ptsToUninit (sp + 0x4130#64) 0xd0) := by
  rw [sp_uninit_split sp 0x3cc0 16 0x530, sp_uninit_split sp 0x3cd0 16 0x520, sp_uninit_split sp 0x3ce0 1 0x51f, sp_uninit_split sp 0x3ce1 16 0x50f,
      sp_uninit_split sp 0x3cf1 16 0x4ff, sp_uninit_split sp 0x3d01 1 0x4fe, sp_uninit_split sp 0x3d02 16 0x4ee, sp_uninit_split sp 0x3d12 16 0x4de,
      sp_uninit_split sp 0x3d22 1 0x4dd, sp_uninit_split sp 0x3d23 0x3d 0x4a0, sp_uninit_split sp 0x3d60 128 0x420,
      ptsToUninit_eq_uninitSlots16 sp 0x3d60 8 (by decide), sp_uninit_split sp 0x3de0 0x190 0x290, sp_uninit_split sp 0x3f70 128 0x210,
      ptsToUninit_eq_uninitSlots16 sp 0x3f70 8 (by decide), sp_uninit_split sp 0x3ff0 0xc0 0x150, sp_uninit_split sp 0x40b0 128 0xd0,
      ptsToUninit_eq_uninitSlots16 sp 0x40b0 8 (by decide)]

section E1Prf
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx polySlots128 cbd2CstSlots

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb3 : MachineRegs) (prf0 prf1 prf2 : List (BitVec 8)),
      prf0 = shake256List 128 (coins ++ [3#8]) → prf1 = shake256List 128 (coins ++ [4#8]) →
      prf2 = shake256List 128 (coins ++ [5#8]) →
      rb3.sp = sp → rb3.x8 = 0#64 → rb3.x9 = sp + 0x8b0#64 →
      rb3.x19 = sp + 0x36c0#64 → rb3.x20 = sp + 0x10d0#64 → rb3.x26 = rb.x26 → rb3.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗ ptsTo (sp + 0x9b0#64) .full prf2 ∗
          ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          ptsToUninit (sp + 0x36c0#64) 512 ∗ ptsToUninit (sp + 0x38c0#64) 512 ∗ ptsToUninit (sp + 0x3ac0#64) 512 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗ ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf0_len : (shake256List 128 (coins ++ [3#8])).length = 128 := shake256List_length 128 _
  have hprf1_len : (shake256List 128 (coins ++ [4#8])).length = 128 := shake256List_length 128 _
  have hprf2_len : (shake256List 128 (coins ++ [5#8])).length = 128 := shake256List_length 128 _
  have hm3 : (coins ++ [3#8]).length = 33 := by simp [hcoins]
  have hm4 : (coins ++ [4#8]).length = 33 := by simp [hcoins]
  have hm5 : (coins ++ [5#8]).length = 33 := by simp [hcoins]
  have hb_36c0_1536 := sp_off_bnd hsp_bnd 0x36c0 1536; have hb_3cc0_33 := sp_off_bnd hsp_bnd 0x3cc0 33
  have hb_3ce1_33 := sp_off_bnd hsp_bnd 0x3ce1 33; have hb_3d02_33 := sp_off_bnd hsp_bnd 0x3d02 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all,
      sp_uninit_split sp 0x36c0 1536 0x540, split_e1_0x8b0 sp, split_e1_0x3cc0 sp, coins_pair_sp sp 0x3090 .full hcoins]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 306 0x4bfc 0x18 e1MemsetSetupBytes ?_; ntt768_chunk_steps to 0x18
  refine exit_ser_subAtom 306 0x4bfc 0x18 0x4c14 e1MemsetSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_memset hpl rb0 (sp := sp) (dst := sp + 0x36c0#64) (cap := remCap) (len := 1536)
    (off := 0x4c14) hpl.ven_4c14 hsp_align hb_36c0_1536 (hcont := fun rbM hcsM => ?_)
  have hsp_M : rbM.sp = sp := hcsM.sp_eq; have hx19_M : rbM.x19 = sp + 0x36c0#64 := hcsM.x19_eq
  have hx26_M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29_M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x36c0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbM; simp_all]
  refine forget_ptsTo_at (addr := sp + 0x36c0#64) (bs := List.replicate 1536 0#8) ?_
  rw [List.length_replicate, sp_uninit_split sp 0x36c0 512 1024, sp_uninit_split sp 0x38c0 512 512]
  refine enter_ser_subAtom 304 0x4c18 0xf0 e1PrfSetupBytes ?_; ntt768_chunk_steps to 0xf0
  refine exit_ser_subAtom 304 0x4c18 0xf0 0x4d08 e1PrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0x3090 .full hcoins).symm ?_
  refine forget_zero8_sp sp 0x3f70 ?_; refine forget_zero8_sp sp 0x40b0 ?_; refine forget_zero8_sp sp 0x3d60 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3cc0 3#8 hcoins) ?_; refine rw_sep_at (coins_msg33_sp sp 0x3ce1 4#8 hcoins) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3d02 5#8 hcoins) ?_; refine rw_sep_at (slicePair_sp sp 0x10d0 (sp + 0x3cc0#64) (sp + 0x3ce1#64) hm3 hm4) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine step_p3_call 0x4d08 (rb := rb1) (cap := remCap)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8]))
    hsp_align hcap hpl.ven_4d08
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_ok onExit 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8])))
    (fun rbK1 hcsK1 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb1.x2 = BitVec.ofNat 64 128 ∧ rb1.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [3#8]).length = (coins ++ [4#8]).length ∧ (coins ++ [3#8]).length < 2 ^ 32 ∧
          (sp + 0x3cc0#64).toNat + (coins ++ [3#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x3ce1#64).toNat + (coins ++ [4#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm3, hm4], by rw [hm3]; decide,
         by rw [hm3]; exact hb_3cc0_33, by rw [hm4]; exact hb_3ce1_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  have hsp_K1 : rbK1.sp = sp := hcsK1.sp_eq; have hx19_K1 : rbK1.x19 = sp + 0x36c0#64 := hcsK1.x19_eq
  have hx20_K1 : rbK1.x20 = sp + 0x10d0#64 := hcsK1.x20_eq; have hx21_K1 : rbK1.x21 = 33#64 := hcsK1.x21_eq
  have hx22_K1 : rbK1.x22 = sp + 0x3d02#64 := hcsK1.x22_eq; have hx26_K1 : rbK1.x26 = rb.x26 := hcsK1.x26_eq
  have hx29_K1 : rbK1.x29 = sp + 0x4240#64 := hcsK1.x29_eq
  rw [show rbK1 = { rbK1 with
          sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x21 := 33#64,
          x22 := sp + 0x3d02#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK1; simp_all]
  refine enter_ser_subAtom 307 0x4d0c 0x2c e1K5SetupBytes ?_; ntt768_chunk_steps to 0x2c
  refine exit_ser_subAtom 307 0x4d0c 0x2c 0x4d38 e1K5SetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (slicePair_sp sp 0x8b0 (sp + 0x3d02#64) (sp + 0x3d02#64) hm5 hm5) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := keccakSlicePairBytes (sp + 0x3cc0#64) (coins ++ [3#8]).length (sp + 0x3ce1#64) (coins ++ [4#8]).length) ?_
  rw [keccakSlicePairBytes_length]; refine rw_sep_at (sp_uninit_split sp 0x10d0 32 96).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_call 0x4d38 (rb := rb2) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8]))
    hsp_align hcap hpl.ven_4d38
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8])))
    (fun rbK2 hcsK2 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb2.x2 = BitVec.ofNat 64 128 ∧ rb2.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [5#8]).length < 2 ^ 32 ∧ (sp + 0x3d02#64).toNat + (coins ++ [5#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm5]; decide, by rw [hm5]; exact hb_3d02_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K2 : rbK2.sp = sp := hcsK2.sp_eq; have hx19_K2 : rbK2.x19 = sp + 0x36c0#64 := hcsK2.x19_eq
  have hx20_K2 : rbK2.x20 = sp + 0x10d0#64 := hcsK2.x20_eq; have hx26_K2 : rbK2.x26 = rb.x26 := hcsK2.x26_eq
  have hx29_K2 : rbK2.x29 = sp + 0x4240#64 := hcsK2.x29_eq
  rw [show rbK2 = { rbK2 with sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK2; simp_all]
  generalize hp0 : shake256List 128 (coins ++ [3#8]) = prf0 at hprf0_len ⊢
  generalize hp1 : shake256List 128 (coins ++ [4#8]) = prf1 at hprf1_len ⊢
  generalize hp2 : shake256List 128 (coins ++ [5#8]) = prf2 at hprf2_len ⊢
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := keccakSlicePairBytes (sp + 0x3d02#64) (coins ++ [5#8]).length (sp + 0x3d02#64) (coins ++ [5#8]).length) ?_
  rw [hprf2_len, keccakSlicePairBytes_length]
  have hx1_1 : rb1.x1 = sp + 0x3f70#64 := rfl; have hx3_1 : rb1.x3 = sp + 0x40b0#64 := rfl
  have hx1_2 : rb2.x1 = sp + 0x3d60#64 := rfl; have hsp_2 : rb2.sp = sp := rfl
  rw [hx1_1, hx3_1, hx1_2, hsp_2]
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 0x180).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x8b0 16 16) ?_
  rw [oct_128_ptsTo sp 0x3f70 .full hprf0_len, oct_128_ptsTo sp 0x40b0 .full hprf1_len, oct_128_ptsTo sp 0x3d60 .full hprf2_len]
  refine enter_ser_subAtom 305 0x4d3c 0xc8 e1PrfCopyBytes ?_; ntt768_chunk_steps to 0xc8
  refine exit_ser_subAtom 305 0x4d3c 0xc8 0x4e04 e1PrfCopyBytes rfl ?_; simp only [hadd_norm]
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf0_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x930 .full hprf1_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x9b0 .full hprf2_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3f70 .full hprf0_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x40b0 .full hprf1_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3d60 .full hprf2_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := coins ++ [3#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3ce1#64) (bs := coins ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d02#64) (bs := coins ++ [5#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3d60#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x3f70#64) (bs := prf0) ?_; refine forget_ptsTo_at (addr := sp + 0x40b0#64) (bs := prf1) ?_
  rw [hm3, hm4, hm5, hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0x40b0 128 0xd0).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ff0 0xc0 0x150).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3f70 128 0x210).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3de0 0x190 0x290).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 128 0x420).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3d23 0x3d 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d02 33 0x4dd).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ce1 33 0x4fe).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 33 0x51f).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb3
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  exact Reaches.mono_pre (by sep_frame) (hcont rb3 prf0 prf1 prf2 hp0.symm hp1.symm hp2.symm rfl rfl rfl rfl rfl rfl rfl)

private theorem step_ser_e1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb1 : MachineRegs) (e1_0 e1_1 e1_2 : Poly16),
      rb1.sp = sp → rb1.x26 = rb.x26 → rb1.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 →
      PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧ PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧ PolyRepresents e1_2 (e1.getD 2 zeroPoly) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗ polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗ ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1_prf rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb3 prf0 prf1 prf2 hp0 hp1 hp2 hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx26_3 hx29_3 => ?_
  have hprf0_len : prf0.length = 128 := hp0 ▸ shake256List_length 128 _
  have hprf1_len : prf1.length = 128 := hp1 ▸ shake256List_length 128 _
  have hprf2_len : prf2.length = 128 := hp2 ▸ shake256List_length 128 _
  have hSpec0 := neonCbd2Poly16_spec hprf0_len; have hSpec1 := neonCbd2Poly16_spec hprf1_len
  have hSpec2 := neonCbd2Poly16_spec hprf2_len; have ⟨he1_0, he1_1, he1_2⟩ := sampleVecCbd2_3_getD hcoins
  rw [← hp0] at he1_0; rw [← hp1] at he1_1; rw [← hp2] at he1_2
  refine Reaches.mono_pre (by sep_perm)
    (step_e1_cbd2_all rb3 hsp_align hprf0_len hprf1_len hprf2_len hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx29_3
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R)
      fun rbOut hspOut hx26Out hx29Out => ?_)
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := sp + 0x930#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x9b0#64) (bs := prf2) ?_
  rw [hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0xa30 0x6a0 0x200).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x9b0 128 0x8a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x930 128 0x920).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x9a0).symm ?_
  generalize neonCbd2Poly16 prf0 = p0 at hSpec0 ⊢
  generalize neonCbd2Poly16 prf1 = p1 at hSpec1 ⊢
  generalize neonCbd2Poly16 prf2 = p2 at hSpec2 ⊢
  refine (hcont rbOut p0 p1 p2 hspOut (hx26Out.trans hx26_3) hx29Out
    ⟨hSpec0.1, hSpec1.1, hSpec2.1⟩
    ⟨(congrArg (PolyRepresents p0) he1_0).mpr hSpec0.2,
     (congrArg (PolyRepresents p1) he1_1).mpr hSpec1.2,
     (congrArg (PolyRepresents p2) he1_2).mpr hSpec2.2⟩).mono_pre ?_
  sep_perm

end E1Prf

/-! ## 4. `e2` AdvSIMD `cbd2` Loop (`+0x55f4 .. +0x5b38`, Sub-Atom `311`) -/

private def e2Cbd2Bytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x55f0 0x548

private def e2Cbd2SubAtom : CodeAtom := subAtom 311 e2Cbd2Bytes

private theorem e2Cbd2Bytes_eq :
    e2Cbd2Bytes = (encapsulate1SerializedAtom.bytes.drop 0x55f0).take 0x548 := by decide +kernel

private theorem e2Cbd2Sub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded e2Cbd2SubAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64)) :=
  Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs (len := 0x548) e2Cbd2Bytes_eq
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

mk_cbd_e2_steps step_e2_partA step_e2_partB step_e2_half
  e2Cbd2SubAtom e2Cbd2Bytes 311
  cbd2CstSlotsEnc 0x750 cbdScratch25Uninit 0x5c0
  0x10d0 0x6f0 0x6d0 0x0004 0x0128 0x0544 0x0548

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_e2_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hbs : bs.length = 128)
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = 0#64)
    (hrb_x9 : rb.x9 = inPtr) (hrb_x19 : rb.x19 = sp + 0x10d0#64)
    (hcont : ∀ rbL : MachineRegs,
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 bs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f4#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        cbdHalfSlots sp 0x10d0 (fun _ => 0#128) ∗
        cbdHalfSlots sp (0x10d0 + 0x100) (fun _ => 0#128) ∗ R) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have h500 : ptsToUninit (sp + 0x500#64) 0x250 =
      (ptsToUninit (sp + 0x500#64) 0xc0 ∗ cbdScratch25Uninit sp 0x5c0) := by
    rw [sp_uninit_split sp 0x500 0xc0 0x190, ptsToUninit_eq_cbdScratch25 sp 0x5c0]
  rw [h500, cbd2CstSlots_eq_enc sp, ptsTo_split128_64 inPtr .full hbs]
  have hpc0 : pl.atomAddr encapsulate1SerializedAtom.id + 0x55f4#64 =
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64)).atomAddr
        e2Cbd2SubAtom.id + 0x0004#64 := by
    change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64) + 0x0004#64
    rw [BitVec.add_assoc]; rfl
  rw [hpc0]
  nth_rw 1 [AtomSep.pers_dup (Encaps1LoadedCtx pl)]
  rw [AtomSep.sepConj_assoc]
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_left _ ((Encaps1Defs.ctx_ser pl).trans (e2Cbd2Sub_loaded pl))) ?_
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨0, by decide⟩
      rb (fun _ => 0#128) hsp hrb_sp hrb_x19 hrb_x8 hrb_x9 ht64 fun rb0' => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨1, by decide⟩
      ({ rb with
          x8 := 0x100#64, x9 := inPtr + 0x40#64, x10 := sp + 0x10d0#64,
          x11 := sp + 0x6f0#64, pstate := subPState 0x100#64 0x200#64,
          fpsr := rb0'.fpsr, simd := rb0'.simd })
      (fun _ => 0#128) hsp hrb_sp hrb_x19 rfl rfl hd64 fun rb1' => ?_)
  dsimp only [e2Cbd2SubAtom, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
  refine exit_ser_subAtom 311 0x55f0 0x548 0x5b38 e2Cbd2Bytes rfl ?_
  refine Reaches.mono_pre ?_
    (hcont { rb with
        x8 := 0x200#64, x9 := inPtr + 0x40#64 + 0x40#64, x10 := sp + 0x11d0#64,
        x11 := sp + 0x6f0#64, pstate := subPState 0x200#64 0x200#64,
        fpsr := rb1'.fpsr, simd := rb1'.simd } hrb_sp rfl rfl)
  rw [h500, cbd2CstSlots_eq_enc sp, ptsTo_split128_64 inPtr .full hbs,
      ← cbdPoly32Slots_eq_polySlots128 sp 0x10d0, ← cbdHalves_eq_poly32Slots sp 0x10d0]
  sep_perm

end SubCombineE2

/-! ## 5. `e2` PRF + Spill + `u` Zeroing & Combined Phase 3 (`+0x4bfc .. +0x5c4c`) -/

private def e2PrfSetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x54ac 0x74

private def e2PrfCopyZeroBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5524 0xd0

private def e2SpillBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5b38 0x110

private theorem split_e2_spill_dst (sp : BitVec 64) :
    ptsToUninit (sp + 0x500#64) 0x250 =
      (uninitSlots16 sp 0x500 29 ∗
       ptsToUninit (sp + 0x6d0#64) 16 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
       ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
       ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 0x30) := by
  rw [sp_uninit_split sp 0x500 464 0x80, ptsToUninit_eq_uninitSlots16 sp 0x500 29 (by decide),
      sp_uninit_split sp 0x6d0 16 0x70, sp_uninit_split sp 0x6e0 16 0x60,
      sp_uninit_split sp 0x6f0 16 0x50, sp_uninit_split sp 0x700 16 0x40,
      sp_uninit_split sp 0x710 16 0x30]

private theorem fold_e2SpillSlots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    (ptsTo (sp + 0x500#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗ ptsTo (sp + 0x510#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
     ptsTo (sp + 0x520#64) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗
     ptsTo (sp + 0x540#64) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗ ptsTo (sp + 0x550#64) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗
     ptsTo (sp + 0x560#64) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + 0x570#64) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗
     ptsTo (sp + 0x580#64) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗ ptsTo (sp + 0x590#64) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗
     ptsTo (sp + 0x5a0#64) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + 0x5b0#64) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗
     ptsTo (sp + 0x5c0#64) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗
     ptsTo (sp + 0x5e0#64) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗
     ptsTo (sp + 0x600#64) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗
     ptsTo (sp + 0x620#64) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗
     ptsTo (sp + 0x640#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗
     ptsTo (sp + 0x660#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗
     ptsTo (sp + 0x680#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗
     ptsTo (sp + 0x6a0#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗
     ptsTo (sp + 0x6c0#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗
     ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
     ptsToUninit (sp + 0x700#64) 16 ∗ ptsTo (sp + 0x710#64) .full (leBytes128 (vecs ⟨0, by decide⟩))) =
    e2SpillSlots sp vecs := by
  simp only [e2SpillSlots, e2RevSlotsFrom, Nat.reduceAdd, Nat.reduceMod,
    AtomSep.sepConj_emp, AtomSep.sepConj_assoc]

section E2Closure
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx cbd2CstSlots shake256List samplePolyCbd2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e2_prf_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rbL : MachineRegs) (e2 : Poly16),
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsToUninit (sp + 0x8b0#64) 0x820 ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf_len : (shake256List 128 (coins ++ [6#8])).length = 128 := shake256List_length 128 _
  have hm6 : (coins ++ [6#8]).length = 33 := by simp [hcoins]
  have hb_3090_33 := sp_off_bnd hsp_bnd 0x3090 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all]
  rw [sp_uninit_split sp 0x8b0 128 0x9a0, ptsToUninit_eq_uninitSlots16 sp 0x8b0 8 (by decide),
      sp_uninit_split sp 0x930 0x7a0 0x200, sp_uninit_split sp 0x10d0 128 384,
      coins_pair_sp sp 0x3090 .full hcoins, sp_uninit_split sp 0x30b0 1 15,
      sp_uninit_split sp 0x3cc0 128 0x4c0, ptsToUninit_eq_uninitSlots16 sp 0x3cc0 8 (by decide),
      sp_uninit_split sp 0x3d40 32 0x4a0, sp_uninit_split sp 0x3d60 8 0x498,
      sp_uninit_split sp 0x3d68 8 0x490, sp_uninit_split sp 0x3d70 8 0x488,
      sp_uninit_split sp 0x3d78 8 0x480]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 312 0x54ac 0x74 e2PrfSetupBytes ?_
  ntt768_chunk_steps to 0x74
  refine exit_ser_subAtom 312 0x54ac 0x74 0x5520 e2PrfSetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine forget_zero8_sp sp 0x8b0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3090 6#8 hcoins) ?_
  refine rw_sep_at (slicePair_sp sp 0x3d60 (sp + 0x3090#64) (sp + 0x3090#64) hm6 hm6) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_call 0x5520 (rb := rb0) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3090#64) (coins ++ [6#8]))
    hsp_align hcap hpl.ven_5520
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3090#64) (coins ++ [6#8])))
    (fun rbK hcsK => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb0.x2 = BitVec.ofNat 64 128 ∧ rb0.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [6#8]).length < 2 ^ 32 ∧ (sp + 0x3090#64).toNat + (coins ++ [6#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm6]; decide, by rw [hm6]; exact hb_3090_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K : rbK.sp = sp := hcsK.sp_eq; have hx19_K : rbK.x19 = sp + 0x10d0#64 := hcsK.x19_eq
  have hx26_K : rbK.x26 = rb.x26 := hcsK.x26_eq; have hx29_K : rbK.x29 = sp + 0x4240#64 := hcsK.x29_eq
  rw [show rbK = { rbK with sp := sp, x19 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK; simp_all]
  have hSpecE2 := neonCbd2Poly16_spec hprf_len
  generalize hprf_def : shake256List 128 (coins ++ [6#8]) = prfE2 at hprf_len hSpecE2 ⊢
  refine forget_ptsTo_at (addr := sp + 0x3090#64) (bs := coins ++ [6#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d60#64)
    (bs := keccakSlicePairBytes (sp + 0x3090#64) (coins ++ [6#8]).length (sp + 0x3090#64) (coins ++ [6#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prfE2) ?_
  rw [hm6, keccakSlicePairBytes_length, hprf_len]
  have hx1_0 : rb0.x1 = sp + 0x8b0#64 := rfl; have hsp_0 : rb0.sp = sp := rfl
  rw [hx1_0, hsp_0]
  refine rw_sep_at (sp_uninit_split sp 0x3090 33 15).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 32 0x480).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d40 32 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 384).symm ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide), oct_128_ptsTo sp 0x8b0 .full hprf_len]
  dsimp only [uninitSlots16, Nat.reduceAdd]
  refine enter_ser_subAtom 313 0x5524 0xd0 e2PrfCopyZeroBytes ?_
  ntt768_chunk_steps to 0xd0
  refine exit_ser_subAtom 313 0x5524 0xd0 0x55f4 e2PrfCopyZeroBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (oct_128_ptsTo sp 0x3cc0 .full hprf_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x7a0).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine Reaches.mono_pre (by
    dsimp only [cbdHalfSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
    (step_e2_cbd2_loop rb1 hsp_align hprf_len rfl rfl rfl rfl
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x8b0#64) 0x820 ∗
        ptsToUninit (sp + 0x3090#64) 48 ∗ ptsToUninit (sp + 0x3d40#64) 0x4c0 ∗ R)
      fun rbL hspL hx26L hx29L => ?_)
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 128 0x4c0).symm ?_
  generalize neonCbd2Poly16 prfE2 = e2 at hSpecE2 ⊢
  have hrepE2 : PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) := by
    rw [hprf_def]; exact hSpecE2.2
  refine (hcont rbL e2 hspL hx26L hx29L hSpecE2.1 hrepE2).mono_pre ?_
  generalize polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) = sOut
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗ ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗ ptsToUninit (sp + 0x3090#64) 48 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  refine step_ser_e2_prf_cbd2 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rbL e2 hspL hx26L hx29L hbndE2 hrepE2 => ?_
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hb_8b0_1536 := sp_off_bnd hsp_bnd 0x8b0 1536
  rw [show rbL = { rbL with sp := sp, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbL; simp_all]
  rw [split_e2_spill_dst sp]
  dsimp only [polySlots128, vecSlotsFrom, uninitSlots16, Nat.reduceAdd, Nat.add_zero]
  refine enter_ser_subAtom 314 0x5b38 0x110 e2SpillBytes ?_
  ntt768_chunk_steps to 0x110
  refine exit_ser_subAtom 314 0x5b38 0x110 0x5c48 e2SpillBytes rfl ?_
  simp only [hadd_norm]
  have hfold_src : vecSlotsFrom (sp + 0x10d0#64) .full (PolyVec128 e2) 0 0 32 =
      polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) := rfl
  dsimp only [vecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_src
  refine rw_sep_at hfold_src ?_; refine forget_polySlots128 (sp + 0x10d0#64) (PolyVec128 e2) ?_
  refine forget_cbd2CstSlots sp ?_
  refine rw_sep_at (sp_uninit_split sp 0x720 0x30 0x160).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 0x820 0x200).symm ?_
  rw [sp_uninit_split sp 0x8b0 1536 0x420]
  refine rw_sep_at (fold_e2SpillSlots sp (PolyVec128 e2)) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_memset hpl rb2 (sp := sp) (dst := sp + 0x8b0#64) (cap := remCap) (len := 1536)
    (off := 0x5c48) hpl.ven_5c48 hsp_align hb_8b0_1536 (hcont := fun rbM hcsM => ?_)
  have hspM : rbM.sp = sp := hcsM.sp_eq; have hx19M : rbM.x19 = sp + 0x8b0#64 := hcsM.x19_eq
  have hx26M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  refine (hcont rbM e2 hspM hx19M hx26M hx29M hbndE2 hrepE2).mono_pre ?_
  generalize e2SpillSlots sp (PolyVec128 e2) = se2
  sep_frame

end E2Closure

section Phase3Top
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx polySlots128 cbd2CstSlots e2SpillSlots

/-- Combined Phase 3 (`+0x4bfc .. +0x5c4c` of `encapsulate1SerializedAtom`): samples `e1[0..2]`
and `e2` via `SHAKE-256` PRF and NEON `cbd2`, spills `e2` into `e2SpillSlots sp (PolyVec128 e2)`,
and zeroes `u` (`1,536` B at `sp + 0x8b0`). -/
theorem step_ser_phase3_e1e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e1_0 e1_1 e1_2 e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      let e2Spec := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
      (PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e2) →
      (PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧
        PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧
        PolyRepresents e1_2 (e1.getD 2 zeroPoly) ∧
        PolyRepresents e2 e2Spec) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb1 e1_0 e1_1 e1_2 hsp1 hx26_1 hx29_1 hbnd1 hrep1 => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_e2 rb1 hpl hk hsp_align hsp_bnd hcap hsp1 hx29_1 hcoins
      fun rb' e2 hsp' hx19' hx26' hx29' hbnd2 hrep2 => ?_)
  refine (hcont rb' e1_0 e1_1 e1_2 e2 hsp' hx19' (hx26'.trans hx26_1) hx29'
    ⟨hbnd1.1, hbnd1.2.1, hbnd1.2.2, hbnd2⟩ ⟨hrep1.1, hrep1.2.1, hrep1.2.2, hrep2⟩).mono_pre ?_
  sep_perm

end Phase3Top

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2
