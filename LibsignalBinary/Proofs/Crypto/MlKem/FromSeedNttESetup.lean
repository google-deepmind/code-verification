/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# `eHat` Zeroing & `SHAKE-256` PRF Expansion Setup (`FromSeedNttESetup`)

Proves `step_nttE_setup` (`+0x4dc8 .. +0x500c` of `generateKeypairAtom`), zeroing
`sp + 0x4410 .. 0x4a10` (`memset`), expanding `SHAKE-256(sigma || [3..5], 128)` via
`keccak2_136_1f`, copying `prf3..5` to `sp + 0x6cf0 .. 0x6e70`, and establishing `ELoopInv` for the
3-iteration `eHat` loop (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttESetup

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RelocSite relocSiteAt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom FromSeedPlacement FromSeedLoadedCtx
  uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len poly32Bytes poly32Bytes_length poly32Bytes_zero
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (ELoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (csRegs step_kp_memset)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (
  sp_uninit_split sp_off_bnd sigma_pair_sp sigma_msg33_sp slicePair_sp oct_128_ptsTo
  rw_sep_at bind_regs_at forget_ptsTo_at forget_zero8_sp forget_zero4_pair_sp
  with_kp_subAtom step_kp_keccak2_1f step_kp_keccak2_1f_single
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Sub-Atom Slices (`+0x4dc8..+0x4de0`, `+0x4de4..+0x4ec0`, `+0x4ec4..+0x4ef4`, `+0x4ef8..+0x500c`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true := by rfl) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winNttE : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4dc8 0x0244

private theorem winNttE_eq :
    winNttE = (generateKeypairAtom.bytes.drop 0x4dc8).take 0x0244 :=
  fast_slice_eq rfl rfl

private theorem nttE_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x4dc8 ≤ start := by decide)
    (hbnd : start - 0x4dc8 + len ≤ 0x0244 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x4dc8) winNttE)).isSome = true := by rfl) :
    sub = (generateKeypairAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winNttE) (start := start - 0x4dc8) (len := len) hlen hm
  rw [winNttE_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x4dc8 + (start - 0x4dc8) = start by omega] at hsub
  exact hsub

private theorem fast_call26_word {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off generateKeypairAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private def ePreBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4dc8 0x0018

private theorem ePre_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 712 ePreBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0018) nttE_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private def ePrf34Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4de4 0x00dc

private theorem ePrf34_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 713 ePrf34Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4de4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00dc) nttE_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private def ePrf5Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4ec4 0x0030

private theorem ePrf5_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 714 ePrf5Bytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4ec4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0030) nttE_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private def eCopyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x4ef8 0x0114

private theorem eCopy_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded (subAtom 715 eCopyBytes) (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x4ef8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0114) nttE_slice_eq (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private theorem hw_0x4de0 : word32OfBytesLE generateKeypairAtom.bytes 0x4de0 &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word
private theorem hw_0x4ec0 : word32OfBytesLE generateKeypairAtom.bytes 0x4ec0 &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word
private theorem hw_0x4ef4 : word32OfBytesLE generateKeypairAtom.bytes 0x4ef4 &&& 0xfc000000#32 = 0x94000000#32 :=
  fast_call26_word

private theorem step_kp_memset_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {off : Nat} {r : RelocSite}
    {Q Frame : SepProp} {rb : MachineRegs} {sp : BitVec 64} {cap len : Nat} {dst : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r)
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hkind : r.kind = .call26 := by decide) (hadd : r.addend = 0 := by decide)
    (htgt : r.target = .sym "memset" false := by decide)
    (hw0 : (word32OfBytesLE generateKeypairAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hrb_sp : rb.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = dst) (hx1 : rb.x1.truncate 8 = 0#8) (hx2 : rb.x2.toNat = len)
    (hbnd : dst.toNat + len ≤ 2 ^ 64)
    (hp : Q ⊢ FromSeedLoadedCtx pl ∗ regsOwn rb ∗ (StackBelow sp cap ∗ ptsToUninit dst len ∗ Frame))
    (hcont : ∀ rb' : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 (off + 4))
        (FromSeedLoadedCtx pl ∗ regsOwn (csRegs rb rb') ∗ StackBelow sp cap ∗
         ptsTo dst .full (List.replicate len 0#8) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off) Q post := by
  subst hrb_sp
  exact Reaches.mono_pre hp
    (step_kp_memset hpl hrel hven hkind hadd htgt hw0 hsp hx0 hx1 hx2 hbnd Entails.rfl hcont)

private theorem zeros_1536_to_poly3 (sp : BitVec 64) :
    ptsTo (sp + 0x4410#64) .full (List.replicate 0x0600 (0#8 : BitVec 8)) =
      (ptsTo (sp + 0x4410#64) .full (poly32Bytes (fun _ => 0#128)) ∗
       ptsTo (sp + 0x4610#64) .full (poly32Bytes (fun _ => 0#128)) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes (fun _ => 0#128))) := by
  have hr : List.replicate 0x0600 (0#8 : BitVec 8) =
      poly32Bytes (fun _ => 0#128) ++
        (poly32Bytes (fun _ => 0#128) ++ poly32Bytes (fun _ => 0#128)) := by
    rw [poly32Bytes_zero, List.replicate_append_replicate, List.replicate_append_replicate]
  rw [hr, ptsTo_append (by simp [poly32Bytes_length])]
  conv_lhs => rhs; rw [ptsTo_append (by simp [poly32Bytes_length])]
  simp only [poly32Bytes_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

/-! ## 2. `eHat` Setup Proof (`+0x4dc8 .. +0x500c`) -/

section SetupProof
attribute [local irreducible] FromSeedLoadedCtx shake256List

local macro "reg_eq" h:ident : tactic =>
  `(tactic| (rw [$h:ident]; try simp only [
    show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl,
    show ∀ a b : BitVec 64, Sub.sub a b = a - b from fun _ _ => rfl,
    BitVec.ofNat_eq_ofNat, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]; try rfl))

private theorem step_e_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {sigma : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr22 : rb.x22 = pl.atomAddr zetaAtom.id) (hr29 : rb.x29 = sp + 0x7550#64)
    (hsig : sigma.length = 32)
    (hNext : ∀ rbK : MachineRegs,
      rbK.sp = sp → rbK.x20 = sp + 0x2730#64 → rbK.x22 = pl.atomAddr zetaAtom.id →
      rbK.x23 = sp + 0x4410#64 → rbK.x29 = sp + 0x7550#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4ef8#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp cap ∗
         ptsToUninit (sp + 0x2730#64) 0x0080 ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsTo (sp + 0x4610#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsTo (sp + 0x4810#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsToUninit (sp + 0x6cf0#64) 0x0180 ∗
         ptsTo (sp + 0x7190#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
         ptsTo (sp + 0x7330#64) .full sigma ∗
         ptsToUninit (sp + 0x7370#64) 0x0070 ∗
         ptsTo (sp + 0x73e0#64) .full (shake256List 128 (sigma ++ [3#8])) ∗
         ptsTo (sp + 0x7460#64) .full (shake256List 128 (sigma ++ [4#8])) ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
       ptsToUninit (sp + 0x2730#64) 0x0080 ∗
       ptsToUninit (sp + 0x4410#64) 0x0600 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0180 ∗
       ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsTo (sp + 0x7330#64) .full sigma ∗
       ptsToUninit (sp + 0x7370#64) 0x0170 ∗ R) post := by
  rw [show rb = { rb with sp := sp, x22 := pl.atomAddr zetaAtom.id, x29 := sp + 0x7550#64 } by
        cases rb; simp_all]
  refine with_kp_subAtom (start := 0x4dc8) (len := 0x0018) (endOff := 0x4de0)
    (ePre_sub pl) (by decide) fun _ exitSub0 => ?_
  sym_block to 0x0018
  refine exitSub0 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64) = 1536#64 from rfl]
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb0 hr0 => ?_
  have hx0_m : rb0.x0 = sp + 0x4410#64 := by reg_eq hr0
  have hx1_m : rb0.x1.truncate 8 = 0#8 := by reg_eq hr0
  have hx2_m : rb0.x2.toNat = 0x0600 := by
    have hx2_bv : rb0.x2 = 0x0600#64 := by reg_eq hr0
    rw [hx2_bv]; rfl
  have hsp_m : rb0.sp = sp := by reg_eq hr0
  refine step_kp_memset_at hpl (off := 0x4de0) (cap := cap) rfl hpl.ven_4de0
    (by decide) (by decide) (by decide) hw_0x4de0
    hsp_m hsp hx0_m hx1_m hx2_m (sp_off_bnd (off := 0x4410) (len := 0x0600) hsp_hi)
    (by sep_cancel; exact Entails.refl _) fun rbM0 => ?_
  rw [zeros_1536_to_poly3 sp]
  have hM_sp : (csRegs rb0 rbM0).sp = sp := by dsimp [csRegs]; exact hsp_m
  have hM_22 : (csRegs rb0 rbM0).x22 = pl.atomAddr zetaAtom.id := by dsimp [csRegs]; reg_eq hr0
  have hM_23 : (csRegs rb0 rbM0).x23 = sp + 0x4410#64 := by dsimp [csRegs]; reg_eq hr0
  have hM_29 : (csRegs rb0 rbM0).x29 = sp + 0x7550#64 := by dsimp [csRegs]; reg_eq hr0
  generalize hrbM : csRegs rb0 rbM0 = rbM at hM_sp hM_22 hM_23 hM_29 ⊢
  rw [show rbM =
      { rbM with sp := sp, x22 := pl.atomAddr zetaAtom.id,
                 x23 := sp + 0x4410#64, x29 := sp + 0x7550#64 } by
      cases rbM; simp_all]
  have hu_2730 : ptsToUninit (sp + 0x2730#64) 0x0080 =
      (ptsToUninit (sp + 0x2730#64) 8 ∗ ptsToUninit (sp + 0x2738#64) 8 ∗
       ptsToUninit (sp + 0x2740#64) 8 ∗ ptsToUninit (sp + 0x2748#64) 8 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (0x2748 + 8)) 96) := by
    rw [show (0x0080 : Nat) = 8 + (8 + (8 + (8 + 96))) from rfl,
        sp_uninit_split sp 0x2730 8 120, sp_uninit_split sp 0x2738 8 112,
        sp_uninit_split sp 0x2740 8 104, sp_uninit_split sp 0x2748 8 96]
  have hu_7460 : ptsToUninit (sp + 0x7460#64) 128 =
      (ptsToUninit (sp + 0x7460#64) 32 ∗ ptsToUninit (sp + 0x7480#64) 32 ∗
       ptsToUninit (sp + 0x74a0#64) 32 ∗ ptsToUninit (sp + 0x74c0#64) 32) := by
    rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl,
        sp_uninit_split sp 0x7460 32 96, sp_uninit_split sp 0x7480 32 64,
        sp_uninit_split sp 0x74a0 32 32]
  rw [sigma_pair_sp sp 0x7330 .full hsig,
      hu_2730,
      ptsToUninit_eq_uninitSlots16 sp 0x7190 8 (by decide),
      show (0x0170 : Nat) = 0x0070 + (128 + 128) from rfl,
      sp_uninit_split sp 0x7370 0x0070 256, sp_uninit_split sp 0x73e0 128 128,
      show (0x0070 : Nat) = 16 + (16 + (1 + (16 + (16 + (1 + (16 + (16 + (1 + 13)))))))) from rfl,
      sp_uninit_split sp 0x7370 16 96, sp_uninit_split sp 0x7380 16 80,
      sp_uninit_split sp 0x7390 1 79, sp_uninit_split sp 0x7391 16 63,
      sp_uninit_split sp 0x73a1 16 47, sp_uninit_split sp 0x73b1 1 46,
      sp_uninit_split sp 0x73b2 16 30, sp_uninit_split sp 0x73c2 16 14,
      sp_uninit_split sp 0x73d2 1 13,
      ptsToUninit_eq_uninitSlots16 sp 0x73e0 8 (by decide),
      hu_7460]
  dsimp only [uninitSlots16]
  refine with_kp_subAtom (start := 0x4de4) (len := 0x00dc) (endOff := 0x4ec0)
    (ePrf34_sub pl) (by decide) fun _ exitSub1 => ?_
  sym_block to 0x00dc
  refine exitSub1 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [
    BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).truncate 8 = 3#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).truncate 8 = 4#8 from rfl,
    show (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)).truncate 8 = 5#8 from rfl]
  refine forget_zero8_sp sp 0x73e0 ?_
  refine forget_zero4_pair_sp sp 0x7460 ?_
  refine forget_zero8_sp sp 0x7190 ?_
  refine rw_sep_at (sigma_pair_sp sp 0x7330 .full hsig).symm ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x7370 3#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x7391 4#8 hsig) ?_
  refine rw_sep_at (sigma_msg33_sp sp 0x73b2 5#8 hsig) ?_
  refine rw_sep_at (slicePair_sp sp 0x2730 (sp + 0x7370#64) (sp + 0x7391#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb1 hr1 => ?_
  have hm3 : (sigma ++ [3#8]).length = 33 := by simp [hsig]
  have hm4 : (sigma ++ [4#8]).length = 33 := by simp [hsig]
  have hm5 : (sigma ++ [5#8]).length = 33 := by simp [hsig]
  have hx0_1 : rb1.x0 = sp + 0x2730#64 := by reg_eq hr1
  have hx1_1 : rb1.x1 = sp + 0x73e0#64 := by reg_eq hr1
  have hx2_1 : rb1.x2 = 128#64 := by reg_eq hr1
  have hx3_1 : rb1.x3 = sp + 0x7460#64 := by reg_eq hr1
  have hx4_1 : rb1.x4 = 128#64 := by reg_eq hr1
  have hsp_1 : rb1.sp = sp := by reg_eq hr1
  have hlen03 : (sigma ++ [0#8]).length = (sigma ++ [3#8]).length := by simp
  have hlen34 : (sigma ++ [3#8]).length = (sigma ++ [4#8]).length := by simp
  rw [show keccakSlicePairBytes (sp + 0x7370#64) (sigma ++ [0#8]).length
        (sp + 0x7391#64) (sigma ++ [0#8]).length =
      keccakSlicePairBytes (sp + 0x7370#64) (sigma ++ [3#8]).length
        (sp + 0x7391#64) (sigma ++ [4#8]).length by rw [hlen03, hlen34]]
  refine step_kp_keccak2_1f hk (off := 0x4ec0)
    (descPtr := sp + 0x2730#64) (p0 := sp + 0x7370#64) (p1 := sp + 0x7391#64)
    (out1 := sp + 0x73e0#64) (out2 := sp + 0x7460#64)
    (msg0 := sigma ++ [3#8]) (msg1 := sigma ++ [4#8])
    rfl hpl.ven_4ec0 hsp_1 hsp hcap
    hx0_1 hx1_1 hx2_1 hx3_1 hx4_1 hlen34 (by simp [hsig])
    (by rw [hm3]; exact sp_off_bnd (off := 0x7370) (len := 33) hsp_hi)
    (by rw [hm4]; exact sp_off_bnd (off := 0x7391) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x4ec0
    (by sep_cancel; exact Entails.refl _) fun rbK1 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x2730#64)
    (bs := keccakSlicePairBytes (sp + 0x7370#64) (sigma ++ [3#8]).length
      (sp + 0x7391#64) (sigma ++ [4#8]).length) ?_
  rw [keccakSlicePairBytes_length]
  refine rw_sep_at (sp_uninit_split sp 0x2730 32 96).symm ?_
  have hK1_sp : (csRegs rb1 rbK1).sp = sp := by dsimp [csRegs]; exact hsp_1
  have hK1_19 : (csRegs rb1 rbK1).x19 = 33#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_20 : (csRegs rb1 rbK1).x20 = sp + 0x2730#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_21 : (csRegs rb1 rbK1).x21 = sp + 0x73b2#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_22 : (csRegs rb1 rbK1).x22 = pl.atomAddr zetaAtom.id := by dsimp [csRegs]; reg_eq hr1
  have hK1_23 : (csRegs rb1 rbK1).x23 = sp + 0x4410#64 := by dsimp [csRegs]; reg_eq hr1
  have hK1_29 : (csRegs rb1 rbK1).x29 = sp + 0x7550#64 := by dsimp [csRegs]; reg_eq hr1
  generalize hrbK : csRegs rb1 rbK1 = rbK at hK1_sp hK1_19 hK1_20 hK1_21 hK1_22 hK1_23 hK1_29 ⊢
  rw [show rbK =
      { rbK with sp := sp, x19 := 33#64, x20 := sp + 0x2730#64,
                 x21 := sp + 0x73b2#64, x22 := pl.atomAddr zetaAtom.id,
                 x23 := sp + 0x4410#64, x29 := sp + 0x7550#64 } by
      cases rbK; simp_all]
  rw [show (0x0180 : Nat) = 8 + (8 + (8 + (8 + 352))) from rfl,
      sp_uninit_split sp 0x6cf0 8 376, sp_uninit_split sp 0x6cf8 8 368,
      sp_uninit_split sp 0x6d00 8 360, sp_uninit_split sp 0x6d08 8 352]
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm _ (FromSeedLoadedCtx pl), AtomSep.sepConj_assoc]
  refine with_kp_subAtom (start := 0x4ec4) (len := 0x0030) (endOff := 0x4ef4)
    (ePrf5_sub pl) (by decide) fun _ exitSub2 => ?_
  sym_block to 0x0030
  refine exitSub2 _ _ (by sep_cancel; exact Entails.refl _) ?_
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl]
  refine rw_sep_at (slicePair_sp sp 0x6cf0 (sp + 0x73b2#64) (sp + 0x73b2#64) hsig) ?_
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rb2 hr2 => ?_
  have hx0_2 : rb2.x0 = sp + 0x6cf0#64 := by reg_eq hr2
  have hx1_2 : rb2.x1 = sp + 0x7190#64 := by reg_eq hr2
  have hx2_2 : rb2.x2 = 128#64 := by reg_eq hr2
  have hx3_2 : rb2.x3 = sp + 0x2730#64 := by reg_eq hr2
  have hx4_2 : rb2.x4 = 128#64 := by reg_eq hr2
  have hsp_2 : rb2.sp = sp := by reg_eq hr2
  have hlen05 : (sigma ++ [0#8]).length = (sigma ++ [5#8]).length := by simp
  rw [show keccakSlicePairBytes (sp + 0x73b2#64) (sigma ++ [0#8]).length
        (sp + 0x73b2#64) (sigma ++ [0#8]).length =
      keccakSlicePairBytes (sp + 0x73b2#64) (sigma ++ [5#8]).length
        (sp + 0x73b2#64) (sigma ++ [5#8]).length by rw [hlen05]]
  refine step_kp_keccak2_1f_single hk (off := 0x4ef4)
    (descPtr := sp + 0x6cf0#64) (p := sp + 0x73b2#64)
    (out1 := sp + 0x7190#64) (out2 := sp + 0x2730#64) (msg := sigma ++ [5#8])
    rfl hpl.ven_4ef4 hsp_2 hsp hcap
    hx0_2 hx1_2 hx2_2 hx3_2 hx4_2 (by simp [hsig])
    (by rw [hm5]; exact sp_off_bnd (off := 0x73b2) (len := 33) hsp_hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hw_0x4ef4
    (by sep_cancel; exact Entails.refl _) fun rbK2 => ?_
  refine forget_ptsTo_at
    (addr := sp + 0x6cf0#64)
    (bs := keccakSlicePairBytes (sp + 0x73b2#64) (sigma ++ [5#8]).length
      (sp + 0x73b2#64) (sigma ++ [5#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x2730#64) (bs := shake256List 128 (sigma ++ [5#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x7370#64) (bs := sigma ++ [3#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7391#64) (bs := sigma ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x73b2#64) (bs := sigma ++ [5#8]) ?_
  rw [keccakSlicePairBytes_length, shake256List_length, hm3, hm4, hm5]
  refine rw_sep_at (sp_uninit_split sp 0x6cf0 32 352).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x73b2 33 13).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7391 33 46).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7370 33 79).symm ?_
  refine Reaches.mono_pre ?_
    (hNext (csRegs rb2 rbK2)
      (by dsimp [csRegs]; exact hsp_2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2)
      (by dsimp [csRegs]; reg_eq hr2))
  sep_cancel

private theorem step_e_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0)
    (hrsp : rb.sp = sp) (hr20 : rb.x20 = sp + 0x2730#64)
    (hr22 : rb.x22 = pl.atomAddr zetaAtom.id) (hr23 : rb.x23 = sp + 0x4410#64)
    (hr29 : rb.x29 = sp + 0x7550#64)
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hNext : ∀ rbE : MachineRegs,
      ELoopInv sp (pl.atomAddr zetaAtom.id) rbE →
      rbE.x1 = sp + 0x6cf0#64 → rbE.x17 = 0#64 → rbE.x8 = (sp + 0x4410#64) + 16#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbE ∗
         ptsTo (sp + 0x6cf0#64) .full prf3 ∗
         ptsTo (sp + 0x6d70#64) .full prf4 ∗
         ptsTo (sp + 0x6df0#64) .full prf5 ∗
         ptsToUninit (sp + 0x7190#64) 0x0080 ∗
         ptsToUninit (sp + 0x73e0#64) 0x0080 ∗
         ptsToUninit (sp + 0x7460#64) 0x0080 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4ef8#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0180 ∗
       ptsTo (sp + 0x7190#64) .full prf5 ∗
       ptsTo (sp + 0x73e0#64) .full prf3 ∗
       ptsTo (sp + 0x7460#64) .full prf4 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x20 := sp + 0x2730#64, x22 := pl.atomAddr zetaAtom.id,
                x23 := sp + 0x4410#64, x29 := sp + 0x7550#64 } by
      cases rb; simp_all]
  refine with_kp_subAtom (start := 0x4ef8) (len := 0x0114) (endOff := 0x500c)
    (eCopy_sub pl) (by decide) fun _ exitSub => ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x6cf0 24 (by decide),
      oct_128_ptsTo sp 0x7190 .full hp5,
      oct_128_ptsTo sp 0x73e0 .full hp3,
      oct_128_ptsTo sp 0x7460 .full hp4]
  dsimp only [uninitSlots16]
  decaps_fast_steps to 0x0114
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6cf0 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6d70 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x6df0 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7190 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x73e0 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7460 .full hp4).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x7190#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := sp + 0x73e0#64) (bs := prf3) ?_
  refine forget_ptsTo_at (addr := sp + 0x7460#64) (bs := prf4) ?_
  rw [hp3, hp4, hp5]
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rbEnd := by
    rw [hrEnd]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : rbEnd.x1 = sp + 0x6cf0#64 := by
    rw [hrEnd]; change (sp + 24576#64) + 3312#64 = sp + 0x6cf0#64; rw [BitVec.add_assoc]; rfl
  have hx17 : rbEnd.x17 = 0#64 := by rw [hrEnd]
  have hx8 : rbEnd.x8 = (sp + 0x4410#64) + 16#64 := by rw [hrEnd]; rfl
  refine Reaches.mono_pre ?_ (hNext rbEnd hinv hx1 hx17 hx8)
  sep_cancel

/-- Complete `eHat` setup (`+0x4dc8 .. +0x500c`). -/
theorem step_nttE_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) (hk : KeccakNeonContracts pl) (rb : MachineRegs)
    {sp : BitVec 64} {cap : Nat} {sigma : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64) (hcap : 1136 ≤ cap)
    (hrsp : rb.sp = sp) (hr22 : rb.x22 = pl.atomAddr zetaAtom.id) (hr29 : rb.x29 = sp + 0x7550#64)
    (hsig : sigma.length = 32)
    (hNext : ∀ rbE : MachineRegs,
      ELoopInv sp (pl.atomAddr zetaAtom.id) rbE →
      rbE.x1 = sp + 0x6cf0#64 → rbE.x17 = 0#64 → rbE.x8 = (sp + 0x4410#64) + 16#64 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
        (FromSeedLoadedCtx pl ∗ regsOwn rbE ∗ StackBelow sp cap ∗
         ptsToUninit (sp + 0x2730#64) 0x0080 ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsTo (sp + 0x4610#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsTo (sp + 0x4810#64) .full (poly32Bytes (fun _ => 0#128)) ∗
         ptsTo (sp + 0x6cf0#64) .full (shake256List 128 (sigma ++ [3#8])) ∗
         ptsTo (sp + 0x6d70#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
         ptsTo (sp + 0x6df0#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
         ptsToUninit (sp + 0x7190#64) 0x0080 ∗
         ptsTo (sp + 0x7330#64) .full sigma ∗
         ptsToUninit (sp + 0x7370#64) 0x0170 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
       ptsToUninit (sp + 0x2730#64) 0x0080 ∗
       ptsToUninit (sp + 0x4410#64) 0x0600 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0180 ∗
       ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsTo (sp + 0x7330#64) .full sigma ∗
       ptsToUninit (sp + 0x7370#64) 0x0170 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_e_prf hpl hk rb hsp hsp_hi hcap hrsp hr22 hr29 hsig (R := R)
      fun rbK hspK h20K h22K h23K h29K => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (step_e_copy rbK hsp hspK h20K h22K h23K h29K
      (shake256List_length 128 (sigma ++ [3#8]))
      (shake256List_length 128 (sigma ++ [4#8]))
      (shake256List_length 128 (sigma ++ [5#8]))
      (R := StackBelow sp cap ∗ ptsToUninit (sp + 0x2730#64) 0x0080 ∗
        ptsTo (sp + 0x4410#64) .full (poly32Bytes (fun _ => 0#128)) ∗
        ptsTo (sp + 0x4610#64) .full (poly32Bytes (fun _ => 0#128)) ∗
        ptsTo (sp + 0x4810#64) .full (poly32Bytes (fun _ => 0#128)) ∗
        ptsTo (sp + 0x7330#64) .full sigma ∗
        ptsToUninit (sp + 0x7370#64) 0x0070 ∗ R)
      fun rbE hinv hx1 hx17 hx8 => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x73e0 0x0080 0x0080).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7370 0x0070 0x0100).symm ?_
  refine Reaches.mono_pre ?_ (hNext rbE hinv hx1 hx17 hx8)
  sep_perm

end SetupProof

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttESetup
