/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# `rHat` Gather, `.rodata` Spill, & AdvSIMD `cbd2` Block (`KyberDecapsCbdR0`)

Proves:
1. `step_decaps_rhat_gather` (`+0x783c .. +0x7ab0`): gathers `prf0..3` into `[spF + 0x7770 .. 0x7970)`,
   spills the 22 `cbd2` `.rodata` constants (`cst16_off21d0 .. cst16_off2320`) to
   `kyberCbd2CstSlots spF` (`[spF + 0x8a0 .. 0xa00)`), and establishes `DecBinomConsts`.
2. `step_kyber_rhat_cbd2` (`+0x7ab0 .. +0x8088`): samples one `rHat` binomial polynomial into
   `ptsTo (spF + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs)))` while preserving
   all hoisted `DecBinomConsts` GPRs (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp pers_dup ptsTo ptsToUninit regsOwn
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 bytesToPoly16)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  cst16_off21d0Atom cst16_off21e0Atom cst16_off21f0Atom cst16_off2200Atom cst16_off2200AtomId
  cst16_off2210Atom cst16_off2220Atom cst16_off2220AtomId cst16_off2230Atom cst16_off2230AtomId
  cst16_off2240Atom cst16_off2240AtomId cst16_off2250Atom cst16_off2250AtomId
  cst16_off2260Atom cst16_off2260AtomId cst16_off2270Atom cst16_off2270AtomId
  cst16_off2280Atom cst16_off2280AtomId cst16_off2290Atom cst16_off2290AtomId
  cst16_off22a0Atom cst16_off22a0AtomId cst16_off22b0Atom cst16_off22b0AtomId
  cst16_off22c0Atom cst16_off22c0AtomId cst16_off22d0Atom cst16_off22d0AtomId
  cst16_off22e0Atom cst16_off22e0AtomId cst16_off22f0Atom cst16_off22f0AtomId
  cst16_off2300Atom cst16_off2300AtomId cst16_off2310Atom cst16_off2310AtomId
  cst16_off2320Atom cst16_off2320AtomId
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 vec128ToPoly16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len zetaAtom
  uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberDecapsRodataCtx
  cst16_off21d0_word128 cst16_off21e0_word128 cst16_off21f0_word128 cst16_off2200_word128
  cst16_off2210_word128 cst16_off2220_word128 cst16_off2230_word128 cst16_off2240_word128
  cst16_off2250_word128 cst16_off2260_word128 cst16_off2270_word128 cst16_off2280_word128
  cst16_off2290_word128 cst16_off22a0_word128 cst16_off22b0_word128 cst16_off22c0_word128
  cst16_off22d0_word128 cst16_off22e0_word128 cst16_off22f0_word128 cst16_off2300_word128
  cst16_off2310_word128 cst16_off2320_word128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom (DecBinomConsts)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  oct_128_ptsTo rw_sep_at forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (kyberCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext samplePolyCbd2_size
  cbdRhatPartARegs cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPoly32Slots_eq_ptsTo_vec32
  cbd2CstSlotsDec cbdRhatScratch26Uninit ptsToUninit_eq_cbdRhatScratch26
  cbd_two_halves_generic)

/-! ## 1. Pure Polynomial & Constant-Slot Bridges -/

theorem polyBounded16_2_to_3 {p : Poly16} (h : PolyBounded16 2 p) : PolyBounded16 3 p :=
  ⟨h.1, fun i hi => by have := h.2 i hi; omega⟩

theorem vec32ToBytes_eq_poly32Bytes (v : Fin 32 → BitVec 128) :
    vec32ToBytes v = poly32Bytes v := by
  have hfr : List.finRange 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  dsimp only [vec32ToBytes, poly32Bytes]
  rw [hfr]
  dsimp only [List.map, List.flatten, Fin.ofNat, Nat.reduceMod]
  simp only [List.append_eq, List.append_assoc, List.append_nil]

theorem bytesToPoly16_poly32Bytes_polyVec128 {p : Poly16} (hp : p.size = 256) :
    bytesToPoly16 (poly32Bytes (PolyVec128 p)) = p := by
  rw [bytesToPoly16_poly32Bytes, vec128ToPoly16_polyVec128 hp]

theorem kyberCbd2CstSlots_eq_decRodata (sp : BitVec 64) :
    (ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE cst16_off2320Atom.bytes 0)) ∗
     ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE cst16_off2310Atom.bytes 0)) ∗
     ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE cst16_off2300Atom.bytes 0)) ∗
     ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE cst16_off22f0Atom.bytes 0)) ∗
     ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE cst16_off22e0Atom.bytes 0)) ∗
     ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE cst16_off22d0Atom.bytes 0)) ∗
     ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE cst16_off22c0Atom.bytes 0)) ∗
     ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE cst16_off22b0Atom.bytes 0)) ∗
     ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE cst16_off22a0Atom.bytes 0)) ∗
     ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE cst16_off2290Atom.bytes 0)) ∗
     ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE cst16_off2280Atom.bytes 0)) ∗
     ptsTo (sp + 0x950#64) .full (leBytes128 (word128OfBytesLE cst16_off2270Atom.bytes 0)) ∗
     ptsTo (sp + 0x960#64) .full (leBytes128 (word128OfBytesLE cst16_off2260Atom.bytes 0)) ∗
     ptsTo (sp + 0x970#64) .full (leBytes128 (word128OfBytesLE cst16_off2240Atom.bytes 0)) ∗
     ptsTo (sp + 0x980#64) .full (leBytes128 (word128OfBytesLE cst16_off2210Atom.bytes 0)) ∗
     ptsTo (sp + 0x990#64) .full (leBytes128 (word128OfBytesLE cst16_off2200Atom.bytes 0)) ∗
     ptsTo (sp + 0x9a0#64) .full (leBytes128 (word128OfBytesLE cst16_off21f0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9b0#64) .full (leBytes128 (word128OfBytesLE cst16_off21e0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9c0#64) .full (leBytes128 (word128OfBytesLE cst16_off21d0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE cst16_off2250Atom.bytes 0)) ∗
     ptsTo (sp + 0x9e0#64) .full (leBytes128 (word128OfBytesLE cst16_off2230Atom.bytes 0)) ∗
     ptsTo (sp + 0x9f0#64) .full (leBytes128 (word128OfBytesLE cst16_off2220Atom.bytes 0))) =
    kyberCbd2CstSlots sp := by
  dsimp only [kyberCbd2CstSlots, cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  have heq (a b : ObjDataAtom)
      (h : word128OfBytesLE a.bytes 0 = word128OfBytesLE b.bytes 0 := by rfl) := h
  rw [heq cst16_off2320Atom libcrux_ml_kem_cst16_off5b0Atom,
      heq cst16_off2310Atom libcrux_ml_kem_cst16_off5a0Atom,
      heq cst16_off2300Atom libcrux_ml_kem_cst16_off590Atom,
      heq cst16_off22f0Atom libcrux_ml_kem_cst16_off580Atom,
      heq cst16_off22e0Atom libcrux_ml_kem_cst16_off570Atom,
      heq cst16_off22d0Atom libcrux_ml_kem_cst16_off560Atom,
      heq cst16_off22c0Atom libcrux_ml_kem_cst16_off550Atom,
      heq cst16_off22b0Atom libcrux_ml_kem_cst16_off540Atom,
      heq cst16_off22a0Atom libcrux_ml_kem_cst16_off530Atom,
      heq cst16_off2290Atom libcrux_ml_kem_cst16_off520Atom,
      heq cst16_off2280Atom libcrux_ml_kem_cst16_off510Atom,
      heq cst16_off2270Atom libcrux_ml_kem_cst16_off500Atom,
      heq cst16_off2260Atom libcrux_ml_kem_cst16_off4f0Atom,
      heq cst16_off2240Atom libcrux_ml_kem_cst16_off4d0Atom,
      heq cst16_off2210Atom libcrux_ml_kem_cst16_off4a0Atom,
      heq cst16_off2200Atom libcrux_ml_kem_cst16_off490Atom,
      heq cst16_off21f0Atom libcrux_ml_kem_cst16_off480Atom,
      heq cst16_off21e0Atom libcrux_ml_kem_cst16_off470Atom,
      heq cst16_off21d0Atom libcrux_ml_kem_cst16_off460Atom,
      heq cst16_off2250Atom libcrux_ml_kem_cst16_off4e0Atom,
      heq cst16_off2230Atom libcrux_ml_kem_cst16_off4c0Atom,
      heq cst16_off2220Atom libcrux_ml_kem_cst16_off4b0Atom]

/-! ## 2. Fast Slice, Uninit-Materialization, Pair-Slot, & `rHat` Gather (`+0x783c .. +0x7ab0`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninitSlots16_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninitSlots sp off 16 n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninitSlots]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private theorem forget_vec16_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 v) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 v) ?_ hp
  simpa only [AtomSep.length_leBytes128] using hcont

private theorem cbdUninit32_eq_uninitSlots16 (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninitSlots sp off 16 32 := by
  dsimp only [cbdUninit32, uninitSlots]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdRhatScratch26_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128) (v130 : BitVec 128),
      Reaches onExit pc
        (vec16N sp (off + 0x010) f1 17 ∗
          ptsTo (sp + BitVec.ofNat 64 (off + 0x130)) .full (leBytes128 v130) ∗
          vec16N sp (off + 0x170) f2 3 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 32 ∗ P) post) :
    Reaches onExit pc (cbdRhatScratch26Uninit sp off ∗ P) post := by
  have heq : cbdRhatScratch26Uninit sp off =
      (uninitSlots sp (off + 0x010) 16 17 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 16 ∗
        uninitSlots sp (off + 0x170) 16 3 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 32) := by
    dsimp only [cbdRhatScratch26Uninit, uninitSlots]
    simp only [AtomSep.sepConj_emp, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := off + 0x010) (n := 17) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16_to_vec (addr := sp + BitVec.ofNat 64 (off + 0x130)) fun v130 =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninitSlots16_to_vec16N (off := off + 0x170) (n := 3) fun f2 =>
              Reaches.mono_pre (by sep_perm) (h f1 f2 v130))))

private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32

private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) =
      (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem cbdHalfPairsPts_eq_cbdHalfSlots (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfPairsPts, cbdHalfSlots]
  simp only [ptsTo_pair16_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]

private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 u ++ leBytes128 v) ⊢ |==> ptsToUninit addr 32 := by
    simpa [List.length_append, AtomSep.length_leBytes128] using
      AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)
  exact AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h) (AtomSep.bupd_sepConj _ _)

private theorem cbdHalfSlots_to_pairsUninit (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlots sp off f ⊢ |==> cbdHalfPairsUninit (sp + BitVec.ofNat 64 off) := by
  rw [← cbdHalfPairsPts_eq_cbdHalfSlots sp off f]
  dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using
    AtomSep.ptsTo_uninit_of_full ((sp + BitVec.ofNat 64 off) + 0xe0#64)
      (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem cr0_fast_len_eq {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem cr0_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · have hge : ¬(i ≥ 8) := by omega
    simp [hi, hge]
  · have hge : i ≥ 8 := by omega
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge; omega)
    simp [hi, hge, hb0]

private theorem cr0_fastWordEq (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val
        (Nat.mul 256 (Nat.add b1.toFin.val
          (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [cr0_shift8_or_eq_add _ _ b2.isLt, cr0_shift8_or_eq_add _ _ b1.isLt, cr0_shift8_or_eq_add _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive VerifyBsCR0 where
  | err | ok (bs : List (BitVec 8))

private noncomputable def fastVerifyNoRelCR0 :
    AtomSep.ObjLink.CodeWordTree → Nat → List (BitVec 8) → VerifyBsCR0 :=
  @AtomSep.ObjLink.CodeWordTree.rec (fun _ => Nat → List (BitVec 8) → VerifyBsCR0)
    (fun span bs => @Bool.rec (fun _ => VerifyBsCR0) .err (.ok bs) (Nat.beq span 0))
    (fun w? span bs =>
      @Bool.rec (fun _ => VerifyBsCR0) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
                (fun b3 bs' _ =>
                  @Option.rec (BitVec 32) (fun _ => VerifyBsCR0) .err
                    (fun w => @Bool.rec (fun _ => VerifyBsCR0) .err (.ok bs')
                      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                    w?) bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun w span bs =>
      @Bool.rec (fun _ => VerifyBsCR0) .err
        (@List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
          (fun b0 bs1 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
            (fun b1 bs2 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
              (fun b2 bs3 _ => @List.rec (BitVec 8) (fun _ => VerifyBsCR0) .err
                (fun b3 bs' _ => @Bool.rec (fun _ => VerifyBsCR0) .err (.ok bs')
                  (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
                    (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) w.toFin.val))
                bs3) bs2) bs1) bs) (Nat.beq span 1))
    (fun half _ _ ihl ihr span bs =>
      @Bool.rec (fun _ => VerifyBsCR0) .err
        (@VerifyBsCR0.rec (fun _ => VerifyBsCR0) .err (fun bs1 => ihr (Nat.sub span half) bs1) (ihl half bs))
        (Nat.ble half span))

private theorem fastVerifyNoRelCR0_sound :
    ∀ (t : AtomSep.ObjLink.CodeWordTree) (span off : Nat) (bs bs' : List (BitVec 8)),
      fastVerifyNoRelCR0 t span bs = .ok bs' →
      AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch t span off bs [] = some (bs', [])
  | .empty, 0, _, _, _, h => by cases h; rfl
  | .empty, _ + 1, _, _, _, h => by cases h
  | .leaf w?, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        cases w? with
        | none => cases h
        | some w =>
          change @Bool.rec (fun _ => VerifyBsCR0) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
          rw [cr0_fastWordEq] at h
          cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
          · rw [hw] at h; cases h
          · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, AtomSep.ObjLink.dropRelocsLtFor, AtomSep.ObjLink.noRelocAtHeadFor, hw]
  | .relocLeaf w, span, off, bs, bs', h => by
    cases span with
    | zero => cases h
    | succ s => cases s with
      | succ _ => cases h
      | zero =>
        cases bs with | nil => cases h | cons b0 bs1 =>
        cases bs1 with | nil => cases h | cons b1 bs2 =>
        cases bs2 with | nil => cases h | cons b2 bs3 =>
        cases bs3 with | nil => cases h | cons b3 bs4 =>
        change @Bool.rec (fun _ => VerifyBsCR0) .err (.ok bs4) (Nat.beq _ w.toFin.val) = .ok bs' at h
        rw [cr0_fastWordEq] at h
        cases hw : ((b3 ++ b2 ++ b1 ++ b0) == w)
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h; simp [AtomSep.ObjLink.verifyCodeWordTreeFor, hw]
  | .branch half l r, span, off, bs, bs', h => by
    change @Bool.rec (fun _ => VerifyBsCR0) .err
      (@VerifyBsCR0.rec (fun _ => VerifyBsCR0) .err (fun bs1 => fastVerifyNoRelCR0 r (Nat.sub span half) bs1)
        (fastVerifyNoRelCR0 l half bs)) (Nat.ble half span) = .ok bs' at h
    cases hle : Nat.ble half span
    · rw [hle] at h; cases h
    · rw [hle] at h; have hle' : half ≤ span := Nat.ble_eq.mp hle
      cases hl : fastVerifyNoRelCR0 l half bs with
      | err => rw [hl] at h; cases h
      | ok bs1 =>
        rw [hl] at h; unfold AtomSep.ObjLink.verifyCodeWordTreeFor
        simp only [hle', ↓reduceIte, fastVerifyNoRelCR0_sound l half off bs bs1 hl]
        exact fastVerifyNoRelCR0_sound r (span - half) (off + 4 * half) bs1 bs' h

private theorem fastVerifyNoRelCR0Valid_sound
    (tree : AtomSep.ObjLink.CodeWordTree) (atom : AtomSep.ObjLink.CodeAtom) (nWords : Nat)
    (halign : (Nat.max atom.align 4 % 4 == 0) = true) (hnorel : atom.relocs = [])
    (h : (@VerifyBsCR0.rec (fun _ => Bool) false (fun _ => true) (fastVerifyNoRelCR0 tree nWords atom.bytes)) = true) :
    tree.Valid atom nWords = true := by
  unfold AtomSep.ObjLink.CodeWordTree.Valid AtomSep.ObjLink.CodeWordTree.ValidFor
  change ((Nat.max atom.align 4 % 4 == 0 &&
      AtomSep.ObjLink.relocsSortedFromFor AtomSep.ObjLink.arm64RelocArch 0 atom.relocs &&
      (AtomSep.ObjLink.verifyCodeWordTreeFor AtomSep.ObjLink.arm64RelocArch tree nWords 0 atom.bytes atom.relocs).isSome) = true)
  cases hv : fastVerifyNoRelCR0 tree nWords atom.bytes with
  | err => rw [hv] at h; cases h
  | ok bs' => rw [hnorel, fastVerifyNoRelCR0_sound tree nWords 0 atom.bytes bs' hv]; simp_all [AtomSep.ObjLink.relocsSortedFromFor]

local elab "#derive_wtree_norel_cr0" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let (words, rawWords, tExpr, nWords) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let some res ← AtomSep.SymExecImpl.computeAtomWordTreeFromAtom? atomExpr (minWords := 1)
        | throwError "failed to compute CodeWordTree for `{atomDeclName}`"
      return res
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let defName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree")
  let okName := Lean.mkPrivateName env (baseFull.appendAfter "_wtree_ok")
  let validCall := Lean.mkApp3 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.Valid) (Lean.mkConst defName) atomExpr (Lean.mkNatLit nWords)
  let okTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool) validCall (Lean.mkConst ``Bool.true)
  let okPrf := Lean.mkAppN (Lean.mkConst ``fastVerifyNoRelCR0Valid_sound)
    #[Lean.mkConst defName, atomExpr, Lean.mkNatLit nWords,
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
        (Lean.mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite))
        (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``AtomSep.ObjLink.RelocSite)),
      Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx defName [] (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree) tExpr (.regular 0) .safe [defName]))
      Lean.enableRealizationsForConst defName
      Lean.Meta.MetaM.run' (Lean.Meta.check okTy)
      Lean.addDecl (.thmDecl { name := okName, levelParams := [], type := okTy, value := okPrf })
      Lean.enableRealizationsForConst okName
      AtomSep.registerCodeWordTreeDecl { atomName := atomDeclName, treeDef := defName, treeOk := okName, nWords := nWords, isPublic := false }
    AtomSep.atomWordTreeDataCache.modify fun m => m.insert atomDeclName (some (words, tExpr, nWords))
    AtomSep.SymExecImpl.atomRawWordsCache.modify fun m => m.insert atomDeclName (some rawWords)

private inductive FastBytePhaseCR0 where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupCR0 : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree → Nat → Nat :=
  @LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx => @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupCR0_eq :
    ∀ (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) (idx : Nat),
      fastNttLookupCR0 t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupCR0 odd (Nat.div idx 2)) (fastNttLookupCR0 even (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupCR0_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupCR0_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeCR0
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseCR0 → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseCR0 → Nat → Bool) (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseCR0.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base) (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 => @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
          (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
            (fastNttLookupCR0 t base))) phase)

private theorem fastCheckNttWTreeCR0_eq
    (t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) :
    ∀ (bs : List (BitVec 8)) (base : Nat),
      fastCheckNttWTreeCR0 t bs .s0 base = LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeCR0 t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupCR0 t base)) = _
    dsimp only [LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupCR0_eq, cr0_fastWordEq]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeCR0_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeCR0_sound
    {t : LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeCR0 t bs .s0 0 = true) :
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeCR0_eq]; exact h

private meta partial def buildNttWTreeExprCR0 (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut ev : Array Lean.Expr := #[]; let mut od : Array Lean.Expr := #[]
    for i in [0 : words.size] do if i % 2 == 0 then ev := ev.push words[i]! else od := od.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprCR0 ev) (buildNttWTreeExprCR0 od)

private meta partial def extractWordsFromNttTreeCR0 (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeCR0 (tc.getArg! 0); let od := extractWordsFromNttTreeCR0 (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do res := res.push ev[i]!; if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_cr0" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do Lean.Meta.MetaM.run' do
      let mut cur ← Lean.Meta.whnf bytesExpr; let mut byteVals : Array Nat := #[]
      while cur.isAppOfArity ``List.cons 3 do
        let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1) | throwError "derive_ntt_cached_cr0: non-literal byte"
        byteVals := byteVals.push b.toNat; cur ← Lean.Meta.whnf (cur.getArg! 2)
      let n := byteVals.size; let nWords := n / 4
      let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
      for k in [0 : nWords] do
        let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) ||| (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
        wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
      return (n, buildNttWTreeExprCR0 wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm [] (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst) (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeCR0_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``cr0_fast_len_eq) #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one]) #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq (← Lean.Meta.mkAppM ``HMod.hMod #[← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4], Lean.mkNatLit 4]) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0) })
      Lean.enableRealizationsForConst aNm

private meta partial def findCodeAtomNamesCR0 (e : Lean.Expr) (acc : Array Lean.Name) : Array Lean.Name :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then findCodeAtomNamesCR0 (ec.getArg! 1) (findCodeAtomNamesCR0 (ec.getArg! 0) acc)
  else if ec.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    match (ec.getArg! 0).cleanupAnnotations.constName? with | some nm => acc.push nm | none => acc
  else acc

private meta def findCachedNttFactsCR0? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    for atomDeclName in findCodeAtomNamesCR0 (goalTy.getArg! 2) #[] do
      let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
      let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
      let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
      let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
      let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
      let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
      if let some (.defnInfo ti) := env.find? tNm then
        if env.contains cNm && env.contains lNm && env.contains aNm then
          let atomExpr := Lean.mkConst atomDeclName
          let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
          let wordLits := extractWordsFromNttTreeCR0 ti.value
          return some {
            atomExpr := atomExpr
            bytesExpr := bytesExpr
            atomLen := wordLits.size * 4
            hAtomLenSymm := Lean.mkConst lNm
            hAlignAtom := Lean.mkConst aNm
            wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
          }
    return none

private meta def atStopOffCR0 (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then return curOff == stopOff
    return false

private meta def regToExprCR0 : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprCR0? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprCR0 base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprCR0 rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprCR0 rd, regToExprCR0 rn, regToExprCR0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprCR0 rd, regToExprCR0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprCR0 rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt => some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprCR0 rd, regToExprCR0 rn, regToExprCR0 rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttCR0? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let some base ← findCachedNttFactsCR0? mvarId | return none
    let some (treeE, hChk, wordLits) := base.wordTree? | return none
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprCR0? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨base, treeE, hChk, wordLits, decoded⟩

private meta def evalNatCR0? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalBv32CR0? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalNatCR0? (ec.getArg! 0) == some 32 then evalNatCR0? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then evalNatCR0? (ec.getArg! 1)
  else none

private meta def rewriteDecodeFastCoreCR0? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  if let some nm := fn.constName? then
    if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
      let wLit := (e.getArg! 0).cleanupAnnotations
      let instExpr := e.getArg! 1
      if wLit.isAppOfArity ``BitVec.ofNat 2 then
        if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
          let nLit := Lean.mkRawNatLit nVal
          let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
          let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
          let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
          if ← Lean.Meta.isDefEq encCall someN then
            let hEnc ← Lean.Meta.mkExpectedTypeHint
              (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
            return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  if e.isAppOfArity ``id 2 then
    let ty := (e.getArg! 0).cleanupAnnotations
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsC := lhs.cleanupAnnotations
      if lhsC.isAppOfArity ``Arm64.decode 1 then
        let wArg := lhsC.getArg! 0
        if let some wNat := evalBv32CR0? wArg then
          let rhsC := rhs.cleanupAnnotations
          if rhsC.isAppOfArity ``Option.some 2 then
            let instExpr := rhsC.getArg! 1
            let nLit := Lean.mkRawNatLit wNat
            let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
            let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
            let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
            if ← Lean.Meta.isDefEq encCall someN then
              let hEnc ← Lean.Meta.mkExpectedTypeHint
                (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
              return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.SimdStep.mkFastDecodeProofCore?
                wNat.toUInt32 wArg instExpr then
              return some prf
  return none

private meta partial def rewriteProofCR0 (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreCR0? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteProofCR0 f) (← rewriteProofCR0 a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteProofCR0 b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteProofCR0 v) (← rewriteProofCR0 b)
    | .mdata _ b => return e.updateMData! (← rewriteProofCR0 b)
    | _ => return e

local syntax (name := cr0FastNttTac) "fast_ntt768_to_cr0 " num : tactic

@[local tactic cr0FastNttTac]
private meta def elabCR0FastNtt : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_ntt768_to_cr0 $stopStx:num) => Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let stopOff := stopStx.getNat
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g (etaBareFVar := false)
      let initBaseExpr ← curGoal.withContext do
        let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let some (initPl, initAtomId, _, _) ← AtomSep.SymExecImpl.parseAtomPc? (goalTy.getArg! 1)
          | throwError "fast_ntt768_to_cr0: bad PC"
        Pure.pure (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttCR0? curGoal
        | throwError "fast_ntt768_to_cr0: no cached atom facts"
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      let (gPk0, pkInit) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? curGoal
      curGoal := gPk0
      let mut isPacked := pkInit
      for _ in [0 : 64] do
        if (← atStopOffCR0 curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop, nowPacked) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false; let mut pk := isPacked
          while steps < 48 do
            if (← atStopOffCR0 subGoal stopOff) then hit := true; break
            let mut steppedFast := false
            if pk then
              let sv ← Lean.saveState
              try
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache subGoal c
                steppedFast := true
              catch _ => Lean.restoreState sv
            else
              let sv ← Lean.saveState
              try
                let (gRe, didRe) ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.packBalGoalRest? subGoal
                if didRe then
                  subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper.stepDirectFast dCache gRe c
                  pk := true; steppedFast := true
                else Lean.restoreState sv
              catch _ => Lean.restoreState sv
            if !steppedFast then
              if pk then
                subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? subGoal
                pk := false
              subGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.stepSingleNtt768Instr subGoal (some c.base)
            steps := steps + 1
          if (← atStopOffCR0 subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_ntt768_to_cr0: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrf ← (rewriteProofCR0 (← Lean.instantiateMVars mChunk)).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (mNext.mvarId!, steps, hit, pk)
        curGoal := nextGoal; isPacked := nowPacked
        if reachedStop || stepsDone == 0 then break
      if isPacked then
        curGoal ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.unpackBalGoalRest? curGoal
      curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace curGoal (etaBareFVar := false)
      curGoal ← curGoal.withContext do
        let gTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let targetPc ← Lean.Meta.mkAppM ``HAdd.hAdd #[initBaseExpr, AtomSep.SymExecImpl.mkBv64OfNat stopOff]
        let newTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) targetPc (gTy.getArg! 2) (gTy.getArg! 3)
        curGoal.replaceTargetDefEq newTy
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private noncomputable def fastMatchAllCR0 : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAllCR0 ss rem

private theorem fastMatchAllCR0_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAllCR0 ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAllCR0 at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAllCR0_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem checkSubCodeAtom_of_slice_cr0 {atom sub : CodeAtom} {startOff len : Nat}
    (hstart_ge : 4 ≤ startOff)
    (hlen_sub : AtomSep.Process.fastLenBytes sub.bytes = len)
    (hsub : sub.bytes = (atom.bytes.drop startOff).take len)
    (hbnd : startOff + len ≤ atom.bytes.length)
    (halign : (Nat.beq (Nat.max atom.align 4 % 4) 0 && Nat.beq sub.align 4 &&
               Nat.beq (startOff % 4) 0 && Nat.beq (len % 4) 0) = true)
    (hwf : KyberSampleBridge1.checkSubRelocsWf sub.id len sub.relocs = true)
    (hwin : KyberSampleBridge1.relocsWindowAgree startOff (startOff + len) atom.relocs sub.relocs = true)
    (hnr1 : (match KyberSampleBridge1.findRelocAt (startOff - 4) atom.relocs with
             | none => true | some r1 => !KyberSampleBridge1.isRelaxablePairFirstKind r1.kind) = true)
    (hnr2 : (match KyberSampleBridge1.findRelocAt (startOff + len - 4) atom.relocs with
             | none => true | some r1 => !KyberSampleBridge1.isRelaxablePairFirstKind r1.kind) = true) :
    checkSubCodeAtom atom sub startOff = true := by
  have noRelOf : ∀ (off : Nat)
      (h : (match KyberSampleBridge1.findRelocAt off atom.relocs with
            | none => true | some r1 => !KyberSampleBridge1.isRelaxablePairFirstKind r1.kind) = true)
      (f : Unit → BitVec 32 × BitVec 32),
      KyberSampleBridge1.noRelaxablePairAtFast atom.relocs off f = true := by
    intro off h f; unfold KyberSampleBridge1.noRelaxablePairAtFast
    cases hf : KyberSampleBridge1.findRelocAt off atom.relocs with
    | none => rfl
    | some r1 => rw [hf] at h; simp [h]
  unfold checkSubCodeAtom
  simp only [AtomSep.Process.withNat_eq]
  rw [hlen_sub, halign, hwf, hwin]
  have hne0 : Nat.beq startOff 0 = false := by cases startOff <;> [omega; rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne0]
  rw [AtomSep.Process.fastDropBytes_eq_drop]
  have hlen4 : 4 ≤ (atom.bytes.drop (startOff - 4)).length := by rw [List.length_drop]; omega
  rcases hdrop : atom.bytes.drop (startOff - 4) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail0⟩⟩⟩⟩
  · simp [hdrop] at hlen4
  · simp [hdrop] at hlen4
  · simp [hdrop] at hlen4
  · simp [hdrop] at hlen4
  · have htail : tail0 = atom.bytes.drop startOff := by
      have h1 : (atom.bytes.drop (startOff - 4)).drop 4 = tail0 := by rw [hdrop]; rfl
      rw [List.drop_drop, show startOff - 4 + 4 = startOff by omega] at h1
      exact h1.symm
    simp only [noRelOf (startOff - 4) hnr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold KyberSampleBridge1.checkSubBytesAndEnd
    have hsplit : tail0 = sub.bytes ++ atom.bytes.drop (startOff + len) := by
      rw [htail, hsub, ← List.drop_drop, List.take_append_drop]
    rw [hsplit, AtomSep.Process.fastMatchBytes_of_prefix]
    cases hlen0 : Nat.beq len 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact noRelOf (startOff + len - 4) hnr2 _
    · simp only [↓reduceIte]

private def decRhatGatherAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5611 }
    align := 4
    bytes := slice_atom_bytes% kyberDecapsNeonAtom 0x783c 0x0274
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0x783c 0x0274 }

private def kyberRhatCbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x7ab0 0x05d8

private def kyberRhatCbdSubAtom : CodeAtom := subAtom 5610 kyberRhatCbdBytes

#derive_ntt_cached_cr0 decRhatGatherAtom
set_option maxRecDepth 8192 in #derive_wtree_norel_cr0 kyberRhatCbdSubAtom
set_option maxRecDepth 8192 in #derive_ntt_cached_cr0 kyberRhatCbdSubAtom

private theorem cr0_all_slices :
    decRhatGatherAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x783c).take 0x0274 ∧
    kyberRhatCbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x7ab0).take 0x05d8 := by
  have hm : fastMatchAllCR0 [decRhatGatherAtom.bytes, kyberRhatCbdBytes]
      (AtomSep.Process.fastDropBytes 0x783c kyberDecapsNeonAtom.bytes) = true := rfl
  rcases fastMatchAllCR0_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      kyberDecapsNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (kyberDecapsNeonAtom.bytes.drop off).take len ∧
      kyberDecapsNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x0274) rfl
  obtain ⟨h1, _⟩ := step r0 (len := 0x05d8) rfl
  exact ⟨h0, h1⟩

private theorem decRhatGatherAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decRhatGatherAtom 0x783c = true :=
  checkSubCodeAtom_of_slice_cr0 (len := 0x0274) (by decide) rfl cr0_all_slices.1
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) rfl rfl rfl rfl rfl

private def gatherRodataA (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off21d0Atom plSub ∗ RODataAtomLoaded cst16_off21e0Atom plSub ∗
  RODataAtomLoaded cst16_off21f0Atom plSub ∗ RODataAtomLoaded cst16_off2210Atom plSub

private def gatherRodataB (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off2200Atom plSub ∗ RODataAtomLoaded cst16_off2220Atom plSub ∗
  RODataAtomLoaded cst16_off2230Atom plSub ∗ RODataAtomLoaded cst16_off2240Atom plSub ∗
  RODataAtomLoaded cst16_off2250Atom plSub ∗ RODataAtomLoaded cst16_off2260Atom plSub ∗
  RODataAtomLoaded cst16_off2270Atom plSub ∗ RODataAtomLoaded cst16_off2280Atom plSub ∗
  RODataAtomLoaded cst16_off2290Atom plSub ∗ RODataAtomLoaded cst16_off22a0Atom plSub ∗
  RODataAtomLoaded cst16_off22b0Atom plSub ∗ RODataAtomLoaded cst16_off22c0Atom plSub ∗
  RODataAtomLoaded cst16_off22d0Atom plSub ∗ RODataAtomLoaded cst16_off22e0Atom plSub ∗
  RODataAtomLoaded cst16_off22f0Atom plSub ∗ RODataAtomLoaded cst16_off2300Atom plSub ∗
  RODataAtomLoaded cst16_off2310Atom plSub ∗ RODataAtomLoaded cst16_off2320Atom plSub

private theorem ctx_gatherRodata (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decRhatGatherAtom.id 0x783c
    Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ gatherRodataB plSub := by
  intro plSub
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded decRhatGatherAtom plSub :=
    (by dsimp only [Kyber1024LoadedCtx]; sep_cancel :
      Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl).trans
      (codeAtomLoaded_subAtom decRhatGatherAtom_ok)
  have hro0 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hro : KyberDecapsRodataCtx pl ⊢ gatherRodataA plSub ∗ gatherRodataB plSub := by
    dsimp only [KyberDecapsRodataCtx, gatherRodataA, gatherRodataB]
    repeat rw [roDataAtomLoaded_shiftAtomPl_eq]
    sep_cancel
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono hcode (hro0.trans hro)

private def RhatGatherMidRegs (plSub : LinkPlacement) (sp : BitVec 64)
    (prf1 prf2 : List (BitVec 8)) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x0 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2260AtomId) ∧
  rb.x1 = sp + 0x7000#64 ∧ rb.x2 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2270AtomId) ∧
  rb.x3 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2280AtomId) ∧
  rb.x4 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2290AtomId) ∧
  rb.x5 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22a0AtomId) ∧
  rb.x6 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22b0AtomId) ∧
  rb.x7 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22c0AtomId) ∧ rb.x8 = sp + 0x6760#64 ∧
  rb.x12 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2200AtomId) ∧
  rb.x14 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2220AtomId) ∧
  rb.x15 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2230AtomId) ∧
  rb.x16 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2240AtomId) ∧
  rb.x18 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2250AtomId) ∧ rb.x19 = sp + 0x38e0#64 ∧
  rb.x20 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22d0AtomId) ∧
  rb.x21 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22e0AtomId) ∧
  rb.x22 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22f0AtomId) ∧
  rb.x23 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2300AtomId) ∧
  rb.x24 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2310AtomId) ∧
  rb.x25 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2320AtomId) ∧ rb.x29 = sp + 0x8830#64 ∧
  rb.simd.v0 = word128OfBytesLE cst16_off2210Atom.bytes 0 ∧
  rb.simd.v1 = word128OfBytesLE prf1 64 ∧ rb.simd.v2 = word128OfBytesLE prf2 96 ∧
  rb.simd.v3 = word128OfBytesLE prf2 112 ∧ rb.simd.v4 = word128OfBytesLE prf2 80 ∧
  rb.simd.v8 = word128OfBytesLE cst16_off21f0Atom.bytes 0 ∧
  rb.simd.v30 = word128OfBytesLE cst16_off21d0Atom.bytes 0 ∧
  rb.simd.v31 = word128OfBytesLE cst16_off21e0Atom.bytes 0

section GatherSetup
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  Kyber1024LoadedCtx kyberCbd2CstSlots

private theorem step_dec_rhat_gather_a {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x38e0#64)
    (hx23 : rb.x23 = sp + 0x6750#64) (hx29 : rb.x29 = sp + 0x8830#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hcont : ∀ rbMid : MachineRegs,
      RhatGatherMidRegs plSub sp prf1 prf2 rbMid →
      Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x128#64)
        (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ regsOwn rbMid ∗
          ptsTo (sp + 0x7770#64) .full prf0 ∗
          ptsTo (sp + 0x77f0#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
          ptsTo (sp + 0x7800#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
          ptsTo (sp + 0x7810#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
          ptsTo (sp + 0x7820#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
          ptsToUninit (sp + 0x7830#64) 16 ∗
          ptsTo (sp + 0x7840#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
          ptsToUninit (sp + 0x7850#64) 16 ∗
          ptsTo (sp + 0x7860#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
          ptsTo (sp + 0x7870#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
          ptsTo (sp + 0x7880#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
          ptsTo (sp + 0x7890#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
          ptsTo (sp + 0x78a0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
          ptsTo (sp + 0x78b0#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
          ptsToUninit (sp + 0x78c0#64) 16 ∗ ptsToUninit (sp + 0x78d0#64) 16 ∗
          ptsToUninit (sp + 0x78e0#64) 16 ∗
          ptsTo (sp + 0x78f0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
          ptsToUninit (sp + 0x7900#64) 16 ∗ ptsToUninit (sp + 0x7910#64) 16 ∗
          ptsToUninit (sp + 0x7920#64) 16 ∗
          ptsTo (sp + 0x7930#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
          ptsToUninit (sp + 0x7940#64) 16 ∗ ptsToUninit (sp + 0x7950#64) 16 ∗
          ptsToUninit (sp + 0x7960#64) 16 ∗
          ptsTo (sp + 0x38e0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
          ptsTo (sp + 0x3920#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
          ptsTo (sp + 0x8170#64) .full prf2 ∗
          ptsTo (sp + 0x8380#64) .full prf0 ∗
          ptsTo (sp + 0x84e0#64) .full prf1 ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0#64)
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x7770#64) 0x200 ∗
        ptsTo (sp + 0x38e0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
        ptsTo (sp + 0x3920#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
        ptsTo (sp + 0x8170#64) .full prf2 ∗
        ptsTo (sp + 0x8380#64) .full prf0 ∗
        ptsTo (sp + 0x84e0#64) .full prf1 ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots sp 0x7770 16 32 (by decide),
      oct_128_ptsTo sp 0x8380 .full hp0, oct_128_ptsTo sp 0x84e0 .full hp1,
      oct_128_ptsTo sp 0x8170 .full hp2]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := 0x7770) (n := 32) fun f => ?_)
  dsimp only [vec16N, gatherRodataA, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  rw [show rb = { rb with
        sp := sp, x19 := sp + 0x38e0#64, x23 := sp + 0x6750#64, x29 := sp + 0x8830#64 }
      by cases rb; simp_all]
  fast_ntt768_to_cr0 0x128
  refine bind_regs_code fun rbMid hrbMid => ?_
  refine forget_vec16_at (addr := sp + 0x7830#64) (v := f 12) ?_
  refine forget_vec16_at (addr := sp + 0x7850#64) (v := f 14) ?_
  refine forget_vec16_at (addr := sp + 0x78c0#64) (v := f 21) ?_
  refine forget_vec16_at (addr := sp + 0x78d0#64) (v := f 22) ?_
  refine forget_vec16_at (addr := sp + 0x78e0#64) (v := f 23) ?_
  refine forget_vec16_at (addr := sp + 0x7900#64) (v := f 25) ?_
  refine forget_vec16_at (addr := sp + 0x7910#64) (v := f 26) ?_
  refine forget_vec16_at (addr := sp + 0x7920#64) (v := f 27) ?_
  refine forget_vec16_at (addr := sp + 0x7940#64) (v := f 29) ?_
  refine forget_vec16_at (addr := sp + 0x7950#64) (v := f 30) ?_
  refine forget_vec16_at (addr := sp + 0x7960#64) (v := f 31) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7770 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8380 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x84e0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8170 .full hp2).symm ?_
  have hmid : RhatGatherMidRegs plSub sp prf1 prf2 rbMid := by
    rw [hrbMid]; unfold RhatGatherMidRegs; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [BitVec.add_assoc]; rfl
  exact Reaches.mono_pre (by dsimp only [gatherRodataA]; sep_perm) (hcont rbMid hmid)

private theorem step_dec_rhat_gather_b {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rbMid : MachineRegs) {sp : BitVec 64} {prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hmid : RhatGatherMidRegs plSub sp prf1 prf2 rbMid)
    (hp1 : prf1.length = 128) (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rbOut : MachineRegs,
      DecBinomConsts rbOut →
      rbOut.sp = sp → rbOut.x1 = sp + 0x7770#64 → rbOut.x8 = sp + 0x6760#64 →
      rbOut.x17 = 0#64 → rbOut.x19 = sp + 0x38e0#64 →
      rbOut.x23 = plSub.atomAddr zetaAtom.id → rbOut.x29 = sp + 0x8830#64 →
      Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x274#64)
        (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataB plSub ∗ regsOwn rbOut ∗
          kyberCbd2CstSlots sp ∗
          ptsTo (sp + 0x38e0#64) .full prf3 ∗
          ptsTo (sp + 0x77f0#64) .full prf1 ∗
          ptsTo (sp + 0x7870#64) .full prf2 ∗
          ptsTo (sp + 0x78f0#64) .full prf3 ∗
          ptsTo (sp + 0x8540#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x128#64)
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataB plSub ∗ regsOwn rbMid ∗
        ptsToUninit (sp + 0x8a0#64) 0x160 ∗
        ptsTo (sp + 0x38e0#64) .full prf3 ∗
        ptsTo (sp + 0x8540#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗
        ptsTo (sp + 0x77f0#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
        ptsTo (sp + 0x7800#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
        ptsTo (sp + 0x7810#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
        ptsTo (sp + 0x7820#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
        ptsToUninit (sp + 0x7830#64) 16 ∗
        ptsTo (sp + 0x7840#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
        ptsToUninit (sp + 0x7850#64) 16 ∗
        ptsTo (sp + 0x7860#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
        ptsTo (sp + 0x7870#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsTo (sp + 0x7880#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
        ptsTo (sp + 0x7890#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        ptsTo (sp + 0x78a0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
        ptsTo (sp + 0x78b0#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
        ptsToUninit (sp + 0x78c0#64) 16 ∗ ptsToUninit (sp + 0x78d0#64) 16 ∗
        ptsToUninit (sp + 0x78e0#64) 16 ∗
        ptsTo (sp + 0x78f0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
        ptsToUninit (sp + 0x7900#64) 16 ∗ ptsToUninit (sp + 0x7910#64) 16 ∗
        ptsToUninit (sp + 0x7920#64) 16 ∗
        ptsTo (sp + 0x7930#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
        ptsToUninit (sp + 0x7940#64) 16 ∗ ptsToUninit (sp + 0x7950#64) 16 ∗
        ptsToUninit (sp + 0x7960#64) 16 ∗ R) post := by
  rcases hmid with ⟨hsp, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx12, hx14, hx15, hx16,
    hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx29,
    hv0, hv1, hv2, hv3, hv4, hv8, hv30, hv31⟩
  rw [ptsToUninit_eq_uninitSlots sp 0x8a0 16 22 (by decide), oct_128_ptsTo sp 0x38e0 .full hp3]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x8a0) (n := 22) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7830#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7850#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78c0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78d0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78e0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7900#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7910#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7920#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7940#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7950#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7960#64) fun _ => ?_)
  dsimp only [vec16N, gatherRodataB, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  cases rbMid; rename_i simd; cases simd
  dsimp only at hsp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx14 hx15 hx16
  dsimp only at hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hv0 hv1 hv2 hv3 hv4 hv8 hv30 hv31
  rw [hsp]
  subst hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx14 hx15 hx16
  subst hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hv0 hv1 hv2 hv3 hv4 hv8 hv30 hv31
  fast_ntt768_to_cr0 0x274
  refine bind_regs_code fun rbOut hrbOut => ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x77f0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7870 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x78f0 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x38e0 .full hp3).symm ?_
  refine rw_sep_at (kyberCbd2CstSlots_eq_decRodata sp) ?_
  have hcst : DecBinomConsts rbOut := by
    rw [hrbOut]; unfold DecBinomConsts; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1_out : rbOut.x1 = sp + 0x7770#64 := by
    rw [hrbOut]; dsimp only
    rw [BitVec.add_assoc]; rfl
  have hx23_out : rbOut.x23 = plSub.atomAddr zetaAtom.id := by rw [hrbOut]; simp; rfl
  exact Reaches.mono_pre (by dsimp only [gatherRodataB]; sep_perm)
    (hcont rbOut hcst (by rw [hrbOut]) hx1_out (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]) hx23_out (by rw [hrbOut]))

/-- Steps `kyberDecapsNeonAtom` `+0x783c .. +0x7ab0`: gathers `prf0..3` into `[0x7770..0x7970)`,
    spills `kyberCbd2CstSlots spF` (`[0x8a0..0xa00)`), demotes the 4 temporary PRF buffers, and
    sets `DecBinomConsts` + `x1 = spF + 0x7770`, `x8 = spF + 0x6760`, `x17 = 0`, `x23 = zetaAtom`. -/
theorem step_decaps_rhat_gather {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x38e0#64)
    (hx23 : rb.x23 = spF + 0x6750#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128)
    (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rb1 : MachineRegs,
      DecBinomConsts rb1 →
      rb1.sp = spF → rb1.x1 = spF + 0x7770#64 → rb1.x8 = spF + 0x6760#64 →
      rb1.x17 = 0#64 → rb1.x19 = spF + 0x38e0#64 →
      rb1.x23 = pl.atomAddr zetaAtom.id → rb1.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          kyberCbd2CstSlots spF ∗
          ptsToUninit (spF + 0x38e0#64) 0x80 ∗
          ptsTo (spF + 0x7770#64) .full prf0 ∗ ptsTo (spF + 0x77f0#64) .full prf1 ∗
          ptsTo (spF + 0x7870#64) .full prf2 ∗ ptsTo (spF + 0x78f0#64) .full prf3 ∗
          ptsToUninit (spF + 0x8170#64) 0x80 ∗ ptsToUninit (spF + 0x8380#64) 0x80 ∗
          ptsToUninit (spF + 0x84e0#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x783c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x8a0#64) 0x160 ∗
        ptsTo (spF + 0x38e0#64) .full prf3 ∗
        ptsToUninit (spF + 0x7770#64) 0x200 ∗
        ptsTo (spF + 0x8170#64) .full prf2 ∗
        ptsTo (spF + 0x8380#64) .full prf0 ∗
        ptsTo (spF + 0x84e0#64) .full prf1 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decRhatGatherAtom.id 0x783c
  have hpers : Kyber1024LoadedCtx pl ⊢
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ gatherRodataB plSub) ∗
        Kyber1024LoadedCtx pl := by
    conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
    exact sepConj_mono (ctx_gatherRodata pl) (.refl _)
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0x783c#64 =
      plSub.atomAddr decRhatGatherAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, oct_128_ptsTo spF 0x38e0 .full hp3]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono hpers (.refl _)) (by sep_frame; exact Entails.refl _))
    (step_dec_rhat_gather_a rb hsp_al hrb_sp hx19 hx23 hx29 hp0 hp1 hp2 fun rbMid hmid => ?_)
  refine rw_sep_at (oct_128_ptsTo spF 0x38e0 .full hp3).symm ?_
  refine Reaches.mono_pre
    (P' := gatherRodataA plSub ∗ _)
    (by sep_frame; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (gatherRodataA plSub) _) ?_
  refine forget_ptsTo_at (addr := spF + 0x8170#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := spF + 0x8380#64) (bs := prf0) ?_
  rw [hp2, hp0, oct_128_ptsTo spF 0x84e0 .full hp1]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_dec_rhat_gather_b rbMid hsp_al hmid hp1 hp2 hp3
      fun rbOut hcst hsp' hx1' hx8' hx17' hx19' hx23' hx29' => ?_)
  have hpc_out : plSub.atomAddr decRhatGatherAtom.id + 0x274#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberDecapsNeonAtom.id) 0x783c 0x274
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decRhatGatherAtom.id zetaAtom.id 0x783c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded decRhatGatherAtom plSub) _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (gatherRodataB plSub) _) ?_
  refine rw_sep_at (oct_128_ptsTo spF 0x84e0 .full hp1).symm ?_
  refine forget_ptsTo_at (addr := spF + 0x84e0#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := prf3) ?_
  rw [hp1, hp3]
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut hcst hsp' hx1' hx8' hx17' hx19' (hx23'.trans hz_ne) hx29')

end GatherSetup

/-! ## 3. `rHat` AdvSIMD `cbd2` Block (`+0x7ab0 .. +0x8088`, Sub-Atom `5610`) -/

private theorem kyberRhatCbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberRhatCbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x05d8) cr0_all_slices.2
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide)

private theorem step_kyber_rhat_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn (cbdRhatPartARegs rb0 rbS (sp + 0x850#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗
          ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗
        ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x9 := curPtr } := by
    cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  fast_ntt768_to_cr0 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
      regsOwn (cbdRhatPartARegs rb0 rbS (sp + 0x850#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗
      ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdRhatPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_kyber_rhat_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x0In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = dstPtr) (hr0 : rb0.x0 = x0In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
            pstate := subPState (x0In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (dstPtr + x0In) ∗
        ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x19 := dstPtr, x0 := x0In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdRhatScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v130 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
      regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp (0x700 + 0x010) f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x130)) .full (leBytes128 v130) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x150)) 32 ∗
      cbdHalfPairsUninit (dstPtr + x0In) ∗
      ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  unfold cbdRhatPartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to_cr0 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdRhatScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
      regsOwn { rb0 with
        x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
        pstate := subPState (x0In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
      ptsToUninit (sp + 0x87e8#64) 8 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_rhat_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr0 : rb0.x0 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x38e0#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_rhat_partB_core rb0 rbSA bs64 hsp hrsp hr29 hr19 hr0 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    sym_branch hbr
    dsimp only [Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_rhat_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hr0 : rb0.x0 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kyber_rhat_partA
      (R := cbdRhatScratch26Uninit sp 0x700 ∗ cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_kyber_rhat_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr .full bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr19 hr0 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombine
attribute [local irreducible]
  cbd2CstSlotsDec cbdRhatScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kyber_rhat_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x38e0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x19 := sp + 0x38e0#64, x1 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninitSlots16]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x38e0 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  fast_ntt768_to_cr0 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
      regsOwn { rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

/-- Full `rHat` `cbd2` block (`+0x7ab0` -> `+0x8088`), preserving all hoisted `DecBinomConsts` GPRs
    and writing `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))` at `sp + 0x38e0#64`. -/
theorem step_kyber_rhat_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr1 : rb0.x1 = inPtr) (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 3 (neonCbd2Poly16 bs) →
      PolyRepresents (neonCbd2Poly16 bs) (samplePolyCbd2 bs) →
      (samplePolyCbd2 bs).size = 256 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsTo (sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
          ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  have ⟨hbnd2, hrep2⟩ := neonCbd2Poly16_spec hbs
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
  rw [ptsToUninit_eq_cbdRhatScratch26 sp 0x700, ptsToUninit_eq_cbdUninit32 sp 0x38e0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x87e8#64) 8) ∗
      (ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x05d8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdRhatScratch26Uninit sp 0x700 ∗
      cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x87e8#64) 8)
    (kyberRhatCbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberRhatCbdSubAtom, kyberCbd2CstSlots]; sep_perm)
      (cbd_two_halves_generic (Cst := cbd2CstSlotsDec sp 0x8a0)
        (Scratch := cbdRhatScratch26Uninit sp 0x700)
        (Extra := ptsToUninit (sp + 0x87e8#64) 8) (inPtr := inPtr) (R := R')
        (mkInit := fun rbH => { rb0 with
          x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
        (mkH0 := fun rb0' => { rb0 with
          x0 := 0x100#64, x2 := sp + 0x38e0#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rb0'.fpsr, simd := rb0'.simd })
        (mkH1 := fun rb1' => { rb0 with
          x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
          pstate := rb1'.pstate, fpsr := rb1'.fpsr, simd := rb1'.simd })
        hbs
        (fun R'' h => step_kyber_rhat_zero rb0 hsp hrsp hr29 hr19 hr1 h)
        (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
          (step_kyber_rhat_half ⟨0, by decide⟩ (curPtr := inPtr) (R := R'')
            ({ rb0 with x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
                        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl ht64
            fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
        (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
          (step_kyber_rhat_half ⟨1, by decide⟩ (curPtr := inPtr + 0x40#64) (R := R'')
            ({ rb0 with x0 := 0x100#64, x2 := sp + 0x38e0#64, x9 := inPtr + 0x40#64,
                        x18 := rb0.x17 + 1#64, pstate := subPState 0x100#64 0x200#64,
                        fpsr := rb0'.fpsr, simd := rb0'.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl hd64
            fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm)
              (h { r with pstate := subPState 0x200#64 0x200#64 })))
        (fun rb1' => Reaches.mono_pre (by dsimp only [kyberRhatCbdSubAtom, kyberCbd2CstSlots]; sep_perm) (hDone rb1')))
  · rw [cbdPoly32Slots_eq_ptsTo_vec32 sp 0x38e0, vec32ToBytes_eq_poly32Bytes]
    have h700 : (ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ cbdRhatScratch26Uninit sp 0x700) =
        ptsToUninit (sp + 0x700#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdRhatScratch26 sp 0x700).symm
    refine Reaches.mono_pre ?_ (hNext rbS' (polyBounded16_2_to_3 hbnd2) hrep2 (samplePolyCbd2_size bs))
    rw [← h700]; sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0
