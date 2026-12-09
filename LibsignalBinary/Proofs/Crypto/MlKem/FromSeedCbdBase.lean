/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import

/-!
# Shared `cbd2` Constant Sub-Bundles, 23-Slot Scratch, & `AutoCbdEngine` Bridges (`FromSeedCbdBase`)

Shared `.rodata` constant sub-bundles, `23`-slot uninit scratch bridge (`cbdScratch23Uninit`),
literal-to-`cbd2CstSlotsDec` equivalence, and arbitrary-`Dfrac` 2-half `cbd2` combinator reused
across `FromSeedCbd`, `KyberKeyGenNoiseSCbd`, and `KyberKeyGenNoiseECbdNtt` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs Reaches
  ptsTo ptsToUninit regsOwn
  ptsTo_uninit_of_full sepConj_mono_left bupd_frame_r
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom)
open LibsignalBinary.Generated.Crypto (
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
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  cbd2CstSlots
  vecs128Bytes vecs128BytesFrom vecs128BytesFrom_length vecSlotsFrom vecSlotsFrom_eq_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes poly32Bytes_eq_vecs128Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2PartA hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  uninit_split_off cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdHalves_eq_poly32Slots cbd2CstSlotsDec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)

/-! ## 1. Disjoint Constant Sub-Bundles & Literal-to-`cbd2CstSlotsDec` Bridge -/

@[expose] def cbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x5e0#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 0x03020302030203020100010001000100#128)

@[expose] def cbdCstA (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x860#64) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128)

@[expose] def cbdCstB (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x770#64) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128)

@[expose] def cbdCst8b0 (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x8b0#64) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128)

@[expose] def cbdCstC (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x780#64) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + 0x8c0#64) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

theorem cbd2CstSlots_split (sp : BitVec 64) :
    cbd2CstSlots sp =
      (cbdCstNtt sp ∗ cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) := by
  unfold cbd2CstSlots cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC
  sep_perm

@[expose] def cbd2CstSlotsLitDec (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x000)) .full (leBytes128 0xfffefffe1f1e0f0efffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x010)) .full (leBytes128 0xfffefffefffefffefffefffe1f1e0f0e#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x020)) .full (leBytes128 0xfffefffefffefffe1f1e0f0efffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x030)) .full (leBytes128 0xfffefffefffefffefffefffe1d1c0d0c#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x040)) .full (leBytes128 0xfffefffefffefffe1d1c0d0cfffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x050)) .full (leBytes128 0x1b1a0b0afffefffefffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x060)) .full (leBytes128 0xfffefffefffefffefffefffe1b1a0b0a#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x070)) .full (leBytes128 0x19180908fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x080)) .full (leBytes128 0xfffefffefffefffe19180908fffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x090)) .full (leBytes128 0xfffefffe17160706fffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) .full (leBytes128 0xfffefffefffefffefffefffe17160706#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) .full (leBytes128 0x15140504fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) .full (leBytes128 0xfffefffefffefffefffefffe15140504#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) .full (leBytes128 0x13120302fffefffefffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) .full (leBytes128 0xfffefffefffefffe11100100fffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) .full (leBytes128 0xffffff03ffffff02ffffff01ffffff00#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x100)) .full (leBytes128 0xffffff07ffffff06ffffff05ffffff04#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x110)) .full (leBytes128 0xffffff0bffffff0affffff09ffffff08#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x120)) .full (leBytes128 0xffffff0fffffff0effffff0dffffff0c#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x130)) .full (leBytes128 0xfffefffe13120302fffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x140)) .full (leBytes128 0xfffefffe11100100fffefffefffefffe#128) ∗
  ptsTo (sp + BitVec.ofNat 64 (baseOff + 0x150)) .full (leBytes128 0x11100100fffefffefffefffefffefffe#128)

theorem cbd2CstSlotsLitDec_eq_dec (sp : BitVec 64) (baseOff : Nat) :
    cbd2CstSlotsLitDec sp baseOff = cbd2CstSlotsDec sp baseOff := by
  dsimp only [cbd2CstSlotsLitDec, cbd2CstSlotsDec]
  have h (a : ObjDataAtom) (v : BitVec 128)
      (hv : word128OfBytesLE a.bytes 0 = v := by decide +kernel) :
      word128OfBytesLE a.bytes 0 = v := hv
  rw [h libcrux_ml_kem_cst16_off5b0Atom 0xfffefffe1f1e0f0efffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off5a0Atom 0xfffefffefffefffefffefffe1f1e0f0e#128,
      h libcrux_ml_kem_cst16_off590Atom 0xfffefffefffefffe1f1e0f0efffefffe#128,
      h libcrux_ml_kem_cst16_off580Atom 0xfffefffefffefffefffefffe1d1c0d0c#128,
      h libcrux_ml_kem_cst16_off570Atom 0xfffefffefffefffe1d1c0d0cfffefffe#128,
      h libcrux_ml_kem_cst16_off560Atom 0x1b1a0b0afffefffefffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off550Atom 0xfffefffefffefffefffefffe1b1a0b0a#128,
      h libcrux_ml_kem_cst16_off540Atom 0x19180908fffefffefffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off530Atom 0xfffefffefffefffe19180908fffefffe#128,
      h libcrux_ml_kem_cst16_off520Atom 0xfffefffe17160706fffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off510Atom 0xfffefffefffefffefffefffe17160706#128,
      h libcrux_ml_kem_cst16_off500Atom 0x15140504fffefffefffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off4f0Atom 0xfffefffefffefffefffefffe15140504#128,
      h libcrux_ml_kem_cst16_off4d0Atom 0x13120302fffefffefffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off4a0Atom 0xfffefffefffefffe11100100fffefffe#128,
      h libcrux_ml_kem_cst16_off490Atom 0xffffff03ffffff02ffffff01ffffff00#128,
      h libcrux_ml_kem_cst16_off480Atom 0xffffff07ffffff06ffffff05ffffff04#128,
      h libcrux_ml_kem_cst16_off470Atom 0xffffff0bffffff0affffff09ffffff08#128,
      h libcrux_ml_kem_cst16_off460Atom 0xffffff0fffffff0effffff0dffffff0c#128,
      h libcrux_ml_kem_cst16_off4e0Atom 0xfffefffe13120302fffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off4c0Atom 0xfffefffe11100100fffefffefffefffe#128,
      h libcrux_ml_kem_cst16_off4b0Atom 0x11100100fffefffefffefffefffefffe#128]

theorem cbd2CstSlots_eq_ntt_dec (sp : BitVec 64) :
    cbd2CstSlots sp = (cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770) := by
  rw [← cbd2CstSlotsLitDec_eq_dec sp 0x770]
  dsimp only [cbd2CstSlots, cbdCstNtt, cbd2CstSlotsLitDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [AtomSep.sepConj_assoc]

/-! ## 2. 23-Slot Scratch Uninit Bundle & `vecSlotsFrom` / `poly32Bytes` Bridges -/

@[expose] def cbdScratch23Uninit (sp : BitVec 64) (baseOff : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x000)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x010)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x020)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x030)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x040)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x050)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x060)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x070)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x080)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x090)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0a0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0b0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0c0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0d0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0e0)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x0f0)) 16 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x100)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x110)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x120)) 32 ∗
  ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x140)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x150)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (baseOff + 0x160)) 16

theorem ptsToUninit_eq_cbdScratch23 (sp : BitVec 64) (baseOff : Nat)
    (hbnd : baseOff + 0x170 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x170 = cbdScratch23Uninit sp baseOff := by
  have h := ptsToUninit_eq_uninitSlots sp baseOff 16 23 (by omega)
  change ptsToUninit (sp + BitVec.ofNat 64 baseOff) 0x170 = uninitSlots sp baseOff 16 23 at h
  rw [h]; dsimp only [uninitSlots, cbdScratch23Uninit]
  have hm := (uninit_split_off sp (baseOff + 0x120) 16 16).symm
  simp only [Nat.add_assoc, Nat.reduceAdd] at hm
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  rw [← hm]; apply Entails.antisymm <;> sep_perm

theorem vecSlots32_sp_eq_poly32 (sp : BitVec 64) (off : Nat) (f : Fin 32 → BitVec 128)
    (hbnd : off + 512 ≤ 2 ^ 64) :
    vecSlotsFrom sp .full f off 0 32 =
      ptsTo (sp + BitVec.ofNat 64 off) .full (poly32Bytes f) := by
  rw [vecSlotsFrom_eq_ptsTo sp .full f off 0 32 hbnd]
  change ptsTo (sp + BitVec.ofNat 64 off) .full (vecs128Bytes f) = _
  rw [← poly32Bytes_eq_vecs128Bytes]

theorem cbdPoly32Slots_eq_poly32Bytes (sp : BitVec 64) (baseOff : Nat)
    (vecs : Fin 32 → BitVec 128) (hbnd : baseOff + 512 ≤ 2 ^ 64 := by decide) :
    cbdPoly32Slots sp baseOff vecs =
      ptsTo (sp + BitVec.ofNat 64 baseOff) .full (poly32Bytes vecs) := by
  rw [← vecSlots32_sp_eq_poly32 sp baseOff vecs hbnd]
  dsimp only [cbdPoly32Slots, vecSlotsFrom]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMod]

private theorem vecs128BytesFrom_word128 {bs : List (BitVec 8)} (k n : Nat)
    (hk : k + n ≤ 32) (hbs : 16 * (k + n) ≤ bs.length) :
    vecs128BytesFrom (fun i : Fin 32 => word128OfBytesLE bs (16 * i.val)) k n =
      (bs.drop (16 * k)).take (16 * n) := by
  induction n generalizing k with
  | zero => simp [vecs128BytesFrom]
  | succ m ih =>
    dsimp only [vecs128BytesFrom]
    have hkm : k % 32 = k := Nat.mod_eq_of_lt (by omega)
    simp only [hkm]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), ih (k + 1) (by omega) (by omega)]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · intro idx h1 h2
      simp only [List.length_append, List.length_take, List.length_drop] at h1
      simp only [List.getElem_append, List.length_take, List.length_drop]
      split_ifs <;> simp [List.getElem_take, List.getElem_drop]
      all_goals (congr 1; omega)

theorem reaches_with_vecSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (startOff n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64) (hn : n ≤ 32)
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Fin 32 → BitVec 128,
      Reaches onExit pc (vecSlotsFrom sp .full f startOff 0 n ∗ P) post) :
    Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * n) ∗ P) post := by
  refine Reaches.materialize_uninit (sp + BitVec.ofNat 64 startOff) (16 * n) fun bs hbs => ?_
  let f : Fin 32 → BitVec 128 := fun i => word128OfBytesLE bs (16 * i.val)
  have heq : vecs128BytesFrom f 0 n = bs := by
    rw [vecs128BytesFrom_word128 0 n (by omega) (by omega)]; simp [hbs]
  rw [← heq, ← vecSlotsFrom_eq_ptsTo sp .full f startOff 0 n hbnd]
  exact h f

theorem reaches_restore_vecSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (startOff k n : Nat) (hbnd : startOff + 16 * n ≤ 2 ^ 64)
    {f : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * n) ∗ P) post) :
    Reaches onExit pc (vecSlotsFrom sp .full f startOff k n ∗ P) post := by
  rw [vecSlotsFrom_eq_ptsTo sp .full f startOff k n hbnd]
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full (sp + BitVec.ofNat 64 startOff) (vecs128BytesFrom f k n)
  rw [vecs128BytesFrom_length] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

theorem reaches_poly32_to_cbdUninit32 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    (baseOff : Nat) (hbnd : baseOff + 512 ≤ 2 ^ 64 := by decide)
    {z : Fin 32 → BitVec 128} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (cbdUninit32 sp baseOff ∗ P) post) :
    Reaches onExit pc (ptsTo (sp + BitVec.ofNat 64 baseOff) .full (poly32Bytes z) ∗ P) post := by
  rw [← vecSlots32_sp_eq_poly32 sp baseOff z hbnd]
  refine reaches_restore_vecSlots baseOff 0 32 hbnd ?_
  rw [show (16 * 32 : Nat) = 0x200 from rfl, ptsToUninit_eq_cbdUninit32 sp baseOff hbnd]
  exact h

theorem reaches_with_uninit64 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 8 ∗ P) post := by
  refine Reaches.materialize_uninit addr 8 fun bs hbs => ?_
  have heq : leBytes64 (word64OfBytesLE bs 0) = bs := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [hbs]
  rw [← heq]
  exact h (word64OfBytesLE bs 0)

theorem reaches_restore_uninit64 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ P) post) :
    Reaches onExit pc (ptsTo addr .full (leBytes64 v) ∗ P) post := by
  refine Reaches.bupd_left ?_ h
  have hu := ptsTo_uninit_of_full addr (leBytes64 v)
  rw [AtomSep.length_leBytes64] at hu
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

/-! ## 3. Arbitrary-`Dfrac` 2-Half `cbd2` Combinator & Part-A Register Summaries -/

@[expose] def cbdSPartARegs (rb0 rbS : MachineRegs) (scratchPtr nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x5 := scratchPtr, x8 := scratchPtr, x9 := nextPtr,
    simd := { rbS.simd with
      v16 := hi1, v17 := hi0, v20 := ah0, v22 := lo1, v24 := ah1, v25 := lo0 } }

@[expose] def cbdKgSPartARegs (rb0 rbS : MachineRegs) (scratchPtr nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x5 := scratchPtr, x8 := scratchPtr, x10 := nextPtr,
    simd := { rbS.simd with
      v16 := hi1, v17 := hi0, v20 := ah0, v22 := lo1, v24 := ah1, v25 := lo0 } }

@[expose] def cbdEPartARegs (rb0 rbS : MachineRegs) (scratchPtr nextPtr : BitVec 64)
    (bs64 : List (BitVec 8)) : MachineRegs :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA bs64
  { rb0 with
    x2 := scratchPtr, x8 := scratchPtr, x9 := nextPtr,
    simd := { rbS.simd with
      v16 := hi1, v17 := hi0, v20 := ah0, v22 := lo1, v24 := ah1, v25 := lo0 } }

section DqCombinator
attribute [local irreducible]
  cbdHalfSlots cbdPoly32Slots cbdUninit32 hwCbd2OutVec neonCbd2Poly16 PolyVec128

theorem cbd_two_halves_dq {onExit : ProcessOutcome → Prop}
    {code : CodeAtom} {plSub : LinkPlacement}
    {sp inPtr : BitVec 64} {dq : Dfrac} {stagingOff : Nat} {halfOff exitOff : BitVec 64}
    {bs : List (BitVec 8)} {Cst Scratch ExtraIn ExtraOut R : SepProp} {post : BitVec 64 → SepProp}
    {rb0 : MachineRegs} {mkInit mkH0 mkH1 : MachineRegs → MachineRegs}
    (hbs : bs.length = 128)
    (hZero : ∀ (R' : SepProp),
      (∀ rbH : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + halfOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkInit rbH) ∗
            cbdHalfSlots sp stagingOff (fun _ => 0#128) ∗
            cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id)
        (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
          cbdUninit32 sp stagingOff ∗ R') post)
    (hHalf0 : ∀ (rbH : MachineRegs) (R' : SepProp),
      (∀ rb0' : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + halfOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkH0 rb0') ∗
            Cst ∗ Scratch ∗ cbdHalfSlots sp stagingOff (hwCbd2OutVec (bs.take 64)) ∗
            ptsTo inPtr dq (bs.take 64) ∗ ExtraOut ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id + halfOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkInit rbH) ∗
          Cst ∗ Scratch ∗ cbdHalfSlots sp stagingOff (fun _ => 0#128) ∗
          ptsTo inPtr dq (bs.take 64) ∗ ExtraIn ∗ R') post)
    (hHalf1 : ∀ (rb0' : MachineRegs) (R' : SepProp),
      (∀ rb1' : MachineRegs,
        Reaches onExit (plSub.atomAddr code.id + exitOff)
          (CodeAtomLoaded code plSub ∗ regsOwn (mkH1 rb1') ∗
            Cst ∗ Scratch ∗ cbdHalfSlots sp (stagingOff + 0x100) (hwCbd2OutVec (bs.drop 64)) ∗
            ptsTo (inPtr + 0x40#64) dq (bs.drop 64) ∗ ExtraOut ∗ R') post) →
      Reaches onExit (plSub.atomAddr code.id + halfOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkH0 rb0') ∗
          Cst ∗ Scratch ∗ cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗
          ptsTo (inPtr + 0x40#64) dq (bs.drop 64) ∗ ExtraOut ∗ R') post)
    (hNext : ∀ rb1' : MachineRegs,
      Reaches onExit (plSub.atomAddr code.id + exitOff)
        (CodeAtomLoaded code plSub ∗ regsOwn (mkH1 rb1') ∗
          Cst ∗ Scratch ∗ cbdPoly32Slots sp stagingOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
          ptsTo inPtr dq bs ∗ ExtraOut ∗ R) post) :
    Reaches onExit (plSub.atomAddr code.id)
      (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
        Cst ∗ Scratch ∗ cbdUninit32 sp stagingOff ∗
        ptsTo inPtr dq bs ∗ ExtraIn ∗ R) post := by
  rw [ptsTo_split128_64 inPtr dq hbs]
  refine Reaches.mono_pre (by sep_perm)
    (hZero (Cst ∗ Scratch ∗ ptsTo inPtr dq (bs.take 64) ∗
      ptsTo (inPtr + 0x40#64) dq (bs.drop 64) ∗ ExtraIn ∗ R) fun rbH => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hHalf0 rbH (cbdHalfSlots sp (stagingOff + 0x100) (fun _ => 0#128) ∗
      ptsTo (inPtr + 0x40#64) dq (bs.drop 64) ∗ R) fun rb0' => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hHalf1 rb0' (cbdHalfSlots sp stagingOff (hwCbd2OutVec (bs.take 64)) ∗
      ptsTo inPtr dq (bs.take 64) ∗ R) fun rb1' => ?_)
  refine Reaches.mono_pre ?_ (hNext rb1')
  rw [← cbdHalves_eq_poly32Slots sp stagingOff, ptsTo_split128_64 inPtr dq hbs]
  sep_perm

end DqCombinator

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
