/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step

/-!
# Kyber-1024 Scalar `rej_sample` 24-Byte Chunk Stepper (`KyberSampleRej0`)

Proves the `772`-byte (`0x304`-byte) scalar rejection-sampling 24-byte chunk body shared
byte-for-byte across `neon::kyber_encapsulate` (`+0x2600..+0x2904`, `+0x33a0..+0x36a4`) and
`neon::kyber_decapsulate` (`+0x5f70..+0x6274`) on `subAtom 1000`, plus reusable `RejStageAt`
combinators for the `dec +0x6d10..+0x7014` variant on `subAtom 1001` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0

open Arm64 (leBytes16)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac MachineRegs Reaches Entails
  regsOwn ptsTo
  ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D1W32 rej12D2W32
  rej12D1W32_truncate16 rej12D2W32_truncate16
  rej12D1W32_ult_3329 rej12D1W32_ule_3328
  rej12D2W32_ult_3329 rej12D2W32_ule_3328
  parseRej12Triple
  parseRej12Chunk24 parseRej12Chunk24_length_le_16
  packHalfwordsLE packHalfwordsLE_append packHalfwordsLE_length
  rejWriteCandidates rejWriteCandidates_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom subAtom
)

/-! ## 1. Relocation-Free `772`-Byte Sub-Atoms (`subAtom 1000`, `subAtom 1001`) -/

/-- Shared `772`-byte (`0x304`-B) scalar `rej_sample` 24-byte-chunk loop (`enc1`, `enc2`, `dec1`). -/
@[expose] def rejInnerSegAtom : CodeAtom :=
  subAtom 1000 (slice_atom_bytes% kyberEncapsNeonAtom 0x2600 0x304)

theorem rejInnerSegAtom_len : rejInnerSegAtom.bytes.length = 0x304 := by decide +kernel
theorem rejInnerSegAtom_norel : rejInnerSegAtom.relocs = [] := rfl
theorem rejInnerSegAtom_align : Nat.max rejInnerSegAtom.align 4 % 4 = 0 := rfl

theorem rejInnerSegAtom_eq_enc1 :
    rejInnerSegAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x2600).take 0x304 := by
  decide +kernel

theorem rejInnerSegAtom_eq_enc2 :
    rejInnerSegAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x33a0).take 0x304 := by
  decide +kernel

theorem rejInnerSegAtom_eq_dec1 :
    rejInnerSegAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x5f70).take 0x304 := by
  decide +kernel

/-- `772`-byte (`0x304`-B) scalar `rej_sample` loop variant at `dec +0x6d10..+0x7014`. -/
@[expose] def rejInnerDec2SegAtom : CodeAtom :=
  subAtom 1001 (slice_atom_bytes% kyberDecapsNeonAtom 0x6d10 0x304)

theorem rejInnerDec2SegAtom_len : rejInnerDec2SegAtom.bytes.length = 0x304 := by decide +kernel
theorem rejInnerDec2SegAtom_norel : rejInnerDec2SegAtom.relocs = [] := rfl
theorem rejInnerDec2SegAtom_align : Nat.max rejInnerDec2SegAtom.align 4 % 4 = 0 := rfl

theorem rejInnerDec2SegAtom_eq_dec2 :
    rejInnerDec2SegAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x6d10).take 0x304 := by
  decide +kernel

/-! ## 2. Window, Bitfield, & `RejStageAt` Combinators -/

private theorem rejWriteCandidates_ge_len (l : List (BitVec 16)) :
    ∀ (k : Nat), l.length ≤ k → ∀ (ys : List Nat), rejWriteCandidates l k ys = l := by
  intro k hk ys
  induction ys generalizing k with
  | nil => rfl
  | cons _ ys' ih =>
    simp only [rejWriteCandidates, List.set_eq_of_length_le hk]; exact ih (k + 1) (by omega)

private theorem list_set_append_mid (acc : List (BitVec 16)) (r : BitVec 16)
    (rs : List (BitVec 16)) (v : BitVec 16) :
    (acc ++ r :: rs).set acc.length v = (acc ++ [v]) ++ rs := by
  induction acc with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem rejWriteCandidates_append_left (doneWs remWs : List (BitVec 16)) (cs : List Nat) :
    rejWriteCandidates (doneWs ++ remWs) doneWs.length cs =
      doneWs ++ rejWriteCandidates remWs 0 cs := by
  have aux : ∀ (acc rem : List (BitVec 16)) (xs : List Nat),
      rejWriteCandidates (acc ++ rem) acc.length xs = acc ++ rejWriteCandidates rem 0 xs := by
    intro acc rem xs
    induction xs generalizing acc rem with
    | nil => rfl
    | cons x xs' ih =>
      cases rem with
      | nil =>
        simp only [List.append_nil]
        rw [rejWriteCandidates_ge_len acc acc.length (Nat.le_refl _) (x :: xs'),
            rejWriteCandidates_ge_len [] 0 (Nat.le_refl _) (x :: xs'), List.append_nil]
      | cons r rs =>
        have h1 : rejWriteCandidates (acc ++ r :: rs) acc.length (x :: xs') =
            (acc ++ [BitVec.ofNat 16 x]) ++ rejWriteCandidates rs 0 xs' := by
          simp only [rejWriteCandidates, list_set_append_mid]
          have hlen : acc.length + 1 = (acc ++ [BitVec.ofNat 16 x]).length := by simp
          rw [hlen, ih (acc ++ [BitVec.ofNat 16 x]) rs]
        have h2 : rejWriteCandidates (r :: rs) 0 (x :: xs') =
            [BitVec.ofNat 16 x] ++ rejWriteCandidates rs 0 xs' := by
          simpa [rejWriteCandidates] using ih [BitVec.ofNat 16 x] rs
        rw [h1, h2, List.append_assoc]
  exact aux doneWs remWs cs

theorem rejWriteCandidates_cons_zero (w : BitVec 16) (ws : List (BitVec 16))
    (c : Nat) (cs : List Nat) :
    rejWriteCandidates (w :: ws) 0 (c :: cs) =
      BitVec.ofNat 16 c :: rejWriteCandidates ws 0 cs := by
  simpa [rejWriteCandidates] using rejWriteCandidates_append_left [BitVec.ofNat 16 c] ws cs

private theorem list_set_append_left_of_lt (wL sfx : List (BitVec 16))
    (k : Nat) (v : BitVec 16) (hk : k < wL.length) :
    (wL ++ sfx).set k v = wL.set k v ++ sfx := by
  induction wL generalizing k with
  | nil => simp at hk
  | cons _ _ ihu =>
    cases k with
    | zero => rfl
    | succ k' => simp only [List.length_cons] at hk; simp [ihu k' (by omega)]

theorem rejWriteCandidates_window (hws : List (BitVec 16)) (pos win : Nat) (cs : List Nat)
    (hpos : pos + win ≤ hws.length) (hcs : cs.length ≤ win) :
    rejWriteCandidates hws pos cs =
      hws.take pos ++ rejWriteCandidates ((hws.drop pos).take win) 0 cs ++ hws.drop (pos + win) := by
  have hsplit : hws = hws.take pos ++ ((hws.drop pos).take win ++ hws.drop (pos + win)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htp : (hws.take pos).length = pos := by rw [List.length_take]; omega
  have h1 := rejWriteCandidates_append_left (hws.take pos)
    ((hws.drop pos).take win ++ hws.drop (pos + win)) cs
  rw [← hsplit, htp] at h1
  rw [h1, List.append_assoc]; congr 1
  have hwin_len : ((hws.drop pos).take win).length = win := by
    rw [List.length_take, List.length_drop]; omega
  have aux : ∀ (wL sfx : List (BitVec 16)) (k : Nat) (xs : List Nat),
      k + xs.length ≤ wL.length →
      rejWriteCandidates (wL ++ sfx) k xs = rejWriteCandidates wL k xs ++ sfx := by
    intro wL sfx k xs hfit
    induction xs generalizing wL k with
    | nil => rfl
    | cons x xs' ih =>
      simp only [List.length_cons] at hfit
      rw [rejWriteCandidates, list_set_append_left_of_lt wL sfx k _ (by omega)]
      exact ih (wL.set k (BitVec.ofNat 16 x)) (k + 1) (by rw [List.length_set]; omega)
  exact aux ((hws.drop pos).take win) (hws.drop (pos + win)) 0 cs (by omega)

theorem bfi_8_4_bytes_eq (b0 b1 : BitVec 8) :
    (((b0.zeroExtend 32) &&& 0xfffff0ff#32) ||| (((b1.zeroExtend 32) &&& 0xf#32) <<< 8)) =
      rej12D1W32 b0 b1 := by
  ext i hi
  simp only [rej12D1W32, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  change (b0.getLsbD i && (0xfffff0ff#32)[i] || (!decide (i < 8) && (b1.getLsbD (i - 8) && (0xf#32)[i - 8]))) =
    (b0.getLsbD i || (!decide (i < 8) && (b1.getLsbD (i - 8) && (0xf#32)[i - 8])))
  rcases (by omega : i < 8 ∨ 8 ≤ i) with hlt8 | hge8
  · have h1 : (0xfffff0ff#32)[i] = true := by revert i; decide
    simp [hlt8, h1]
  · simp [BitVec.getLsbD_of_ge b0 i hge8]

theorem evalBitfield_bfi84_w32 (b0 b1 : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32 =
      rej12D1W32 b0 b1 := by
  have heq : (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32 =
      (((b0.zeroExtend 32) &&& 0xfffff0ff#32) ||| (((b1.zeroExtend 32) &&& 0xf#32) <<< 8)) := by
    ext i _; dsimp only [Arm64.evalBitfield]; simp
  rw [heq, bfi_8_4_bytes_eq]

theorem evalBitfield_bfi84_u16 (b0 b1 : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 16 =
      BitVec.ofNat 16 (rej12D1 b0 b1) := by
  have h16 : (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 16 =
      ((Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32).truncate 16 := by
    ext i _; simp [BitVec.truncate]
  rw [h16, evalBitfield_bfi84_w32, rej12D1W32_truncate16]

theorem d1_lt_of_ule (b0 b1 : BitVec 8)
    (h : (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32 ≤ 3328#32) :
    rej12D1 b0 b1 < mlkemQ := by rw [evalBitfield_bfi84_w32] at h; exact (rej12D1W32_ule_3328 b0 b1).mp h
theorem d1_not_lt_of_not_ule (b0 b1 : BitVec 8)
    (h : ¬ ((Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32 ≤ 3328#32)) :
    ¬ (rej12D1 b0 b1 < mlkemQ) :=
  fun hlt => h (by rw [evalBitfield_bfi84_w32]; exact (rej12D1W32_ule_3328 b0 b1).mpr hlt)
theorem d1_not_lt_of_hi (b0 b1 : BitVec 8)
    (h : 3328#32 < (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by
  rw [evalBitfield_bfi84_w32] at h; intro hlt
  have hle := (rej12D1W32_ule_3328 b0 b1).mpr hlt; rw [BitVec.lt_def] at h; rw [BitVec.le_def] at hle; omega
theorem d1_lt_of_not_hi (b0 b1 : BitVec 8)
    (h : ¬ (3328#32 < (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32)) :
    rej12D1 b0 b1 < mlkemQ := by
  rw [evalBitfield_bfi84_w32] at h; apply (rej12D1W32_ule_3328 b0 b1).mp
  rw [BitVec.lt_def] at h; rw [BitVec.le_def]; omega
theorem d1_not_lt_of_uge3329 (b0 b1 : BitVec 8)
    (h : 3329#32 ≤ (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by
  rw [evalBitfield_bfi84_w32] at h; intro hlt
  have hu := (rej12D1W32_ult_3329 b0 b1).mpr hlt; rw [BitVec.le_def] at h; rw [BitVec.lt_def] at hu; omega
theorem d1_lt_of_not_uge3329 (b0 b1 : BitVec 8)
    (h : ¬ (3329#32 ≤ (Arm64.evalBitfield .W32 .BFM (b0.zeroExtend 64) (b1.zeroExtend 64) 24 3).truncate 32)) :
    rej12D1 b0 b1 < mlkemQ := by
  rw [evalBitfield_bfi84_w32] at h; apply (rej12D1W32_ult_3329 b0 b1).mp
  rw [BitVec.le_def] at h; rw [BitVec.lt_def]; omega

theorem d2_lt_of_ule (b1 b2 : BitVec 8) (h : rej12D2W32 b1 b2 ≤ 3328#32) :
    rej12D2 b1 b2 < mlkemQ := (rej12D2W32_ule_3328 b1 b2).mp h
theorem d2_not_lt_of_not_ule (b1 b2 : BitVec 8) (h : ¬ (rej12D2W32 b1 b2 ≤ 3328#32)) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := fun hlt => h ((rej12D2W32_ule_3328 b1 b2).mpr hlt)
theorem d2_not_lt_of_hi (b1 b2 : BitVec 8) (h : 3328#32 < rej12D2W32 b1 b2) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  intro hlt; have hle := (rej12D2W32_ule_3328 b1 b2).mpr hlt
  rw [BitVec.lt_def] at h; rw [BitVec.le_def] at hle; omega
theorem d2_lt_of_not_hi (b1 b2 : BitVec 8) (h : ¬ (3328#32 < rej12D2W32 b1 b2)) :
    rej12D2 b1 b2 < mlkemQ := by
  apply (rej12D2W32_ule_3328 b1 b2).mp; rw [BitVec.lt_def] at h; rw [BitVec.le_def]; omega
theorem d2_lt_of_ult3329 (b1 b2 : BitVec 8) (h : rej12D2W32 b1 b2 < 3329#32) :
    rej12D2 b1 b2 < mlkemQ := (rej12D2W32_ult_3329 b1 b2).mp h
theorem d2_not_lt_of_not_ult3329 (b1 b2 : BitVec 8) (h : ¬ (rej12D2W32 b1 b2 < 3329#32)) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := fun hlt => h ((rej12D2W32_ult_3329 b1 b2).mpr hlt)
theorem d2_not_lt_of_uge3329 (b1 b2 : BitVec 8) (h : 3329#32 ≤ rej12D2W32 b1 b2) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  intro hlt; have hu := (rej12D2W32_ult_3329 b1 b2).mpr hlt
  rw [BitVec.le_def] at h; rw [BitVec.lt_def] at hu; omega
theorem d2_lt_of_not_uge3329 (b1 b2 : BitVec 8) (h : ¬ (3329#32 ≤ rej12D2W32 b1 b2)) :
    rej12D2 b1 b2 < mlkemQ := by
  apply (rej12D2W32_ult_3329 b1 b2).mp; rw [BitVec.le_def] at h; rw [BitVec.lt_def]; omega

theorem bv64_ofNat_shl1_add2 (outBase : BitVec 64) (k : Nat) :
    (outBase + (BitVec.ofNat 64 k <<< 1)) + 2#64 = outBase + (BitVec.ofNat 64 (k + 1) <<< 1) := by
  have hk : (BitVec.ofNat 64 k <<< 1) + 2#64 = BitVec.ofNat 64 (k + 1) <<< 1 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, hk]

theorem bv64_ofNat_add1 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
  (BitVec.ofNat_add (n := 64) k 1).symm

theorem outBase_cur_bnd {outBase : BitVec 64} {k : Nat} {remWs : List (BitVec 16)}
    (hrem : 1 ≤ remWs.length) (hk : k + remWs.length ≤ 16) (hbase : outBase.toNat + 32 ≤ 2 ^ 64) :
    (outBase + (BitVec.ofNat 64 k <<< 1)).toNat + 2 * remWs.length ≤ 2 ^ 64 := by
  have hk15 : k ≤ 15 := by omega
  have hsh : BitVec.ofNat 64 k <<< 1 = BitVec.ofNat 64 (2 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2k : (BitVec.ofNat 64 (2 * k)).toNat = 2 * k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsh, BitVec.toNat_add, h2k, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Registers preserved across every inner `rej_sample` 24-byte chunk (`x0, x15..x18, pstate` scratch). -/
@[expose] def RejInnerKeep (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧
  rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
  rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr ∧ rb'.simd = rb.simd

theorem rejInnerKeep_trans {a b c : MachineRegs} (h1 : RejInnerKeep a b) (h2 : RejInnerKeep b c) :
    RejInnerKeep a c := by
  rcases h1 with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, esp, efpsr, esimd⟩
  rcases h2 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, fsp, ffpsr, fsimd⟩
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6,
    f7.trans e7, f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12,
    f13.trans e13, f14.trans e14, f19.trans e19, f20.trans e20, f21.trans e21, f22.trans e22,
    f23.trans e23, f24.trans e24, f25.trans e25, f26.trans e26, f27.trans e27, f28.trans e28,
    f29.trans e29, f30.trans e30, fsp.trans esp, ffpsr.trans efpsr, fsimd.trans esimd⟩

macro "prove_rej_keep" : tactic => `(tactic|
  (unfold RejInnerKeep;
   refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl))

theorem ptsTo_packHalfwords_cons {addr : BitVec 64} {w : BitVec 16} {ws : List (BitVec 16)}
    (hbnd : addr.toNat + 2 * (ws.length + 1) ≤ 2 ^ 64) :
    ptsTo addr .full (packHalfwordsLE (w :: ws)) =
      (ptsTo addr .full (leBytes16 w) ∗ ptsTo (addr + 2#64) .full (packHalfwordsLE ws)) := by
  change ptsTo addr .full (leBytes16 w ++ packHalfwordsLE ws) = _
  have hl : (leBytes16 w).length = 2 := rfl
  rw [ptsTo_append (by rw [hl, packHalfwordsLE_length]; omega), hl]

theorem ptsTo_merge_cand {outBase : BitVec 64} {k : Nat} {w : BitVec 16}
    {ws : List (BitVec 16)} {c : Nat} {cs : List Nat}
    (hbnd : (outBase + (BitVec.ofNat 64 k <<< 1)).toNat + 2 * (ws.length + 1) ≤ 2 ^ 64) :
    (ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (leBytes16 (BitVec.ofNat 16 c)) ∗
     ptsTo (outBase + (BitVec.ofNat 64 (k + 1) <<< 1)) .full
       (packHalfwordsLE (rejWriteCandidates ws 0 cs))) =
    ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full
      (packHalfwordsLE (rejWriteCandidates (w :: ws) 0 (c :: cs))) := by
  rw [rejWriteCandidates_cons_zero, ← bv64_ofNat_shl1_add2]
  exact (ptsTo_packHalfwords_cons (w := BitVec.ofNat 16 c) (ws := rejWriteCandidates ws 0 cs)
    (by rw [rejWriteCandidates_length]; exact hbnd)).symm

theorem bind_regs_code {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

/-- Stage contract inside `rej_sample` from `pl.atomAddr atom.id + pcOff` to `pl.atomAddr atom.id`. -/
@[expose] def RejStageAt (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (bufPtr outBase : BitVec 64) (dq : Dfrac) (chunkBytes : List (BitVec 8))
    (remNeed : Nat) (pcOff : BitVec 64) (remCands : List Nat)
    (extraPre : MachineRegs → Prop) : Prop :=
  ∀ {k : Nat} {remWs : List (BitVec 16)},
    remNeed ≤ remWs.length → k + remWs.length ≤ 16 → outBase.toNat + 32 ≤ 2 ^ 64 →
    ∀ {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      rb.x13 = bufPtr + 11#64 → rb.x15 = outBase → rb.x16 = BitVec.ofNat 64 k →
      extraPre rb →
      (∀ rb' : MachineRegs, RejInnerKeep rb rb' → rb'.x15 = outBase →
        rb'.x16 = BitVec.ofNat 64 (k + remCands.length) →
        Reaches onExit (pl.atomAddr atom.id)
          (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq chunkBytes ∗
            ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full
              (packHalfwordsLE (rejWriteCandidates remWs 0 remCands)) ∗ R) post) →
      Reaches onExit (pl.atomAddr atom.id + pcOff)
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq chunkBytes ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post

/-- Continuation combinator right after `strh; add x16, x16, #1` lands at `offNext`. -/
theorem rejStage_after_strh {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} {chunkBytes : List (BitVec 8)}
    {remNext : Nat} {offNext : BitVec 64} {c : Nat} {tailCands : List Nat}
    {extraNext : MachineRegs → Prop}
    (hnext : RejStageAt onExit atom pl bufPtr outBase dq chunkBytes remNext offNext tailCands extraNext)
    {k : Nat} {w : BitVec 16} {ws : List (BitVec 16)} {rawVal16 : BitVec 16}
    (hrem' : remNext ≤ ws.length) (hk : k + (ws.length + 1) ≤ 16) (hbase : outBase.toNat + 32 ≤ 2 ^ 64)
    {rb0 rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hkM : RejInnerKeep rb0 rbM)
    (hx13M : rbM.x13 = bufPtr + 11#64) (hx15M : rbM.x15 = outBase)
    (hx16M : rbM.x16 = BitVec.ofNat 64 k + 1#64)
    (hextraM : extraNext rbM)
    (htr : rawVal16 = BitVec.ofNat 16 c)
    (hcont : ∀ rb' : MachineRegs, RejInnerKeep rb0 rb' → rb'.x15 = outBase →
      rb'.x16 = BitVec.ofNat 64 (k + (c :: tailCands).length) →
      Reaches onExit (pl.atomAddr atom.id)
        (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq chunkBytes ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full
            (packHalfwordsLE (rejWriteCandidates (w :: ws) 0 (c :: tailCands))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + offNext)
      (CodeAtomLoaded atom pl ∗ regsOwn rbM ∗ ptsTo bufPtr dq chunkBytes ∗
        ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (leBytes16 rawVal16) ∗
        ptsTo ((outBase + (BitVec.ofNat 64 k <<< 1)) + 2#64) .full (packHalfwordsLE ws) ∗ R) post := by
  have hbnd : (outBase + (BitVec.ofNat 64 k <<< 1)).toNat + 2 * (ws.length + 1) ≤ 2 ^ 64 :=
    outBase_cur_bnd (remWs := w :: ws) (by simp) (by simpa using hk) hbase
  have hstep := hnext hrem' (by omega) hbase
    (R := ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (leBytes16 (BitVec.ofNat 16 c)) ∗ R)
    hx13M hx15M (hx16M.trans (bv64_ofNat_add1 k)) hextraM
    (fun rb' hkeep hx15' hx16' => by
      refine Carbon.Reaches.mono_pre ?_ (hcont rb' (rejInnerKeep_trans hkM hkeep) hx15'
        (by rw [hx16']; apply congrArg (BitVec.ofNat 64); simp only [List.length_cons]; omega))
      have hm := ptsTo_merge_cand (w := w) (c := c) (cs := tailCands) hbnd
      rw [← hm]; sep_perm)
  refine Carbon.Reaches.mono_pre ?_ hstep
  rw [htr, bv64_ofNat_shl1_add2]; sep_perm

/-- Continuation combinator when a candidate is rejected (`¬ (c < mlkemQ)`) and jumps/falls to `offNext`. -/
theorem rejStage_miss {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {bufPtr outBase : BitVec 64} {dq : Dfrac} {chunkBytes : List (BitVec 8)}
    {remNext : Nat} {offNext : BitVec 64} {tailCands : List Nat}
    {extraNext : MachineRegs → Prop}
    (hnext : RejStageAt onExit atom pl bufPtr outBase dq chunkBytes remNext offNext tailCands extraNext)
    {k : Nat} {remWs : List (BitVec 16)}
    (hrem' : remNext ≤ remWs.length) (hk : k + remWs.length ≤ 16) (hbase : outBase.toNat + 32 ≤ 2 ^ 64)
    {rb0 rbC : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hkC : RejInnerKeep rb0 rbC)
    (hx13C : rbC.x13 = bufPtr + 11#64) (hx15C : rbC.x15 = outBase)
    (hx16C : rbC.x16 = BitVec.ofNat 64 k)
    (hextraC : extraNext rbC)
    (hcont : ∀ rb' : MachineRegs, RejInnerKeep rb0 rb' → rb'.x15 = outBase →
      rb'.x16 = BitVec.ofNat 64 (k + tailCands.length) →
      Reaches onExit (pl.atomAddr atom.id)
        (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq chunkBytes ∗
          ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full
            (packHalfwordsLE (rejWriteCandidates remWs 0 tailCands)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + offNext)
      (CodeAtomLoaded atom pl ∗ regsOwn rbC ∗ ptsTo bufPtr dq chunkBytes ∗
        ptsTo (outBase + (BitVec.ofNat 64 k <<< 1)) .full (packHalfwordsLE remWs) ∗ R) post :=
  hnext hrem' hk hbase hx13C hx15C hx16C hextraC
    (fun rb' hkeep hx15' hx16' => hcont rb' (rejInnerKeep_trans hkC hkeep) hx15' hx16')

/-! ## 3. Shared `24`-Byte Chunk & `272`-Halfword Window Wrapper -/

theorem parseRej12Chunk24_list_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] = (parseRej12Triple b0 b1 b2 ++ (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ parseRej12Triple b21 b22 b23))))))) := by
  unfold parseRej12Chunk24
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.append_assoc]

theorem shl1_eq_two_mul {pos : Nat} (hpos : pos < 256) :
    (BitVec.ofNat 64 pos <<< 1) = BitVec.ofNat 64 (2 * pos) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem slot_outBase_bnd {slotPtr : BitVec 64} {pos : Nat}
    (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64) (hpos : pos < 256) :
    (slotPtr + (BitVec.ofNat 64 pos <<< 1)).toNat + 32 ≤ 2 ^ 64 := by
  rw [shl1_eq_two_mul hpos, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem ptsTo_slot_window_split {slotPtr : BitVec 64} {hws : List (BitVec 16)} {pos : Nat}
    (hlen : hws.length = 272) (hpos : pos < 256) (_hslot : slotPtr.toNat + 544 ≤ 2 ^ 64) :
    ptsTo slotPtr .full (packHalfwordsLE hws) =
      (ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full
         (packHalfwordsLE ((hws.drop pos).take 16)) ∗
       (ptsTo slotPtr .full (packHalfwordsLE (hws.take pos)) ∗
        ptsTo (slotPtr + BitVec.ofNat 64 (2 * (pos + 16))) .full
          (packHalfwordsLE (hws.drop (pos + 16))))) := by
  have hsplit : hws = hws.take pos ++ ((hws.drop pos).take 16 ++ hws.drop (pos + 16)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (packHalfwordsLE (hws.take pos)).length = 2 * pos := by
    rw [packHalfwordsLE_length, List.length_take]; omega
  have hl2 : (packHalfwordsLE ((hws.drop pos).take 16)).length = 32 := by
    rw [packHalfwordsLE_length, List.length_take, List.length_drop]; omega
  have hl3 : (packHalfwordsLE (hws.drop (pos + 16))).length = 2 * (272 - (pos + 16)) := by
    rw [packHalfwordsLE_length, List.length_drop]; omega
  conv_lhs => rw [hsplit]
  rw [packHalfwordsLE_append, packHalfwordsLE_append,
      ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
      ptsTo_append (by rw [hl2, hl3]; omega)]
  have had2 : (slotPtr + BitVec.ofNat 64 (2 * pos)) + BitVec.ofNat 64 32 =
      slotPtr + BitVec.ofNat 64 (2 * (pos + 16)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * pos + 32 = 2 * (pos + 16) by omega]
  rw [hl1, hl2, had2, ← shl1_eq_two_mul hpos]
  sep_perm

theorem ptsTo_slot_window_merge {slotPtr : BitVec 64} {hws : List (BitVec 16)} {pos : Nat}
    {cs : List Nat} (hlen : hws.length = 272) (hpos : pos < 256) (hcs : cs.length ≤ 16)
    (_hslot : slotPtr.toNat + 544 ≤ 2 ^ 64) :
    (ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full
       (packHalfwordsLE (rejWriteCandidates ((hws.drop pos).take 16) 0 cs)) ∗
     (ptsTo slotPtr .full (packHalfwordsLE (hws.take pos)) ∗
      ptsTo (slotPtr + BitVec.ofNat 64 (2 * (pos + 16))) .full
        (packHalfwordsLE (hws.drop (pos + 16))))) =
    ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws pos cs)) := by
  have hl1 : (packHalfwordsLE (hws.take pos)).length = 2 * pos := by
    rw [packHalfwordsLE_length, List.length_take]; omega
  have hl2 : (packHalfwordsLE (rejWriteCandidates ((hws.drop pos).take 16) 0 cs)).length = 32 := by
    rw [packHalfwordsLE_length, rejWriteCandidates_length, List.length_take, List.length_drop]; omega
  have hl3 : (packHalfwordsLE (hws.drop (pos + 16))).length = 2 * (272 - (pos + 16)) := by
    rw [packHalfwordsLE_length, List.length_drop]; omega
  rw [rejWriteCandidates_window hws pos 16 cs (by omega) hcs,
      List.append_assoc, packHalfwordsLE_append, packHalfwordsLE_append,
      ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
      ptsTo_append (by rw [hl2, hl3]; omega)]
  have had2 : (slotPtr + BitVec.ofNat 64 (2 * pos)) + BitVec.ofNat 64 32 =
      slotPtr + BitVec.ofNat 64 (2 * (pos + 16)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 2 * pos + 32 = 2 * (pos + 16) by omega]
  rw [hl1, hl2, had2, ← shl1_eq_two_mul hpos]
  sep_perm

/-- Lift a triple-0 stepper on a 16-halfword window to the full `272`-halfword `hws` slot. -/
theorem rejChunk24_of_t0 {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {chunk24 : List (BitVec 8)}
    {pos : Nat} {hws : List (BitVec 16)}
    (hc24 : chunk24.length = 24) (hhws : hws.length = 272) (hpos : pos < 256)
    (hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    (ht0 : ∀ {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8} {win16 : List (BitVec 16)},
      win16.length = 16 →
      ∀ {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.x11 = BitVec.ofNat 64 pos → rb.x12 = slotPtr → rb.x13 = bufPtr + 11#64 →
        (∀ rb' : MachineRegs, RejInnerKeep rb rb' →
          rb'.x16 = BitVec.ofNat 64 ((parseRej12Triple b0 b1 b2 ++ (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ parseRej12Triple b21 b22 b23)))))))).length →
          Reaches onExit (pl.atomAddr atom.id)
            (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
              ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full
                (packHalfwordsLE (rejWriteCandidates win16 0 (parseRej12Triple b0 b1 b2 ++ (parseRej12Triple b3 b4 b5 ++ (parseRej12Triple b6 b7 b8 ++ (parseRej12Triple b9 b10 b11 ++ (parseRej12Triple b12 b13 b14 ++ (parseRej12Triple b15 b16 b17 ++ (parseRej12Triple b18 b19 b20 ++ parseRej12Triple b21 b22 b23))))))))) ∗ R) post) →
        Reaches onExit (pl.atomAddr atom.id + 0x18#64)
          (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
            ptsTo (slotPtr + (BitVec.ofNat 64 pos <<< 1)) .full (packHalfwordsLE win16) ∗ R) post)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 pos) (hx12 : rb.x12 = slotPtr) (hx13 : rb.x13 = bufPtr + 11#64)
    (hcont : ∀ rb' : MachineRegs, RejInnerKeep rb rb' →
      rb'.x16 = BitVec.ofNat 64 (parseRej12Chunk24 chunk24).length →
      Reaches onExit (pl.atomAddr atom.id)
        (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq chunk24 ∗
          ptsTo slotPtr .full
            (packHalfwordsLE (rejWriteCandidates hws pos (parseRej12Chunk24 chunk24))) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x18#64)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq chunk24 ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rcases chunk24 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hc24; done)
  clear hc24
  have hc_eq := parseRej12Chunk24_list_eq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
  have hwin_len : ((hws.drop pos).take 16).length = 16 := by
    rw [List.length_take, List.length_drop]; omega
  rw [ptsTo_slot_window_split hhws hpos hslot]
  have hstep := ht0 (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5)
    (b6 := b6) (b7 := b7) (b8 := b8) (b9 := b9) (b10 := b10) (b11 := b11)
    (b12 := b12) (b13 := b13) (b14 := b14) (b15 := b15) (b16 := b16) (b17 := b17)
    (b18 := b18) (b19 := b19) (b20 := b20) (b21 := b21) (b22 := b22) (b23 := b23)
    hwin_len
    (R := (ptsTo slotPtr .full (packHalfwordsLE (hws.take pos)) ∗
           ptsTo (slotPtr + BitVec.ofNat 64 (2 * (pos + 16))) .full
             (packHalfwordsLE (hws.drop (pos + 16)))) ∗ R)
    hx11 hx12 hx13
    (fun rb' hkeep hx16' => by
      rw [← hc_eq] at hx16' ⊢
      have hm := ptsTo_slot_window_merge hhws hpos
        (parseRej12Chunk24_length_le_16 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) hslot
      refine Carbon.Reaches.mono_pre ?_ (hcont rb' hkeep hx16')
      rw [← hm]; sep_perm)
  exact Carbon.Reaches.mono_pre (by sep_perm) hstep

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
