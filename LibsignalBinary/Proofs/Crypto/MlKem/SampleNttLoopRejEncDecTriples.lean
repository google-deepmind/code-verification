/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms

/-!
# `SampleNTT` `rej_uniform` Sub-Atom & Triples `0..4` (`SampleNttLoopRejEncDecTriples`)

Sub-atom definitions, symbolic-offset `strh` helpers, and triples `0..4` of the `772`-byte
`rej_uniform` loop for Incremental ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples

open Arm64 (PState Reg leBytes16 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D1W32 rej12D2W32
  rej12D1W32_truncate16 rej12D2W32_truncate16
  rej12D1W32_ult_3329 rej12D1W32_ule_3328
  rej12D2W32_ult_3329 rej12D2W32_ule_3328
  parseRej12Triple
  packHalfwordsLE packHalfwordsLE_length
  rejWriteCandidates
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (writeSlice_packHalfwordsLE)

/-! ## 1. Sub-Atom & Bitwise/Memory Helpers -/

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

abbrev decapsulateNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom

/-- Relocation-free `772`-byte (`193`-instruction) `rej_uniform` slice shared across `encapsulate1` and `decapsulate_compressed_key`. -/
@[expose] def rejEncDecBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x21fc 0x304

/-- Relocation-free `772`-byte `rej_uniform` sub-atom (`idx = 101`). -/
@[expose] def rejEncDecSubAtom : CodeAtom := subAtom 101 rejEncDecBytes

theorem rejEncDecSubAtom_bytes_len : rejEncDecSubAtom.bytes.length = 772 := rfl
private theorem e1_len : encapsulate1SerializedAtom.bytes.length = 31732 := rfl
set_option maxRecDepth 500000 in
private theorem dec_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

theorem codeAtomLoaded_rejE1_init (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) rfl (by decide) (by decide) (by decide)
    (by rw [e1_len]; omega) (by decide)

theorem codeAtomLoaded_rejE1_extra (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2eb4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) rfl (by decide) (by decide) (by decide)
    (by rw [e1_len]; omega) (by decide)

theorem codeAtomLoaded_rejDec_init (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) rfl (by decide) (by decide) (by decide)
    (by rw [dec_len]; omega) (by decide)

theorem codeAtomLoaded_rejDec_extra (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6ce4#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x304) rfl (by decide) (by decide) (by decide)
    (by rw [dec_len]; omega) (by decide)

/-- Register state inside `rejEncDecSubAtom`, preserving `x2..x11`, `x19..x30`, `sp`, `fpsr`, `simd`. -/
@[expose] def rejEncDecRegs (rb0 : MachineRegs) (x12 x13 x14 x15 x16 x17 x0 x1 x18 : BitVec 64)
    (pst : PState) : MachineRegs :=
  { rb0 with
    x0 := x0, x1 := x1, x12 := x12, x13 := x13, x14 := x14,
    x15 := x15, x16 := x16, x17 := x17, x18 := x18, pstate := pst }

theorem close_rej_step_ed {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {pl : LinkPlacement} {rb rb0 : MachineRegs} {dq : Dfrac} {chunkPtr slotPtr : BitVec 64}
    {chunkBs : List (BitVec 8)} {hws1 hws2 : List (BitVec 16)}
    {a1 a2 a3 a4 a5 a6 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hhws : hws1 = hws2)
    (hrb : rb = rejEncDecRegs rb0 a1 a2 a3 a4 a5 a6 rb.x0 rb.x1 rb.x18 rb.pstate)
    (hfin : Reaches onExit pc'
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 a1 a2 a3 a4 a5 a6 rb.x0 rb.x1 rb.x18 rb.pstate) ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws2) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws1) ∗ R) post := by
  subst hpc hhws; rw [hrb]; exact hfin

theorem close_rej_pstate_ed {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {rb rb0 : MachineRegs} {dq : Dfrac} {chunkPtr slotPtr : BitVec 64}
    {chunkBs : List (BitVec 8)} {hws : List (BitVec 16)}
    {a1 a2 a3 a4 a5 a6 t0 t1 t2 : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb : rb = rejEncDecRegs rb0 a1 a2 a3 a4 a5 a6 t0 t1 t2 rb.pstate)
    (hfin : Reaches onExit pc
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 a1 a2 a3 a4 a5 a6 t0 t1 t2 rb.pstate) ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  rw [hrb]; exact hfin

theorem orr_11_eq_add_11 {x : BitVec 64} (halign : x.toNat % 16 = 0) :
    x ||| 11#64 = x + 11#64 := by
  have h1 : x &&& 11#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk4 : k < 4
    · rw [BitVec.getLsbD_and]
      have hxk : x.getLsbD k = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
      simp [hxk]
    · have hm : (11#64).getLsbD k = false := by revert k hk hk4; decide
      simp [hm]
  exact (BitVec.add_eq_or_of_and_eq_zero x 11#64 h1).symm

theorem rawD1W32_eq (b0 b1 : BitVec 8) :
    BitVec.truncate 32
    (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8) = rej12D1W32 b0 b1 := by
  unfold rej12D1W32; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases k with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ |
    _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | k32 <;> first | omega | simp

theorem rawD2W32_eq (b1 b2 : BitVec 8) :
    BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) = rej12D2W32 b1 b2 := by
  unfold rej12D2W32; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases k with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ |
    _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | k32 <;> first | omega | simp

theorem trunc32_3329 : BitVec.truncate 32 3329#64 = 3329#32 := rfl
theorem trunc32_3328 : BitVec.truncate 32 3328#64 = 3328#32 := rfl

private theorem slot_addr_add_lsl1 (slotPtr : BitVec 64) {sampled acc : Nat}
    (_hbnd : sampled + acc < 272) :
    (slotPtr + BitVec.ofNat 64 (2 * sampled)) + (BitVec.ofNat 64 acc <<< 1) =
      slotPtr + BitVec.ofNat 64 (2 * (sampled + acc)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem bv64_lsl1_ofNat (sampled : Nat) (_hs : sampled < 256) :
    (BitVec.ofNat 64 sampled <<< 1) = BitVec.ofNat 64 (2 * sampled) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem bv64_add1_ofNat (a : Nat) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) :=
  bv64_add_ofNat a 1

theorem bv64_sub1_succ (rem : Nat) :
    BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
  rw [← bv64_add1_ofNat rem, BitVec.add_sub_cancel]

private theorem trunc16_zext64_32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 16 = w.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, show k < 32 by omega]

theorem trunc16_d1 (b0 b1 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))).truncate 16 = BitVec.ofNat 16 (rej12D1 b0 b1) := by
  rw [rawD1W32_eq, trunc16_zext64_32, rej12D1W32_truncate16]

theorem trunc16_d2 (b1 b2 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)))).truncate 16 = BitVec.ofNat 16 (rej12D2 b1 b2) := by
  rw [rawD2W32_eq, trunc16_zext64_32, rej12D2W32_truncate16]

theorem rejWriteCandidates_append (hws : List (BitVec 16)) (pos : Nat) (cs1 cs2 : List Nat) :
    rejWriteCandidates hws pos (cs1 ++ cs2) =
      rejWriteCandidates (rejWriteCandidates hws pos cs1) (pos + cs1.length) cs2 := by
  induction cs1 generalizing hws pos with
  | nil => simp [rejWriteCandidates]
  | cons c cs ih =>
    simp only [List.cons_append, rejWriteCandidates, List.length_cons, ih]
    have hadd : pos + 1 + cs.length = pos + (cs.length + 1) := by omega
    rw [hadd]

theorem rejWrite_triple_step (hws : List (BitVec 16)) (pos : Nat) (b0 b1 b2 : BitVec 8) :
    rejWriteCandidates hws pos (parseRej12Triple b0 b1 b2) =
      let h1 := if rej12D1 b0 b1 < mlkemQ then hws.set pos (BitVec.ofNat 16 (rej12D1 b0 b1)) else hws
      let p1 := if rej12D1 b0 b1 < mlkemQ then pos + 1 else pos
      if rej12D2 b1 b2 < mlkemQ then h1.set p1 (BitVec.ofNat 16 (rej12D2 b1 b2)) else h1 := by
  unfold parseRej12Triple
  by_cases h_1 : rej12D1 b0 b1 < mlkemQ <;> by_cases h_2 : rej12D2 b1 b2 < mlkemQ <;>
    simp [h_1, h_2, rejWriteCandidates]

theorem parseTriple_len_step (b0 b1 b2 : BitVec 8) :
    (parseRej12Triple b0 b1 b2).length =
      (if rej12D1 b0 b1 < mlkemQ then 1 else 0) + (if rej12D2 b1 b2 < mlkemQ then 1 else 0) := by
  unfold parseRej12Triple
  by_cases h_1 : rej12D1 b0 b1 < mlkemQ <;> by_cases h_2 : rej12D2 b1 b2 < mlkemQ <;> simp [h_1, h_2]

private theorem decode_strh_imm0_ed :
    Arm64.decode (word32OfBytesLE rejEncDecSubAtom.bytes 0x30) =
      some (.str .H16 .x17 (.Offset .x16 0#64)) := by decide

private theorem step_strh_imm0_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {dq : Dfrac} {chunkPtr : BitVec 64} {chunkBs : List (BitVec 8)}
    (slotPtr : BitVec 64) (sampled : Nat) (hws : List (BitVec 16)) {val16 : BitVec 16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hwbase : rb.x16 = slotPtr + BitVec.ofNat 64 (2 * sampled))
    (hval : rb.x17.truncate 16 = val16)
    (hs : sampled < 272) (hhws : hws.length = 272)
    (hcont : Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x34#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE (hws.set sampled val16)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x30#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
    ptsTo slotPtr .full (packHalfwordsLE hws) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) (by sep_perm)
  refine Carbon.step_atom_memWrite_slice_noReloc (atom := rejEncDecSubAtom) (pl := pl) (off := 0x30)
    (offSlice := 2 * sampled)
    (Entails.refl _) (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) rfl (by decide) decode_strh_imm0_ed rfl rfl ?_ ?_ ?_
  · change rb.x16 + 0#64 = _
    rw [BitVec.add_zero]; exact hwbase
  · change 2 * sampled + (leBytes16 (rb.x17.truncate 16)).length ≤ (packHalfwordsLE hws).length
    rw [packHalfwordsLE_length, hhws]; dsimp [leBytes16]; omega
  · change Reaches onExit ((pl.atomAddr rejEncDecSubAtom.id + 0x30#64) + 4#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo slotPtr .full (Carbon.Pure.writeSlice (packHalfwordsLE hws) (2 * sampled)
          (leBytes16 (rb.x17.truncate 16))) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) post
    rw [hval, writeSlice_packHalfwordsLE hws val16 (by omega), BitVec.add_assoc]
    exact Reaches.mono_pre (by sep_perm) hcont

theorem step_strh_reg_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (off : Nat) (rt : Reg) {rb : MachineRegs}
    {dq : Dfrac} {chunkPtr : BitVec 64} {chunkBs : List (BitVec 8)}
    (slotPtr : BitVec 64) (sampled acc : Nat) (hws : List (BitVec 16)) (val16 : BitVec 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ rejEncDecSubAtom.bytes.length)
    (hdec : Arm64.decode (word32OfBytesLE rejEncDecSubAtom.bytes off) =
      some (.str .H16 rt (.RegOffset .x16 .x17 .UXTX 1)))
    (hval : (rb.readReg64 rt).truncate 16 = val16)
    (hwbase : rb.x16 = slotPtr + BitVec.ofNat 64 (2 * sampled))
    (hacc : rb.x17 = BitVec.ofNat 64 acc)
    (hpos : sampled + acc < 272) (hhws : hws.length = 272)
    (hcont : Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + BitVec.ofNat 64 (off + 4))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE (hws.set (sampled + acc) val16)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  apply Reaches.mono_pre (P' := CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
    ptsTo slotPtr .full (packHalfwordsLE hws) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) (by sep_perm)
  refine Carbon.step_atom_memWrite_slice_noReloc (atom := rejEncDecSubAtom) (pl := pl) (off := off)
    (offSlice := 2 * (sampled + acc))
    (Entails.refl _) hoff_align hoff_bound rfl (by decide) hdec rfl rfl ?_ ?_ ?_
  · change rb.x16 + (rb.x17 <<< 1) = _
    rw [hwbase, hacc]; exact slot_addr_add_lsl1 slotPtr hpos
  · change 2 * (sampled + acc) + (leBytes16 ((rb.readReg64 rt).truncate 16)).length ≤
      (packHalfwordsLE hws).length
    rw [packHalfwordsLE_length, hhws]; dsimp [leBytes16]; omega
  · change Reaches onExit ((pl.atomAddr rejEncDecSubAtom.id + BitVec.ofNat 64 off) + 4#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo slotPtr .full (Carbon.Pure.writeSlice (packHalfwordsLE hws) (2 * (sampled + acc))
          (leBytes16 ((rb.readReg64 rt).truncate 16))) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) post
    have hpc : (pl.atomAddr rejEncDecSubAtom.id + BitVec.ofNat 64 off) + 4#64 =
        pl.atomAddr rejEncDecSubAtom.id + BitVec.ofNat 64 (off + 4) := by
      rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat off 4
    rw [hpc, hval, writeSlice_packHalfwordsLE hws val16 (by omega)]
    exact Reaches.mono_pre (by sep_perm) hcont

/-! ## 2. Per-Triple Step Lemmas (`t = 0 .. 4`) -/

theorem step_triple0_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem : Nat} {x16 x17 x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)}
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hhws : hws.length = 272)
    (hnext : ∀ (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs0 := parseRej12Triple b0 b1 b2
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x70#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 cs0.length) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws sampled cs0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x18#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) x16 x17 x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  unfold rejEncDecRegs
  sym_chunk_steps to 0x2c
  sym_branch hbr1
  · have hd1 : ¬ (rej12D1 b0 b1 < mlkemQ) := by
      rw [rawD1W32_eq, trunc32_3329] at hbr1
      exact fun hlt => absurd ((rej12D1W32_ult_3329 b0 b1).mpr hlt)
        (BitVec.not_lt.mpr (of_decide_eq_true hbr1))
    sym_chunk_steps to 0x64
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b1 b2 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3329] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ult_3329 b1 b2).mpr hlt)
          (BitVec.not_lt.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]
            simp only [hd1, hd2, ↓reduceIte, Nat.add_zero])
        (hnext _ _ _ _)
    · have hd2 : rej12D2 b1 b2 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3329] at hbr2
        exact (rej12D2W32_ult_3329 b1 b2).mp (BitVec.not_le.mp (of_decide_eq_false hbr2))
      refine step_strh_reg_ed 0x68 .x18 slotPtr sampled 0 hws (BitVec.ofNat 16 (rej12D2 b1 b2))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b1 b2)
        (by dsimp; rw [bv64_lsl1_ofNat sampled hs]) rfl (by omega) hhws ?_
      sym_chunk_steps to 0x70
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]
            simp only [hd1, hd2, ↓reduceIte, Nat.zero_add])
        (hnext _ _ _ _)
  · have hd1 : rej12D1 b0 b1 < mlkemQ := by
      rw [rawD1W32_eq, trunc32_3329] at hbr1
      exact (rej12D1W32_ult_3329 b0 b1).mp (BitVec.not_le.mp (of_decide_eq_false hbr1))
    refine step_strh_imm0_ed slotPtr sampled hws
      (by dsimp; rw [bv64_lsl1_ofNat sampled hs])
      (trunc16_d1 b0 b1) (by omega) hhws ?_
    have hhws1 : (hws.set sampled (BitVec.ofNat 16 (rej12D1 b0 b1))).length = 272 := by simp [hhws]
    sym_chunk_steps to 0x48
    sym_branch hbr2
    · have hd2 : rej12D2 b1 b2 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3329] at hbr2
        exact (rej12D2W32_ult_3329 b1 b2).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x68 .x18 slotPtr sampled 1
        (hws.set sampled (BitVec.ofNat 16 (rej12D1 b0 b1))) (BitVec.ofNat 16 (rej12D2 b1 b2))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b1 b2)
        (by dsimp; rw [bv64_lsl1_ofNat sampled hs]) rfl (by omega) hhws1 ?_
      sym_chunk_steps to 0x70
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]
            simp only [hd1, hd2, ↓reduceIte]; rfl)
        (hnext _ _ _ _)
    · have hd2 : ¬ (rej12D2 b1 b2 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3329] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ult_3329 b1 b2).mpr hlt)
      sym_chunk_steps to 0x70
      refine close_rej_step_ed rfl
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step, bv64_lsl1_ofNat sampled hs]
            simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; rfl)
        (hnext _ _ _ _)

theorem step_triple1_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 2) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b3 b4 b5
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x1b0#64 else 0x98#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x70#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b3 b4 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x18c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b3 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b4) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x18c .x0 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b3 b4))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b3 b4) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x1a4
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b4 b5 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b4 b5).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b4 b5 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b4 b5).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b3 b4))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x1a8 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b3 b4)))
        (BitVec.ofNat 16 (rej12D2 b4 b5))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b4 b5)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x1b0
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b3 b4 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x84#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b3 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b4) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0x94
    sym_branch hbr2
    · have hd2 : rej12D2 b4 b5 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b4 b5).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x1a8 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b4 b5))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b4 b5) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x1b0
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b4 b5 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b4 b5).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  unfold rejEncDecRegs
  sym_chunk_steps to 0x80
  sym_branch hbr1
  · have hd1 : rej12D1 b3 b4 < mlkemQ := by
      rw [rawD1W32_eq, trunc32_3328] at hbr1
      exact (rej12D1W32_ule_3328 b3 b4).mp (of_decide_eq_true hbr1)
    exact close_rej_pstate_ed rfl (hS1 hd1 _)
  · have hd1 : ¬ (rej12D1 b3 b4 < mlkemQ) := by
      rw [rawD1W32_eq, trunc32_3328] at hbr1
      exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b3 b4).mpr hlt)
    exact close_rej_pstate_ed rfl (hD2 hd1 _)

theorem step_triple2_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 4) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b6 b7 b8
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x1e8#64 else 0xc0#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x1b0#64 else 0x98#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b6 b7 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x1c4#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b6 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b7) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x1c4 .x0 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b6 b7))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b6 b7) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x1dc
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b7 b8 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b7 b8).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b7 b8 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b7 b8).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b6 b7))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x1e0 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b6 b7)))
        (BitVec.ofNat 16 (rej12D2 b7 b8))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b7 b8)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x1e8
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b6 b7 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0xac#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b6 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b7 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b7) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0xbc
    sym_branch hbr2
    · have hd2 : rej12D2 b7 b8 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b7 b8).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x1e0 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b7 b8))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b7 b8) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x1e8
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b7 b8 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b7 b8).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0xa8
    sym_branch hbr1
    · have hd1 : rej12D1 b6 b7 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b6 b7).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b6 b7 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b6 b7).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x1c0
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b6 b7 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b6 b7).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b6 b7 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b6 b7).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

theorem step_triple3_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 6) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b9 b10 b11
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x220#64 else 0xe8#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x1e8#64 else 0xc0#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b9 b10 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x1fc#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b9 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b10) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x1fc .x0 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b9 b10))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b9 b10) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x214
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b10 b11 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b10 b11).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b10 b11 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b10 b11).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b9 b10))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x218 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b9 b10)))
        (BitVec.ofNat 16 (rej12D2 b10 b11))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b10 b11)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x220
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b9 b10 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0xd4#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b9 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b10) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0xe4
    sym_branch hbr2
    · have hd2 : rej12D2 b10 b11 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b10 b11).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x218 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b10 b11))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b10 b11) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x220
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b10 b11 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b10 b11).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0xd0
    sym_branch hbr1
    · have hd1 : rej12D1 b9 b10 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b9 b10).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b9 b10 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b9 b10).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x1f8
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b9 b10 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b9 b10).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b9 b10 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b9 b10).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

theorem step_triple4_ed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
    {sampled rem acc : Nat} (alt : Bool) {x0 x1 x18 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hs : sampled < 256) (hacc : acc ≤ 8) (hhws : hws.length = 272)
    (hnext : ∀ (alt' : Bool) (x0' x1' x18' : BitVec 64) (pst' : PState),
      let cs := parseRej12Triple b12 b13 b14
      Reaches onExit
        (pl.atomAddr rejEncDecSubAtom.id + (if alt' then 0x258#64 else 0x110#64))
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 (acc + cs.length)) x0' x1' x18' pst') ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE (rejWriteCandidates hws (sampled + acc) cs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + (if alt then 0x220#64 else 0xe8#64))
      (CodeAtomLoaded rejEncDecSubAtom pl ∗
        regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
          (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
          (BitVec.ofNat 64 acc) x0 x1 x18 pst) ∗
        ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hS1 : rej12D1 b12 b13 < mlkemQ → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x234#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b12 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b13 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b13) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    refine step_strh_reg_ed 0x234 .x0 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D1 b12 b13))
      (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d1 b12 b13) rfl rfl (by omega) hhws ?_
    sym_chunk_steps to 0x24c
    sym_branch hbr2
    · have hd2 : ¬ (rej12D2 b13 b14 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => absurd ((rej12D2W32_ule_3328 b13 b14).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr2))
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]) (hnext false _ _ _ _)
    · have hd2 : rej12D2 b13 b14 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b13 b14).mp (BitVec.not_lt.mp (of_decide_eq_false hbr2))
      have hhws1 : (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b12 b13))).length = 272 := by
        simp [hhws]
      refine step_strh_reg_ed 0x250 .x18 slotPtr sampled (acc + 1)
        (hws.set (sampled + acc) (BitVec.ofNat 16 (rej12D1 b12 b13)))
        (BitVec.ofNat 16 (rej12D2 b13 b14))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b13 b14)
        rfl (by dsimp; rw [bv64_add1_ofNat]) (by omega) hhws1 ?_
      sym_chunk_steps to 0x258
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]) (hnext true _ _ _ _)
  have hD2 : ¬ (rej12D1 b12 b13 < mlkemQ) → ∀ (pst1 : PState),
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0xfc#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb0 (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 rem) (slotPtr + BitVec.ofNat 64 (2 * sampled))
            (BitVec.ofNat 64 acc) (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b12 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) ||| (BitVec.zeroExtend 64 b13 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) x1 (BitVec.zeroExtend 64 b13) pst1) ∗
          ptsTo chunkPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
    intro hd1 pst1
    unfold rejEncDecRegs
    sym_chunk_steps to 0x10c
    sym_branch hbr2
    · have hd2 : rej12D2 b13 b14 < mlkemQ := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact (rej12D2W32_ule_3328 b13 b14).mp (of_decide_eq_true hbr2)
      refine step_strh_reg_ed 0x250 .x18 slotPtr sampled acc hws (BitVec.ofNat 16 (rej12D2 b13 b14))
        (by decide) (by rw [rejEncDecSubAtom_bytes_len]; omega) (by decide) (trunc16_d2 b13 b14) rfl rfl (by omega) hhws ?_
      sym_chunk_steps to 0x258
      refine close_rej_step_ed (by simp only [↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]) (hnext true _ _ _ _)
    · have hd2 : ¬ (rej12D2 b13 b14 < mlkemQ) := by
        rw [rawD2W32_eq, trunc32_3328] at hbr2
        exact fun hlt => of_decide_eq_false hbr2 ((rej12D2W32_ule_3328 b13 b14).mpr hlt)
      refine close_rej_step_ed (by simp only [Bool.false_eq_true, ↓reduceIte])
        (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
        (by dsimp only [rejEncDecRegs]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]) (hnext false _ _ _ _)
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0xf8
    sym_branch hbr1
    · have hd1 : rej12D1 b12 b13 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b12 b13).mp (of_decide_eq_true hbr1)
      exact close_rej_pstate_ed rfl (hS1 hd1 _)
    · have hd1 : ¬ (rej12D1 b12 b13 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => of_decide_eq_false hbr1 ((rej12D1W32_ule_3328 b12 b13).mpr hlt)
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
  · simp only [↓reduceIte]
    unfold rejEncDecRegs
    sym_chunk_steps to 0x230
    sym_branch hbr1
    · have hd1 : ¬ (rej12D1 b12 b13 < mlkemQ) := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact fun hlt => absurd ((rej12D1W32_ule_3328 b12 b13).mpr hlt)
          (BitVec.not_le.mpr (of_decide_eq_true hbr1))
      exact close_rej_pstate_ed rfl (hD2 hd1 _)
    · have hd1 : rej12D1 b12 b13 < mlkemQ := by
        rw [rawD1W32_eq, trunc32_3328] at hbr1
        exact (rej12D1W32_ule_3328 b12 b13).mp (BitVec.not_lt.mp (of_decide_eq_false hbr1))
      exact close_rej_pstate_ed rfl (hS1 hd1 _)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
