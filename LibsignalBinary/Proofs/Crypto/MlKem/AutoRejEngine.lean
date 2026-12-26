/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Arm64

/-!
# Unified `rej_uniform` 24-Byte Chunk & Multi-Chunk Proof Engine (`AutoRejEngine`)

Centralizes all shared pure bitvector/list helpers, parametric symbolic-offset `strh` steppers
(`step_strh_imm0_gen`, `step_strh_reg_gen`), generic multi-chunk loop driver (`step_rej_chunks_gen`),
and single-line triple-stepping macros (`rej_prove_t0`, `rej_prove_t1`, `rej_prove_mid`,
`rej_prove_t7`) shared across ML-KEM-768 and Kyber-1024 rejection sampling (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine

open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (simd_eta)

open Arm64 (PState Reg leBytes16 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsTo_append)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (mlkemQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1 rej12D2 rej12D1W32 rej12D2W32
  rej12D1W32_truncate16 rej12D2W32_truncate16
  rej12D1W32_ult_3329 rej12D1W32_ule_3328
  rej12D2W32_ult_3329 rej12D2W32_ule_3328
  parseRej12Triple parseRej12Chunk24 parseRej12Chunk24_length_le_16
  packHalfwordsLE packHalfwordsLE_length
  rejWriteCandidates rejWriteCandidates_length rejChunkStepPure rejChunksFoldPure
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (writeSlice_packHalfwordsLE)

/-! ## 1. Shared Bitwise, Address & Candidate-List Lemmas -/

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

theorem slot_addr_add_lsl1 (slotPtr : BitVec 64) {sampled acc : Nat}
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
      (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))).truncate 16 =
      BitVec.ofNat 16 (rej12D1 b0 b1) := by
  rw [rawD1W32_eq, trunc16_zext64_32, rej12D1W32_truncate16]

theorem trunc16_d2 (b1 b2 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)))).truncate 16 =
      BitVec.ofNat 16 (rej12D2 b1 b2) := by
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

theorem decompose_chunk24 {bs : List (BitVec 8)} (hlen : bs.length = 24) :
    bs = [bs.getD 0 0#8, bs.getD 1 0#8, bs.getD 2 0#8, bs.getD 3 0#8,
          bs.getD 4 0#8, bs.getD 5 0#8, bs.getD 6 0#8, bs.getD 7 0#8,
          bs.getD 8 0#8, bs.getD 9 0#8, bs.getD 10 0#8, bs.getD 11 0#8,
          bs.getD 12 0#8, bs.getD 13 0#8, bs.getD 14 0#8, bs.getD 15 0#8,
          bs.getD 16 0#8, bs.getD 17 0#8, bs.getD 18 0#8, bs.getD 19 0#8,
          bs.getD 20 0#8, bs.getD 21 0#8, bs.getD 22 0#8, bs.getD 23 0#8] := by
  rcases bs with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7,
    _ | ⟨y8, _ | ⟨y9, _ | ⟨y10, _ | ⟨y11, _ | ⟨y12, _ | ⟨y13, _ | ⟨y14, _ | ⟨y15,
    _ | ⟨y16, _ | ⟨y17, _ | ⟨y18, _ | ⟨y19, _ | ⟨y20, _ | ⟨y21, _ | ⟨y22, _ | ⟨y23,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  rfl

theorem ptr_advance_24 (chunkPtr : BitVec 64) :
    chunkPtr + 35#64 = (chunkPtr + 24#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl

theorem parseRej12Chunk24_24 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] =
      parseRej12Triple b0 b1 b2 ++ parseRej12Triple b3 b4 b5 ++
      parseRej12Triple b6 b7 b8 ++ parseRej12Triple b9 b10 b11 ++
      parseRej12Triple b12 b13 b14 ++ parseRej12Triple b15 b16 b17 ++
      parseRej12Triple b18 b19 b20 ++ parseRej12Triple b21 b22 b23 := rfl

theorem merge_8_triples_write (hws : List (BitVec 16)) (sampled : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    rejWriteCandidates (rejWriteCandidates (rejWriteCandidates (rejWriteCandidates
      (rejWriteCandidates (rejWriteCandidates (rejWriteCandidates
        (rejWriteCandidates hws sampled (parseRej12Triple b0 b1 b2))
        (sampled + (parseRej12Triple b0 b1 b2).length) (parseRej12Triple b3 b4 b5))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length))
        (parseRej12Triple b6 b7 b8))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length))
        (parseRej12Triple b9 b10 b11))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length))
        (parseRej12Triple b12 b13 b14))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
          (parseRej12Triple b12 b13 b14).length))
        (parseRej12Triple b15 b16 b17))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
          (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length))
        (parseRej12Triple b18 b19 b20))
        (sampled + ((parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
          (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
          (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length +
          (parseRej12Triple b18 b19 b20).length))
        (parseRej12Triple b21 b22 b23) =
      rejWriteCandidates hws sampled
        (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) := by
  rw [parseRej12Chunk24_24]
  simp only [rejWriteCandidates_append, List.length_append, Nat.add_assoc]

theorem merge_8_triples_len
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    (parseRej12Triple b0 b1 b2).length + (parseRej12Triple b3 b4 b5).length +
      (parseRej12Triple b6 b7 b8).length + (parseRej12Triple b9 b10 b11).length +
      (parseRej12Triple b12 b13 b14).length + (parseRej12Triple b15 b16 b17).length +
      (parseRej12Triple b18 b19 b20).length + (parseRej12Triple b21 b22 b23).length =
      (parseRej12Chunk24 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]).length := by
  rw [parseRej12Chunk24_24]; simp only [List.length_append]

theorem ptsTo_split_24 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (m : Nat)
    (hm : m + 24 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take m) ∗
        (ptsTo (addr + BitVec.ofNat 64 m) dq ((bs.drop m).take 24) ∗
         ptsTo (addr + BitVec.ofNat 64 (m + 24)) dq (bs.drop (m + 24)))) := by
  have h1 : bs = bs.take m ++ bs.drop m := (List.take_append_drop m bs).symm
  have hlen1 : (bs.take m).length = m := List.length_take_of_le (by omega)
  have hbnd1 : (bs.take m).length + (bs.drop m).length ≤ 2 ^ 64 := by
    rw [hlen1, List.length_drop]; omega
  have h2 : bs.drop m = (bs.drop m).take 24 ++ (bs.drop m).drop 24 :=
    (List.take_append_drop 24 (bs.drop m)).symm
  have hlen2 : ((bs.drop m).take 24).length = 24 := by
    apply List.length_take_of_le; rw [List.length_drop]; omega
  have hbnd2 : ((bs.drop m).take 24).length + ((bs.drop m).drop 24).length ≤ 2 ^ 64 := by
    rw [hlen2, List.length_drop, List.length_drop]; omega
  have hdrop : (bs.drop m).drop 24 = bs.drop (m + 24) := by
    rw [List.drop_drop, Nat.add_comm]
  have haddr : addr + BitVec.ofNat 64 m + 24#64 = addr + BitVec.ofNat 64 (m + 24) := by
    rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat m 24
  conv => lhs; rw [h1, ptsTo_append hbnd1, hlen1]
  conv => lhs; rhs; rw [h2, ptsTo_append hbnd2, hlen2, hdrop]
  simp only [haddr]

theorem rejChunkStepPure_le_271 {sampled : Nat} (hs : sampled ≤ 271)
    (hws : List (BitVec 16)) (chunk24 : List (BitVec 8)) :
    (rejChunkStepPure sampled hws chunk24).1 ≤ 271 := by
  unfold rejChunkStepPure
  by_cases h : sampled < 256
  · simp only [h, ↓reduceIte]
    have h16 := parseRej12Chunk24_length_le_16 chunk24
    omega
  · simp [h, hs]

theorem rejChunkStepPure_len {sampled : Nat} {hws : List (BitVec 16)}
    (hhws : hws.length = 272) (chunk24 : List (BitVec 8)) :
    (rejChunkStepPure sampled hws chunk24).2.length = 272 := by
  unfold rejChunkStepPure
  by_cases h : sampled < 256 <;> simp [h, rejWriteCandidates_length, hhws]

/-! ## 2. Parametric Symbolic-Offset `strh` Steppers & Multi-Chunk Driver -/

theorem step_strh_imm0_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom) (rt wbReg : Reg) {rb : MachineRegs}
    {dq : Dfrac} {chunkPtr : BitVec 64} {chunkBs : List (BitVec 8)}
    (slotPtr : BitVec 64) (sampled : Nat) (hws : List (BitVec 16)) {val16 : BitVec 16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hbound : 0x30 + 4 ≤ atom.bytes.length)
    (hnorel : atom.relocs = [])
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes 0x30) = some (.str .H16 rt (.Offset wbReg 0#64)))
    (hnotsp : wbReg ≠ .sp)
    (hwbase : rb.readReg64 wbReg = slotPtr + BitVec.ofNat 64 (2 * sampled))
    (hval : (rb.readReg64 rt).truncate 16 = val16)
    (hs : sampled < 272) (hhws : hws.length = 272)
    (hcont : Reaches onExit (pl.atomAddr atom.id + 0x34#64)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE (hws.set sampled val16)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x30#64)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hsp : AtomSep.checkMemSPAligned (.str .H16 rt (.Offset wbReg 0#64)) rb = true := by
    cases wbReg <;> first | exact absurd rfl hnotsp | rfl
  apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗ regsOwn rb ∗
    ptsTo slotPtr .full (packHalfwordsLE hws) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) (by sep_perm)
  refine AtomSep.step_atom_memWrite_slice_noReloc (atom := atom) (pl := pl) (off := 0x30)
    (offSlice := 2 * sampled)
    (Entails.refl _) (by decide) hbound (by rw [hnorel]; rfl) halign hdec hsp rfl ?_ ?_ ?_
  · change rb.readReg64 wbReg + 0#64 = _
    rw [BitVec.add_zero]; exact hwbase
  · change 2 * sampled + (leBytes16 ((rb.readReg64 rt).truncate 16)).length ≤ (packHalfwordsLE hws).length
    rw [packHalfwordsLE_length, hhws]; dsimp [leBytes16]; omega
  · change Reaches onExit ((pl.atomAddr atom.id + 0x30#64) + 4#64)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        ptsTo slotPtr .full (AtomSep.Pure.writeSlice (packHalfwordsLE hws) (2 * sampled)
          (leBytes16 ((rb.readReg64 rt).truncate 16))) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) post
    rw [hval, writeSlice_packHalfwordsLE hws val16 (by omega), BitVec.add_assoc]
    exact Reaches.mono_pre (by sep_perm) hcont

theorem step_strh_reg_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom) (off : Nat) (rt wbReg accReg : Reg) {rb : MachineRegs}
    {dq : Dfrac} {chunkPtr : BitVec 64} {chunkBs : List (BitVec 8)}
    (slotPtr : BitVec 64) (sampled acc : Nat) (hws : List (BitVec 16)) (val16 : BitVec 16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnorel : atom.relocs = [])
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.str .H16 rt (.RegOffset wbReg accReg .UXTX 1)))
    (hnotsp : wbReg ≠ .sp)
    (hval : (rb.readReg64 rt).truncate 16 = val16)
    (hwbase : rb.readReg64 wbReg = slotPtr + BitVec.ofNat 64 (2 * sampled))
    (hacc : rb.readReg64 accReg = BitVec.ofNat 64 acc)
    (hpos : sampled + acc < 272) (hhws : hws.length = 272)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE (hws.set (sampled + acc) val16)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hsp : AtomSep.checkMemSPAligned (.str .H16 rt (.RegOffset wbReg accReg .UXTX 1)) rb = true := by
    cases wbReg <;> first | exact absurd rfl hnotsp | rfl
  apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗ regsOwn rb ∗
    ptsTo slotPtr .full (packHalfwordsLE hws) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) (by sep_perm)
  refine AtomSep.step_atom_memWrite_slice_noReloc (atom := atom) (pl := pl) (off := off)
    (offSlice := 2 * (sampled + acc))
    (Entails.refl _) hoff_align hoff_bound (by rw [hnorel]; rfl) halign hdec hsp rfl ?_ ?_ ?_
  · change rb.readReg64 wbReg + (rb.readReg64 accReg <<< 1) = _
    rw [hwbase, hacc]; exact slot_addr_add_lsl1 slotPtr hpos
  · change 2 * (sampled + acc) + (leBytes16 ((rb.readReg64 rt).truncate 16)).length ≤
      (packHalfwordsLE hws).length
    rw [packHalfwordsLE_length, hhws]; dsimp [leBytes16]; omega
  · change Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        ptsTo slotPtr .full (AtomSep.Pure.writeSlice (packHalfwordsLE hws) (2 * (sampled + acc))
          (leBytes16 ((rb.readReg64 rt).truncate 16))) ∗ (ptsTo chunkPtr dq chunkBs ∗ R)) post
    have hpc : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 =
        pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
      rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat off 4
    rw [hpc, hval, writeSlice_packHalfwordsLE hws val16 (by omega)]
    exact Reaches.mono_pre (by sep_perm) hcont

theorem close_rej_step_gen {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {C : SepProp} {rb rb' : MachineRegs} {dq : Dfrac} {chunkPtr slotPtr : BitVec 64}
    {chunkBs : List (BitVec 8)} {hws1 hws2 : List (BitVec 16)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hhws : hws1 = hws2) (hrb : rb = rb')
    (hfin : Reaches onExit pc'
      (C ∗ regsOwn rb' ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws2) ∗ R) post) :
    Reaches onExit pc
      (C ∗ regsOwn rb ∗ ptsTo chunkPtr dq chunkBs ∗
        ptsTo slotPtr .full (packHalfwordsLE hws1) ∗ R) post := by
  subst hpc hhws hrb; exact hfin

theorem close_rej_res_gen {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp}
    (mkRegs : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → PState → MachineRegs)
    {dq : Dfrac} {bufPtr slotPtr : BitVec 64}
    {buf : List (BitVec 8)} {res1 res2 : Nat × List (BitVec 16)} {ptr1 ptr2 : BitVec 64}
    {rem wb ac t0 t1 t2 : BitVec 64} {pst : PState}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hres : res1 = res2) (hptr : ptr1 = ptr2)
    (hfin : Reaches onExit pc
      (C ∗
        regsOwn (mkRegs (BitVec.ofNat 64 res2.1) slotPtr ptr2 rem wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE res2.2) ∗ R) post) :
    Reaches onExit pc
      (C ∗
        regsOwn (mkRegs (BitVec.ofNat 64 res1.1) slotPtr ptr1 rem wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE res1.2) ∗ R) post := by
  rw [hres, hptr]; exact hfin

private theorem step_rej_chunks_from_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {post : BitVec 64 → SepProp} (atom : CodeAtom)
    (mkRegs : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → PState → MachineRegs)
    (hchunkStep : ∀ {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
      {sampled rem : Nat} {wb ac t0 t1 t2 : BitVec 64} {pst : PState}
      {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)} {R : SepProp},
      sampled ≤ 271 → rem < 21 → hws.length = 272 → chunk24.length = 24 →
      (∀ (wb' ac' t0' t1' t2' : BitVec 64) (pst' : PState),
        let res := rejChunkStepPure sampled hws chunk24
        Reaches onExit
          (if rem = 0 then pl.atomAddr atom.id - 0x2c#64 else pl.atomAddr atom.id + 0x10#64)
          (CodeAtomLoaded atom pl ∗
            regsOwn (mkRegs (BitVec.ofNat 64 res.1) slotPtr ((chunkPtr + 24#64) + 11#64)
              (BitVec.ofNat 64 rem) wb' ac' t0' t1' t2' pst') ∗
            ptsTo chunkPtr dq chunk24 ∗
            ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64)
        (CodeAtomLoaded atom pl ∗
          regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 (rem + 1)) wb ac t0 t1 t2 pst) ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post)
    {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (i rem : Nat) {sampled : Nat} {wb ac t0 t1 t2 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)} {R : SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (i + rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wb' ac' t0' t1' t2' : BitVec 64) (pst' : PState),
      let res := (List.range (rem + 1)).foldl
        (fun p k => rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + k))).take 24))
        (sampled, hws)
      Reaches onExit (pl.atomAddr atom.id - 0x2c#64)
        (CodeAtomLoaded atom pl ∗
          regsOwn (mkRegs (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (i + rem + 1))) + 11#64)
            0#64 wb' ac' t0' t1' t2' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64)
      (CodeAtomLoaded atom pl ∗
        regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr
          ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64)
          (BitVec.ofNat 64 (rem + 1)) wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  induction rem generalizing i sampled hws wb ac t0 t1 t2 pst with
  | zero =>
    have hsp := ptsTo_split_24 (addr := bufPtr) (dq := dq) (bs := buf) (24 * i) (by omega) hbuf64
    have hchk_len : ((buf.drop (24 * i)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop]; omega
    apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗
      regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr
        ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64) 1#64 wb ac t0 t1 t2 pst) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (24 * i)) dq ((buf.drop (24 * i)).take 24) ∗
      ptsTo slotPtr .full (packHalfwordsLE hws) ∗
      (ptsTo bufPtr dq (buf.take (24 * i)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (24 * i + 24)) dq (buf.drop (24 * i + 24)) ∗ R))
      (by rw [hsp]; sep_perm)
    refine hchunkStep hs_le (by omega) hhws hchk_len (fun wb' ac' u0 u1 u2 pst' => ?_)
    dsimp only [↓reduceIte]
    apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗
      regsOwn (mkRegs
        (BitVec.ofNat 64 (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).1) slotPtr
        (((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) + 11#64) 0#64 wb' ac' u0 u1 u2 pst') ∗
      ptsTo bufPtr dq buf ∗
      ptsTo slotPtr .full
        (packHalfwordsLE (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).2) ∗ R)
      (by rw [hsp]; sep_perm)
    refine close_rej_res_gen mkRegs ?_ ?_ (hnext wb' ac' u0 u1 u2 pst')
    · symm
      rw [show List.range (0 + 1) = [0] from rfl, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    · congr 1; rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (24 * i) 24
  | succ rem' ih =>
    have hsp := ptsTo_split_24 (addr := bufPtr) (dq := dq) (bs := buf) (24 * i) (by omega) hbuf64
    have hchk_len : ((buf.drop (24 * i)).take 24).length = 24 := by
      rw [List.length_take, List.length_drop]; omega
    apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗
      regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr
        ((bufPtr + BitVec.ofNat 64 (24 * i)) + 11#64)
        (BitVec.ofNat 64 (rem' + 1 + 1)) wb ac t0 t1 t2 pst) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 (24 * i)) dq ((buf.drop (24 * i)).take 24) ∗
      ptsTo slotPtr .full (packHalfwordsLE hws) ∗
      (ptsTo bufPtr dq (buf.take (24 * i)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (24 * i + 24)) dq (buf.drop (24 * i + 24)) ∗ R))
      (by rw [hsp]; sep_perm)
    refine hchunkStep hs_le (by omega) hhws hchk_len (fun wb' ac' u0 u1 u2 pst1 => ?_)
    dsimp only [Nat.succ_ne_zero, ↓reduceIte]
    have hs1 : (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).1 ≤ 271 :=
      rejChunkStepPure_le_271 hs_le hws _
    have hlen1 : (rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24)).2.length = 272 :=
      rejChunkStepPure_len hhws _
    generalize hres : rejChunkStepPure sampled hws ((buf.drop (24 * i)).take 24) = res1 at hs1 hlen1 ⊢
    apply Reaches.mono_pre (P' := CodeAtomLoaded atom pl ∗
      regsOwn (mkRegs (BitVec.ofNat 64 res1.1) slotPtr
        (((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) + 11#64)
        (BitVec.ofNat 64 (rem' + 1)) wb' ac' u0 u1 u2 pst1) ∗
      ptsTo bufPtr dq buf ∗
      ptsTo slotPtr .full (packHalfwordsLE res1.2) ∗ R)
      (by rw [hsp]; sep_perm)
    refine close_rej_res_gen mkRegs (res1 := res1) (res2 := res1) rfl
      (by congr 1; rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat (24 * i) 24)
      (ih (i + 1) hs1 (by omega) hlen1 (by omega) (fun wb2 ac2 v0 v1 v2 pst2 => ?_))
    have hidx : 24 * (i + 1 + rem' + 1) = 24 * (i + (rem' + 1) + 1) := by omega
    refine close_rej_res_gen mkRegs ?_ (by rw [hidx]) (hnext wb2 ac2 v0 v1 v2 pst2)
    symm
    rw [@List.range_succ_eq_map (rem' + 1), List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero]
    rw [hres]
    have hstep_eq :
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + (k + 1)))).take 24)) =
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (i + 1 + k))).take 24)) := by
      funext p k
      have hk : 24 * (i + (k + 1)) = 24 * (i + 1 + k) := by omega
      rw [hk]
    rw [hstep_eq]

/-- Generic multi-chunk `rej_uniform` loop driver (`rem + 1` consecutive 24-byte chunks). -/
theorem step_rej_chunks_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {post : BitVec 64 → SepProp} (atom : CodeAtom)
    (mkRegs : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → PState → MachineRegs)
    (hchunkStep : ∀ {dq : Dfrac} {slotPtr chunkPtr : BitVec 64}
      {sampled rem : Nat} {wb ac t0 t1 t2 : BitVec 64} {pst : PState}
      {hws : List (BitVec 16)} {chunk24 : List (BitVec 8)} {R : SepProp},
      sampled ≤ 271 → rem < 21 → hws.length = 272 → chunk24.length = 24 →
      (∀ (wb' ac' t0' t1' t2' : BitVec 64) (pst' : PState),
        let res := rejChunkStepPure sampled hws chunk24
        Reaches onExit
          (if rem = 0 then pl.atomAddr atom.id - 0x2c#64 else pl.atomAddr atom.id + 0x10#64)
          (CodeAtomLoaded atom pl ∗
            regsOwn (mkRegs (BitVec.ofNat 64 res.1) slotPtr ((chunkPtr + 24#64) + 11#64)
              (BitVec.ofNat 64 rem) wb' ac' t0' t1' t2' pst') ∗
            ptsTo chunkPtr dq chunk24 ∗
            ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) →
      Reaches onExit (pl.atomAddr atom.id + 0x10#64)
        (CodeAtomLoaded atom pl ∗
          regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr (chunkPtr + 11#64)
            (BitVec.ofNat 64 (rem + 1)) wb ac t0 t1 t2 pst) ∗
          ptsTo chunkPtr dq chunk24 ∗
          ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post)
    {dq : Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {wb ac t0 t1 t2 : BitVec 64} {pst : PState}
    {hws : List (BitVec 16)} {buf : List (BitVec 8)} {R : SepProp}
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wb' ac' t0' t1' t2' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr atom.id - 0x2c#64)
        (CodeAtomLoaded atom pl ∗
          regsOwn (mkRegs (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wb' ac' t0' t1' t2' pst') ∗
          ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + 0x10#64)
      (CodeAtomLoaded atom pl ∗
        regsOwn (mkRegs (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
          (BitVec.ofNat 64 (rem + 1)) wb ac t0 t1 t2 pst) ∗
        ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hfn :
      (List.range (rem + 1)).foldl
        (fun p k => rejChunkStepPure p.1 p.2 ((buf.drop (24 * (0 + k))).take 24)) (sampled, hws) =
      rejChunksFoldPure buf (rem + 1) sampled hws := by
    unfold rejChunksFoldPure
    have hstep0 :
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * (0 + k))).take 24)) =
        (fun (p : Nat × List (BitVec 16)) (k : Nat) =>
          rejChunkStepPure p.1 p.2 ((buf.drop (24 * k)).take 24)) := by
      funext p k; rw [Nat.zero_add]
    rw [hstep0]
  refine close_rej_res_gen mkRegs (res1 := (sampled, hws)) (res2 := (sampled, hws)) rfl
    (by simp only [Nat.mul_zero, BitVec.add_zero])
    (@step_rej_chunks_from_gen onExit pl post atom mkRegs hchunkStep dq slotPtr bufPtr
      0 rem sampled wb ac t0 t1 t2 pst hws buf R
      hs_le hrem hhws (by simpa using hbuf) hbuf64
      (fun wb' ac' u0 u1 u2 pst' => ?_))
  have hidx0 : 24 * (0 + rem + 1) = 24 * (rem + 1) := by omega
  refine close_rej_res_gen mkRegs hfn (by rw [hidx0]) (hnext wb' ac' u0 u1 u2 pst')

/-! ## 3. Branch-Discharge Helpers for Rejection Triples -/

theorem rej_d1_lt_of_ule_true (b0 b1 : BitVec 8)
    (h : decide ((BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)) ≤
      BitVec.truncate 32 3328#64) = true) :
    rej12D1 b0 b1 < mlkemQ := by
  rw [rawD1W32_eq, trunc32_3328] at h
  exact (rej12D1W32_ule_3328 b0 b1).mp (of_decide_eq_true h)

theorem rej_d1_not_lt_of_ule_false (b0 b1 : BitVec 8)
    (h : decide ((BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8)) ≤
      BitVec.truncate 32 3328#64) = false) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by
  rw [rawD1W32_eq, trunc32_3328] at h
  exact fun hlt => of_decide_eq_false h ((rej12D1W32_ule_3328 b0 b1).mpr hlt)

theorem rej_d1_not_lt_of_hi_true (b0 b1 : BitVec 8)
    (h : decide (BitVec.truncate 32 3328#64 < (BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) = true) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by
  rw [rawD1W32_eq, trunc32_3328] at h
  exact fun hlt => absurd ((rej12D1W32_ule_3328 b0 b1).mpr hlt) (BitVec.not_le.mpr (of_decide_eq_true h))

theorem rej_d1_lt_of_hi_false (b0 b1 : BitVec 8)
    (h : decide (BitVec.truncate 32 3328#64 < (BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) = false) :
    rej12D1 b0 b1 < mlkemQ := by
  rw [rawD1W32_eq, trunc32_3328] at h
  exact (rej12D1W32_ule_3328 b0 b1).mp (BitVec.not_lt.mp (of_decide_eq_false h))

theorem rej_d1_not_lt_of_uge_true (b0 b1 : BitVec 8)
    (h : decide (BitVec.truncate 32 3329#64 ≤ (BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) = true) :
    ¬ (rej12D1 b0 b1 < mlkemQ) := by
  rw [rawD1W32_eq, trunc32_3329] at h
  exact fun hlt => absurd ((rej12D1W32_ult_3329 b0 b1).mpr hlt) (BitVec.not_lt.mpr (of_decide_eq_true h))

theorem rej_d1_lt_of_uge_false (b0 b1 : BitVec 8)
    (h : decide (BitVec.truncate 32 3329#64 ≤ (BitVec.truncate 32
      (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
        (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))) = false) :
    rej12D1 b0 b1 < mlkemQ := by
  rw [rawD1W32_eq, trunc32_3329] at h
  exact (rej12D1W32_ult_3329 b0 b1).mp (BitVec.not_le.mp (of_decide_eq_false h))

theorem rej_d2_lt_of_ule_true (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) ≤
      BitVec.truncate 32 3328#64) = true) :
    rej12D2 b1 b2 < mlkemQ := by
  rw [rawD2W32_eq, trunc32_3328] at h
  exact (rej12D2W32_ule_3328 b1 b2).mp (of_decide_eq_true h)

theorem rej_d2_not_lt_of_ule_false (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) ≤
      BitVec.truncate 32 3328#64) = false) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  rw [rawD2W32_eq, trunc32_3328] at h
  exact fun hlt => of_decide_eq_false h ((rej12D2W32_ule_3328 b1 b2).mpr hlt)

theorem rej_d2_not_lt_of_hi_true (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32 3328#64 < BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) = true) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  rw [rawD2W32_eq, trunc32_3328] at h
  exact fun hlt => absurd ((rej12D2W32_ule_3328 b1 b2).mpr hlt) (BitVec.not_le.mpr (of_decide_eq_true h))

theorem rej_d2_lt_of_hi_false (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32 3328#64 < BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) = false) :
    rej12D2 b1 b2 < mlkemQ := by
  rw [rawD2W32_eq, trunc32_3328] at h
  exact (rej12D2W32_ule_3328 b1 b2).mp (BitVec.not_lt.mp (of_decide_eq_false h))

theorem rej_d2_not_lt_of_uge_true (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32 3329#64 ≤ BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) = true) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  rw [rawD2W32_eq, trunc32_3329] at h
  exact fun hlt => absurd ((rej12D2W32_ult_3329 b1 b2).mpr hlt) (BitVec.not_lt.mpr (of_decide_eq_true h))

theorem rej_d2_lt_of_uge_false (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32 3329#64 ≤ BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4))) = false) :
    rej12D2 b1 b2 < mlkemQ := by
  rw [rawD2W32_eq, trunc32_3329] at h
  exact (rej12D2W32_ult_3329 b1 b2).mp (BitVec.not_le.mp (of_decide_eq_false h))

theorem rej_d2_lt_of_ult_true (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) <
      BitVec.truncate 32 3329#64) = true) :
    rej12D2 b1 b2 < mlkemQ := by
  rw [rawD2W32_eq, trunc32_3329] at h
  exact (rej12D2W32_ult_3329 b1 b2).mp (of_decide_eq_true h)

theorem rej_d2_not_lt_of_ult_false (b1 b2 : BitVec 8)
    (h : decide (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b1 >>> 4)) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 4)) <
      BitVec.truncate 32 3329#64) = false) :
    ¬ (rej12D2 b1 b2 < mlkemQ) := by
  rw [rawD2W32_eq, trunc32_3329] at h
  exact fun hlt => of_decide_eq_false h ((rej12D2W32_ult_3329 b1 b2).mpr hlt)

abbrev rawD1_64 (b0 b1 : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 b0 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) <<< 8) |||
      (BitVec.zeroExtend 64 b1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) <<< 8))

/-! ## 4. Parametric Triple-Stepping Tactics (`rej_prove_t0`, `rej_prove_t1`, `rej_prove_mid`, `rej_prove_t7`) -/

section MetaRejTactics

open Lean Elab Tactic

private meta def rejMkMidSubgoals (atom atomLen regs : Ident) (wbReg accReg r1 d2Reg : Term) (bLo bMid bHi : Ident)
    (s1Off d2Off s1Br s2Off s1End d2Br : TSyntax `num) (t0E t1E t2E : Term) : TacticM Unit := do
  let onExit := mkIdent `onExit; let pl := mkIdent `pl; let rb0 := mkIdent `rb0; let dq := mkIdent `dq
  let slotPtr := mkIdent `slotPtr; let chunkPtr := mkIdent `chunkPtr
  let sampled := mkIdent `sampled; let rem := mkIdent `rem; let acc := mkIdent `acc
  let hws := mkIdent `hws; let R := mkIdent `R; let post := mkIdent `post
  let hhws := mkIdent `hhws; let hnext := mkIdent `hnext
  let b0 := mkIdent `b0; let b1 := mkIdent `b1; let b2 := mkIdent `b2; let b3 := mkIdent `b3
  let b4 := mkIdent `b4; let b5 := mkIdent `b5; let b6 := mkIdent `b6; let b7 := mkIdent `b7
  let b8 := mkIdent `b8; let b9 := mkIdent `b9; let b10 := mkIdent `b10; let b11 := mkIdent `b11
  let b12 := mkIdent `b12; let b13 := mkIdent `b13; let b14 := mkIdent `b14; let b15 := mkIdent `b15
  let b16 := mkIdent `b16; let b17 := mkIdent `b17; let b18 := mkIdent `b18; let b19 := mkIdent `b19
  let b20 := mkIdent `b20; let b21 := mkIdent `b21; let b22 := mkIdent `b22; let b23 := mkIdent `b23
  let hS1 := mkIdent `hS1; let hD2 := mkIdent `hD2
  evalTactic (← `(tactic| (
    have $hS1 : rej12D1 $bLo $bMid < mlkemQ → ∀ (pst1 : Arm64.PState),
        Reaches $onExit (($pl).atomAddr ($atom).id + BitVec.ofNat 64 $s1Off)
          (CodeAtomLoaded $atom $pl ∗
            regsOwn ($regs $rb0 (BitVec.ofNat 64 $sampled) $slotPtr ($chunkPtr + 11#64)
              $rem ($slotPtr + BitVec.ofNat 64 (2 * $sampled)) (BitVec.ofNat 64 $acc)
              $t0E $t1E $t2E pst1) ∗
            ptsTo $chunkPtr $dq [$b0, $b1, $b2, $b3, $b4, $b5, $b6, $b7, $b8, $b9, $b10, $b11, $b12, $b13, $b14, $b15, $b16, $b17, $b18, $b19, $b20, $b21, $b22, $b23] ∗
            ptsTo $slotPtr .full (packHalfwordsLE $hws) ∗ $R) $post := by
      intro hd1 pst1
      unfold $regs:ident
      refine step_strh_reg_gen $atom $s1Off $r1 $wbReg $accReg $slotPtr $sampled $acc $hws
        (BitVec.ofNat 16 (rej12D1 $bLo $bMid))
        (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d1 $bLo $bMid) rfl rfl (by omega) $hhws ?_
      sym_chunk_steps to $s1Br
      sym_branch hbr2
      · have hd2 := rej_d2_not_lt_of_hi_true $bMid $bHi hbr2
        refine close_rej_step_gen (by simp only [Bool.false_eq_true, ↓reduceIte])
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext false _ _ _ _)
      · have hd2 := rej_d2_lt_of_hi_false $bMid $bHi hbr2
        have hhws1 : (($hws).set ($sampled + $acc) (BitVec.ofNat 16 (rej12D1 $bLo $bMid))).length = 272 := by simp [$hhws:term]
        refine step_strh_reg_gen $atom $s2Off $d2Reg $wbReg $accReg $slotPtr $sampled ($acc + 1)
          (($hws).set ($sampled + $acc) (BitVec.ofNat 16 (rej12D1 $bLo $bMid)))
          (BitVec.ofNat 16 (rej12D2 $bMid $bHi))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $bMid $bHi) rfl (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_add1_ofNat]; rfl) (by omega) hhws1 ?_
        sym_chunk_steps to $s1End
        refine close_rej_step_gen (by simp only [↓reduceIte])
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext true _ _ _ _)
    have $hD2 : ¬ (rej12D1 $bLo $bMid < mlkemQ) → ∀ (pst1 : Arm64.PState),
        Reaches $onExit (($pl).atomAddr ($atom).id + BitVec.ofNat 64 $d2Off)
          (CodeAtomLoaded $atom $pl ∗
            regsOwn ($regs $rb0 (BitVec.ofNat 64 $sampled) $slotPtr ($chunkPtr + 11#64)
              $rem ($slotPtr + BitVec.ofNat 64 (2 * $sampled)) (BitVec.ofNat 64 $acc)
              $t0E $t1E $t2E pst1) ∗
            ptsTo $chunkPtr $dq [$b0, $b1, $b2, $b3, $b4, $b5, $b6, $b7, $b8, $b9, $b10, $b11, $b12, $b13, $b14, $b15, $b16, $b17, $b18, $b19, $b20, $b21, $b22, $b23] ∗
            ptsTo $slotPtr .full (packHalfwordsLE $hws) ∗ $R) $post := by
      intro hd1 pst1
      unfold $regs:ident
      sym_chunk_steps to $d2Br
      sym_branch hbr2
      · have hd2 := rej_d2_lt_of_ule_true $bMid $bHi hbr2
        refine step_strh_reg_gen $atom $s2Off $d2Reg $wbReg $accReg $slotPtr $sampled $acc $hws
          (BitVec.ofNat 16 (rej12D2 $bMid $bHi))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $bMid $bHi) rfl rfl (by omega) $hhws ?_
        sym_chunk_steps to $s1End
        refine close_rej_step_gen (by simp only [↓reduceIte])
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext true _ _ _ _)
      · have hd2 := rej_d2_not_lt_of_ule_false $bMid $bHi hbr2
        refine close_rej_step_gen (by simp only [Bool.false_eq_true, ↓reduceIte])
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext false _ _ _ _))))

elab "rej_prove_t1" ppSpace atom:ident ppSpace atomLen:ident ppSpace regs:ident
    ppSpace wbReg:term:max ppSpace accReg:term:max ppSpace r1:term:max ppSpace d2Reg:term:max
    ppSpace bLo:ident ppSpace bMid:ident ppSpace bHi:ident
    ppSpace s1Off:num ppSpace d2Off:num ppSpace s1Br:num ppSpace s2Off:num ppSpace s1End:num ppSpace d2Br:num ppSpace alt0Br:num
    ppSpace t0E:term:max ppSpace t1E:term:max ppSpace t2E:term:max : tactic => do
  rejMkMidSubgoals atom atomLen regs wbReg accReg r1 d2Reg bLo bMid bHi s1Off d2Off s1Br s2Off s1End d2Br t0E t1E t2E
  let hS1 := mkIdent `hS1; let hD2 := mkIdent `hD2
  evalTactic (← `(tactic| (
    unfold $regs:ident
    sym_chunk_steps to $alt0Br
    sym_branch hbr1
    · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hS1 (rej_d1_lt_of_ule_true $bLo $bMid hbr1) _)
    · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hD2 (rej_d1_not_lt_of_ule_false $bLo $bMid hbr1) _))))

elab "rej_prove_mid" ppSpace atom:ident ppSpace atomLen:ident ppSpace regs:ident
    ppSpace wbReg:term:max ppSpace accReg:term:max ppSpace r1:term:max ppSpace d2Reg:term:max
    ppSpace bLo:ident ppSpace bMid:ident ppSpace bHi:ident
    ppSpace s1Off:num ppSpace d2Off:num ppSpace s1Br:num ppSpace s2Off:num ppSpace s1End:num ppSpace d2Br:num ppSpace alt0Br:num ppSpace alt1Br:num
    ppSpace t0E:term:max ppSpace t1E:term:max ppSpace t2E:term:max : tactic => do
  rejMkMidSubgoals atom atomLen regs wbReg accReg r1 d2Reg bLo bMid bHi s1Off d2Off s1Br s2Off s1End d2Br t0E t1E t2E
  let hS1 := mkIdent `hS1; let hD2 := mkIdent `hD2; let alt := mkIdent `alt
  evalTactic (← `(tactic| (
    cases $alt:ident
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold $regs:ident
      sym_chunk_steps to $alt0Br
      sym_branch hbr1
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hS1 (rej_d1_lt_of_ule_true $bLo $bMid hbr1) _)
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hD2 (rej_d1_not_lt_of_ule_false $bLo $bMid hbr1) _)
    · simp only [↓reduceIte]; unfold $regs:ident
      sym_chunk_steps to $alt1Br
      sym_branch hbr1
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hD2 (rej_d1_not_lt_of_hi_true $bLo $bMid hbr1) _)
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) ($hS1 (rej_d1_lt_of_hi_false $bLo $bMid hbr1) _))))

elab "rej_prove_t0" ppSpace atom:ident ppSpace atomLen:ident ppSpace regs:ident
    ppSpace wbReg:term:max ppSpace accReg:term:max ppSpace d1ImmReg:term:max ppSpace d2Reg:term:max : tactic => do
  let slotPtr := mkIdent `slotPtr; let sampled := mkIdent `sampled
  let hws := mkIdent `hws; let hs := mkIdent `hs; let hhws := mkIdent `hhws
  let hnext := mkIdent `hnext; let b0 := mkIdent `b0; let b1 := mkIdent `b1; let b2 := mkIdent `b2
  evalTactic (← `(tactic| (
    unfold $regs:ident
    sym_chunk_steps to 0x2c
    sym_branch hbr1
    · have hd1 := rej_d1_not_lt_of_uge_true $b0 $b1 hbr1
      sym_chunk_steps to 0x64
      sym_branch hbr2
      · have hd2 := rej_d2_not_lt_of_uge_true $b1 $b2 hbr2
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step, bv64_lsl1_ofNat $sampled $hs]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
      · have hd2 := rej_d2_lt_of_uge_false $b1 $b2 hbr2
        refine step_strh_reg_gen $atom 0x68 $d2Reg $wbReg $accReg $slotPtr $sampled 0 $hws
          (BitVec.ofNat 16 (rej12D2 $b1 $b2))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $b1 $b2) (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat $sampled $hs]; rfl) rfl (by omega) $hhws ?_
        sym_chunk_steps to 0x70
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step, bv64_lsl1_ofNat $sampled $hs]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
    · have hd1 := rej_d1_lt_of_uge_false $b0 $b1 hbr1
      refine step_strh_imm0_gen $atom $d1ImmReg $wbReg $slotPtr $sampled $hws
        (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
        (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat $sampled $hs]; rfl) (trunc16_d1 $b0 $b1) (by omega) $hhws ?_
      have hhws1 : (($hws).set $sampled (BitVec.ofNat 16 (rej12D1 $b0 $b1))).length = 272 := by simp [$hhws:term]
      sym_chunk_steps to 0x48
      sym_branch hbr2
      · have hd2 := rej_d2_lt_of_ult_true $b1 $b2 hbr2
        refine step_strh_reg_gen $atom 0x68 $d2Reg $wbReg $accReg $slotPtr $sampled 1
          (($hws).set $sampled (BitVec.ofNat 16 (rej12D1 $b0 $b1))) (BitVec.ofNat 16 (rej12D2 $b1 $b2))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $b1 $b2) (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_lsl1_ofNat $sampled $hs]; rfl) rfl (by omega) hhws1 ?_
        sym_chunk_steps to 0x70
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step, bv64_lsl1_ofNat $sampled $hs]; simp only [hd1, hd2, ↓reduceIte]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
      · have hd2 := rej_d2_not_lt_of_ult_false $b1 $b2 hbr2
        sym_chunk_steps to 0x70
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step, bv64_lsl1_ofNat $sampled $hs]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _))))

elab "rej_prove_t7" ppSpace atom:ident ppSpace atomLen:ident ppSpace regs:ident
    ppSpace wbReg:term:max ppSpace accReg:term:max ppSpace r1:term:max ppSpace d2Reg:term:max
    ppSpace t0E:term:max ppSpace t1E:term:max ppSpace t2E:term:max : tactic => do
  let onExit := mkIdent `onExit; let pl := mkIdent `pl; let rb0 := mkIdent `rb0; let dq := mkIdent `dq
  let slotPtr := mkIdent `slotPtr; let chunkPtr := mkIdent `chunkPtr
  let sampled := mkIdent `sampled; let rem := mkIdent `rem; let acc := mkIdent `acc
  let hws := mkIdent `hws; let R := mkIdent `R; let post := mkIdent `post
  let hhws := mkIdent `hhws; let hnext := mkIdent `hnext; let alt := mkIdent `alt
  let b0 := mkIdent `b0; let b1 := mkIdent `b1; let b2 := mkIdent `b2; let b3 := mkIdent `b3
  let b4 := mkIdent `b4; let b5 := mkIdent `b5; let b6 := mkIdent `b6; let b7 := mkIdent `b7
  let b8 := mkIdent `b8; let b9 := mkIdent `b9; let b10 := mkIdent `b10; let b11 := mkIdent `b11
  let b12 := mkIdent `b12; let b13 := mkIdent `b13; let b14 := mkIdent `b14; let b15 := mkIdent `b15
  let b16 := mkIdent `b16; let b17 := mkIdent `b17; let b18 := mkIdent `b18; let b19 := mkIdent `b19
  let b20 := mkIdent `b20; let b21 := mkIdent `b21; let b22 := mkIdent `b22; let b23 := mkIdent `b23
  evalTactic (← `(tactic| (
    have hS1 : rej12D1 $b21 $b22 < mlkemQ → ∀ (pst1 : Arm64.PState),
        Reaches $onExit (($pl).atomAddr ($atom).id + 0x2e0#64)
          (CodeAtomLoaded $atom $pl ∗
            regsOwn ($regs $rb0 (BitVec.ofNat 64 $sampled) $slotPtr ($chunkPtr + 11#64)
              $rem ($slotPtr + BitVec.ofNat 64 (2 * $sampled)) (BitVec.ofNat 64 $acc)
              $t0E $t1E $t2E pst1) ∗
            ptsTo $chunkPtr $dq [$b0, $b1, $b2, $b3, $b4, $b5, $b6, $b7, $b8, $b9, $b10, $b11, $b12, $b13, $b14, $b15, $b16, $b17, $b18, $b19, $b20, $b21, $b22, $b23] ∗
            ptsTo $slotPtr .full (packHalfwordsLE $hws) ∗ $R) $post := by
      intro hd1 pst1; unfold $regs:ident
      refine step_strh_reg_gen $atom 0x2e0 $r1 $wbReg $accReg $slotPtr $sampled $acc $hws
        (BitVec.ofNat 16 (rej12D1 $b21 $b22))
        (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
        (trunc16_d1 $b21 $b22) rfl rfl (by omega) $hhws ?_
      sym_chunk_steps to 0x2f4
      sym_branch hbr2
      · have hd2 := rej_d2_not_lt_of_hi_true $b22 $b23 hbr2
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero, bv64_add1_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
      · have hd2 := rej_d2_lt_of_hi_false $b22 $b23 hbr2
        have hhws1 : (($hws).set ($sampled + $acc) (BitVec.ofNat 16 (rej12D1 $b21 $b22))).length = 272 := by simp [$hhws:term]
        refine step_strh_reg_gen $atom 0x2f8 $d2Reg $wbReg $accReg $slotPtr $sampled ($acc + 1)
          (($hws).set ($sampled + $acc) (BitVec.ofNat 16 (rej12D1 $b21 $b22))) (BitVec.ofNat 16 (rej12D2 $b22 $b23))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $b22 $b23) rfl (by dsimp only [AtomSep.MachineRegs.readReg64]; rw [bv64_add1_ofNat]; rfl) (by omega) hhws1 ?_
        sym_chunk_steps to 0x300; sym_step
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_assoc])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, bv64_add_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
    have hD2 : ¬ (rej12D1 $b21 $b22 < mlkemQ) → ∀ (pst1 : Arm64.PState),
        Reaches $onExit (($pl).atomAddr ($atom).id + 0x178#64)
          (CodeAtomLoaded $atom $pl ∗
            regsOwn ($regs $rb0 (BitVec.ofNat 64 $sampled) $slotPtr ($chunkPtr + 11#64)
              $rem ($slotPtr + BitVec.ofNat 64 (2 * $sampled)) (BitVec.ofNat 64 $acc)
              $t0E $t1E $t2E pst1) ∗
            ptsTo $chunkPtr $dq [$b0, $b1, $b2, $b3, $b4, $b5, $b6, $b7, $b8, $b9, $b10, $b11, $b12, $b13, $b14, $b15, $b16, $b17, $b18, $b19, $b20, $b21, $b22, $b23] ∗
            ptsTo $slotPtr .full (packHalfwordsLE $hws) ∗ $R) $post := by
      intro hd1 pst1; unfold $regs:ident
      sym_chunk_steps to 0x184
      sym_branch hbr2
      · have hd2 := rej_d2_not_lt_of_hi_true $b22 $b23 hbr2
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.add_zero]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
      · have hd2 := rej_d2_lt_of_hi_false $b22 $b23 hbr2
        sym_chunk_steps to 0x2f8
        refine step_strh_reg_gen $atom 0x2f8 $d2Reg $wbReg $accReg $slotPtr $sampled $acc $hws
          (BitVec.ofNat 16 (rej12D2 $b22 $b23))
          (by decide) (by rw [$atomLen:term]; omega) rfl (by decide) (by decide) (by decide)
          (trunc16_d2 $b22 $b23) rfl rfl (by omega) $hhws ?_
        sym_chunk_steps to 0x300; sym_step
        refine close_rej_step_gen rfl
          (by rw [rejWrite_triple_step]; simp only [hd1, hd2, ↓reduceIte])
          (by dsimp only [$regs:term]; rw [parseTriple_len_step]; simp only [hd1, hd2, ↓reduceIte, Nat.zero_add, bv64_add1_ofNat]; all_goals first | rfl | (rw [simd_eta]; rfl))
          ($hnext _ _ _ _)
    cases $alt:ident
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold $regs:ident
      sym_chunk_steps to 0x174; sym_branch hbr1
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) (hS1 (rej_d1_lt_of_ule_true $b21 $b22 hbr1) _)
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) (hD2 (rej_d1_not_lt_of_ule_false $b21 $b22 hbr1) _)
    · simp only [↓reduceIte]; unfold $regs:ident
      sym_chunk_steps to 0x2dc; sym_branch hbr1
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) (hD2 (rej_d1_not_lt_of_hi_true $b21 $b22 hbr1) _)
      · exact close_rej_step_gen rfl rfl (by dsimp only [$regs:term]; all_goals first | rfl | (rw [simd_eta]; rfl)) (hS1 (rej_d1_lt_of_hi_false $b21 $b22 hbr1) _))))

end MetaRejTactics

end LibsignalBinary.Proofs.Crypto.MlKem.AutoRejEngine
