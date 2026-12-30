/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs

/-!
# Shared `SampleNTT` Refill Invariant, Rate-Block Lemmas, & `MetaM` Tactics (`Encaps1SampleDefs`)

Shared `+0x2580` refill invariant (`sampleRefillRegs`, `sampleRefillStack`), rate-lane/clamping
lemmas, and `O(N)` `MetaM` tactics (`init_split_uninit_8b0`, `init_split_uninit_36c0`,
`sponge_focus_offs_ext`, `sponge_norm_rate_stores`, `sponge_fold_rate168`, `sponge_free_range`)
used across `Encaps1SampleInit`, `Encaps1SampleRefill`, and `Encaps1SampleRow` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs

open Arm64 (leBytes64 leBytes128)
open AtomSep (MachineRegs SimdRegs SepProp Entails Reaches emp regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs scratchSlot_to_uninit sep_assoc_entails sep_unassoc_entails sep_swap_head sep_swap_pair)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane leBytes64_eq_unpackLane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdZip1_2d simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  leBytes128_zip1_dualLane leBytes128_zip2_dualLane leBytes64_dualLane_lo leBytes64_dualLane_hi keccakExtractRate_21_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 unpackLane64 keccakExtractRate shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE clampSampled shake128BlockAt_length shake128FirstBlocks_length shake128FirstBlocks_three
)

/-! ## 1. Refill Loop Entry (`+0x2580`) Register & Stack Invariant -/

/-- Register file at refill loop header `+0x2580` after `extra` refill iterations (`extra = 0` at init). -/
@[expose] def sampleRefillRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (sA sB sC : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := BitVec.ofNat 64 (r + 1), x19 := pl.atomAddr keccakRcAtom.id,
    x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64, x22 := BitVec.ofNat 64 r,
    x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
    x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64,
    simd := SimdRegs.mk
      (dualLane sC sC 3) rb.simd.v1 (dualLane sA sB 22) (dualLane sA sB 23)
      (dualLane sA sB 24) (dualLane sA sB 14) (dualLane sC sC 18) (dualLane sC sC 21)
      (dualLane sC sC 19) (dualLane sA sB 12) (dualLane sA sB 3) (dualLane sA sB 9)
      (dualLane sA sB 5) (dualLane sC sC 4) (dualLane sA sB 10) (dualLane sA sB 1)
      rb.simd.v16 (dualLane sA sB 21) (dualLane sA sB 0) (dualLane sC sC 24)
      rb.simd.v20 (dualLane sA sB 7) (dualLane sC sC 13) (dualLane sA sB 16)
      (dualLane sA sB 13) (dualLane sA sB 11) (dualLane sA sB 4) (dualLane sA sB 19)
      (dualLane sA sB 8) (dualLane sC sC 22) rb.simd.v30 (dualLane sA sB 18) }

/-- Live `71 × 16`-byte stack slots in `[sp + 0x3f0 .. sp + 0x8b0)` (`46` `ptsTo` + `25` `scratchSlot`) at `+0x2580`. -/
@[expose] def sampleRefillStack (sp : BitVec 64) (sA sB sC : KeccakState) : SepProp :=
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA sB 0)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA sB 5)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA sB 11)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA sB 12)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA sB 6)) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 (dualLane sC sC 21)) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA sB 21)) ∗ ptsTo (sp + 0x4a0#64) .full (leBytes128 (dualLane sC sC 22)) ∗
  scratchSlot (sp + 0x4e0#64) ∗ scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗
  ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sC sC 20)) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x580#64) ∗
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗ ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC sC 0)) ∗
  scratchSlot (sp + 0x5c0#64) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC sC 15)) ∗ scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗ scratchSlot (sp + 0x600#64) ∗ scratchSlot (sp + 0x610#64) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC sC 10)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC sC 6)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sC sC 7)) ∗
  ptsTo (sp + 0x660#64) .full (leBytes128 (dualLane sC sC 2)) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sC sC 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sC sC 3)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sA sB 1)) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC sC 16)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC sC 11)) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC sC 12)) ∗
  scratchSlot (sp + 0x6f0#64) ∗ scratchSlot (sp + 0x710#64) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA sB 15)) ∗
  scratchSlot (sp + 0x730#64) ∗ scratchSlot (sp + 0x740#64) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sC sC 17)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA sB 7)) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sA sB 23)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sA sB 18)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA sB 8)) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA sB 9)) ∗
  scratchSlot (sp + 0x7c0#64) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sC sC 1)) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA sB 2)) ∗ scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane sC sC 14)) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane sC sC 9)) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA sB 19)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA sB 22)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA sB 3)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA sB 14)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sA sB 24)) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA sB 4)) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sC sC 23))

/-! ## 2. Rate-Lane Normalization, 168-Byte Block Folding, Freeing, & Clamping Lemmas -/

theorem leBytes64_lane0_dualLane (s0 s1 : KeccakState) (a : Nat) :
    leBytes64 (lane64 (dualLane s0 s1 a) ⟨0, by decide⟩) = unpackLane64 (s0.getD a 0#64) := by
  simp [lane64_dualLane, leBytes64_eq_unpackLane64]

theorem leBytes64_zext_lane1_dualLane (s0 s1 : KeccakState) (a : Nat) :
    leBytes64 (((lane64 (dualLane s0 s1 a) ⟨1, by decide⟩).zeroExtend 128).truncate 64) =
      unpackLane64 (s1.getD a 0#64) := by
  have ht : ((lane64 (dualLane s0 s1 a) ⟨1, by decide⟩).zeroExtend 128).truncate 64 =
      lane64 (dualLane s0 s1 a) ⟨1, by decide⟩ := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]
  rw [ht]; exact leBytes64_dualLane_hi s0 s1 a

theorem sp_add_split (sp : BitVec 64) (off b imm : Nat) (h : b + imm = off) :
    sp + BitVec.ofNat 64 off = (sp + BitVec.ofNat 64 b) + BitVec.ofNat 64 imm := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem split_uninit_cons {sp addr : BitVec 64} {off mid sz1 sz2 sumSz : Nat} {Rest : SepProp}
    (haddr : sp + BitVec.ofNat 64 off = addr) (hmid : off + sz1 = mid) (hsum : sz1 + sz2 = sumSz)
    (hbnd : sumSz ≤ 2 ^ 64) (hrest : ptsToUninit (sp + BitVec.ofNat 64 mid) sz2 ⊢ Rest) :
    ptsToUninit (sp + BitVec.ofNat 64 off) sumSz ⊢ ptsToUninit addr sz1 ∗ Rest := by
  subst hsum hmid haddr
  rw [ptsToUninit_add hbnd, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact AtomSep.sepConj_mono_right _ hrest

theorem split_uninit_last {sp addr : BitVec 64} {off sz : Nat}
    (haddr : sp + BitVec.ofNat 64 off = addr) :
    ptsToUninit (sp + BitVec.ofNat 64 off) sz ⊢ ptsToUninit addr sz := by
  subst haddr; exact Entails.refl _

theorem split_stp128_gen {sp addr : BitVec 64} {off off16 : Nat} (a b : BitVec 128)
    (ha : sp + BitVec.ofNat 64 off = addr) (h16 : off + 16 = off16) :
    ptsTo addr .full (leBytes128 a ++ leBytes128 b) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
        ptsTo (sp + BitVec.ofNat 64 off16) .full (leBytes128 b) := by
  subst ha h16
  rw [ptsTo_append (by simp), AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.refl _

theorem unpackLane64_len (w : BitVec 64) : (unpackLane64 w).length = 8 := by simp [unpackLane64]

theorem len_append_unpack8 (w : BitVec 64) {rest : List (BitVec 8)} {n m : Nat}
    (hr : rest.length = n) (hsum : 8 + n = m) :
    (unpackLane64 w ++ rest).length = m := by
  subst hsum hr; rw [List.length_append, unpackLane64_len]
theorem norm_zip1_store {sp addr : BitVec 64} {off off8 : Nat}
    (s0 s1 : KeccakState) (k0 k1 : Nat) (ha : sp + BitVec.ofNat 64 off = addr) (h8 : off + 8 = off8) :
    ptsTo addr .full (leBytes128 (simdZip1_2d (dualLane s0 s1 k0) (dualLane s0 s1 k1))) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s0.getD k0 0#64)) ∗
        ptsTo (sp + BitVec.ofNat 64 off8) .full (unpackLane64 (s0.getD k1 0#64)) := by
  subst ha h8
  rw [leBytes128_zip1_dualLane, ptsTo_append (by simp [unpackLane64_len]), unpackLane64_len,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.refl _
theorem norm_zip2_store {sp addr : BitVec 64} {off off8 : Nat}
    (s0 s1 : KeccakState) (k0 k1 : Nat) (ha : sp + BitVec.ofNat 64 off = addr) (h8 : off + 8 = off8) :
    ptsTo addr .full (leBytes128 (simdZip2_2d (dualLane s0 s1 k0) (dualLane s0 s1 k1))) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s1.getD k0 0#64)) ∗
        ptsTo (sp + BitVec.ofNat 64 off8) .full (unpackLane64 (s1.getD k1 0#64)) := by
  subst ha h8
  rw [leBytes128_zip2_dualLane, ptsTo_append (by simp [unpackLane64_len]), unpackLane64_len,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.refl _
theorem norm_lo_trunc_store {sp addr : BitVec 64} {off : Nat}
    (s0 s1 : KeccakState) (k : Nat) (ha : sp + BitVec.ofNat 64 off = addr) :
    ptsTo addr .full (leBytes64 ((dualLane s0 s1 k).truncate 64)) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s0.getD k 0#64)) := by
  subst ha; rw [leBytes64_dualLane_lo]; exact Entails.refl _
theorem norm_lane0_store {sp addr : BitVec 64} {off : Nat}
    (s0 s1 : KeccakState) (k : Nat) (ha : sp + BitVec.ofNat 64 off = addr) :
    ptsTo addr .full (leBytes64 (lane64 (dualLane s0 s1 k) ⟨0, by decide⟩)) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s0.getD k 0#64)) := by
  subst ha; rw [leBytes64_lane0_dualLane]; exact Entails.refl _
theorem norm_lane1_store {sp addr : BitVec 64} {off : Nat}
    (s0 s1 : KeccakState) (k : Nat) (ha : sp + BitVec.ofNat 64 off = addr) :
    ptsTo addr .full (leBytes64 (lane64 (dualLane s0 s1 k) ⟨1, by decide⟩)) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s1.getD k 0#64)) := by
  subst ha; rw [leBytes64_dualLane_hi]; exact Entails.refl _
theorem norm_zext_lane1_store {sp addr : BitVec 64} {off : Nat}
    (s0 s1 : KeccakState) (k : Nat) (ha : sp + BitVec.ofNat 64 off = addr) :
    ptsTo addr .full (leBytes64 (((lane64 (dualLane s0 s1 k) ⟨1, by decide⟩).zeroExtend 128).truncate 64)) ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 (s1.getD k 0#64)) := by
  subst ha; rw [leBytes64_zext_lane1_dualLane]; exact Entails.refl _

theorem merge_ptsTo8_cons {sp : BitVec 64} {off off8 restLen : Nat} {w : BitVec 64} {rest : List (BitVec 8)}
    (hlen : rest.length = restLen) (hbnd : 8 + restLen ≤ 2 ^ 64) (h8 : off + 8 = off8) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 w) ∗
      ptsTo (sp + BitVec.ofNat 64 off8) .full rest ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (unpackLane64 w ++ rest) := by
  subst h8 hlen
  rw [ptsTo_append (by rw [unpackLane64_len]; exact hbnd), unpackLane64_len,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Entails.refl _

theorem keccakExtractRate_21_right (s : KeccakState) :
    keccakExtractRate 21 s =
      unpackLane64 (s.getD 0 0#64) ++ (unpackLane64 (s.getD 1 0#64) ++ (unpackLane64 (s.getD 2 0#64) ++
      (unpackLane64 (s.getD 3 0#64) ++ (unpackLane64 (s.getD 4 0#64) ++ (unpackLane64 (s.getD 5 0#64) ++
      (unpackLane64 (s.getD 6 0#64) ++ (unpackLane64 (s.getD 7 0#64) ++ (unpackLane64 (s.getD 8 0#64) ++
      (unpackLane64 (s.getD 9 0#64) ++ (unpackLane64 (s.getD 10 0#64) ++ (unpackLane64 (s.getD 11 0#64) ++
      (unpackLane64 (s.getD 12 0#64) ++ (unpackLane64 (s.getD 13 0#64) ++ (unpackLane64 (s.getD 14 0#64) ++
      (unpackLane64 (s.getD 15 0#64) ++ (unpackLane64 (s.getD 16 0#64) ++ (unpackLane64 (s.getD 17 0#64) ++
      (unpackLane64 (s.getD 18 0#64) ++ (unpackLane64 (s.getD 19 0#64) ++ unpackLane64 (s.getD 20 0#64)))))))))))))))))))) := by
  simp only [keccakExtractRate_21_eq, List.append_assoc]

theorem finish_rate168 {sp : BitVec 64} {off : Nat} {s : KeccakState} {bs : List (BitVec 8)}
    (heq : keccakExtractRate 21 s = bs) :
    ptsTo (sp + BitVec.ofNat 64 off) .full bs ⊢
      ptsTo (sp + BitVec.ofNat 64 off) .full (keccakExtractRate 21 s) := by
  rw [heq]; exact Entails.refl _

theorem fold_3blocks_504 {sp : BitVec 64} {o0 o1 o2 : Nat} {seed : List (BitVec 8)} {r c : Nat}
    {s1 s2 s3 : KeccakState}
    (hs1 : s1 = sAbs seed r c) (hs2 : s2 = keccakF1600 s1) (hs3 : s3 = keccakF1600 s2)
    (ho1 : o0 + 168 = o1) (ho2 : o0 + 336 = o2) :
    (ptsTo (sp + BitVec.ofNat 64 o0) .full (keccakExtractRate 21 s1) ∗
      (ptsTo (sp + BitVec.ofNat 64 o1) .full (keccakExtractRate 21 s2) ∗
       ptsTo (sp + BitVec.ofNat 64 o2) .full (keccakExtractRate 21 s3))) =
      ptsTo (sp + BitVec.ofNat 64 o0) .full
        (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) 3) := by
  subst hs1 hs2 hs3 ho1 ho2
  let seed34 := seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]
  change (ptsTo (sp + BitVec.ofNat 64 o0) .full (shake128BlockAt seed34 0) ∗
    (ptsTo (sp + BitVec.ofNat 64 (o0 + 168)) .full (shake128BlockAt seed34 1) ∗
     ptsTo (sp + BitVec.ofNat 64 (o0 + 336)) .full (shake128BlockAt seed34 2))) = _
  rw [shake128FirstBlocks_three seed34, List.append_assoc,
      ptsTo_append (by simp [shake128BlockAt_length]), shake128BlockAt_length,
      BitVec.add_assoc, ← BitVec.ofNat_add,
      ptsTo_append (by simp [shake128BlockAt_length]), shake128BlockAt_length,
      BitVec.add_assoc, ← BitVec.ofNat_add, show o0 + 168 + 168 = o0 + 336 by omega]
theorem fold_3blocks_entails {sp : BitVec 64} {o0 o1 o2 : Nat} {seed : List (BitVec 8)} {r c : Nat}
    {s1 s2 s3 : KeccakState} {R : SepProp}
    (hs1 : s1 = sAbs seed r c) (hs2 : s2 = keccakF1600 s1) (hs3 : s3 = keccakF1600 s2)
    (ho1 : o0 + 168 = o1) (ho2 : o0 + 336 = o2) :
    ptsTo (sp + BitVec.ofNat 64 o0) .full (keccakExtractRate 21 s1) ∗
      (ptsTo (sp + BitVec.ofNat 64 o1) .full (keccakExtractRate 21 s2) ∗
       (ptsTo (sp + BitVec.ofNat 64 o2) .full (keccakExtractRate 21 s3) ∗ R)) ⊢
      ptsTo (sp + BitVec.ofNat 64 o0) .full (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) 3) ∗ R := by
  rw [← AtomSep.sepConj_assoc (ptsTo (sp + BitVec.ofNat 64 o1) _ _), ← AtomSep.sepConj_assoc,
      fold_3blocks_504 hs1 hs2 hs3 ho1 ho2]
  exact Entails.refl _

theorem fold_const_slots_entails (sp : BitVec 64) (seed : List (BitVec 8)) (R : SepProp) :
    ptsTo (sp + 0x28#64) .full (leBytes64 (sp + 0xdc8#64)) ∗
      (ptsTo (sp + 0x30#64) .full LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off20Atom.bytes ∗
       (ptsTo (sp + 0x40#64) .full LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off10Atom.bytes ∗
        (ptsToUninit (sp + 0x50#64) 8 ∗
         (ptsTo (sp + 0x58#64) .full (leBytes64 ((sp + 0x8b0#64) + 11#64)) ∗
          (ptsToUninit (sp + 0x60#64) 0xf0 ∗
           (ptsTo (sp + 0x150#64) .full LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off0Atom.bytes ∗
            (Encaps1Prologue.seedDupSlots sp seed ∗ R))))))) ⊢
      Encaps1Prologue.sampleNttConstSlots sp seed ∗ R := by
  unfold Encaps1Prologue.sampleNttConstSlots; sep_perm
theorem free_leBytes128 (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.length_leBytes128 v)
theorem free_leBytes64 (addr : BitVec 64) (v : BitVec 64) :
    ptsTo addr .full (leBytes64 v) ⊢ |==> ptsToUninit addr 8 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes64_length v)
theorem free_packHalfwords272 (addr : BitVec 64) (hws : List (BitVec 16)) (hhws : hws.length = 272) :
    ptsTo addr .full (packHalfwordsLE hws) ⊢ |==> ptsToUninit addr 544 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [hhws])
theorem free_shake128_3 (addr : BitVec 64) (seed34 : List (BitVec 8)) :
    ptsTo addr .full (shake128FirstBlocks seed34 3) ⊢ |==> ptsToUninit addr 504 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (by rw [shake128FirstBlocks_length])
theorem free_shake128_1 (addr : BitVec 64) (seed34 : List (BitVec 8)) (blk : Nat) :
    ptsTo addr .full (shake128BlockAt seed34 blk) ⊢ |==> ptsToUninit addr 168 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (shake128BlockAt_length seed34 blk)

theorem merge_free_last {sp : BitVec 64} {off sz : Nat} {A R : SepProp}
    (h1 : A ⊢ |==> ptsToUninit (sp + BitVec.ofNat 64 off) sz) :
    A ∗ R ⊢ |==> (ptsToUninit (sp + BitVec.ofNat 64 off) sz ∗ R) :=
  Entails.trans (AtomSep.sepConj_mono h1 (AtomSep.bupd_intro R)) (AtomSep.bupd_sepConj _ _)

theorem merge_free_cons {sp : BitVec 64} {off mid sz1 sz2 sumSz : Nat} {A Rest R : SepProp}
    (h1 : A ⊢ |==> ptsToUninit (sp + BitVec.ofNat 64 off) sz1)
    (hrest : Rest ⊢ |==> (ptsToUninit (sp + BitVec.ofNat 64 mid) sz2 ∗ R))
    (hmid : off + sz1 = mid) (hsum : sz1 + sz2 = sumSz) (hbnd : sumSz ≤ 2 ^ 64) :
    A ∗ Rest ⊢ |==> (ptsToUninit (sp + BitVec.ofNat 64 off) sumSz ∗ R) := by
  refine AtomSep.goal_bupd_trans _ _ _
    (Entails.trans (AtomSep.sepConj_mono h1 hrest) (AtomSep.bupd_sepConj _ _))
    (Entails.trans ?_ (AtomSep.bupd_intro _))
  rw [← AtomSep.sepConj_assoc]
  refine AtomSep.sepConj_mono_left _ ?_
  subst hmid hsum
  rw [show sp + BitVec.ofNat 64 (off + sz1) =
        (sp + BitVec.ofNat 64 off) + BitVec.ofNat 64 sz1 by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← ptsToUninit_add hbnd]
  exact Entails.refl _

theorem csel_clampSampled {raw : Nat} (hle : raw ≤ 271) :
    (if decide (255#64 < BitVec.ofNat 64 raw) = true then 256#64 else BitVec.ofNat 64 raw) =
      BitVec.ofNat 64 (clampSampled raw) := by
  unfold clampSampled
  have hiff : (255#64 < BitVec.ofNat 64 raw) ↔ 255 < raw := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  by_cases h : 255 < raw
  · simp [hiff.mpr h, h]
  · simp [show ¬(255#64 < BitVec.ofNat 64 raw) from fun hc => h (hiff.mp hc), h]
theorem clamp_lt256_of_blo {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (BitVec.ofNat 64 raw < 256#64) = true) : clampSampled raw < 256 := by
  have h := of_decide_eq_true hbr; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega
theorem clamp_eq256_of_not_blo {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (BitVec.ofNat 64 raw < 256#64) = false) : clampSampled raw = 256 := by
  have h := of_decide_eq_false hbr; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega
theorem clamp_eq256_of_bhs {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (256#64 ≤ BitVec.ofNat 64 raw) = true) : clampSampled raw = 256 := by
  have h := of_decide_eq_true hbr; simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega
theorem clamp_lt256_of_not_bhs {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (256#64 ≤ BitVec.ofNat 64 raw) = false) : clampSampled raw < 256 := by
  have h := of_decide_eq_false hbr; simp only [BitVec.le_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega
theorem clamp_eq256_of_bhi {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (255#64 < BitVec.ofNat 64 raw) = true) : clampSampled raw = 256 := by
  have h := of_decide_eq_true hbr; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega
theorem clamp_lt256_of_not_bhi {raw : Nat} (hle : raw ≤ 271)
    (hbr : decide (255#64 < BitVec.ofNat 64 raw) = false) : clampSampled raw < 256 := by
  have h := of_decide_eq_false hbr; simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h
  unfold clampSampled; split <;> omega


end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs
