/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `Chain::into_pb` Pure Arithmetic & Relocation Helpers (`ChainIntoPbPure`)

Proves the pure `BitVec 64` magic-multiplier `/ 7` identity, slice byte-roundtrip helpers, and the
`ChainEpochOwn -> ChainEpochPBOwn` header detach/reattach combinators used by `ChainIntoPb` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPbPure

open Arm64
open AtomSep (
  SepProp Entails
  ptsTo ptsToU32
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepConj_mono sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open AtomSep.Pure (
  readSlice readSlice_length leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochDirection ChainEpoch ChainEpochPB
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochDirOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochOwn ChainEpochPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (add_ofNat_bound addr_add_nat_add)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsToU32 relocatable_spqrByteVecOwn
)

/-! ## 1. Pure Arithmetic & `writeSlice`/`readSlice` Shuffle Lemmas -/

theorem intoPb_len_le_max {n : Nat} (hmax : 112 * n ≤ MAX_MALLOC_REQ) :
    decide (BitVec.ofNat 64 n ≤ 0x0124924924924924#64) = true := by
  dsimp only [MAX_MALLOC_REQ] at hmax
  rw [decide_eq_true_iff, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change n ≤ 82351536043346212; omega

theorem ofNat64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem ofNat64_add {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have := hab; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem decide_ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  by_cases h : a < b <;>
    simp only [h, decide_true, decide_false, decide_eq_true_iff, decide_eq_false_iff_not,
      BitVec.lt_def, BitVec.toNat_ofNat] <;> omega

theorem intoPb_umulh_div7 {n : Nat} (hn1 : 1 ≤ n) (hn : n * 112 < 2 ^ 63) :
    ((((BitVec.ofNat 64 (n * 112) - 112#64) >>> 4).zeroExtend 128 *
        (0x2492492492492493#64 : BitVec 64).zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 (n - 1) := by
  have hsub : BitVec.ofNat 64 (n * 112) - 112#64 = BitVec.ofNat 64 ((n - 1) * 112) := by
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, ofNat64_sub (by omega) (by omega)]
    congr 1; omega
  have hshr : (BitVec.ofNat 64 ((n - 1) * 112)) >>> 4 = BitVec.ofNat 64 ((n - 1) * 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    change ((n - 1) * 112) / 16 = (n - 1) * 7; omega
  rw [hsub, hshr]; apply BitVec.eq_of_toNat_eq
  have hm : ((0x2492492492492493#64 : BitVec 64).zeroExtend 128).toNat = 2635249153387078803 := rfl
  have hk : ((BitVec.ofNat 64 ((n - 1) * 7)).zeroExtend 128).toNat = (n - 1) * 7 := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, hk, hm, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul : (n - 1) * 7 * 2635249153387078803 = (n - 1) * 18446744073709551616 + (n - 1) * 5 := by
    omega
  rw [hmul]; omega

theorem leBytes128_w128_slice {bs : List (BitVec 8)} {off len k : Nat}
    (hb : off + len ≤ bs.length) (hk : k + 16 ≤ len) :
    leBytes128 (word128OfBytesLE (readSlice bs off len) k) = readSlice bs (off + k) 16 := by
  have hrl : (readSlice bs off len).length = len := readSlice_length hb
  rw [leBytes128_word128OfBytesLE (by omega)]
  unfold readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

theorem leBytes64_w64_slice {bs : List (BitVec 8)} {off : Nat}
    (hb : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hrl : (readSlice bs off 8).length = 8 := readSlice_length hb
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

/-! ## 2. `ChainEpochOwn -> ChainEpochPBOwn` Header Detach / Reattach Combinators -/

@[expose] def intoPbMapFn (link : ChainEpoch) : ChainEpochPB :=
  { send := some link.send.intoPb, recv := some link.recv.intoPb }

private def DirActive52 (block : BitVec 64 → Nat → SepProp)
    (ced : ChainEpochDirection) (p : BitVec 64) : SepProp :=
  SpqrByteVecOwn block p .full ced.next ∗
  SpqrByteVecOwn block (p + 0x18#64) .full ced.prev.data ∗
  ptsToU32 (p + 0x30#64) .full ced.ctr

private theorem relocatable_dirActive52 (block : BitVec 64 → Nat → SepProp)
    (ced : ChainEpochDirection) : Relocatable 52 (DirActive52 block ced) := by
  have hraw : Relocatable (24 + (24 + 4)) (fun p =>
      SpqrByteVecOwn block p .full ced.next ∗
        (SpqrByteVecOwn block (p + BitVec.ofNat 64 24) .full ced.prev.data ∗
          ptsToU32 (p + BitVec.ofNat 64 24 + BitVec.ofNat 64 24) .full ced.ctr)) :=
    (relocatable_spqrByteVecOwn block ced.next).seq
      ((relocatable_spqrByteVecOwn block ced.prev.data).seq
        (relocatable_ptsToU32 ced.ctr))
  refine Relocatable.congr (fun p _ => ?_) hraw
  unfold DirActive52
  rw [addr_add_nat_add p 24 24]
  exact ⟨Entails.rfl, Entails.rfl⟩

private theorem ptsTo_epoch112_eq (p : BitVec 64) {bsS padS bsR padR : List (BitVec 8)}
    (hbsS : bsS.length = 52) (hps : padS.length = 4)
    (hbsR : bsR.length = 52) (hpr : padR.length = 4) :
    (ptsTo p .full bsS ∗ ptsTo (p + 0x34#64) .full padS ∗
      ptsTo (p + 0x38#64) .full bsR ∗ ptsTo (p + 0x38#64 + 0x34#64) .full padR) =
    ptsTo p .full (bsS ++ padS ++ bsR ++ padR) := by
  rw [List.append_assoc, List.append_assoc,
    ptsTo_append (by simp [hbsS, hps, hbsR, hpr]), hbsS,
    show BitVec.ofNat 64 52 = 0x34#64 from rfl,
    ptsTo_append (by simp [hps, hbsR, hpr]), hps,
    show p + 0x34#64 + BitVec.ofNat 64 4 = p + 0x38#64 from addr_add_nat_add p 52 4,
    ptsTo_append (by simp [hbsR, hpr]), hbsR,
    show BitVec.ofNat 64 52 = 0x34#64 from rfl]

theorem epoch_intoPb_detach (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (ep : ChainEpoch) (hsrc : src.toNat + 112 ≤ 2 ^ 64) :
    ChainEpochOwn block src .full ep ⊢
      ∃ₛ (bsS padS bsR padR : List (BitVec 8)) (H : SepProp),
        ⌜bsS.length = 52 ∧ padS.length = 4 ∧ bsR.length = 52 ∧ padR.length = 4 ∧
          (∀ (dst : BitVec 64) (nPadS nPadR : List (BitVec 8)),
            dst.toNat + 112 ≤ 2 ^ 64 → nPadS.length = 4 → nPadR.length = 4 →
            (ptsTo dst .full (bsS ++ nPadS ++ bsR ++ nPadR) ∗ H) ⊢
              ChainEpochPBOwn block dst .full (intoPbMapFn ep))⌝ ∗
        ptsTo src .full (bsS ++ padS ++ bsR ++ padR) ∗ H := by
  unfold ChainEpochOwn ChainEpochDirOwn intoPbMapFn
  apply pure_sepConj_elim_left; intro _
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro padS
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro padR
  have hrelS := relocatable_dirActive52 block ep.send src (by omega)
  have hrelR := relocatable_dirActive52 block ep.recv (src + 0x38#64)
    (add_ofNat_bound (n1 := 56) (n2 := 52) (by omega))
  refine Entails.trans (by unfold DirActive52; sep_cancel <;> omega :
      _ ⊢ ⌜padS.length = 4⌝ ∗ ⌜padR.length = 4⌝ ∗
          DirActive52 block ep.send src ∗ DirActive52 block ep.recv (src + 0x38#64) ∗
          ptsTo (src + 0x34#64) .full padS ∗ ptsTo (src + 0x38#64 + 0x34#64) .full padR) ?_
  apply pure_sepConj_elim_left; intro hps
  apply pure_sepConj_elim_left; intro hpr
  refine Entails.trans (sepConj_mono hrelS (sepConj_mono hrelR Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bsS
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro Hs
  rw [sepConj_comm, sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro bsR
  rw [sepExists_sepConj_left, sepExists_sepConj_left]; apply sepExists_elim; intro Hr
  let φS := bsS.length = 52 ∧
    ∀ dst : BitVec 64, dst.toNat + 52 ≤ 2 ^ 64 → (ptsTo dst .full bsS ∗ Hs) ⊢ DirActive52 block ep.send dst
  let φR := bsR.length = 52 ∧
    ∀ dst : BitVec 64, dst.toNat + 52 ≤ 2 ^ 64 → (ptsTo dst .full bsR ∗ Hr) ⊢ DirActive52 block ep.recv dst
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜φS⌝ ∗ ⌜φR⌝ ∗
        ((ptsTo src .full bsS ∗ ptsTo (src + 0x34#64) .full padS ∗
          ptsTo (src + 0x38#64) .full bsR ∗ ptsTo (src + 0x38#64 + 0x34#64) .full padR) ∗
          (Hs ∗ Hr))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hbsS, hrecS⟩
  apply pure_sepConj_elim_left; rintro ⟨hbsR, hrecR⟩
  rw [ptsTo_epoch112_eq src hbsS hps hbsR hpr]
  apply Entails.trans _ (sepExists_intro _ bsS)
  apply Entails.trans _ (sepExists_intro _ padS)
  apply Entails.trans _ (sepExists_intro _ bsR)
  apply Entails.trans _ (sepExists_intro _ padR)
  apply Entails.trans _ (sepExists_intro _ (Hs ∗ Hr))
  refine pure_sepConj_intro_left ⟨hbsS, hps, hbsR, hpr, ?_⟩ Entails.rfl
  intro dst nPadS nPadR hdst hnps hnpr
  rw [← ptsTo_epoch112_eq dst hbsS hnps hbsR hnpr]
  have hdstR : (dst + 0x38#64).toNat + 56 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 56) (n2 := 56) hdst
  have hs_out := hrecS dst (by omega)
  have hr_out := hrecR (dst + 0x38#64) (by omega)
  unfold ChainEpochPBOwn OptEpochDirectionPBOwn EpochDirectionPBOwn ChainEpochDirection.intoPb
  unfold DirActive52 at hs_out hr_out
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo dst .full bsS ∗ Hs) ∗ ptsTo (dst + 0x34#64) .full nPadS) ∗
        ((ptsTo (dst + 0x38#64) .full bsR ∗ Hr) ∗ ptsTo (dst + 0x38#64 + 0x34#64) .full nPadR)) ?_
  refine sepConj_mono ?_ ?_
  · refine Entails.trans (sepConj_mono hs_out Entails.rfl) ?_
    apply Entails.trans _ (sepExists_intro _ nPadS)
    exact pure_sepConj_intro_left ⟨by omega, hnps⟩ (by sep_cancel)
  · refine Entails.trans (sepConj_mono hr_out Entails.rfl) ?_
    apply Entails.trans _ (sepExists_intro _ nPadR)
    exact pure_sepConj_intro_left ⟨hdstR, hnpr⟩ (by sep_cancel)

end LibsignalBinary.Proofs.Spqr.ChainIntoPbPure
