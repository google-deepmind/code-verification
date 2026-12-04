/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::decode_state` Tag 3 Helpers (`ProtoDecodeStateTag3Base`)

Proves `v1StatePBOwn_peek_word0` (`w0 + 3 ≠ 0`), `224`-byte NEON `q`-word split/join helpers
(`ptsTo_224_q128`, `ptsTo_224_of_stp`, `uninit_224_stp`), stack scratch split/join helpers, and the
`0x5e8..0x63c` `V1State` `.ok` install block `tag3_none_install5e8` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step
  bupd_frame_r length_leBytes64 length_leBytes128)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType RECURSION_LIMIT)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom ProstSubCursorOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU TopLoopBudgetU
  DecodeStateCoreRegs pqMaxVecLen pqChainLinksLen)

/-! ## 1. `V1StatePBOwn` Word-0 Niche Non-Collision (`w0 + 3 ≠ 0`) & 224-Byte `q`-Word Split/Join -/

private theorem peek_u64 {ptr : BitVec 64} {w0 : BitVec 64} {R P : SepProp}
    (hneq : w0 + 3#64 ≠ 0#64) (hre : (ptsToU64 ptr .full w0 ∗ R) ⊢ P) :
    (ptsToU64 ptr .full w0 ∗ R) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ R)
  exact pure_sepConj_intro_left ⟨hneq, hre⟩ Entails.rfl

private theorem cap_lt_pow63_add3_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 3#64 ≠ 0#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h3, h0,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem spqrByteVecOwn_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) {Tail P : SepProp}
    (hre : (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢ P) :
    (SpqrByteVecOwn block ptr .full bs ∗ Tail) ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ P)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  conv_lhs => unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
  rw [sepConj_assoc]
  refine peek_u64 (cap_lt_pow63_add3_ne_zero hp.2.2.1) (Entails.trans ?_ hre)
  rw [← sepConj_assoc]; apply sepConj_mono_left
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hp Entails.rfl

/-- Every `V1StatePBOwn` starts with a 64-bit word `w0` satisfying `w0 + 3#64 ≠ 0#64`, so
`cmn x8, #0x3` at `0x144` is always false when `curM.inner = some (.v1 v0)`. -/
theorem v1StatePBOwn_peek_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (v : V1State) :
    V1StatePBOwn block ptr .full v ⊢
      ∃ₛ w : BitVec 64, ∃ₛ Rest : SepProp,
        ⌜w + 3#64 ≠ 0#64 ∧ ((ptsToU64 ptr .full w ∗ Rest) ⊢ V1StatePBOwn block ptr .full v)⌝ ∗
        ptsToU64 ptr .full w ∗ Rest := by
  rcases hin : v.innerState with _ | st
  · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
    refine peek_u64 (by decide) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp Entails.rfl
  · rcases st with ku | ks | hs | cr | escr | nhr | hr | cs | ercs | ca | c2s
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; rw [hin]; dsimp only
      apply pure_sepConj_elim_left; intro hb_e0
      rcases huc : cs.uc with _ | u
      · dsimp only [OptUnchunkedCt1SentPBOwn]
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro tail
        simp only [sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
        refine peek_u64 (by decide) ?_
        refine Entails.trans ?_ (pure_sepConj_intro_left hb_e0 Entails.rfl)
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hp Entails.rfl
      · dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hb_80
        rw [sepConj_assoc]
        refine spqrByteVecOwn_peek_word0 block ptr u.hdr ?_
        refine Entails.trans ?_ (pure_sepConj_intro_left hb_e0 Entails.rfl)
        rw [← sepConj_assoc]
        exact pure_sepConj_intro_left hb_80 Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    · dsimp only [V1StatePBOwn]; rw [hin]; dsimp only
      apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro hp
      refine peek_u64 (by decide) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl

private theorem split_pts_16 (p : BitVec 64) (xs : List (BitVec 8))
    (h16 : 16 ≤ xs.length) (hlt : xs.length < 2 ^ 64) :
    ptsTo p .full xs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE xs 0)) ∗
       ptsTo (p + 0x10#64) .full (xs.drop 16)) := by
  have htake : leBytes128 (word128OfBytesLE xs 0) = xs.take 16 := by
    simpa using leBytes128_word128OfBytesLE (xs := xs) (off := 0) h16
  conv_lhs => rw [← List.take_append_drop 16 xs, ← htake]
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE xs 0)) (bs2 := xs.drop 16)
    (by rw [length_leBytes128, List.length_drop]; omega)
  rw [length_leBytes128] at h; exact h

private theorem ptsTo_112_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 112) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE (bs.drop 80) 0)) ∗
       ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE (bs.drop 96) 0))) := by
  have s0 := split_pts_16 p bs (by omega) (by omega)
  have s1 := split_pts_16 (p + 0x10#64) (bs.drop 16) (by simp [hbs]) (by simp [hbs])
  have s2 := split_pts_16 (p + 0x20#64) (bs.drop 32) (by simp [hbs]) (by simp [hbs])
  have s3 := split_pts_16 (p + 0x30#64) (bs.drop 48) (by simp [hbs]) (by simp [hbs])
  have s4 := split_pts_16 (p + 0x40#64) (bs.drop 64) (by simp [hbs]) (by simp [hbs])
  have s5 := split_pts_16 (p + 0x50#64) (bs.drop 80) (by simp [hbs]) (by simp [hbs])
  have hlast : bs.drop 96 = leBytes128 (word128OfBytesLE (bs.drop 96) 0) := by
    rw [leBytes128_word128OfBytesLE (xs := bs.drop 96) (off := 0) (by simp [hbs]),
        List.drop_zero, List.take_of_length_le (by simp [hbs])]
  rw [List.drop_drop, show 16 + 16 = 32 from rfl, BitVec.add_assoc, show (0x10#64 + 0x10#64 : BitVec 64) = 0x20#64 from rfl] at s1
  rw [List.drop_drop, show 32 + 16 = 48 from rfl, BitVec.add_assoc, show (0x20#64 + 0x10#64 : BitVec 64) = 0x30#64 from rfl] at s2
  rw [List.drop_drop, show 48 + 16 = 64 from rfl, BitVec.add_assoc, show (0x30#64 + 0x10#64 : BitVec 64) = 0x40#64 from rfl] at s3
  rw [List.drop_drop, show 64 + 16 = 80 from rfl, BitVec.add_assoc, show (0x40#64 + 0x10#64 : BitVec 64) = 0x50#64 from rfl] at s4
  rw [List.drop_drop, show 80 + 16 = 96 from rfl, BitVec.add_assoc, show (0x50#64 + 0x10#64 : BitVec 64) = 0x60#64 from rfl, hlast] at s5
  rw [s0, s1, s2, s3, s4, s5]

@[expose] def qChunk (bs : List (BitVec 8)) (i : Nat) : BitVec 128 :=
  word128OfBytesLE (bs.drop (16 * i)) 0

theorem ptsTo_224_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 224) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (qChunk bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (qChunk bs 1)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (qChunk bs 3)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (qChunk bs 5)) ∗
       ptsTo (p + 0x60#64) .full (leBytes128 (qChunk bs 6)) ∗
       ptsTo (p + 0x70#64) .full (leBytes128 (qChunk bs 7)) ∗
       ptsTo (p + 0x80#64) .full (leBytes128 (qChunk bs 8)) ∗
       ptsTo (p + 0x90#64) .full (leBytes128 (qChunk bs 9)) ∗
       ptsTo (p + 0xa0#64) .full (leBytes128 (qChunk bs 10)) ∗
       ptsTo (p + 0xb0#64) .full (leBytes128 (qChunk bs 11)) ∗
       ptsTo (p + 0xc0#64) .full (leBytes128 (qChunk bs 12)) ∗
       ptsTo (p + 0xd0#64) .full (leBytes128 (qChunk bs 13))) := by
  have h112_a : (bs.take 112).length = 112 := by simp [hbs]
  have h112_b : (bs.drop 112).length = 112 := by simp [hbs]
  have hsplit : ptsTo p .full bs =
      (ptsTo p .full (bs.take 112) ∗ ptsTo (p + 0x70#64) .full (bs.drop 112)) := by
    conv_lhs => rw [← List.take_append_drop 112 bs]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := bs.take 112) (bs2 := bs.drop 112) (by omega)
    rw [h112_a] at h; exact h
  have ha := ptsTo_112_q128 p (bs.take 112) h112_a
  have hb := ptsTo_112_q128 (p + 0x70#64) (bs.drop 112) h112_b
  have ht (k : Nat) (hk : k + 16 ≤ 112) :
      leBytes128 (word128OfBytesLE ((bs.take 112).drop k) 0) =
        leBytes128 (word128OfBytesLE (bs.drop k) 0) := by
    rw [leBytes128_word128OfBytesLE (by simp [hbs]; omega),
        leBytes128_word128OfBytesLE (by simp [hbs]; omega),
        List.drop_zero, List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [show leBytes128 (word128OfBytesLE (bs.take 112) 0) = leBytes128 (qChunk bs 0) from ht 0 (by decide),
      ht 16 (by decide), ht 32 (by decide), ht 48 (by decide),
      ht 64 (by decide), ht 80 (by decide), ht 96 (by decide)] at ha
  simp only [List.drop_drop, BitVec.add_assoc] at hb
  rw [hsplit, ha, hb]; dsimp only [qChunk, List.drop_zero]
  simp only [sepConj_assoc]; rfl

theorem ptsTo_224_of_stp (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 224) :
    (ptsTo p .full (leBytes128 (qChunk bs 0) ++ leBytes128 (qChunk bs 1)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (qChunk bs 2) ++ leBytes128 (qChunk bs 3)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (qChunk bs 4) ++ leBytes128 (qChunk bs 5)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (qChunk bs 6) ++ leBytes128 (qChunk bs 7)) ∗
     ptsTo (p + 0x80#64) .full (leBytes128 (qChunk bs 8) ++ leBytes128 (qChunk bs 9)) ∗
     ptsTo (p + 0xa0#64) .full (leBytes128 (qChunk bs 10) ++ leBytes128 (qChunk bs 11)) ∗
     ptsTo (p + 0xc0#64) .full (leBytes128 (qChunk bs 12) ++ leBytes128 (qChunk bs 13))) =
    ptsTo p .full bs := by
  have jp (q : BitVec 64) (a b : BitVec 128) :
      ptsTo q .full (leBytes128 a ++ leBytes128 b) =
        (ptsTo q .full (leBytes128 a) ∗ ptsTo (q + 0x10#64) .full (leBytes128 b)) := by
    have h := ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b)
      (by rw [length_leBytes128, length_leBytes128]; decide)
    rw [length_leBytes128] at h; exact h
  rw [jp p, jp (p + 0x20#64), jp (p + 0x40#64), jp (p + 0x60#64),
      jp (p + 0x80#64), jp (p + 0xa0#64), jp (p + 0xc0#64)]
  simp only [BitVec.add_assoc, sepConj_assoc]
  exact (ptsTo_224_q128 p bs hbs).symm

theorem uninit_224_stp (p : BitVec 64) :
    ptsToUninit p 224 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 0x20#64) 32 ∗ ptsToUninit (p + 0x40#64) 32 ∗
       ptsToUninit (p + 0x60#64) 32 ∗ ptsToUninit (p + 0x80#64) 32 ∗
       ptsToUninit (p + 0xa0#64) 32 ∗ ptsToUninit (p + 0xc0#64) 32) := by
  have m0 := (ptsToUninit_merge_step (base := p) (m := 32) (n := 192) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := p + 0x20#64) (m := 32) (n := 160) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := p + 0x40#64) (m := 32) (n := 128) (by decide)).symm
  have m3 := (ptsToUninit_merge_step (base := p + 0x60#64) (m := 32) (n := 96) (by decide)).symm
  have m4 := (ptsToUninit_merge_step (base := p + 0x80#64) (m := 32) (n := 64) (by decide)).symm
  have m5 := (ptsToUninit_merge_step (base := p + 0xa0#64) (m := 32) (n := 32) (by decide)).symm
  rw [show (32 + 192 : Nat) = 224 from rfl] at m0
  rw [BitVec.add_assoc, show (0x20#64 + 32#64 : BitVec 64) = 0x40#64 from rfl, show (32 + 160 : Nat) = 192 from rfl] at m1
  rw [BitVec.add_assoc, show (0x40#64 + 32#64 : BitVec 64) = 0x60#64 from rfl, show (32 + 128 : Nat) = 160 from rfl] at m2
  rw [BitVec.add_assoc, show (0x60#64 + 32#64 : BitVec 64) = 0x80#64 from rfl, show (32 + 96 : Nat) = 128 from rfl] at m3
  rw [BitVec.add_assoc, show (0x80#64 + 32#64 : BitVec 64) = 0xa0#64 from rfl, show (32 + 64 : Nat) = 96 from rfl] at m4
  rw [BitVec.add_assoc, show (0xa0#64 + 32#64 : BitVec 64) = 0xc0#64 from rfl] at m5
  have m5' : ptsToUninit (p + 0xa0#64) 64 = ptsToUninit (p + 0xa0#64) 32 ∗ ptsToUninit (p + 0xc0#64) 32 := m5
  rw [m0, m1, m2, m3, m4, m5']

/-! ## 2. Callee-Saved Preservation, Stack Splitting, & `0x5e8..0x63c` Install -/

abbrev trunc64 := @BitVec.truncate 128 64

theorem core_step {rb0 rb : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) (rb' : MachineRegs)
    (hsp : rb'.sp = rb.sp := by rfl) (hx29 : rb'.x29 = rb.x29 := by rfl)
    (hx19 : rb'.x19 = rb.x19 := by rfl) (hx21 : rb'.x21 = rb.x21 := by rfl)
    (hx22 : rb'.x22 = rb.x22 := by rfl) (hx23 : rb'.x23 = rb.x23 := by rfl)
    (hx24 : rb'.x24 = rb.x24 := by rfl) (hx26 : rb'.x26 = rb.x26 := by rfl)
    (hx28 : rb'.x28 = rb.x28 := by rfl)
    (hv8 : trunc64 rb'.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hd9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hd10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hd11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hd12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hd13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hd14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hd15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rb' sretPtr := by
  rcases h with ⟨hsp0, hx290, hx190, hx210, hx220, hx230, hx240, hx260, hx280, hv80, h9⟩
  exact ⟨hsp.trans hsp0, hx29.trans hx290, hx19.trans hx190, hx21.trans hx210,
    hx22.trans hx220, hx23.trans hx230, hx24.trans hx240, hx26.trans hx260,
    hx28.trans hx280, hv8.trans hv80,
    ⟨hd9.trans h9.1, hd10.trans h9.2.1, hd11.trans h9.2.2.1, hd12.trans h9.2.2.2.1,
     hd13.trans h9.2.2.2.2.1, hd14.trans h9.2.2.2.2.2.1, hd15.trans h9.2.2.2.2.2.2⟩⟩

theorem core_call {rb0 rb rb_call rb_ret : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) (rbCur : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : DecodeStateCoreRegs rb0 rb_call sretPtr)
    (hsp : rbCur.sp = rb_ret.sp := by rfl) (hx29 : rbCur.x29 = rb_ret.x29 := by rfl)
    (hx19 : rbCur.x19 = rb_ret.x19 := by rfl) (hx21 : rbCur.x21 = rb_ret.x21 := by rfl)
    (hx22 : rbCur.x22 = rb_ret.x22 := by rfl) (hx23 : rbCur.x23 = rb_ret.x23 := by rfl)
    (hx24 : rbCur.x24 = rb_ret.x24 := by rfl) (hx26 : rbCur.x26 = rb_ret.x26 := by rfl)
    (hx28 : rbCur.x28 = rb_ret.x28 := by rfl)
    (hv8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rbCur sretPtr := by
  let _ := h
  exact core_step (hpre.of_sym_call rb_ret hcs) rbCur hsp hx29 hx19 hx21 hx22 hx23 hx24 hx26 hx28
    (congrArg trunc64 hv8) (congrArg trunc64 hd9) (congrArg trunc64 hd10) (congrArg trunc64 hd11)
    (congrArg trunc64 hd12) (congrArg trunc64 hd13) (congrArg trunc64 hd14) (congrArg trunc64 hd15)

theorem split_scratch_250 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 224 ∗ ptsToUninit (sp + 0x3a0#64) 8 ∗
       ptsToUninit (sp + 0x3a8#64) 0x80 ∗ ptsToUninit (sp + 0x428#64) 8 ∗
       ptsToUninit (sp + 0x430#64) 216 ∗ ptsToUninit (sp + 0x508#64) 8) := by
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 224) (n := 368) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0x3a0#64) (m := 8) (n := 360) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := sp + 0x3a8#64) (m := 0x80) (n := 232) (by decide)).symm
  have m3 := (ptsToUninit_merge_step (base := sp + 0x428#64) (m := 8) (n := 224) (by decide)).symm
  have m4 := (ptsToUninit_merge_step (base := sp + 0x430#64) (m := 216) (n := 8) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + 224#64 : BitVec 64) = 0x3a0#64 from rfl] at m0
  rw [BitVec.add_assoc, show (0x3a0#64 + 8#64 : BitVec 64) = 0x3a8#64 from rfl] at m1
  rw [BitVec.add_assoc, show (0x3a8#64 + 128#64 : BitVec 64) = 0x428#64 from rfl] at m2
  rw [BitVec.add_assoc, show (0x428#64 + 8#64 : BitVec 64) = 0x430#64 from rfl] at m3
  rw [BitVec.add_assoc, show (0x430#64 + 216#64 : BitVec 64) = 0x508#64 from rfl] at m4
  change ptsToUninit (sp + 0x2c0#64) (224 + 368) = _
  rw [m0, show (368 : Nat) = 8 + 360 from rfl, m1, show (360 : Nat) = 0x80 + 232 from rfl, m2,
      show (232 : Nat) = 8 + 224 from rfl, m3, show (224 : Nat) = 216 + 8 from rfl, m4]

theorem join_scratch_250 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x2c0#64) 224 ∗ ptsToUninit (sp + 0x3a0#64) 8 ∗
     ptsToUninit (sp + 0x3a8#64) 0x80 ∗ ptsToUninit (sp + 0x428#64) 224 ∗
     ptsToUninit (sp + 0x508#64) 8) =
    ptsToUninit (sp + 0x2c0#64) 0x250 := by
  have m3 := (ptsToUninit_merge_step (base := sp + 0x428#64) (m := 8) (n := 216) (by decide)).symm
  rw [BitVec.add_assoc, show (0x428#64 + 8#64 : BitVec 64) = 0x430#64 from rfl] at m3
  rw [show (224 : Nat) = 8 + 216 from rfl, m3]; simp only [sepConj_assoc]
  exact (split_scratch_250 sp).symm

/-- Helper for `0x5e8..0x63c -> 0x640` installing the newly decoded `V1State` (`224` B) from
`sp + 0x428` into `sp + 0x1e0` when `curM.inner = none`. -/
theorem tag3_none_install5e8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs _cur rest : List (BitVec 8)) (wt : WireType) (curM : PqRatchetState)
    (physAvail slotsAvail : Nat) (R : SepProp) (post : BitVec 64 → SepProp)
    (rb0 rb : MachineRegs)
    (v' : V1State) (rest' rawV1 : List (BitVec 8)) (Hv1 : SepProp) (pa' sa' : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hmf : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
      .ok ({ curM with inner := some (.v1 v') }, rest'))
    (hrest'_le : rest'.length ≤ rest.length)
    (hrest'_drop : rest' = rest.drop (rest.length - rest'.length))
    (hvec_le : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤
      pqMaxVecLen curM + rest.length)
    (hbud' : TopLoopBudgetU deps bs physAvail slotsAvail { curM with inner := some (.v1 v') } rest' pa' sa')
    (hraw_len : rawV1.length = 224)
    (hraw_rebuild : ∀ dst : BitVec 64, dst.toNat + 224 ≤ 2 ^ 64 →
      (ptsTo dst .full rawV1 ∗ Hv1) ⊢ V1StatePBOwn block dst .full v')
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx25 : rb.x25 = 8#64) (hx0 : rb.x0 = 0#64)
    (hok_cont :
      let sp := rb0.sp - 0x580#64
      ∀ (nextM : PqRatchetState) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb' : MachineRegs),
        PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .ok (nextM, rest') →
        rest'.length ≤ rest.length →
        rest' = rest.drop (rest.length - rest'.length) →
        pqMaxVecLen nextM + rest'.length ≤ pqMaxVecLen curM + rest.length →
        pqChainLinksLen nextM = pqChainLinksLen curM →
        DecodeStateCoreRegs rb0 rb' sretPtr →
        rb'.x25 = 8#64 →
        TopLoopBudgetU deps bs physAvail slotsAvail nextM rest' pa' sa' →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x640#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
            ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
            ptsTo dataPtr dq bs ∗
            PqRatchetStatePBOwn block (sp + 0x160#64) .full nextM ∗
            ptsToUninit (sp + 0x2c0#64) 0x250 ∗
            heap pa' sa' ∗ R)
          post) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x5e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗
        OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
        OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
        ptsToUninit (sp + 0x1e0#64) 224 ∗
        ptsTo (sp + 0x2c0#64) .full rawV1 ∗
        ptsToU64 (sp + 0x3a0#64) .full (sp + 0x1e0#64) ∗
        ptsToUninit (sp + 0x3a8#64) 0x80 ∗
        ptsTo (sp + 0x428#64) .full rawV1 ∗
        Hv1 ∗
        ptsToUninit (sp + 0x508#64) 8 ∗
        heap pa' sa' ∗ R)
      post := by
  intro sp
  have _hcode := deps.h_code_ds
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_b)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hb160 : (sp + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb1e0 : (sp + 0x1e0#64).toNat + 224 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hx29_sp : rb0.sp - 0x60#64 = sp + 0x520#64 := by
    dsimp only [sp]; bv_omega
  have hrb_sp := hcore.1; have hrb_x29 := hcore.2.1.trans hx29_sp
  have hrb_x24 := hcore.2.2.2.2.2.2.1
  have hrb_eq : rb = { rb with sp := sp, x0 := 0#64, x24 := sp + 0x1e0#64, x29 := sp + 0x520#64 } := by
    cases rb; dsimp only [sp] at hrb_sp hrb_x29 hrb_x24 ⊢
    subst hrb_sp hrb_x29 hrb_x24 hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sep_rw [Entails.of_eq (ptsTo_224_q128 (sp + 0x428#64) rawV1 hraw_len),
          Entails.of_eq (uninit_224_stp (sp + 0x1e0#64))]
  simp only [BitVec.add_assoc]
  sym_steps to 0x63c
  sym_branch hcbnz_ok
  sym_bind_regs rb640
  have hcore640 : DecodeStateCoreRegs rb0 rb640 sretPtr :=
    core_step hcore rb640 (hsp := hrb_sp.symm)
      (hx29 := hx29_sp.symm.trans hcore.2.1.symm) (hx24 := hrb_x24.symm)
  have hj_src :
      (ptsTo (sp + 0x428#64) .full (leBytes128 (qChunk rawV1 0)) ∗
       ptsTo (sp + 0x438#64) .full (leBytes128 (qChunk rawV1 1)) ∗
       ptsTo (sp + 0x448#64) .full (leBytes128 (qChunk rawV1 2)) ∗
       ptsTo (sp + 0x458#64) .full (leBytes128 (qChunk rawV1 3)) ∗
       ptsTo (sp + 0x468#64) .full (leBytes128 (qChunk rawV1 4)) ∗
       ptsTo (sp + 0x478#64) .full (leBytes128 (qChunk rawV1 5)) ∗
       ptsTo (sp + 0x488#64) .full (leBytes128 (qChunk rawV1 6)) ∗
       ptsTo (sp + 0x498#64) .full (leBytes128 (qChunk rawV1 7)) ∗
       ptsTo (sp + 0x4a8#64) .full (leBytes128 (qChunk rawV1 8)) ∗
       ptsTo (sp + 0x4b8#64) .full (leBytes128 (qChunk rawV1 9)) ∗
       ptsTo (sp + 0x4c8#64) .full (leBytes128 (qChunk rawV1 10)) ∗
       ptsTo (sp + 0x4d8#64) .full (leBytes128 (qChunk rawV1 11)) ∗
       ptsTo (sp + 0x4e8#64) .full (leBytes128 (qChunk rawV1 12)) ∗
       ptsTo (sp + 0x4f8#64) .full (leBytes128 (qChunk rawV1 13))) =
      ptsTo (sp + 0x428#64) .full rawV1 := by
    have h := (ptsTo_224_q128 (sp + 0x428#64) rawV1 hraw_len).symm
    simp only [BitVec.add_assoc] at h; exact h
  have hj_dst :
      (ptsTo (sp + 0x1e0#64) .full (leBytes128 (qChunk rawV1 0) ++ leBytes128 (qChunk rawV1 1)) ∗
       ptsTo (sp + 0x200#64) .full (leBytes128 (qChunk rawV1 2) ++ leBytes128 (qChunk rawV1 3)) ∗
       ptsTo (sp + 0x220#64) .full (leBytes128 (qChunk rawV1 4) ++ leBytes128 (qChunk rawV1 5)) ∗
       ptsTo (sp + 0x240#64) .full (leBytes128 (qChunk rawV1 6) ++ leBytes128 (qChunk rawV1 7)) ∗
       ptsTo (sp + 0x260#64) .full (leBytes128 (qChunk rawV1 8) ++ leBytes128 (qChunk rawV1 9)) ∗
       ptsTo (sp + 0x280#64) .full (leBytes128 (qChunk rawV1 10) ++ leBytes128 (qChunk rawV1 11)) ∗
       ptsTo (sp + 0x2a0#64) .full (leBytes128 (qChunk rawV1 12) ++ leBytes128 (qChunk rawV1 13))) =
      ptsTo (sp + 0x1e0#64) .full rawV1 := by
    have h := ptsTo_224_of_stp (sp + 0x1e0#64) rawV1 hraw_len
    simp only [BitVec.add_assoc] at h; exact h
  sep_rw [Entails.of_eq hj_src, Entails.of_eq hj_dst]
  sep_rw [hraw_rebuild (sp + 0x1e0#64) hb1e0]
  have hu1 : ptsTo (sp + 0x2c0#64) .full rawV1 ⊢ |==> ptsToUninit (sp + 0x2c0#64) 224 := by
    simpa [hraw_len] using ptsTo_uninit_of_full (sp + 0x2c0#64) rawV1
  have hu2 : ptsToU64 (sp + 0x3a0#64) .full (sp + 0x1e0#64) ⊢ |==> ptsToUninit (sp + 0x3a0#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (sp + 0x3a0#64) (leBytes64 (sp + 0x1e0#64))
  have hu3 : ptsTo (sp + 0x428#64) .full rawV1 ⊢ |==> ptsToUninit (sp + 0x428#64) 224 := by
    simpa [hraw_len] using ptsTo_uninit_of_full (sp + 0x428#64) rawV1
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu1) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu3) (bupd_frame_r _ _))) ?_
  sep_rw [Entails.of_eq (join_scratch_250 sp)]
  have hpq : (OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
      OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
      V1StatePBOwn block (sp + 0x1e0#64) .full v') ⊢
      PqRatchetStatePBOwn block (sp + 0x160#64) .full { curM with inner := some (.v1 v') } := by
    unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
    simp only [BitVec.add_assoc]
    exact pure_sepConj_intro_left hb160 Entails.rfl
  sep_rw [hpq]
  exact Reaches.mono_pre (by sep_perm)
    (hok_cont { curM with inner := some (.v1 v') } rest' pa' sa' rb640
      hmf hrest'_le hrest'_drop hvec_le rfl hcore640 hx25 hbud')

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base
