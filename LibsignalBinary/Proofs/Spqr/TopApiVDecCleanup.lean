/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5TopRecvDecomp

/-!
# SPQR v1.6.0 `spqr::recv` ProofLib V5 Shared Cleanup & Exit Blocks (`TopApiVDecCleanup`)

Proves `TopApiWP` for the shared epilogue, error-packing, and destructor-chain blocks
(`B15`, `B18`, `B35..B50`, `B79`, `B83..B88`, `B91..B94`) of
`GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPB VersionNegotiationPB PqRatchetState V1State Error
  spqrDeps spqrHkdfWith recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainPBOwn OptChainPBOwn OptChainParamsPBOwn SpqrErrorOwn
  ChainEpochPBSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvPhysNeed recvSlotsNeed
  cst16_offa0_w128_eq cst16_offb0_w128_eq pack_recvResult_err_tag pack_recvResult_ok_empty
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiWP topApiExt_symAddr_0 topApiExt_symAddr_6
  topApiExt_dealloc topApiExt_dropOptChainPb topApiExt_dropSliceEpochPb topApiExt_dropPbInner
  adrp_add_eq topApi_leBytes128_ok_empty
  uninit_split uninit_merge uninit_split_off uninit_merge_off exit_b51 exit_b51_bupd
)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)
open GeneratedLean.VDec.SpqrV5TopRecvDecomp (spqrTopRecv_l1 spqrTopRecv_l2)
open ProofLib.V4 (Val)
open ProofLib.Arm64.V5

/-! ## 1. Pure BitVec Flag Predicates & Packing Helpers -/

theorem add3_beq_zero_iff (w : BitVec 64) :
    (w + 3#64 == 0#64) = true ↔ w = nicheMinus3Word := by
  dsimp only [nicheMinus3Word]; bv_solve

theorem add1_beq_zero_iff (w : BitVec 64) :
    (w + 1#64 == 0#64) = true ↔ w = vecNoneNicheWord := by
  dsimp only [vecNoneNicheWord]; bv_solve

theorem slt_one_of_none : BitVec.slt vecNoneNicheWord 1#64 = true := by decide
theorem slt_one_of_zero : BitVec.slt 0#64 1#64 = true := by decide

theorem slt_one_of_pos_cap {cap : Nat} (hpos : 0 < cap) (hlt : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  have hc1 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
  have h1 : 0 < (BitVec.ofNat 64 cap).toNat := by omega
  have h2 : (BitVec.ofNat 64 cap).toNat < 2 ^ 63 := by omega
  generalize BitVec.ofNat 64 cap = x at h1 h2
  bv_solve

theorem bv64_mul112_shl_sub (cap : Nat) (hlt : cap * 112 < 2 ^ 63) :
    ((BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4)) = BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have hc : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; omega
  simp [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hc]
  omega

/-- Pack `RecvResultOwn (.error (.err err))` from `vecNoneNicheWord`, `16B + 8B` error payload,
and materialized `16B` tail `resTail` at `sretPtr + 0x20`. -/
theorem pack_sret_err_16_8 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (w16 : BitVec 128) (w8 : BitVec 64)
    (resTail : List (BitVec 8)) (H : SepProp)
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hres : resTail.length = 16)
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full (leBytes128 w16) ∗
      ptsTo (sretPtr + 0x18#64) .full (leBytes64 w8) ∗
      ptsTo (sretPtr + 0x20#64) .full resTail ∗ H) ⊢
    RecvResultOwn block sretPtr .full (.error (.err err)) := by
  have ha18 : sretPtr + 0x18#64 = (sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hjoin :
      (ptsTo (sretPtr + 8#64) .full (leBytes128 w16) ∗
        ptsTo (sretPtr + 0x18#64) .full (leBytes64 w8)) =
      ptsTo (sretPtr + 8#64) .full (leBytes128 w16 ++ leBytes64 w8) := by
    rw [ha18]
    exact (ptsTo_append (addr := sretPtr + 8#64) (bs1 := leBytes128 w16) (bs2 := leBytes64 w8)
      (by simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length])).symm
  have hb24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  sep_rw [hjoin]
  unfold RecvResultOwn
  refine Entails.trans ?_ (sepExists_intro _ resTail)
  refine pure_sepConj_intro_left ⟨hsret_bnd, hres⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      (ptsTo (sretPtr + 8#64) .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ∗
      ptsTo (sretPtr + 0x20#64) .full resTail)) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (hpack (sretPtr + 8#64) hb24))

/-- Pack `RecvResultOwn (.error (.err err))` from `vecNoneNicheWord` + three `u64` words at
`sretPtr + 8, +16, +24` plus materialized `16B` tail `resTail` at `sretPtr + 0x20`. -/
theorem pack_sret_err_8_8_8 (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (err : Error) (w0 w1 w2 : BitVec 64)
    (resTail : List (BitVec 8)) (H : SepProp)
    (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hres : resTail.length = 16)
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ∗ H) ⊢ SpqrErrorOwn dst .full err) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full w0 ∗
      ptsToU64 (sretPtr + 0x10#64) .full w1 ∗
      ptsToU64 (sretPtr + 0x18#64) .full w2 ∗
      ptsTo (sretPtr + 0x20#64) .full resTail ∗ H) ⊢
    RecvResultOwn block sretPtr .full (.error (.err err)) := by
  have ha10 : sretPtr + 0x10#64 = (sretPtr + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha18 : sretPtr + 0x18#64 = (sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hj1 :
      (ptsToU64 (sretPtr + 8#64) .full w0 ∗ ptsToU64 (sretPtr + 0x10#64) .full w1) =
      ptsTo (sretPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1) := by
    rw [ha10]; exact ptsToU64_pair_eq (sretPtr + 8#64) w0 w1
  have hj2 :
      (ptsTo (sretPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
        ptsToU64 (sretPtr + 0x18#64) .full w2) =
      ptsTo (sretPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [ha18]; unfold ptsToU64
    exact (ptsTo_append (addr := sretPtr + 8#64)
      (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2)
      (by simp [AtomSep.Pure.leBytes64_length])).symm
  have hb24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  sep_rw [hj1]; sep_rw [hj2]
  unfold RecvResultOwn
  refine Entails.trans ?_ (sepExists_intro _ resTail)
  refine pure_sepConj_intro_left ⟨hsret_bnd, hres⟩ ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 sretPtr .full vecNoneNicheWord ∗
      (ptsTo (sretPtr + 8#64) .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) ∗ H) ∗
      ptsTo (sretPtr + 0x20#64) .full resTail)) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (hpack (sretPtr + 8#64) hb24))

/-- Unpack `SpqrErrorOwn ptr .full err` into a 16-byte + 8-byte pair with a relocatable repack. -/
theorem spqrError_split_16_8 (rel : ∀ err : Error, Relocatable 24 (fun p => SpqrErrorOwn p .full err))
    (ptr : BitVec 64) (err : Error) (hptr : ptr.toNat + 24 ≤ 2 ^ 64) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err⌝ ∗
        ptsTo ptr .full (leBytes128 w16) ∗ ptsTo (ptr + 0x10#64) .full (leBytes64 w8) ∗ H := by
  refine Entails.trans (rel err ptr hptr) ?_
  refine sepExists_elim fun bs => sepExists_elim fun H => ?_
  refine pure_sepConj_elim_left fun ⟨hbs, hpack⟩ => ?_
  let b16 := bs.take 16
  let b8 := bs.drop 16
  have hb16 : b16.length = 16 := by simp [b16, hbs]
  have hb8 : b8.length = 8 := by simp [b8, hbs]
  have h16eq : leBytes128 (word128OfBytesLE b16 0) = b16 := by
    rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have h8eq : leBytes64 (word64OfBytesLE b8 0) = b8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have hcat : leBytes128 (word128OfBytesLE b16 0) ++ leBytes64 (word64OfBytesLE b8 0) = bs := by
    rw [h16eq, h8eq]; exact List.take_append_drop 16 bs
  have hsp : ptsTo ptr .full bs =
      (ptsTo ptr .full (leBytes128 (word128OfBytesLE b16 0)) ∗
       ptsTo (ptr + 0x10#64) .full (leBytes64 (word64OfBytesLE b8 0))) := by
    conv => lhs; rw [← hcat]
    exact ptsTo_append (addr := ptr) (by simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length])
  refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE b16 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE b8 0))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left (fun dst hdst => by rw [hcat]; exact hpack dst hdst) ?_
  rw [hsp]; sep_perm

/-- Forget `OptChainParamsPBOwn ptr .full opt` (`12` B) to `ptsToUninit ptr 12`. -/
theorem optChainParamsPB_forget (ptr : BitVec 64) (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢ |==> ptsToUninit ptr 12 := by
  cases opt with
  | none =>
    unfold OptChainParamsPBOwn
    refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨_, hp⟩ => ?_
    have h1 : ptsToU32 ptr .full 0#32 ⊢ |==> ptsToUninit ptr 4 := by
      simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full ptr (leBytes32 0#32)
    have h2 : ptsTo (ptr + 4#64) .full p ⊢ |==> ptsToUninit (ptr + 4#64) 8 := by
      simpa [hp] using ptsTo_uninit_of_full (ptr + 4#64) p
    exact Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge ptr 4 8 (by decide))))
  | some cp =>
    unfold OptChainParamsPBOwn
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 : ptsToU32 ptr .full 1#32 ⊢ |==> ptsToUninit ptr 4 := by
      simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full ptr (leBytes32 1#32)
    have h2 : ptsToU32 (ptr + 4#64) .full cp.maxJump ⊢ |==> ptsToUninit (ptr + 4#64) 4 := by
      simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full (ptr + 4#64) (leBytes32 cp.maxJump)
    have h3 : ptsToU32 (ptr + 8#64) .full cp.maxOooKeys ⊢ |==> ptsToUninit (ptr + 8#64) 4 := by
      simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full (ptr + 8#64) (leBytes32 cp.maxOooKeys)
    refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
    have m1 : (ptsToUninit (ptr + 4#64) 4 ∗ ptsToUninit (ptr + 8#64) 4) ⊢ ptsToUninit (ptr + 4#64) 8 :=
      uninit_merge_off ptr 4 4 4 (by decide)
    exact Entails.trans (sepConj_mono_right _ m1) (uninit_merge ptr 4 8 (by decide))

/-- Unpack `OptVnWordOwn` into either empty (for `none` or `cap = 0`) or a `freeBlockBudgetSpec`
obligation (for `some vn` with `0 < cap`). -/
theorem optVnWord_forget_or_dealloc (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB) :
    OptVnWordOwn block ptr vnWord optVn ⊢
      (⌜BitVec.slt vnWord 1#64 = true⌝ ∗
        ptsToU64 ptr .full vnWord ∗
        (|==> ptsToUninit (ptr + 8#64) 40)) ∨ₛ
      (∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜0 < cap ∧ cap < 2 ^ 63 ∧ vnWord = BitVec.ofNat 64 cap ∧ bufPtr ≠ 0#64 ∧
          BitVec.slt vnWord 1#64 = false⌝ ∗
        ptsToU64 ptr .full vnWord ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        (|==> ptsToUninit (ptr + 16#64) 32) ∗
        (|==> ptsToUninit bufPtr cap) ∗
        block bufPtr cap) := by
  cases optVn with
  | none =>
    unfold OptVnWordOwn
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail, hvnw⟩ => ?_
    subst hvnw
    refine Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine pure_sepConj_intro_left slt_one_of_none ?_
    refine sepConj_mono_right _ ?_
    exact Entails.trans (ptsTo_uninit_of_full (ptr + 8#64) tail) (by rw [htail]; exact Entails.rfl)
  | some vn =>
    unfold OptVnWordOwn
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => sepExists_elim fun pad => ?_
    refine pure_sepConj_elim_left fun ⟨_, hpad, hvnw, hlen, hcap, hnz, _⟩ => ?_
    subst hvnw
    have hforget32 :
        (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn (ptr + 0x18#64) .full vn.chainParams ∗
          ptsToU32 (ptr + 0x24#64) .full vn.direction ∗
          ptsToU32 (ptr + 0x28#64) .full vn.minVersion ∗
          ptsTo (ptr + 0x2c#64) .full pad) ⊢
        |==> ptsToUninit (ptr + 16#64) 32 := by
      have h16 : ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ⊢ |==> ptsToUninit (ptr + 16#64) 8 := by
        simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using
          ptsTo_uninit_of_full (ptr + 16#64) (leBytes64 (BitVec.ofNat 64 vn.authKey.length))
      have h24 : ptsToU32 (ptr + 0x24#64) .full vn.direction ⊢ |==> ptsToUninit (ptr + 0x24#64) 4 := by
        simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full (ptr + 0x24#64) (leBytes32 vn.direction)
      have h28 : ptsToU32 (ptr + 0x28#64) .full vn.minVersion ⊢ |==> ptsToUninit (ptr + 0x28#64) 4 := by
        simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full (ptr + 0x28#64) (leBytes32 vn.minVersion)
      have h2c : ptsTo (ptr + 0x2c#64) .full pad ⊢ |==> ptsToUninit (ptr + 0x2c#64) 4 := by
        simpa [hpad] using ptsTo_uninit_of_full (ptr + 0x2c#64) pad
      refine Entails.trans (sepConj_mono h16 (sepConj_mono (optChainParamsPB_forget _ _)
        (sepConj_mono h24 (sepConj_mono h28 h2c)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off ptr 0x28 4 4 (by decide)
      have m2 := uninit_merge_off ptr 0x24 4 8 (by decide)
      have m3 := uninit_merge_off ptr 0x18 12 12 (by decide)
      have m4 := uninit_merge_off ptr 16 8 24 (by decide)
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ m1)))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ m2))
          (Entails.trans (sepConj_mono_right _ m3) m4))
    by_cases hcap0 : cap = 0
    · subst hcap0; simp only [↓reduceIte, AtomSep.emp_sepConj]
      refine Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
      refine pure_sepConj_intro_left slt_one_of_zero ?_
      refine sepConj_mono_right _ ?_
      have h8 : ptsToU64 (ptr + 8#64) .full bufPtr ⊢ |==> ptsToUninit (ptr + 8#64) 8 := by
        simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (ptr + 8#64) (leBytes64 bufPtr)
      exact Entails.trans (sepConj_mono h8 hforget32)
        (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge_off ptr 8 8 32 (by decide))))
    · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap0
      simp only [hcap0, ↓reduceIte]
      refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨hpos, hcap, rfl, hnz, slt_one_of_pos_cap hpos hcap⟩ ?_
      have hbuf_u : (ptsTo bufPtr .full vn.authKey ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length)) ⊢
          |==> ptsToUninit bufPtr cap := by
        refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr vn.authKey)) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        have hm := uninit_merge bufPtr vn.authKey.length (cap - vn.authKey.length) (by omega)
        simpa [Nat.add_sub_of_le hlen] using hm
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
          (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
            OptChainParamsPBOwn (ptr + 0x18#64) .full vn.chainParams ∗
            ptsToU32 (ptr + 0x24#64) .full vn.direction ∗
            ptsToU32 (ptr + 0x28#64) .full vn.minVersion ∗
            ptsTo (ptr + 0x2c#64) .full pad) ∗
          (ptsTo bufPtr .full vn.authKey ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length)) ∗
          block bufPtr cap)) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hforget32 (sepConj_mono_left _ hbuf_u)))

/-- Forget a `ptsToU64 p .full w` to `|==> ptsToUninit p 8`. -/
theorem forget_u64 (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 w)

/-- Split `OptVnWordOwn` inside any `|==>`-absorbing goal `Q` into the `slt < 1` (`none`/`cap = 0`)
and `0 < cap` (`freeBlockBudgetSpec`) cases. -/
theorem wp_split_optVnWord {Q : SepProp}
    (hBupd : (|==> Q) ⊢ Q)
    {block : BitVec 64 → Nat → SepProp}
    {ptr vnWord : BitVec 64} {optVn : Option VersionNegotiationPB} {P R : SepProp}
    (hp : P ⊢ OptVnWordOwn block ptr vnWord optVn ∗ R)
    (h1 : BitVec.slt vnWord 1#64 = true →
      (ptsToU64 ptr .full vnWord ∗ ptsToUninit (ptr + 8#64) 40 ∗ R) ⊢ Q)
    (h2 : ∀ (cap : Nat) (bufPtr : BitVec 64),
      0 < cap → cap < 2 ^ 63 → vnWord = BitVec.ofNat 64 cap → bufPtr ≠ 0#64 →
      BitVec.slt vnWord 1#64 = false →
      (ptsToU64 ptr .full vnWord ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToUninit (ptr + 16#64) 32 ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ R) ⊢ Q) :
    P ⊢ Q := by
  refine Entails.trans (Entails.trans hp (sepConj_mono_left R (optVnWord_forget_or_dealloc block ptr vnWord optVn))) ?_
  refine Entails.trans (by rw [AtomSep.sepOr_sepConj_left]; exact Entails.rfl) (AtomSep.sepOr_elim ?_ ?_)
  · refine Entails.trans (by sep_perm :
        _ ⊢ (⌜BitVec.slt vnWord 1#64 = true⌝ ∗ ((|==> ptsToUninit (ptr + 8#64) 40) ∗
          (ptsToU64 ptr .full vnWord ∗ R)))) ?_
    refine pure_sepConj_elim_left fun hslt => ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (AtomSep.bupd_mono ?_) hBupd)
    exact Entails.trans (by sep_perm) (h1 hslt)
  · refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun cap => ?_)
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun bp => ?_)
    refine Entails.trans (by sep_perm :
        _ ⊢ (⌜0 < cap ∧ cap < 2 ^ 63 ∧ vnWord = BitVec.ofNat 64 cap ∧ bp ≠ 0#64 ∧
          BitVec.slt vnWord 1#64 = false⌝ ∗
          (((|==> ptsToUninit (ptr + 16#64) 32) ∗ (|==> ptsToUninit bp cap)) ∗
            (ptsToU64 ptr .full vnWord ∗ ptsToU64 (ptr + 8#64) .full bp ∗ block bp cap ∗ R)))) ?_
    refine pure_sepConj_elim_left fun ⟨hpos, hlt, hvn, hnz, hslt⟩ => ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (AtomSep.bupd_mono ?_) hBupd)
    exact Entails.trans (by sep_perm) (h2 cap bp hpos hlt hvn hnz hslt)

/-- Residual `pre` slot `[ab 0 .. ab 0 + 0x160)`: uninit when `dropFlag = 0`, or
`OptVnWordOwn @ 0x00 ∗ uninit 0x50 @ 0x30 ∗ V1StatePBOwn @ 0x80` when `dropFlag = 1`. -/
@[expose] def PreResidualOwn (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (dropFlag preVnWord : BitVec 64) (preVn : Option VersionNegotiationPB) (preV1 : V1State) : SepProp :=
  if dropFlag = 0#64 then ptsToUninit base 0x160
  else
    ⌜dropFlag = 1#64⌝ ∗
    OptVnWordOwn block base preVnWord preVn ∗
    ptsToUninit (base + 0x30#64) 0x50 ∗
    V1StatePBOwn block (base + 0x80#64) .full preV1

/-! ## 2. `|==>` Absorption Lemmas for Cleanup Blocks -/

section BupdHelpers

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

private theorem spqrTopRecv_l2_blk {bid : ProofLib.V4.BlockId} {b0 bOut : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hRaise : ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0 = bOut) :
    spqrTopRecv_l2.blocks[bid]? = some bOut :=
  ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased spqrTopRecv_l1
    ProofLib.V4.L2.L2Hints.default bid (Or.inl rfl) hGet hRaise

private theorem topApiWP_eq_enter (e : TopApiVDecEnv F K m d)
    {blkId : ProofLib.V4.BlockId} {blk : ProofLib.V4.V4Block} {args : List Val}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some blk) :
    TopApiWP e blkId args =
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit blk.ops args.reverse
        fun env' =>
          ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
              e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
            .erased e.ctxBlock.ext blkId (TopApiWP e) e.retPost e.retPost blk.term env' := by
  have hstep := ProofLib.V4.wpBlockTerm_eq_step
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
    .erased e.ctxBlock.ext e.ctxBlock.cfg spqrTopRecv_l2 e.ab e.retPost e.retPost
    e.ctxBlock.onExit blkId args
  refine hstep.trans ?_
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hBlk]
  dsimp only
  rw [ProofLib.V4.V4Arch.emitLeak_erased]
  exact AtomSep.emp_sepConj _

private def opsAbsorbs (termOk : Bool) : List ProofLib.V4.Op → Bool
  | [] => termOk
  | .pure _ _ :: rest => opsAbsorbs termOk rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

private theorem wpOps_bupd_of_opsAbsorbs (e : TopApiVDecEnv F K m d)
    {termOk : Bool} {k : List Val → SepProp}
    (hk : termOk = true → ∀ env, (|==> k env) ⊢ k env) :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val), opsAbsorbs termOk ops = true →
      (|==> ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit ops env k) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit ops env k
  | [], env, h => hk h env
  | .pure _ _ :: rest, env, h => by
    dsimp only [opsAbsorbs] at h
    have : ∀ env', AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
            e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
          .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit rest env' k) :=
      fun env' => ⟨wpOps_bupd_of_opsAbsorbs e hk rest env' h⟩
    change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd _) _
    exact AtomSep.IPM.ElimBupd.elim_bupd
  | .load _ _ :: _, _, _ => by
    change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd _) _
    exact AtomSep.IPM.ElimBupd.elim_bupd
  | .store _ _ _ :: _, _, _ => by
    change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd _) _
    exact AtomSep.IPM.ElimBupd.elim_bupd
  | .call _ _ _ :: _, _, _ => by
    change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd _) _
    exact AtomSep.IPM.ElimBupd.elim_bupd
  | .loadAtm _ _ _ :: _, _, h => by cases h
  | .storeAtm _ _ _ _ :: _, _, h => by cases h
  | .rmwAtm _ _ _ _ _ :: _, _, h => by cases h
  | .casAtm _ _ _ _ _ _ :: _, _, h => by cases h
  | .callInd _ _ _ :: _, _, h => by cases h
  | .syscall _ _ :: _, _, h => by cases h
  | .isaRaw _ _ :: _, _, h => by cases h
  | .undef _ :: _, _, h => by cases h

private theorem topApiWP_bupd_of_blk (e : TopApiVDecEnv F K m d)
    (bid : ProofLib.V4.BlockId) (args : List Val)
    {b0 : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsAbsorbs false (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true) :
    (|==> TopApiWP e bid args) ⊢ TopApiWP e bid args := by
  have hBlk := spqrTopRecv_l2_blk (bid := bid) (b0 := b0) hGet rfl
  rw [topApiWP_eq_enter e hBlk]
  exact wpOps_bupd_of_opsAbsorbs e (fun h => by cases h) _ _ hOps

private theorem topApiWP_bupd_of_term (e : TopApiVDecEnv F K m d)
    (bid : ProofLib.V4.BlockId) (args : List Val)
    {b0 : ProofLib.V4.V4Block} {t : ProofLib.V4.Term}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsAbsorbs true (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true)
    (hTerm : (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).term = t)
    (hk : ∀ env,
      (|==> ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext bid (TopApiWP e) e.retPost e.retPost t env) ⊢
      ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext bid (TopApiWP e) e.retPost e.retPost t env) :
    (|==> TopApiWP e bid args) ⊢ TopApiWP e bid args := by
  have hBlk := spqrTopRecv_l2_blk (bid := bid) (b0 := b0) hGet rfl
  rw [topApiWP_eq_enter e hBlk]
  exact wpOps_bupd_of_opsAbsorbs e (fun _ env => by rw [hTerm]; exact hk env) _ _ hOps

private theorem topApiWP_bupd_51 (e : TopApiVDecEnv F K m d) :
    (|==> TopApiWP e 51 []) ⊢ TopApiWP e 51 [] :=
  topApiWP_bupd_of_term e 51 [] (b0 := _) (t := .ret []) rfl (by decide) (by decide) fun _ => by
    dsimp only [ProofLib.V4.wpTerm, TopApiVDecEnv.retPost]
    rw [AtomSep.bupd_trans]; exact Entails.rfl

private theorem topApiWP_bupd_50 (e : TopApiVDecEnv F K m d) :
    (|==> TopApiWP e 50 []) ⊢ TopApiWP e 50 [] :=
  topApiWP_bupd_of_blk e 50 [] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_44 (e : TopApiVDecEnv F K m d) (w : BitVec 64) :
    (|==> TopApiWP e 44 [.int .w64 w]) ⊢ TopApiWP e 44 [.int .w64 w] :=
  topApiWP_bupd_of_blk e 44 [.int .w64 w] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_43 (e : TopApiVDecEnv F K m d) (w1 w2 : BitVec 64) :
    (|==> TopApiWP e 43 [.int .w64 w1, .int .w64 w2]) ⊢ TopApiWP e 43 [.int .w64 w1, .int .w64 w2] :=
  topApiWP_bupd_of_blk e 43 [.int .w64 w1, .int .w64 w2] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_47 (e : TopApiVDecEnv F K m d) (w : BitVec 64) :
    (|==> TopApiWP e 47 [.int .w64 w]) ⊢ TopApiWP e 47 [.int .w64 w] :=
  topApiWP_bupd_of_blk e 47 [.int .w64 w] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_49 (e : TopApiVDecEnv F K m d) (w : BitVec 64) :
    (|==> TopApiWP e 49 [.int .w64 w]) ⊢ TopApiWP e 49 [.int .w64 w] :=
  topApiWP_bupd_of_term e 49 [.int .w64 w] (b0 := _) (t := .condBr 0 51 [] 50 [])
    rfl (by decide) (by decide) fun _ => by
    dsimp only [ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.map]
    rw [ProofLib.V4.V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    split
    · exact topApiWP_bupd_51 e
    · exact topApiWP_bupd_50 e

private theorem topApiWP_bupd_88 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    (|==> TopApiWP e 88 vs) ⊢ TopApiWP e 88 vs :=
  topApiWP_bupd_of_blk e 88 vs (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    (|==> TopApiWP e 87 vs) ⊢ TopApiWP e 87 vs :=
  topApiWP_bupd_of_term e 87 vs (b0 := _) (t := .condBr 0 50 [] 88 [2])
    rfl (by decide) (by decide) fun _ => by
    dsimp only [ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.map]
    rw [ProofLib.V4.V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    split
    · exact topApiWP_bupd_50 e
    · exact topApiWP_bupd_88 e _

private theorem topApiWP_bupd_92 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    (|==> TopApiWP e 92 vs) ⊢ TopApiWP e 92 vs :=
  topApiWP_bupd_of_blk e 92 vs (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_94 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    (|==> TopApiWP e 94 vs) ⊢ TopApiWP e 94 vs :=
  topApiWP_bupd_of_term e 94 vs (b0 := _) (t := .br 87 [0])
    rfl (by decide) (by decide) fun _ => topApiWP_bupd_87 e _

private theorem topApiWP_bupd_93 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    (|==> TopApiWP e 93 vs) ⊢ TopApiWP e 93 vs :=
  topApiWP_bupd_of_term e 93 vs (b0 := _) (t := .condBr 0 51 [] 94 [5])
    rfl (by decide) (by decide) fun _ => by
    dsimp only [ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.map]
    rw [ProofLib.V4.V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    split
    · exact topApiWP_bupd_51 e
    · exact topApiWP_bupd_94 e _

private theorem topApiWP_bupd_91 (e : TopApiVDecEnv F K m d) (w1 w2 w3 : BitVec 64) :
    (|==> TopApiWP e 91 [.int .w64 w1, .int .w64 w2, .int .w64 w3]) ⊢
      TopApiWP e 91 [.int .w64 w1, .int .w64 w2, .int .w64 w3] :=
  topApiWP_bupd_of_term e 91 [.int .w64 w1, .int .w64 w2, .int .w64 w3] (b0 := _)
    (t := .condBr 0 93 [3, 2] 92 [4, 3, 2]) rfl (by decide) (by decide) fun _ => by
    dsimp only [ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.map]
    rw [ProofLib.V4.V4Arch.emitLeak_erased]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
    split
    · exact topApiWP_bupd_93 e _
    · exact topApiWP_bupd_92 e _

private theorem topApiWP_bupd_84 (e : TopApiVDecEnv F K m d) (w1 w2 : BitVec 64) :
    (|==> TopApiWP e 84 [.int .w64 w1, .int .w64 w2]) ⊢ TopApiWP e 84 [.int .w64 w1, .int .w64 w2] :=
  topApiWP_bupd_of_blk e 84 [.int .w64 w1, .int .w64 w2] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_35 (e : TopApiVDecEnv F K m d) (w1 w2 w3 : BitVec 64) :
    (|==> TopApiWP e 35 [.int .w64 w1, .int .w64 w2, .int .w64 w3]) ⊢
      TopApiWP e 35 [.int .w64 w1, .int .w64 w2, .int .w64 w3] :=
  topApiWP_bupd_of_blk e 35 [.int .w64 w1, .int .w64 w2, .int .w64 w3] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_37 (e : TopApiVDecEnv F K m d) (w1 w2 : BitVec 64) :
    (|==> TopApiWP e 37 [.int .w64 w1, .int .w64 w2]) ⊢ TopApiWP e 37 [.int .w64 w1, .int .w64 w2] :=
  topApiWP_bupd_of_blk e 37 [.int .w64 w1, .int .w64 w2] (b0 := _) rfl (by decide)

private theorem topApiWP_bupd_86 (e : TopApiVDecEnv F K m d) (w1 w2 : BitVec 64) :
    (|==> TopApiWP e 86 [.int .w64 w1, .int .w64 w2]) ⊢ TopApiWP e 86 [.int .w64 w1, .int .w64 w2] :=
  topApiWP_bupd_of_blk e 86 [.int .w64 w1, .int .w64 w2] (b0 := _) rfl (by decide)

private theorem progArch_symAddr_0 :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o)).symAddr
        (TopApiVDecBase.topApiExt F K pl m d) 0 =
      pl.atomAddr cst16_offa0Atom.id :=
  @topApiExt_symAddr_0 F K onExit pl ctx m d

private theorem progArch_symAddr_6 :
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o)).symAddr
        (TopApiVDecBase.topApiExt F K pl m d) 6 =
      pl.atomAddr cst16_offb0Atom.id :=
  @topApiExt_symAddr_6 F K onExit pl ctx m d

private def opsMaterializes : List ProofLib.V4.Op → Bool
  | .pure _ _ :: rest => opsMaterializes rest
  | .load _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

private theorem wpOps_elimUninit_of_opsMaterializes (e : TopApiVDecEnv F K m d)
    {k : List Val → SepProp} :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val), opsMaterializes ops = true →
      AtomSep.IPM.ElimUninit
        (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
            e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
          .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit ops env k)
  | .pure _ _ :: rest, env, h => by
    dsimp only [opsMaterializes] at h
    have ih : ∀ env', @AtomSep.IPM.ElimUninit SepProp
        (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
            e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit).logic
        (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
            e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
          .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit rest env' k) :=
      fun env' => wpOps_elimUninit_of_opsMaterializes e rest env' h
    exact @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp
      (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
      e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit _ _ rest env k (ih _)
  | .load _ _ :: _, _, _ => inferInstance
  | .call _ _ _ :: _, _, _ => inferInstance
  | [], _, h => by cases h
  | .store _ _ _ :: _, _, h => by cases h
  | .loadAtm _ _ _ :: _, _, h => by cases h
  | .storeAtm _ _ _ _ :: _, _, h => by cases h
  | .rmwAtm _ _ _ _ _ :: _, _, h => by cases h
  | .casAtm _ _ _ _ _ _ :: _, _, h => by cases h
  | .callInd _ _ _ :: _, _, h => by cases h
  | .syscall _ _ :: _, _, h => by cases h
  | .isaRaw _ _ :: _, _, h => by cases h
  | .undef _ :: _, _, h => by cases h

private theorem topApiWP_elimUninit_of_blk (e : TopApiVDecEnv F K m d)
    (bid : ProofLib.V4.BlockId) (args : List Val)
    {b0 : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsMaterializes (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true) :
    AtomSep.IPM.ElimUninit (TopApiWP e bid args) := by
  have hBlk := spqrTopRecv_l2_blk (bid := bid) (b0 := b0) hGet rfl
  rw [topApiWP_eq_enter e hBlk]
  exact wpOps_elimUninit_of_opsMaterializes e _ _ hOps

private theorem topApiWP_elimUninit_44 (e : TopApiVDecEnv F K m d) (w : BitVec 64) :
    AtomSep.IPM.ElimUninit (TopApiWP e 44 [.int .w64 w]) :=
  topApiWP_elimUninit_of_blk e 44 [.int .w64 w] (b0 := _) rfl (by decide)

private theorem topApiWP_elimUninit_84 (e : TopApiVDecEnv F K m d) (w1 w2 : BitVec 64) :
    AtomSep.IPM.ElimUninit (TopApiWP e 84 [.int .w64 w1, .int .w64 w2]) :=
  topApiWP_elimUninit_of_blk e 84 [.int .w64 w1, .int .w64 w2] (b0 := _) rfl (by decide)

end BupdHelpers

/-! ## 3. Shared Exit Blocks (`B15`, `B18`, `B50`, `B49`, `B44..B48`, `B43`, `B40..B42`) -/

section CleanupBlocks

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

/-- `B15 [sretPtr]`: write `.error (.err .msgDecode)` via `cst16_offa0Atom` and return via `B51`. -/
theorem cleanup_b15 (e : TopApiVDecEnv F K m d) {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .msgDecode))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 15 [.int .w64 e.sretPtr] := by
  have hro := e.frame_ro_a0
  have hsplit : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 0x10#64) 16 ∗
      ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 16 32 (by decide)) ?_
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 16 16 16 (by decide))
  refine Entails.trans (sepConj_mono hro (sepConj_mono_right _ (sepConj_mono_left _ hsplit))) ?_
  prog_enter
  prog_pure_n 7
  simp only [progArch_symAddr_0]
  prog_materialize (e.sretPtr + 0x10#64); intro mid16 hmid16
  prog_materialize (e.sretPtr + 0x20#64); intro resTail hresTail
  prog_steps_block
  have hpack : (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE cst16_offa0Atom.bytes 0)) ∗
      ptsTo (e.sretPtr + 0x10#64) .full mid16 ∗ ptsTo (e.sretPtr + 0x20#64) .full resTail) ⊢
      RecvResultOwn m.Block e.sretPtr .full (.error (.err .msgDecode)) := by
    rw [cst16_offa0_w128_eq, ← ptsToU64_pair_eq e.sretPtr vecNoneNicheWord 2#64]
    have hsplit8 : ptsToU64 (e.sretPtr + 8#64) .full 2#64 =
        (ptsToU8 (e.sretPtr + 8#64) .full 2#8 ∗ ptsTo (e.sretPtr + 9#64) .full (List.replicate 7 0#8)) := by
      have ha9 : e.sretPtr + 9#64 = (e.sretPtr + 8#64) + 1#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha9]; unfold ptsToU64 ptsToU8
      have h2 : leBytes64 2#64 = [2#8] ++ List.replicate 7 0#8 := by decide
      rw [h2]; exact ptsTo_append (addr := e.sretPtr + 8#64) (by decide)
    have hjoin23 : (ptsTo (e.sretPtr + 9#64) .full (List.replicate 7 0#8) ∗
        ptsTo (e.sretPtr + 0x10#64) .full mid16) =
        ptsTo (e.sretPtr + 9#64) .full (List.replicate 7 0#8 ++ mid16) := by
      have ha10 : e.sretPtr + 0x10#64 = (e.sretPtr + 9#64) + 7#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha10]; exact (ptsTo_append (addr := e.sretPtr + 9#64) (by simp [hmid16])).symm
    sep_rw [hsplit8]; sep_rw [hjoin23]
    refine Entails.trans (by sep_perm)
      (pack_recvResult_err_tag m.Block e.sretPtr .msgDecode (List.replicate 7 0#8 ++ mid16) resTail
        e.hsret_bnd (by simp [hmid16]) hresTail trivial)
  refine Entails.trans ?_ (exit_b51 e hpa hsa)
  rw [hrecv]
  refine Entails.trans (by sep_perm :
    _ ⊢ (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      (ptsTo e.sretPtr .full (leBytes128 (word128OfBytesLE cst16_offa0Atom.bytes 0)) ∗
        ptsTo (e.sretPtr + 0x10#64) .full mid16 ∗ ptsTo (e.sretPtr + 0x20#64) .full resTail) ∗
      m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded cst16_offa0Atom.bytes)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpack))) ?_
  sep_frame

set_option linter.unusedSectionVars false in
/-- `B18 [sretPtr]`: copy 24-byte `SpqrErrorOwn` from `ab 0 + 0xb50` to `sretPtr + 8`, reclaim
`ab 0`, and return via `B51`. -/
theorem cleanup_b18 (e : TopApiVDecEnv F K m d) {err : Error} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 0xb50 ∗ SpqrErrorOwn (e.ab 0 + 0xb50#64) .full err ∗
      ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 18 [.int .w64 e.sretPtr] := by
  have hspErr := spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb50#64) err (e.ab0_off_bnd 0xb50 24 (by decide))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hspErr))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err⌝ ∗
        ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗
        ptsTo ((e.ab 0 + 0xb50#64) + 0x10#64) .full (leBytes64 w8) ∗ H) ∗
      (e.frame ∗ ptsToUninit (e.ab 0) 0xb50 ∗ ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa))) ?_
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun w16 => ?_)
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun w8 => ?_)
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun H => ?_)
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun hpack => ?_)
  have ha_b60 : ptsTo ((e.ab 0 + 0xb50#64) + 0x10#64) .full (leBytes64 w8) =
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) := by rw [BitVec.add_assoc]; rfl
  have hsplitSret : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
      ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 8 40 (by decide)) ?_
    refine sepConj_mono_right _ (Entails.trans (uninit_split_off e.sretPtr 8 16 24 (by decide)) ?_)
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 0x18 8 16 (by decide))
  rw [ha_b60]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit e.sretPtr 0x30 ∗
      (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗ ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ∗ H ∗
        e.frame ∗ ptsToUninit (e.ab 0) 0xb50 ∗ ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗ m.Heap pa sa))) ?_
  refine Entails.trans (sepConj_mono_left _ hsplitSret) ?_
  prog_enter
  prog_pure_n 3
  prog_materialize (e.sretPtr + 0x20#64); intro resTail hresTail
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  refine exit_b51_bupd e hpa hsa ?_
  rw [hrecv]
  have hf1 : ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0xb50#64) 16 := by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb50#64) (leBytes128 w16)
  have hf2 : ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ⊢ |==> ptsToUninit (e.ab 0 + 0xb60#64) 8 := by
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb60#64) (leBytes64 w8)
  have hrec : (ptsToUninit (e.ab 0) 0xb50 ∗ ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ∗ ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8) ⊢
      |==> ptsToUninit e.ab0 4896 := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono hf1 (sepConj_mono_left _ hf2))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    have m1 := uninit_merge_off (e.ab 0) 0xb50 16 8 (by decide)
    have m2 := uninit_merge_off (e.ab 0) 0xb50 24 0x7b8 (by decide)
    have m3 := uninit_merge (e.ab 0) 0xb50 0x7d0 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0) 0xb50 ∗ ((ptsToUninit (e.ab 0 + 0xb50#64) 16 ∗
        ptsToUninit (e.ab 0 + 0xb60#64) 8) ∗ ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8))) ?_
    exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ m1) m2)) m3
  have hres := pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToUninit (e.ab 0) 0xb50 ∗ ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ∗
        ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ∗ ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8) ∗
      (ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 w16) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H) ∗
      (e.frame ∗ m.Heap pa sa))) ?_
  refine Entails.trans (sepConj_mono hrec (sepConj_mono_left _ hres)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  sep_frame

omit [SepPersistent ctx] in
private theorem exit_retPost (e : TopApiVDecEnv F K m d) {pa' sa' : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa')
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa') :
    (e.frame ∗ ptsToUninit e.ab0 4896 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa' sa') ⊢ e.ctxBlock.post [] := by
  have h := exit_b51 e hpa hsa
  have h51 : TopApiWP e 51 [] = e.ctxBlock.post [] := by
    have hBlk := spqrTopRecv_l2_blk (bid := 51) (b0 := _) rfl rfl
    rw [topApiWP_eq_enter e hBlk]
    rfl
  rwa [h51] at h

set_option linter.unusedSectionVars false in
/-- `B50 []`: drop `V1StatePBOwn` at `ab 0 + 0x80` (`0xe0` B) and return via `B51`. -/
theorem cleanup_b50 (e : TopApiVDecEnv F K m d) {v1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 0x80 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full v1 ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 50 [] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (topApiExt_dropPbInner (e.ab 0 + 0x80#64) v1 pa sa) => _
  · exact ⟨rfl, e.ab0_off_bnd 0x80 0xe0 (by decide)⟩
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun pa' => ?_)
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun hpa' => ?_)
  prog_steps_block
  have hm1 := uninit_merge_off (e.ab 0) 0x80 0xe0 0x11c0 (by decide)
  have hm2 := uninit_merge (e.ab 0) 0x80 0x12a0 (by decide)
  refine Entails.trans ?_ (exit_retPost e (pa' := pa') (sa' := sa) (by omega) hsa)
  refine Entails.trans (by sep_perm :
    _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x80 ∗
      (ptsToUninit (e.ab 0 + 0x80#64) 0xe0 ∗ ptsToUninit (e.ab 0 + 0x160#64) 0x11c0)) ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa' sa)) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ hm1) hm2))

set_option linter.unusedSectionVars false in
/-- `B49 [innerWord]`: conditionally drop `OptPqRatchetInnerPBOwn` at `ab 0 + 0x80` via `B50` or `B51`. -/
theorem cleanup_b49 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 0x80 ∗ OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 49 [.int .w64 innerWord] := by
  prog_enter
  prog_steps_block
  prog_branch
  · rename_i hbr
    have hnone : optInner = none := hinner.mp ((add3_beq_zero_iff innerWord).mp hbr)
    subst hnone
    have hforget : OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full none ⊢
        |==> ptsToUninit (e.ab 0 + 0x80#64) 0xe0 := by
      unfold OptPqRatchetInnerPBOwn
      refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
      have h2 : ptsTo ((e.ab 0 + 0x80#64) + 8#64) .full tail ⊢ |==> ptsToUninit ((e.ab 0 + 0x80#64) + 8#64) 216 := by
        simpa [htail] using ptsTo_uninit_of_full ((e.ab 0 + 0x80#64) + 8#64) tail
      exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
        (Entails.trans (AtomSep.bupd_sepConj _ _)
          (AtomSep.bupd_mono (uninit_merge (e.ab 0 + 0x80#64) 8 216 (by decide))))
    refine exit_b51_bupd e hpa hsa ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hforget))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ((|==> ptsToUninit (e.ab 0 + 0x80#64) 0xe0) ∗
        (e.frame ∗ ptsToUninit (e.ab 0) 0x80 ∗ ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hm1 := uninit_merge_off (e.ab 0) 0x80 0xe0 0x11c0 (by decide)
    have hm2 := uninit_merge (e.ab 0) 0x80 0x12a0 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x80 ∗
        (ptsToUninit (e.ab 0 + 0x80#64) 0xe0 ∗ ptsToUninit (e.ab 0 + 0x160#64) 0x11c0)) ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa)) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ hm1) hm2))
  · rename_i hbr
    have hne : optInner ≠ none := fun h => by
      have hw := (add3_beq_zero_iff innerWord).mpr (hinner.mpr h); exact hbr hw
    cases optInner with
    | none => exact absurd rfl hne
    | some inner =>
      cases inner with
      | v1 v1 =>
        exact Entails.trans (by dsimp only [OptPqRatchetInnerPBOwn]; sep_frame) (cleanup_b50 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B47 [innerWord]`: drop `nextRoot : SpqrByteVecOwn` at `ab 0 + 0x48` (via `B48`) and finish via `B49`. -/
private theorem cleanup_b47 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optInner : Option PqRatchetState.Inner} {nextRoot : List (BitVec 8)} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 0x48 ∗
      SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full nextRoot ∗
      ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
      OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 47 [.int .w64 innerWord] := by
  have hunp : SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full nextRoot ⊢
      ∃ₛ (cap : Nat) (bp : BitVec 64),
        ⌜nextRoot.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
        ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
        (if cap = 0 then emp else ptsTo bp .full nextRoot ∗
          ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length) ∗ m.Block bp cap) := by
    unfold SpqrByteVecOwn
    refine sepExists_elim fun cap => sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, hl, hc, hnz, hb⟩ => ?_
    simp only [↓reduceIte]
    have ha50 : (e.ab 0 + 0x48#64) + 8#64 = e.ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have ha58 : (e.ab 0 + 0x48#64) + 16#64 = e.ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha50, ha58]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bp)
    exact pure_sepConj_intro_left ⟨hl, hc, hnz, hb⟩ Entails.rfl
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hunp))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ (cap : Nat) (bp : BitVec 64),
        ⌜nextRoot.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
        ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
        (if cap = 0 then emp else ptsTo bp .full nextRoot ∗
          ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length) ∗ m.Block bp cap)) ∗
      (e.frame ∗ ptsToUninit (e.ab 0) 0x48 ∗ ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa))) ?_
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun cap => ?_)
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun bp => ?_)
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun h => ?_)
  rcases h with ⟨hlen, hcap, hnz, _⟩
  have hmerge80 : ∀ (w0 w1 w2 : BitVec 64),
      (ptsToUninit (e.ab 0) 0x48 ∗ ptsToU64 (e.ab 0 + 0x48#64) .full w0 ∗
        ptsToU64 (e.ab 0 + 0x50#64) .full w1 ∗ ptsToU64 (e.ab 0 + 0x58#64) .full w2 ∗
        ptsToUninit (e.ab 0 + 0x60#64) 0x20) ⊢ |==> ptsToUninit (e.ab 0) 0x80 := by
    intro w0 w1 w2
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono (forget_u64 _ _)
      (sepConj_mono (forget_u64 _ _) (sepConj_mono_left _ (forget_u64 _ _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
    have m1 := uninit_merge_off (e.ab 0) 0x50 8 8 (by decide)
    have m2 := uninit_merge_off (e.ab 0) 0x48 8 16 (by decide)
    have m3 := uninit_merge_off (e.ab 0) 0x48 24 0x20 (by decide)
    have m4 := uninit_merge (e.ab 0) 0x48 0x38 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0) 0x48 ∗ ((ptsToUninit (e.ab 0 + 0x48#64) 8 ∗
        (ptsToUninit (e.ab 0 + 0x50#64) 8 ∗ ptsToUninit (e.ab 0 + 0x58#64) 8)) ∗
        ptsToUninit (e.ab 0 + 0x60#64) 0x20))) ?_
    exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ m1) m2)) m3)) m4
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [↓reduceIte]
    prog_enter
    prog_steps_block
    refine Entails.trans ?_ (topApiWP_bupd_49 e innerWord)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (e.ab 0) 0x48 ∗ ptsToU64 (e.ab 0 + 0x48#64) .full 0#64 ∗
          ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
          ptsToUninit (e.ab 0 + 0x60#64) 0x20) ∗
        (e.frame ∗ OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (sepConj_mono_left _ (hmerge80 _ _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact Entails.trans (by sep_frame) (cleanup_b49 e hinner hpa hsa)
  · simp only [hcap0, ↓reduceIte]
    prog_enter
    prog_steps_block
    prog_branch
    prog_enter
    prog_steps_block
    have hbuf : (ptsTo bp .full nextRoot ∗
        ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length)) ⊢ |==> ptsToUninit bp cap := by
      refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bp nextRoot)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have hm := uninit_merge bp nextRoot.length (cap - nextRoot.length) (by omega)
      simpa [Nat.add_sub_of_le hlen] using hm
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo bp .full nextRoot ∗ ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length)) ∗
        (m.Block bp cap ∗ ptsToU64 (e.ab 0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
          e.frame ∗ ptsToUninit (e.ab 0) 0x48 ∗ ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (sepConj_mono_left _ hbuf) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono ?_) (by
        change AtomSep.IPM.IpmLogic.Entails (AtomSep.IPM.IpmLogic.bupd _) _
        exact AtomSep.IPM.ElimBupd.elim_bupd))
    prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
    dsimp only [ProofLib.V4.wpOps]; prog_term
    refine Entails.trans ?_ (topApiWP_bupd_49 e innerWord)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (e.ab 0) 0x48 ∗ ptsToU64 (e.ab 0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
          ptsToUninit (e.ab 0 + 0x60#64) 0x20) ∗
        (e.frame ∗ OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa))) ?_
    refine Entails.trans (sepConj_mono_left _ (hmerge80 _ _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact Entails.trans (by sep_frame) (cleanup_b49 e hinner (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B44 [innerWord]`: drop `OptChainPBOwn` at `ab 0 + 0x30` (`80` B) via `B44..B48`, then
`OptPqRatchetInnerPBOwn` at `ab 0 + 0x80` via `B49`. -/
theorem cleanup_b44 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗ OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
      OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 44 [.int .w64 innerWord] := by
  cases optCh with
  | none =>
    have hunp : OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ⊢
        ∃ₛ tail : List (BitVec 8), ⌜tail.length = 72⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (e.ab 0 + 0x38#64) .full tail := by
      unfold OptChainPBOwn
      refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      have ha38 : (e.ab 0 + 0x30#64) + 8#64 = e.ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha38]; refine Entails.trans ?_ (sepExists_intro _ t)
      exact pure_sepConj_intro_left ht Entails.rfl
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hunp))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ tail : List (BitVec 8), ⌜tail.length = 72⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (e.ab 0 + 0x38#64) .full tail) ∗
        (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun tail => ?_)
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun htail => ?_)
    prog_enter
    prog_steps_block
    prog_branch
    · have htail_u : ptsTo (e.ab 0 + 0x38#64) .full tail ⊢ |==> ptsToUninit (e.ab 0 + 0x38#64) 72 := by
        simpa [htail] using ptsTo_uninit_of_full (e.ab 0 + 0x38#64) tail
      refine Entails.trans ?_ (topApiWP_bupd_49 e innerWord)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (e.ab 0 + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (e.ab 0 + 0x38#64) .full tail) ∗
          (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗
            OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
            ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap pa sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (forget_u64 _ _) htail_u)
        (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off (e.ab 0) 0x30 8 72 (by decide)
      have m2 := uninit_merge (e.ab 0) 0x30 0x50 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x30 ∗
          (ptsToUninit (e.ab 0 + 0x30#64) 8 ∗ ptsToUninit (e.ab 0 + 0x38#64) 72)) ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ m1) m2)))
        (cleanup_b49 e hinner hpa hsa)
  | some cpb =>
    have hunp : OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full (some cpb) ⊢
        ∃ₛ (cap : Nat) (bp : BitVec 64),
          ⌜cpb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧
            bp.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
          (if cap = 0 then emp else ChainEpochPBSliceOwn m.Block bp .full cpb.links ∗
            ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112) ∗
            m.Block bp (cap * 112)) ∗
          SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
          (|==> ptsToUninit (e.ab 0 + 0x60#64) 0x20) := by
      unfold OptChainPBOwn ChainPBOwn
      refine sepExists_elim fun cap => sepExists_elim fun bp =>
        pure_sepConj_elim_left fun ⟨_, hl, hc, hnz, hal, hb⟩ => ?_
      simp only [↓reduceIte]
      have ha38 : (e.ab 0 + 0x30#64) + 8#64 = e.ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      have ha40 : (e.ab 0 + 0x30#64) + 0x10#64 = e.ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
      have ha48 : (e.ab 0 + 0x30#64) + 0x18#64 = e.ab 0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
      have ha60 : (e.ab 0 + 0x30#64) + 0x30#64 = e.ab 0 + 0x60#64 := by rw [BitVec.add_assoc]; rfl
      have ha68 : (e.ab 0 + 0x30#64) + 0x38#64 = e.ab 0 + 0x68#64 := by rw [BitVec.add_assoc]; rfl
      have ha70 : (e.ab 0 + 0x30#64) + 0x40#64 = e.ab 0 + 0x70#64 := by rw [BitVec.add_assoc]; rfl
      have ha7c : (e.ab 0 + 0x30#64) + 0x4c#64 = e.ab 0 + 0x7c#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
      have htail32 :
          (ptsToU64 (e.ab 0 + 0x60#64) .full cpb.currentEpoch ∗
            ptsToU64 (e.ab 0 + 0x68#64) .full cpb.sendEpoch ∗
            OptChainParamsPBOwn (e.ab 0 + 0x70#64) .full cpb.params ∗
            ptsToU32 (e.ab 0 + 0x7c#64) .full cpb.direction) ⊢ |==> ptsToUninit (e.ab 0 + 0x60#64) 0x20 := by
        have h7c : ptsToU32 (e.ab 0 + 0x7c#64) .full cpb.direction ⊢ |==> ptsToUninit (e.ab 0 + 0x7c#64) 4 := by
          simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using
            ptsTo_uninit_of_full (e.ab 0 + 0x7c#64) (leBytes32 cpb.direction)
        refine Entails.trans (sepConj_mono (forget_u64 _ _) (sepConj_mono (forget_u64 _ _)
          (sepConj_mono (optChainParamsPB_forget _ _) h7c))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
        refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
        have m1 := uninit_merge_off (e.ab 0) 0x70 12 4 (by decide)
        have m2 := uninit_merge_off (e.ab 0) 0x68 8 16 (by decide)
        have m3 := uninit_merge_off (e.ab 0) 0x60 8 24 (by decide)
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ m1))
          (Entails.trans (sepConj_mono_right _ m2) m3)
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bp)
      refine pure_sepConj_intro_left ⟨hl, hc, hnz, hal, hb⟩ ?_
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htail32)))))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hunp))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ (cap : Nat) (bp : BitVec 64),
          ⌜cpb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧
            bp.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
          (if cap = 0 then emp else ChainEpochPBSliceOwn m.Block bp .full cpb.links ∗
            ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112) ∗
            m.Block bp (cap * 112)) ∗
          SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
          (|==> ptsToUninit (e.ab 0 + 0x60#64) 0x20)) ∗
        (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun cap => ?_)
    refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun bp => ?_)
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun h => ?_)
    rcases h with ⟨hlen, hcap112, hnz, hal, hb⟩
    refine Entails.trans ?_ (topApiWP_bupd_44 e innerWord)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((|==> ptsToUninit (e.ab 0 + 0x60#64) 0x20) ∗
        (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
          (if cap = 0 then emp else ChainEpochPBSliceOwn m.Block bp .full cpb.links ∗
            ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112) ∗
            m.Block bp (cap * 112)) ∗
          SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hmerge48 : ∀ (w0 w1 w2 : BitVec 64),
        (ptsToUninit (e.ab 0) 0x30 ∗ ptsToU64 (e.ab 0 + 0x30#64) .full w0 ∗
          ptsToU64 (e.ab 0 + 0x38#64) .full w1 ∗ ptsToU64 (e.ab 0 + 0x40#64) .full w2) ⊢
        |==> ptsToUninit (e.ab 0) 0x48 := by
      intro w0 w1 w2
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono (forget_u64 _ _)
        (sepConj_mono (forget_u64 _ _) (forget_u64 _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off (e.ab 0) 0x38 8 8 (by decide)
      have m2 := uninit_merge_off (e.ab 0) 0x30 8 16 (by decide)
      have m3 := uninit_merge (e.ab 0) 0x30 24 (by decide)
      exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ m1) m2)) m3
    by_cases hcap0 : cap = 0
    · subst hcap0
      have hlen0 : cpb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [↓reduceIte, hlen0, List.length_nil]
      prog_enter
      prog_steps_block
      prog_enter
      prog_steps_block
      have haddEmp : ∀ P : SepProp, P ⊢ P ∗ ChainEpochPBSliceOwn m.Block bp .full [] := fun P => by
        unfold ChainEpochPBSliceOwn; rw [AtomSep.sepConj_emp]; exact Entails.rfl
      refine Entails.trans (haddEmp _) ?_
      prog_ext_call! (topApiExt_dropSliceEpochPb bp [] pa sa) => _
      prog_steps_block
      refine Entails.trans ?_ (topApiWP_bupd_47 e innerWord)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToUninit (e.ab 0) 0x30 ∗ ptsToU64 (e.ab 0 + 0x30#64) .full 0#64 ∗
            ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗ ptsToU64 (e.ab 0 + 0x40#64) .full 0#64) ∗
          (e.frame ∗ SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
            ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
            OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
            ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap pa sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (hmerge48 _ _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_frame) (cleanup_b47 e hinner hpa hsa)
    · simp only [hcap0, ↓reduceIte]
      prog_enter
      prog_steps_block
      prog_branch
      prog_enter
      prog_steps_block
      prog_ext_call! (topApiExt_dropSliceEpochPb bp cpb.links pa sa) => _
      · exact ⟨rfl, rfl, by omega, by omega⟩
      prog_steps_block
      prog_branch
      prog_enter
      prog_steps_block
      have hmul : ((BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4)) =
          BitVec.ofNat 64 (cap * 112) := bv64_mul112_shl_sub cap hcap112
      have hmergeBuf : (ptsToUninit bp (cpb.links.length * 112) ∗
          ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112)) ⊢
          ptsToUninit bp (cap * 112) := by
        have hm := uninit_merge bp (cpb.links.length * 112) ((cap - cpb.links.length) * 112) (by omega)
        have heq : cpb.links.length * 112 + (cap - cpb.links.length) * 112 = cap * 112 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hlen]
        rwa [heq] at hm
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToUninit bp (cpb.links.length * 112) ∗
            ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112)) ∗
          (m.Block bp (cap * 112) ∗ m.Heap pa sa ∗ ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
            e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗
            ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
            ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
            SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
            OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
            ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs)))) ?_
      refine Entails.trans (sepConj_mono_left _ hmergeBuf) ?_
      prog_ext_call! (topApiExt_dealloc bp (cap * 112) pa sa) => _
      dsimp only [ProofLib.V4.wpOps]; prog_term
      refine Entails.trans ?_ (topApiWP_bupd_47 e innerWord)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToUninit (e.ab 0) 0x30 ∗ ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
            ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length)) ∗
          (e.frame ∗ SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
            ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
            OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
            ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund (cap * 112)) sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (hmerge48 _ _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_frame) (cleanup_b47 e hinner (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B43 [vnWord, innerWord]` (when `vnWord` has `0 < cap`) -> drop `vn.authKey` -> `B44`. -/
theorem cleanup_b43_or_b44 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optVn : Option VersionNegotiationPB} {optCh : Option ChainPB}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (BitVec.slt vnWord 1#64 = true →
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) ⊢ TopApiWP e 44 [.int .w64 innerWord]) ∧
    (BitVec.slt vnWord 1#64 = false →
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) ⊢ TopApiWP e 43 [.int .w64 vnWord, .int .w64 innerWord]) := by
  constructor
  · intro hslt
    refine wp_split_optVnWord (topApiWP_bupd_44 e innerWord) (block := m.Block) (ptr := e.ab 0)
      (vnWord := vnWord) (optVn := optVn) (by sep_perm) (fun _ => ?_)
      (fun _ _ _ _ _ _ hne => by rw [hslt] at hne; cases hne)
    refine Entails.trans ?_ (topApiWP_bupd_44 e innerWord)
    refine Entails.trans (sepConj_mono_left _ (forget_u64 (e.ab 0) vnWord)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have hm := uninit_merge (e.ab 0) 8 40 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 8#64) 40) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa)) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hm)) (cleanup_b44 e hinner hpa hsa)
  · intro hslt
    refine wp_split_optVnWord (topApiWP_bupd_43 e vnWord innerWord) (block := m.Block) (ptr := e.ab 0)
      (vnWord := vnWord) (optVn := optVn) (by sep_perm)
      (fun htr => by rw [hslt] at htr; cases htr)
      (fun cap bp hpos hlt hvn hnz _ => ?_)
    subst hvn
    prog_enter
    prog_steps_block
    prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
    dsimp only [ProofLib.V4.wpOps]; prog_term
    refine Entails.trans ?_ (topApiWP_bupd_44 e innerWord)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.ab 0 + 8#64) .full bp) ∗
        (e.frame ∗ ptsToUninit (e.ab 0 + 16#64) 32 ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa))) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (forget_u64 _ _) (forget_u64 _ _))
      (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have m1 := uninit_merge_off (e.ab 0) 8 8 32 (by decide)
    have m2 := uninit_merge (e.ab 0) 8 40 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 8 ∗ (ptsToUninit (e.ab 0 + 8#64) 8 ∗ ptsToUninit (e.ab 0 + 16#64) 32)) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa)) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ m1) m2)))
      (cleanup_b44 e hinner (by omega) hsa)

/-- `B42 [sretPtr, vnWord, innerWord]`: write `Ok { state := [], key := none }` via `cst16_offb0`,
then drop `pre` (`vn`, `chain`, `inner`) via `B43`/`B44`. -/
theorem cleanup_b42 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optVn : Option VersionNegotiationPB} {optCh : Option ChainPB}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
      OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 42 [.int .w64 e.sretPtr, .int .w64 vnWord, .int .w64 innerWord] := by
  have hro := e.frame_ro_b0
  have hsplit : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 0x10#64) 16 ∗
      ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 16 32 (by decide)) ?_
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 16 16 16 (by decide))
  refine Entails.trans (sepConj_mono hro (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit)))))) ?_
  prog_enter
  prog_pure_n 7
  simp only [progArch_symAddr_6]
  prog_materialize (e.sretPtr + 0x20#64); intro keyTail hkeyTail
  prog_steps_block
  have hpack : (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
      ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
      ptsTo (e.sretPtr + 0x20#64) .full keyTail) ⊢
      RecvResultOwn m.Block e.sretPtr .full (.ok { state := [], key := none }) := by
    rw [topApi_leBytes128_ok_empty, cst16_offb0_w128_eq]
    exact pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
  have h4344 := cleanup_b43_or_b44 e (vnWord := vnWord) (optVn := optVn) (optCh := optCh) hinner hpa hsa
  prog_branch
  · rename_i hbr
    refine Entails.trans ?_ (h4344.1 hbr)
    rw [hrecv]
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
          ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
          ptsTo (e.sretPtr + 0x20#64) .full keyTail) ∗
        m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpack)))))) ?_
    sep_frame
  · rename_i hbr
    have hbrF : BitVec.slt vnWord 1#64 = false := Bool.eq_false_iff.mpr hbr
    refine Entails.trans ?_ (h4344.2 hbrF)
    rw [hrecv]
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
          ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
          ptsTo (e.sretPtr + 0x20#64) .full keyTail) ∗
        m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpack)))))) ?_
    sep_frame

set_option linter.unusedSectionVars false in
/-- `B41 [sretPtr, innerWord]`: write `.error (.err .versionMismatch)` and drop via `B44`. -/
theorem cleanup_b41 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .versionMismatch))
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord none ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
      OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 41 [.int .w64 e.sretPtr, .int .w64 innerWord] := by
  have hsplit : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 1 ∗
      ptsToUninit (e.sretPtr + 9#64) 23 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 8 40 (by decide)) ?_
    refine sepConj_mono_right _ (Entails.trans (uninit_split_off e.sretPtr 8 1 39 (by decide)) ?_)
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 9 23 16 (by decide))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit)))))) ?_
  prog_enter
  prog_steps_block
  have := topApiWP_elimUninit_44 e innerWord
  prog_materialize (e.sretPtr + 9#64); intro errTail herrTail
  prog_materialize (e.sretPtr + 0x20#64); intro resTail hresTail
  have hforget_vn : OptVnWordOwn m.Block (e.ab 0) vnWord none ⊢ |==> ptsToUninit (e.ab 0) 0x30 := by
    unfold OptVnWordOwn
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht, _⟩ => ?_
    have h2 : ptsTo (e.ab 0 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 8#64) 40 := by
      simpa [ht] using ptsTo_uninit_of_full (e.ab 0 + 8#64) t
    exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge (e.ab 0) 8 40 (by decide))))
  have hpack := pack_recvResult_err_tag m.Block e.sretPtr .versionMismatch errTail resTail
    e.hsret_bnd herrTail hresTail trivial
  refine Entails.trans ?_ (topApiWP_bupd_44 e innerWord)
  refine Entails.trans (by sep_perm :
    _ ⊢ (OptVnWordOwn m.Block (e.ab 0) vnWord none ∗
      (ptsToU64 e.sretPtr .full vecNoneNicheWord ∗ ptsToU8 (e.sretPtr + 8#64) .full 7#8 ∗
        ptsTo (e.sretPtr + 9#64) .full errTail ∗ ptsTo (e.sretPtr + 0x20#64) .full resTail) ∗
      (e.frame ∗ OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ m.Heap pa sa))) ?_
  refine Entails.trans (sepConj_mono hforget_vn (sepConj_mono_left _ hpack)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← hrecv]
  exact Entails.trans (by sep_frame) (cleanup_b44 e hinner hpa hsa)

/-- `B40 [sretPtr, vnWord, innerWord]`: dispatch `innerWord == nicheMinus3Word` to `B42` or `B41`. -/
theorem cleanup_b40 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hrecv_none : optInner = none →
      recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hrecv_some : optInner ≠ none →
      recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .versionMismatch))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord none ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
      OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 40 [.int .w64 e.sretPtr, .int .w64 vnWord, .int .w64 innerWord] := by
  prog_enter
  prog_steps_block
  prog_branch
  · rename_i hbr
    have hn : optInner = none := hinner.mp ((add3_beq_zero_iff innerWord).mp hbr)
    exact cleanup_b42 e (hrecv_none hn) hinner hpa hsa
  · rename_i hbr
    have hs : optInner ≠ none := fun h => hbr ((add3_beq_zero_iff innerWord).mpr (hinner.mpr h))
    exact cleanup_b41 e (hrecv_some hs) hinner hpa hsa

/-! ## 4. Shared `pre`-Residual & `cur`-State Drop Chains (`B87..B88`, `B93..B94`, `B38..B39`, `B91..B92`, `B84..B86`, `B35..B37`, `B83`, `B79`) -/

set_option linter.unusedSectionVars false in
/-- `B87 [vnWord]` (V1 `B88`): drop `OptVnWordOwn` at `ab 0 + 0x00` (via `B88`) and `V1StatePBOwn`
at `ab 0 + 0x80` (via `B50`). -/
theorem cleanup_b87 (e : TopApiVDecEnv F K m d) {vnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord preVn ∗
      ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 87 [.int .w64 vnWord] := by
  refine wp_split_optVnWord (topApiWP_bupd_87 e [.int .w64 vnWord]) (block := m.Block) (ptr := e.ab 0)
    (vnWord := vnWord) (optVn := preVn) (by sep_perm) (fun hslt => ?_)
    (fun cap bp hpos hlt hvn hnz hslt => ?_)
  · prog_enter
    prog_steps_block
    prog_branch
    · refine Entails.trans ?_ (topApiWP_bupd_50 e)
      refine Entails.trans (sepConj_mono_left _ (forget_u64 (e.ab 0) vnWord)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge (e.ab 0) 8 40 (by decide)
      have m2 := uninit_merge (e.ab 0) 0x30 0x50 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ ((ptsToUninit (e.ab 0) 8 ∗ ptsToUninit (e.ab 0 + 8#64) 40) ∗
          ptsToUninit (e.ab 0 + 0x30#64) 0x50) ∗
          V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ m1) m2)))
        (cleanup_b50 e hpa hsa)
  · subst hvn
    prog_enter
    prog_steps_block
    prog_branch
    · prog_enter
      prog_steps_block
      prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
      dsimp only [ProofLib.V4.wpOps]; prog_term
      refine Entails.trans ?_ (topApiWP_bupd_50 e)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.ab 0 + 8#64) .full bp) ∗
          (e.frame ∗ ptsToUninit (e.ab 0 + 16#64) 32 ∗ ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
            V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
            ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (forget_u64 _ _) (forget_u64 _ _))
        (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off (e.ab 0) 8 8 32 (by decide)
      have m2 := uninit_merge (e.ab 0) 8 40 (by decide)
      have m3 := uninit_merge (e.ab 0) 0x30 0x50 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ ((ptsToUninit (e.ab 0) 8 ∗ (ptsToUninit (e.ab 0 + 8#64) 8 ∗ ptsToUninit (e.ab 0 + 16#64) 32)) ∗
          ptsToUninit (e.ab 0 + 0x30#64) 0x50) ∗
          V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ m1) m2)) m3)))
        (cleanup_b50 e (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B93 [preVnWord, dropFlag]` (V1 `B94`): finish via `B51` (`dropFlag = 0`) or `B94 -> B87` (`dropFlag = 1`). -/
theorem cleanup_b93 (e : TopApiVDecEnv F K m d) {dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 93 [.int .w64 preVnWord, .int .w64 dropFlag] := by
  by_cases hdf : dropFlag = 0#64
  · subst hdf
    simp only [PreResidualOwn, ↓reduceIte]
    prog_enter
    prog_steps_block
    have hm := uninit_merge (e.ab 0) 0x160 0x11c0 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x160 ∗ ptsToUninit (e.ab 0 + 0x160#64) 0x11c0) ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa)) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hm)) (exit_b51 e hpa hsa)
  · simp only [PreResidualOwn, hdf, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜dropFlag = 1#64⌝ ∗ (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa))) ?_
    refine pure_sepConj_elim_left fun h1 => ?_
    subst h1
    prog_enter
    prog_steps_block
    prog_enter
    dsimp only [ProofLib.V4.wpOps]; prog_term
    exact cleanup_b87 e hpa hsa

set_option linter.unusedSectionVars false in
/-- `B38 [preVnWord, dropFlag]`: finish via `B51` (`dropFlag = 0`) or `B39 -> B87` (`dropFlag = 1`). -/
theorem cleanup_b38 (e : TopApiVDecEnv F K m d) {dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 38 [.int .w64 preVnWord, .int .w64 dropFlag] := by
  by_cases hdf : dropFlag = 0#64
  · subst hdf
    simp only [PreResidualOwn, ↓reduceIte]
    prog_enter
    prog_steps_block
    have hm := uninit_merge (e.ab 0) 0x160 0x11c0 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x160 ∗ ptsToUninit (e.ab 0 + 0x160#64) 0x11c0) ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa)) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hm)) (exit_b51 e hpa hsa)
  · simp only [PreResidualOwn, hdf, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜dropFlag = 1#64⌝ ∗ (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa))) ?_
    refine pure_sepConj_elim_left fun h1 => ?_
    subst h1
    prog_enter
    prog_steps_block
    prog_enter
    dsimp only [ProofLib.V4.wpOps]; prog_term
    exact cleanup_b87 e hpa hsa

set_option linter.unusedSectionVars false in
/-- `B91 [curVnWord, preVnWord, dropFlag]` (V1 `B92`): drop `OptVnWordOwn` at `ab 0 + 0x160`
(via `B92`), then `PreResidualOwn` via `B93`. -/
theorem cleanup_b91 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
      ptsToUninit (e.ab 0 + 0x190#64) 0x1190 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 91 [.int .w64 curVnWord, .int .w64 preVnWord, .int .w64 dropFlag] := by
  refine wp_split_optVnWord (topApiWP_bupd_91 e curVnWord preVnWord dropFlag) (block := m.Block)
    (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn) (by sep_perm)
    (fun hslt => ?_) (fun cap bp hpos hlt hvn hnz hslt => ?_)
  · prog_enter
    prog_steps_block
    prog_branch
    · refine Entails.trans ?_ (topApiWP_bupd_93 e [.int .w64 preVnWord, .int .w64 dropFlag])
      refine Entails.trans (sepConj_mono_left _ (forget_u64 (e.ab 0 + 0x160#64) curVnWord)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168]
      have m1 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      have m2 := uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          ((ptsToUninit (e.ab 0 + 0x160#64) 8 ∗ ptsToUninit (e.ab 0 + 0x168#64) 40) ∗
            ptsToUninit (e.ab 0 + 0x190#64) 0x1190) ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_left _ m1) m2)))) (cleanup_b93 e hpa hsa)
  · subst hvn
    prog_enter
    prog_steps_block
    prog_branch
    · have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168, ha170]
      prog_enter
      prog_steps_block
      prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
      dsimp only [ProofLib.V4.wpOps]; prog_term
      refine Entails.trans ?_ (topApiWP_bupd_93 e [.int .w64 preVnWord, .int .w64 dropFlag])
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (e.ab 0 + 0x160#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.ab 0 + 0x168#64) .full bp) ∗
          (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
            ptsToUninit (e.ab 0 + 0x170#64) 32 ∗ ptsToUninit (e.ab 0 + 0x190#64) 0x1190 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (forget_u64 _ _) (forget_u64 _ _))
        (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off (e.ab 0) 0x168 8 32 (by decide)
      have m2 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      have m3 := uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          ((ptsToUninit (e.ab 0 + 0x160#64) 8 ∗
              (ptsToUninit (e.ab 0 + 0x168#64) 8 ∗ ptsToUninit (e.ab 0 + 0x170#64) 32)) ∗
            ptsToUninit (e.ab 0 + 0x190#64) 0x1190) ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ m1) m2)) m3))))
        (cleanup_b93 e (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B84 [preVnWord, dropFlag]` (V1 `B85`): drop `OptVnWordOwn` at `ab 0 + 0x160` (via `B85`),
`OptChainPBOwn` at `ab 0 + 0x190` (`B86`), then `PreResidualOwn` via `B51`/`B87`. -/
theorem cleanup_b84 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
      ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
      m.Heap pa sa) ⊢
      TopApiWP e 84 [.int .w64 preVnWord, .int .w64 dropFlag] := by
  have hB86 : ∀ (pa1 : Nat), e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1 →
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa1 sa) ⊢
        TopApiWP e 86 [.int .w64 preVnWord, .int .w64 dropFlag] := by
    intro pa1 hpa1
    prog_enter
    prog_steps_block
    prog_ext_call! (topApiExt_dropOptChainPb (e.ab 0 + 0x190#64) curCh pa1 sa) => _
    prog_steps_block
    have m1 := uninit_merge_off (e.ab 0) 0x190 0x50 0x1140 (by decide)
    have m2 := uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
    by_cases hdf : dropFlag = 0#64
    · subst hdf
      simp only [PreResidualOwn, ↓reduceIte]
      prog_branch
      have m3 := uninit_merge (e.ab 0) 0x160 0x11c0 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ (ptsToUninit (e.ab 0) 0x160 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
            (ptsToUninit (e.ab 0 + 0x190#64) 0x50 ∗ ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140))) ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa1 sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ m1) m2)) m3)))
        (exit_b51 e hpa1 hsa)
    · simp only [PreResidualOwn, hdf, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ (⌜dropFlag = 1#64⌝ ∗ (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
          ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
            (ptsToUninit (e.ab 0 + 0x190#64) 0x50 ∗ ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140)) ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa1 sa))) ?_
      refine pure_sepConj_elim_left fun h1 => ?_
      subst h1
      prog_branch
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ m1) m2))))))
        (cleanup_b87 e hpa1 hsa)
  refine wp_split_optVnWord (topApiWP_bupd_84 e preVnWord dropFlag) (block := m.Block)
    (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn) (by sep_perm)
    (fun hslt => ?_) (fun cap bp hpos hlt hvn hnz hslt => ?_)
  · prog_enter
    prog_steps_block
    prog_branch
    · refine Entails.trans ?_ (topApiWP_bupd_86 e preVnWord dropFlag)
      refine Entails.trans (sepConj_mono_left _ (forget_u64 (e.ab 0 + 0x160#64) curVnWord)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168]
      have m1 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 8 ∗ ptsToUninit (e.ab 0 + 0x168#64) 40) ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ m1))) (hB86 pa hpa)
  · subst hvn
    prog_enter
    prog_steps_block
    prog_branch
    · have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168, ha170]
      prog_enter
      prog_steps_block
      prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
      dsimp only [ProofLib.V4.wpOps]; prog_term
      refine Entails.trans ?_ (topApiWP_bupd_86 e preVnWord dropFlag)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (e.ab 0 + 0x160#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.ab 0 + 0x168#64) .full bp) ∗
          (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
            ptsToUninit (e.ab 0 + 0x170#64) 32 ∗
            OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
            ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
            RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
            m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono (forget_u64 _ _) (forget_u64 _ _))
        (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have m1 := uninit_merge_off (e.ab 0) 0x168 8 32 (by decide)
      have m2 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 8 ∗
            (ptsToUninit (e.ab 0 + 0x168#64) 8 ∗ ptsToUninit (e.ab 0 + 0x170#64) 32)) ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa)) ?_
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_right _ m1) m2)))) (hB86 _ (by omega))

/-- `B35 [sretPtr, preVnWord, dropFlag]`: write `Ok { state := [], key := none }` via `cst16_offb0`,
drop `curVn` (`B36`), `curCh` (`B37`), and `PreResidualOwn` (`B38`). -/
theorem cleanup_b35 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
      ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 35 [.int .w64 e.sretPtr, .int .w64 preVnWord, .int .w64 dropFlag] := by
  have hB37 : ∀ (pa1 : Nat), e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1 →
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa1 sa) ⊢
        TopApiWP e 37 [.int .w64 preVnWord, .int .w64 dropFlag] := by
    intro pa1 hpa1
    prog_enter
    prog_steps_block
    prog_ext_call! (topApiExt_dropOptChainPb (e.ab 0 + 0x190#64) curCh pa1 sa) => _
    dsimp only [ProofLib.V4.wpOps]; prog_term
    have m1 := uninit_merge_off (e.ab 0) 0x190 0x50 0x1140 (by decide)
    have m2 := uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        (ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
          (ptsToUninit (e.ab 0 + 0x190#64) 0x50 ∗ ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140)) ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa1 sa)) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _ m1) m2)))) (cleanup_b38 e hpa1 hsa)
  have hro := e.frame_ro_b0
  have hsplit : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 0x10#64) 16 ∗
      ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 16 32 (by decide)) ?_
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 16 16 16 (by decide))
  refine Entails.trans (sepConj_mono hro (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit)))))) ?_
  refine wp_split_optVnWord (topApiWP_bupd_35 e e.sretPtr preVnWord dropFlag) (block := m.Block)
    (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn) (by sep_perm)
    (fun hslt => ?_) (fun cap bp hpos hlt hvn hnz hslt => ?_)
  · prog_enter
    prog_pure_n 4
    prog_materialize (e.sretPtr + 0x20#64); intro keyTail hkeyTail
    prog_steps_block 1
    prog_pure_n 4
    simp only [progArch_symAddr_6]
    prog_steps_block
    have hpack : (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
        ptsTo (e.sretPtr + 0x20#64) .full keyTail) ⊢
        RecvResultOwn m.Block e.sretPtr .full (.ok { state := [], key := none }) := by
      rw [topApi_leBytes128_ok_empty, cst16_offb0_w128_eq]
      exact pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
    prog_branch
    · refine Entails.trans ?_ (topApiWP_bupd_37 e preVnWord dropFlag)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (e.ab 0 + 0x160#64) .full curVnWord ∗
          (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
            ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
            ptsTo (e.sretPtr + 0x20#64) .full keyTail) ∗
          (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
            ptsToUninit (e.ab 0 + 0x168#64) 40 ∗
            OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
            ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗ m.Heap pa sa ∗
            ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes))) ?_
      refine Entails.trans (sepConj_mono (forget_u64 _ _) (sepConj_mono_left _ hpack)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      rw [← hrecv]
      have m1 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 8 ∗ ptsToUninit (e.ab 0 + 0x168#64) 40) ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa ∗ ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ m1))) ?_
      exact Entails.trans (by sep_frame) (hB37 pa hpa)
  · subst hvn
    prog_enter
    prog_pure_n 4
    prog_materialize (e.sretPtr + 0x20#64); intro keyTail hkeyTail
    prog_steps_block 1
    prog_pure_n 4
    simp only [progArch_symAddr_6]
    prog_steps_block
    have hpack : (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
        ptsTo (e.sretPtr + 0x20#64) .full keyTail) ⊢
        RecvResultOwn m.Block e.sretPtr .full (.ok { state := [], key := none }) := by
      rw [topApi_leBytes128_ok_empty, cst16_offb0_w128_eq]
      exact pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
    prog_branch
    · have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha168, ha170]
      prog_enter
      prog_steps_block
      prog_ext_call! (topApiExt_dealloc bp cap pa sa) => _
      dsimp only [ProofLib.V4.wpOps]; prog_term
      refine Entails.trans ?_ (topApiWP_bupd_37 e preVnWord dropFlag)
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (e.ab 0 + 0x160#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (e.ab 0 + 0x168#64) .full bp) ∗
          (ptsTo e.sretPtr .full (leBytes128 0x10000000000000000#128) ∗
            ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
            ptsTo (e.sretPtr + 0x20#64) .full keyTail) ∗
          (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
            ptsToUninit (e.ab 0 + 0x170#64) 32 ∗
            OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
            ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗ m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa ∗
            ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes))) ?_
      refine Entails.trans (sepConj_mono
        (Entails.trans (sepConj_mono (forget_u64 _ _) (forget_u64 _ _)) (AtomSep.bupd_sepConj _ _))
        (sepConj_mono_left _ hpack)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      rw [← hrecv]
      have m1 := uninit_merge_off (e.ab 0) 0x168 8 32 (by decide)
      have m2 := uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          (ptsToUninit (e.ab 0 + 0x160#64) 8 ∗
            (ptsToUninit (e.ab 0 + 0x168#64) 8 ∗ ptsToUninit (e.ab 0 + 0x170#64) 32)) ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa ∗
          ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (Entails.trans (sepConj_mono_right _ m1) m2)))) ?_
      exact Entails.trans (by sep_frame) (hB37 _ (by omega))

set_option linter.unusedSectionVars false in
/-- `B83 [w8, sretPtr, preVnWord, dropFlag, w16]` (V1 `B84`): finish writing 24-byte error to
`sretPtr + 8` and jump to `B84`. -/
theorem cleanup_b83 (e : TopApiVDecEnv F K m d) {w16 : BitVec 128}
    {w8 curVnWord dropFlag preVnWord : BitVec 64} {err : Error} {H : SepProp}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
      ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
      ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
      ptsToUninit (e.sretPtr + 8#64) 40 ∗ H ∗ m.Heap pa sa) ⊢
      TopApiWP e 83 [.int .w64 w8, .int .w64 e.sretPtr, .int .w64 preVnWord,
        .int .w64 dropFlag, .v128 w16] := by
  have hsplit : ptsToUninit (e.sretPtr + 8#64) 40 ⊢
      ptsToUninit (e.sretPtr + 8#64) 16 ∗ ptsToUninit (e.sretPtr + 0x18#64) 8 ∗
      ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split_off e.sretPtr 8 16 24 (by decide)) ?_
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 0x18 8 16 (by decide))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit))))))) ?_
  prog_enter
  prog_steps_block
  have := topApiWP_elimUninit_84 e preVnWord dropFlag
  prog_materialize (e.sretPtr + 0x20#64); intro resTail hresTail
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ProofLib.V4.Val.as128]
  have hres := pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack
  refine Entails.trans ?_ (cleanup_b84 e (curVnWord := curVnWord) (curVn := curVn)
    (preVn := preVn) (curCh := curCh) (preV1 := preV1) hpa hsa)
  rw [hrecv]
  refine Entails.trans (by sep_perm :
    _ ⊢ (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
      OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
      ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
      (ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 w16) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H) ∗
      m.Heap pa sa)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hres)))))

set_option linter.unusedSectionVars false in
/-- `B79 [sretPtr, fp, errBase, preVnWord]` (V1 `B80`): copy 24-byte `SpqrErrorOwn` from
`ab 0 + 0xb58` (`errBase + 8`) to `sretPtr + 8` and drop `pre` via `B87`. -/
theorem cleanup_b79 (e : TopApiVDecEnv F K m d) {preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {err : Error} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
      ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
      ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
      SpqrErrorOwn (e.ab 0 + 0xb58#64) .full err ∗
      ptsToUninit (e.ab 0 + 0xb70#64) 0x7b0 ∗
      ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 79 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (e.ab 0 + 0xb50#64), .int .w64 preVnWord] := by
  have hspErr := spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb58#64) err (e.ab0_off_bnd 0xb58 24 (by decide))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hspErr)))))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err⌝ ∗
        ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗
        ptsTo ((e.ab 0 + 0xb58#64) + 0x10#64) .full (leBytes64 w8) ∗ H) ∗
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗ ptsToUninit (e.ab 0 + 0xb70#64) 0x7b0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa))) ?_
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun w16 => ?_)
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun w8 => ?_)
  refine Entails.trans (by rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun H => ?_)
  refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun hpack => ?_)
  have ha_b68 : ptsTo ((e.ab 0 + 0xb58#64) + 0x10#64) .full (leBytes64 w8) =
      ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) := by rw [BitVec.add_assoc]; rfl
  have hsplitTail : ptsToUninit (e.ab 0 + 0xb70#64) 0x7b0 ⊢
      ptsToUninit (e.ab 0 + 0xb70#64) 0x780 ∗ ptsToUninit (e.ab 0 + 0x12f0#64) 16 ∗
      ptsToUninit (e.ab 0 + 0x1300#64) 8 ∗ ptsToUninit (e.ab 0 + 0x1308#64) 0x18 := by
    refine Entails.trans (uninit_split_off (e.ab 0) 0xb70 0x780 0x30 (by decide)) ?_
    refine sepConj_mono_right _ (Entails.trans (uninit_split_off (e.ab 0) 0x12f0 16 0x20 (by decide)) ?_)
    exact sepConj_mono_right _ (uninit_split_off (e.ab 0) 0x1300 8 0x18 (by decide))
  have hsplitSret : ptsToUninit e.sretPtr 0x30 ⊢
      ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
      ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16 := by
    refine Entails.trans (uninit_split e.sretPtr 8 40 (by decide)) ?_
    refine sepConj_mono_right _ (Entails.trans (uninit_split_off e.sretPtr 8 16 24 (by decide)) ?_)
    exact sepConj_mono_right _ (uninit_split_off e.sretPtr 0x18 8 16 (by decide))
  rw [ha_b68]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (e.ab 0 + 0xb70#64) 0x7b0 ∗ ptsToUninit e.sretPtr 0x30 ∗
      (ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗ ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ∗ H ∗
        e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗ m.Heap pa sa))) ?_
  refine Entails.trans (sepConj_mono hsplitTail (sepConj_mono_left _ hsplitSret)) ?_
  prog_enter
  prog_pure_n 2
  prog_materialize (e.sretPtr + 0x20#64); intro resTail hresTail
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hf1 : ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0xb58#64) 16 := by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb58#64) (leBytes128 w16)
  have hf2 : ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ⊢ |==> ptsToUninit (e.ab 0 + 0xb68#64) 8 := by
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb68#64) (leBytes64 w8)
  have hf3 : ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0x12f0#64) 16 := by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0x12f0#64) (leBytes128 w16)
  have hrec : (ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
      ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗
      ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ∗
      ptsToUninit (e.ab 0 + 0xb70#64) 0x780 ∗
      ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 w16) ∗
      ptsToU64 (e.ab 0 + 0x1300#64) .full w8 ∗
      ptsToUninit (e.ab 0 + 0x1308#64) 0x18) ⊢ |==> ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 := by
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗ ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ∗
          ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 w16) ∗ ptsToU64 (e.ab 0 + 0x1300#64) .full w8) ∗
        (ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗ ptsToUninit (e.ab 0 + 0xb70#64) 0x780 ∗
          ptsToUninit (e.ab 0 + 0x1308#64) 0x18))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono hf1 (sepConj_mono hf2 (sepConj_mono hf3 (forget_u64 _ _))))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have m1 := uninit_merge_off (e.ab 0) 0x12f0 16 8 (by decide)
    have m2 := uninit_merge_off (e.ab 0) 0x12f0 24 0x18 (by decide)
    have m3 := uninit_merge_off (e.ab 0) 0xb70 0x780 0x30 (by decide)
    have m4 := uninit_merge_off (e.ab 0) 0xb58 16 8 (by decide)
    have m5 := uninit_merge_off (e.ab 0) 0xb58 24 0x7b0 (by decide)
    have m6 := uninit_merge_off (e.ab 0) 0x160 0x9f8 0x7c8 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        ((ptsToUninit (e.ab 0 + 0xb58#64) 16 ∗ ptsToUninit (e.ab 0 + 0xb68#64) 8) ∗
          (ptsToUninit (e.ab 0 + 0xb70#64) 0x780 ∗
            ((ptsToUninit (e.ab 0 + 0x12f0#64) 16 ∗ ptsToUninit (e.ab 0 + 0x1300#64) 8) ∗
              ptsToUninit (e.ab 0 + 0x1308#64) 0x18))))) ?_
    exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono m4
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ m1) m2)) m3)) m5)) m6
  have hres := pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack
  refine Entails.trans ?_ (topApiWP_bupd_87 e [.int .w64 preVnWord])
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ∗
        ptsToUninit (e.ab 0 + 0xb70#64) 0x780 ∗
        ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 w16) ∗
        ptsToU64 (e.ab 0 + 0x1300#64) .full w8 ∗
        ptsToUninit (e.ab 0 + 0x1308#64) 0x18) ∗
      (ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 w16) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H) ∗
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        m.Heap pa sa))) ?_
  refine Entails.trans (sepConj_mono hrec (sepConj_mono_left _ hres)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← hrecv]
  exact Entails.trans (by sep_frame) (cleanup_b87 e hpa hsa)

end CleanupBlocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
