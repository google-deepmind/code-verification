/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# SPQR v1.6.0 `spqr::recv` VDec Shared Cleanup & Exit Blocks (`TopApiVDecCleanup`)

Proves `TopApiReaches` for the shared epilogue, error-packing, and destructor-chain blocks
(`B15`, `B18`, `B35..B50`, `B80`, `B84..B89`, `B92..B95`) of
`GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecvIR` in [LibsignalBinary](../../../README.md).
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
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPB VersionNegotiationPB PqRatchetState V1State Error
  spqrDeps spqrHkdfWith recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainPBOwn OptChainPBOwn OptChainParamsPBOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (dropSliceEpochPbSpec dropOptChainPbSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvPhysNeed recvSlotsNeed
  cst16_offa0_w128_eq cst16_offb0_w128_eq pack_recvResult_err_tag pack_recvResult_ok_empty
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiReaches topApiCallees_symAddr_23 topApiCallees_symAddr_24
  uninit_split uninit_merge uninit_split_off uninit_merge_off exit_b51
)
open LibsignalBinary.Generated.Spqr (cst16_offa0Atom cst16_offb0Atom)
open GeneratedLean.VDec.SpqrTopRecvDecomp (spqrTopRecvIR)
open VDec.IR (Val IRReaches)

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
    refine pure_sepConj_elim_left fun ⟨hb, hpad, hvnw, hlen, hcap, hnz, hbuf⟩ => ?_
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

/-- Split `OptVnWordOwn` inside any `IRReaches` goal into the `slt < 1` (`none`/`cap = 0`) and
`0 < cap` (`freeBlockBudgetSpec`) cases. -/
private theorem ir_split_optVnWord {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : Nat} {args : List Val} {block : BitVec 64 → Nat → SepProp}
    {ptr vnWord : BitVec 64} {optVn : Option VersionNegotiationPB} {P R : SepProp}
    (hp : P ⊢ OptVnWordOwn block ptr vnWord optVn ∗ R)
    (h1 : BitVec.slt vnWord 1#64 = true →
      IRReaches fn callees ab post bid args
        (ptsToU64 ptr .full vnWord ∗ ptsToUninit (ptr + 8#64) 40 ∗ R) tailPost)
    (h2 : ∀ (cap : Nat) (bufPtr : BitVec 64),
      0 < cap → cap < 2 ^ 63 → vnWord = BitVec.ofNat 64 cap → bufPtr ≠ 0#64 →
      BitVec.slt vnWord 1#64 = false →
      IRReaches fn callees ab post bid args
        (ptsToU64 ptr .full vnWord ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
          ptsToUninit (ptr + 16#64) 32 ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ R) tailPost) :
    IRReaches fn callees ab post bid args P tailPost := by
  refine IRReaches.conseq (Entails.trans hp (sepConj_mono_left R (optVnWord_forget_or_dealloc block ptr vnWord optVn))) ?_
  refine IRReaches.conseq (by rw [AtomSep.sepOr_sepConj_left]; exact Entails.rfl) (IRReaches.or_left ?_ ?_)
  · ir_pure_left hslt; ir_bupd
    exact IRReaches.conseq (by sep_frame) (h1 hslt)
  · ir_exists cap; ir_exists bp; ir_pure_left ⟨hpos, hlt, hvn, hnz, hslt⟩; ir_bupd; ir_bupd
    exact IRReaches.conseq (by sep_frame) (h2 cap bp hpos hlt hvn hnz hslt)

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

/-! ## 2. Shared Exit Blocks (`B15`, `B18`, `B50`, `B49`, `B44..B48`, `B43`, `B40..B42`) -/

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
    TopApiReaches e 15 [.i64 e.sretPtr]
      (e.frame ∗ ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_enter
  ir_sep_apply e.frame_ro_a0
  rw [topApiCallees_symAddr_23]; ir_steps
  ir_sep_apply (show ptsToUninit (e.sretPtr + 16#64) 32 ⊢
      ptsToUninit (e.sretPtr + 0x10#64) 16 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16 from
    uninit_split_off e.sretPtr 16 16 16 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x10#64), mid16, hmid16
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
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
  ir_sep_apply hpack
  rw [← hrecv]
  exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B18 [sretPtr]`: copy 24-byte `SpqrErrorOwn` from `ab 0 + 0xb50` to `sretPtr + 8`, reclaim
`ab 0`, and return via `B51`. -/
theorem cleanup_b18 (e : TopApiVDecEnv F K m d) {err : Error} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 18 [.i64 e.sretPtr]
      (e.frame ∗ ptsToUninit (e.ab 0) 0xb50 ∗ SpqrErrorOwn (e.ab 0 + 0xb50#64) .full err ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_enter
  ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb50#64) err (e.ab0_off_bnd 0xb50 24 (by decide)))
    as [w16, w8, H, hpack]
  have ha_b60 : ptsTo ((e.ab 0 + 0xb50#64) + 0x10#64) .full (leBytes64 w8) =
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60]
  ir_steps
  ir_sep_apply (show ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0xb50#64) 16 by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb50#64) (leBytes128 w16))
  ir_sep_apply (show ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ⊢ |==> ptsToUninit (e.ab 0 + 0xb60#64) 8 by
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb60#64) (leBytes64 w8))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 16 8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 24 0x7b8 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0xb50 0x7d0 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
  simp only [AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full w8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) from Entails.rfl)
  ir_sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack)
  rw [← hrecv]
  exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B50 []`: drop `V1StatePBOwn` at `ab 0 + 0x80` (`0xe0` B) and return via `B51`. -/
theorem cleanup_b50 (e : TopApiVDecEnv F K m d) {v1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 50 []
      (e.frame ∗ ptsToUninit (e.ab 0) 0x80 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full v1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_50) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_50, List.reverse]
  ir_steps
  ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x80#64) 0xe0 (V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full v1)
    pa sa d.dropPbInnerSN)
  swap; exact ⟨rfl, e.ab0_off_bnd 0x80 0xe0 (by decide)⟩
  ir_exists pa'; ir_pure_left hpa'
  ir_steps
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x80 0xe0 0x11c0 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x80 0x12a0 (by decide))
  exact IRReaches.conseq (by sep_frame) (exit_b51 e (pa' := pa') (sa' := sa) (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B49 [innerWord]`: conditionally drop `OptPqRatchetInnerPBOwn` at `ab 0 + 0x80` via `B50` or `B51`. -/
theorem cleanup_b49 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 49 [.i64 innerWord]
      (e.frame ∗ ptsToUninit (e.ab 0) 0x80 ∗ OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  ir_enter
  ir_branch_bv hbr
  · have hnone : optInner = none := hinner.mp ((add3_beq_zero_iff innerWord).mp hbr)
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
    ir_sep_apply hforget
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x80 0xe0 0x11c0 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 0x80 0x12a0 (by decide))
    exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa hsa)
  · have hne : optInner ≠ none := fun h => by
      have hw := (add3_beq_zero_iff innerWord).mpr (hinner.mpr h); rw [hw] at hbr; cases hbr
    cases optInner with
    | none => exact absurd rfl hne
    | some inner =>
      cases inner with
      | v1 v1 =>
        exact IRReaches.conseq (by dsimp only [OptPqRatchetInnerPBOwn]; sep_frame) (cleanup_b50 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B47 [innerWord]`: drop `nextRoot : SpqrByteVecOwn` at `ab 0 + 0x48` (via `B48`) and finish via `B49`. -/
private theorem cleanup_b47 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optInner : Option PqRatchetState.Inner} {nextRoot : List (BitVec 8)} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 47 [.i64 innerWord]
      (e.frame ∗ ptsToUninit (e.ab 0) 0x48 ∗
        SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full nextRoot ∗
        ptsToUninit (e.ab 0 + 0x60#64) 0x20 ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  ir_enter
  ir_sep_apply (show SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full nextRoot ⊢
      ∃ₛ (cap : Nat) (bp : BitVec 64),
        ⌜nextRoot.length ≤ cap ∧ cap < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 0x48#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (e.ab 0 + 0x50#64) .full bp ∗
        ptsToU64 (e.ab 0 + 0x58#64) .full (BitVec.ofNat 64 nextRoot.length) ∗
        (if cap = 0 then emp else ptsTo bp .full nextRoot ∗
          ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length) ∗ m.Block bp cap) by
    unfold SpqrByteVecOwn
    refine sepExists_elim fun cap => sepExists_elim fun bp => pure_sepConj_elim_left fun ⟨_, hl, hc, hnz, hb⟩ => ?_
    simp only [↓reduceIte]
    have ha50 : (e.ab 0 + 0x48#64) + 8#64 = e.ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have ha58 : (e.ab 0 + 0x48#64) + 16#64 = e.ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha50, ha58]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bp)
    exact pure_sepConj_intro_left ⟨hl, hc, hnz, hb⟩ Entails.rfl)
  ir_exists cap; ir_exists bp; ir_pure_left ⟨hlen, hcap, hnz, _⟩
  ir_steps
  ir_branch_bv hbr
  · have hcap0 : cap = 0 := by
      have h0 := congrArg BitVec.toNat (eq_of_beq hbr)
      simp only [BitVec.toNat_ofNat] at h0; omega
    subst hcap0; simp only [↓reduceIte]
    ir_sep_apply (forget_u64 (e.ab 0 + 0x48#64) 0#64)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x50#64) bp)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x58#64) (BitVec.ofNat 64 nextRoot.length))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x50 8 8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x48 8 16 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x48 24 0x20 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 0x48 0x38 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b49 e hinner hpa hsa)
  · have hcap_ne : cap ≠ 0 := by intro h0; subst h0; exact absurd hbr (by decide)
    simp only [hcap_ne, ↓reduceIte]
    ir_enter
    ir_steps
    ir_sep_apply (show (ptsTo bp .full nextRoot ∗
        ptsToUninit (bp + BitVec.ofNat 64 nextRoot.length) (cap - nextRoot.length)) ⊢ |==> ptsToUninit bp cap by
      refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bp nextRoot)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have hm := uninit_merge bp nextRoot.length (cap - nextRoot.length) (by omega)
      simpa [Nat.add_sub_of_le hlen] using hm)
    ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
    ir_steps
    ir_sep_apply (forget_u64 (e.ab 0 + 0x48#64) (BitVec.ofNat 64 cap))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x50#64) bp)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x58#64) (BitVec.ofNat 64 nextRoot.length))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x50 8 8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x48 8 16 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x48 24 0x20 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 0x48 0x38 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b49 e hinner (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B44 [innerWord]`: drop `OptChainPBOwn` at `ab 0 + 0x30` (`80` B) via `B44..B48`, then
`OptPqRatchetInnerPBOwn` at `ab 0 + 0x80` via `B49`. -/
theorem cleanup_b44 (e : TopApiVDecEnv F K m d) {innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 44 [.i64 innerWord]
      (e.frame ∗ ptsToUninit (e.ab 0) 0x30 ∗ OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  cases optCh with
  | none =>
    ir_enter
    ir_sep_apply (show OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full none ⊢
        ∃ₛ tail : List (BitVec 8), ⌜tail.length = 72⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (e.ab 0 + 0x38#64) .full tail by
      unfold OptChainPBOwn
      refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      have ha38 : (e.ab 0 + 0x30#64) + 8#64 = e.ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha38]; refine Entails.trans ?_ (sepExists_intro _ t)
      exact pure_sepConj_intro_left ht Entails.rfl)
    ir_exists tail; ir_pure_left htail
    ir_steps
    ir_branch_bv hbr
    · ir_sep_apply (forget_u64 (e.ab 0 + 0x30#64) vecNoneNicheWord)
      ir_sep_apply (show ptsTo (e.ab 0 + 0x38#64) .full tail ⊢ |==> ptsToUninit (e.ab 0 + 0x38#64) 72 by
        simpa [htail] using ptsTo_uninit_of_full (e.ab 0 + 0x38#64) tail)
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x30 8 72 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
      exact IRReaches.conseq (by sep_frame) (cleanup_b49 e hinner hpa hsa)
    · exfalso; have h1 : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
      rw [h1] at hbr; cases hbr
  | some cpb =>
    ir_enter
    ir_sep_apply (show OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full (some cpb) ⊢
        ∃ₛ (cap : Nat) (bp : BitVec 64),
          ⌜cpb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧
            bp.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (e.ab 0 + 0x30#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (e.ab 0 + 0x38#64) .full bp ∗
          ptsToU64 (e.ab 0 + 0x40#64) .full (BitVec.ofNat 64 cpb.links.length) ∗
          (if cap = 0 then emp else LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn m.Block bp .full cpb.links ∗
            ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112) ∗
            m.Block bp (cap * 112)) ∗
          SpqrByteVecOwn m.Block (e.ab 0 + 0x48#64) .full cpb.nextRoot ∗
          (|==> ptsToUninit (e.ab 0 + 0x60#64) 0x20) by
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
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htail32))))))
    ir_exists cap; ir_exists bp; ir_pure_left ⟨hlen, hcap112, hnz, hal, hb⟩; ir_bupd
    ir_steps
    ir_branch_bv hbr
    · exfalso
      have heq := (add1_beq_zero_iff _).mp hbr
      have h1 : (BitVec.ofNat 64 cap).toNat = vecNoneNicheWord.toNat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat] at h1
      have h2 : vecNoneNicheWord.toNat = 2 ^ 64 - 1 := by decide
      omega
    · ir_enter
      ir_steps
      -- B45 calls drop_slice_epoch_pb (sym 14) on (bp, cpb.links.length)
      by_cases hcap0 : cap = 0
      · subst hcap0
        have hlen0 : cpb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [↓reduceIte, hlen0, List.length_nil]
        have hslice0 : (emp : SepProp) ⊢ LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn m.Block bp .full [] := by
          unfold LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn; exact Entails.rfl
        ir_sep_apply (show m.Heap pa sa ⊢ m.Heap pa sa ∗ LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn m.Block bp .full [] by
          refine Entails.trans (by rw [AtomSep.sepConj_emp]; exact Entails.rfl) (sepConj_mono_right _ hslice0))
        ir_call (dropSliceEpochPbSpec m.Heap m.Block bp [] pa sa d.deallocSN)
        ir_steps
        ir_branch_bv hbr2
        · ir_sep_apply (forget_u64 (e.ab 0 + 0x30#64) 0#64)
          ir_sep_apply (forget_u64 (e.ab 0 + 0x38#64) bp)
          ir_sep_apply (forget_u64 (e.ab 0 + 0x40#64) 0#64)
          ir_sep_apply (uninit_merge_off (e.ab 0) 0x38 8 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 0x30 8 16 (by decide))
          ir_sep_apply (uninit_merge (e.ab 0) 0x30 24 (by decide))
          exact IRReaches.conseq (by sep_frame) (cleanup_b47 e hinner hpa hsa)
        · exact absurd hbr2 (by decide)
      · simp only [hcap0, ↓reduceIte]
        ir_call (dropSliceEpochPbSpec m.Heap m.Block bp cpb.links pa sa d.deallocSN)
        swap; exact ⟨rfl, rfl, by omega, by omega⟩
        ir_steps
        ir_branch_bv hbr2
        · exfalso
          have h0 := congrArg BitVec.toNat (eq_of_beq hbr2)
          simp only [BitVec.toNat_ofNat] at h0; omega
        · ir_enter
          ir_sep_apply (show (ptsToUninit bp (cpb.links.length * 112) ∗
              ptsToUninit (bp + BitVec.ofNat 64 (cpb.links.length * 112)) ((cap - cpb.links.length) * 112)) ⊢
              ptsToUninit bp (cap * 112) by
            have hm := uninit_merge bp (cpb.links.length * 112) ((cap - cpb.links.length) * 112) (by omega)
            have heq : cpb.links.length * 112 + (cap - cpb.links.length) * 112 = cap * 112 := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hlen]
            rwa [heq] at hm)
          ir_call (freeBlockBudgetSpec m.Heap m.Block bp (cap * 112) pa sa d.deallocSN)
          ir_steps
          ir_sep_apply (forget_u64 (e.ab 0 + 0x30#64) (BitVec.ofNat 64 cap))
          ir_sep_apply (forget_u64 (e.ab 0 + 0x38#64) bp)
          ir_sep_apply (forget_u64 (e.ab 0 + 0x40#64) (BitVec.ofNat 64 cpb.links.length))
          ir_sep_apply (uninit_merge_off (e.ab 0) 0x38 8 8 (by decide))
          ir_sep_apply (uninit_merge_off (e.ab 0) 0x30 8 16 (by decide))
          ir_sep_apply (uninit_merge (e.ab 0) 0x30 24 (by decide))
          exact IRReaches.conseq (by sep_frame) (cleanup_b47 e hinner (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B43 [vnWord, innerWord]` (when `vnWord` has `0 < cap`) -> drop `vn.authKey` -> `B44`. -/
theorem cleanup_b43_or_b44 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optVn : Option VersionNegotiationPB} {optCh : Option ChainPB}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (BitVec.slt vnWord 1#64 = true →
      TopApiReaches e 44 [.i64 innerWord]
        (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) ∧
    (BitVec.slt vnWord 1#64 = false →
      TopApiReaches e 43 [.i64 vnWord, .i64 innerWord]
        (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
          OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa sa)) := by
  constructor
  · intro hslt
    refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0) (vnWord := vnWord) (optVn := optVn)
      (by sep_frame; exact Entails.rfl) (fun _ => ?_) (fun _ _ _ _ _ _ hne => by rw [hslt] at hne; cases hne)
    ir_sep_apply (forget_u64 (e.ab 0) vnWord)
    ir_sep_apply (uninit_merge (e.ab 0) 8 40 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b44 e hinner hpa hsa)
  · intro hslt
    refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0) (vnWord := vnWord) (optVn := optVn)
      (by sep_frame; exact Entails.rfl) (fun htr => by rw [hslt] at htr; cases htr) (fun cap bp _ _ hvn hnz _ => ?_)
    subst hvn
    ir_enter; ir_steps
    ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
    ir_steps
    ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 cap))
    ir_sep_apply (forget_u64 (e.ab 0 + 8#64) bp)
    ir_sep_apply (uninit_merge_off (e.ab 0) 8 8 32 (by decide))
    ir_sep_apply (uninit_merge (e.ab 0) 8 40 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b44 e hinner (by omega) hsa)

/-- `B42 [sretPtr, vnWord, innerWord]`: write `Ok { state := [], key := none }` via `cst16_offb0`,
then drop `pre` (`vn`, `chain`, `inner`) via `B43`/`B44`. -/
theorem cleanup_b42 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optVn : Option VersionNegotiationPB} {optCh : Option ChainPB}
    {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 42 [.i64 e.sretPtr, .i64 vnWord, .i64 innerWord]
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord optVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_sep_apply (uninit_split e.sretPtr 0x20 16 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x20#64), keyTail, hkeyTail
  ir_enter
  ir_sep_apply e.frame_ro_b0
  rw [topApiCallees_symAddr_24]; ir_steps
  have hpack : (ptsToU64 e.sretPtr .full 0#64 ∗
      ptsToU64 (e.sretPtr + 8#64) .full (BitVec.zeroExtend 64 1#32) ∗
      ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
      ptsTo (e.sretPtr + 0x20#64) .full keyTail) ⊢
      RecvResultOwn m.Block e.sretPtr .full (.ok { state := [], key := none }) := by
    have h1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
    rw [h1, cst16_offb0_w128_eq]
    have hpair := ptsToU64_pair_eq e.sretPtr 0#64 1#64
    refine Entails.trans (by rw [← sepConj_assoc, hpair]; exact Entails.rfl) ?_
    exact pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
  have h4344 := cleanup_b43_or_b44 e (vnWord := vnWord) (optVn := optVn) (optCh := optCh) hinner hpa hsa
  ir_branch_bv hbr
  · ir_sep_apply hpack; rw [← hrecv]
    exact IRReaches.conseq (by sep_frame) (h4344.1 hbr)
  · ir_sep_apply hpack; rw [← hrecv]
    exact IRReaches.conseq (by sep_frame) (h4344.2 hbr)

set_option linter.unusedSectionVars false in
/-- `B41 [sretPtr, innerWord]`: write `.error (.err .versionMismatch)` and drop via `B44`. -/
theorem cleanup_b41 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .versionMismatch))
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 41 [.i64 e.sretPtr, .i64 innerWord]
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord none ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_enter; ir_steps
  ir_sep_apply (show ptsToUninit (e.sretPtr + 9#64) 39 ⊢
      ptsToUninit (e.sretPtr + 9#64) 23 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16 from
    uninit_split_off e.sretPtr 9 23 16 (by decide))
  ir_materialize_uninit (e.sretPtr + 9#64), errTail, herrTail
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
  ir_sep_apply (pack_recvResult_err_tag m.Block e.sretPtr .versionMismatch errTail resTail
    e.hsret_bnd herrTail hresTail trivial)
  rw [← hrecv]
  have hforget_vn : OptVnWordOwn m.Block (e.ab 0) vnWord none ⊢ |==> ptsToUninit (e.ab 0) 0x30 := by
    unfold OptVnWordOwn
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht, _⟩ => ?_
    have h2 : ptsTo (e.ab 0 + 8#64) .full t ⊢ |==> ptsToUninit (e.ab 0 + 8#64) 40 := by
      simpa [ht] using ptsTo_uninit_of_full (e.ab 0 + 8#64) t
    exact Entails.trans (sepConj_mono (forget_u64 _ _) h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge (e.ab 0) 8 40 (by decide))))
  ir_sep_apply hforget_vn
  exact IRReaches.conseq (by sep_frame) (cleanup_b44 e hinner hpa hsa)

/-- `B40 [innerWord, sretPtr, vnWord]`: dispatch `innerWord == nicheMinus3Word` to `B42` or `B41`. -/
theorem cleanup_b40 (e : TopApiVDecEnv F K m d) {vnWord innerWord : BitVec 64}
    {optCh : Option ChainPB} {optInner : Option PqRatchetState.Inner} {pa sa : Nat}
    (hinner : innerWord = nicheMinus3Word ↔ optInner = none)
    (hrecv_none : optInner = none →
      recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hrecv_some : optInner ≠ none →
      recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err .versionMismatch))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 40 [.i64 innerWord, .i64 e.sretPtr, .i64 vnWord]
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord none ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full optCh ∗
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x80#64) .full optInner ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_enter
  ir_branch_bv hbr
  · have hn : optInner = none := hinner.mp ((add3_beq_zero_iff innerWord).mp hbr)
    exact cleanup_b42 e (hrecv_none hn) hinner hpa hsa
  · have hs : optInner ≠ none := fun h => by
      have hw := (add3_beq_zero_iff innerWord).mpr (hinner.mpr h); rw [hw] at hbr; cases hbr
    exact cleanup_b41 e (hrecv_some hs) hinner hpa hsa

/-! ## 3. Shared `pre`-Residual & `cur`-State Drop Chains (`B88..B89`, `B94..B95`, `B38..B39`, `B92..B93`, `B85..B87`, `B35..B37`, `B84`, `B80`) -/

set_option linter.unusedSectionVars false in
/-- `B88 [vnWord]`: drop `OptVnWordOwn` at `ab 0 + 0x00` (via `B89`) and `V1StatePBOwn` at
`ab 0 + 0x80` (via `B50`). -/
theorem cleanup_b88 (e : TopApiVDecEnv F K m d) {vnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 88 [.i64 vnWord]
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) vnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0) (vnWord := vnWord) (optVn := preVn)
    (by sep_frame; exact Entails.rfl) (fun hslt => ?_) (fun cap bp _ _ hvn hnz hslt => ?_)
  · ir_enter
    ir_branch_bv hbr
    · ir_sep_apply (forget_u64 (e.ab 0) vnWord)
      ir_sep_apply (uninit_merge (e.ab 0) 8 40 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
      exact IRReaches.conseq (by sep_frame) (cleanup_b50 e hpa hsa)
    · rw [hslt] at hbr; cases hbr
  · subst hvn
    ir_enter
    ir_branch_bv hbr
    · rw [hslt] at hbr; cases hbr
    · ir_enter; ir_steps
      ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
      ir_steps
      ir_sep_apply (forget_u64 (e.ab 0) (BitVec.ofNat 64 cap))
      ir_sep_apply (forget_u64 (e.ab 0 + 8#64) bp)
      ir_sep_apply (uninit_merge_off (e.ab 0) 8 8 32 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 8 40 (by decide))
      ir_sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
      exact IRReaches.conseq (by sep_frame) (cleanup_b50 e (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B94 [dropFlag, preVnWord]`: finish via `B51` (`dropFlag = 0`) or `B95 -> B88` (`dropFlag = 1`). -/
theorem cleanup_b94 (e : TopApiVDecEnv F K m d) {dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 94 [.i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  by_cases hdf : dropFlag = 0#64
  · subst hdf
    ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) 0#64 preVnWord preVn preV1 ⊢ ptsToUninit (e.ab 0) 0x160 by
      simp only [PreResidualOwn, ↓reduceIte]; exact Entails.rfl)
    ir_sep_apply (uninit_merge (e.ab 0) 0x160 0x11c0 (by decide))
    ir_enter; ir_branch_bv hbr
    · exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa hsa)
    · exfalso; simp at hbr
  · ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ⊢
        ⌜dropFlag = 1#64⌝ ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
          ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 by
      simp only [PreResidualOwn, hdf, ↓reduceIte]; exact Entails.rfl)
    ir_pure_left h1; subst h1
    ir_enter; ir_branch_bv hbr
    · exfalso; simp at hbr
    · ir_enter
      exact IRReaches.conseq (by sep_frame) (cleanup_b88 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B38 [dropFlag, preVnWord]`: finish via `B51` (`dropFlag = 0`) or `B39 -> B88` (`dropFlag = 1`). -/
theorem cleanup_b38 (e : TopApiVDecEnv F K m d) {dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 38 [.i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  by_cases hdf : dropFlag = 0#64
  · subst hdf
    ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) 0#64 preVnWord preVn preV1 ⊢ ptsToUninit (e.ab 0) 0x160 by
      simp only [PreResidualOwn, ↓reduceIte]; exact Entails.rfl)
    ir_sep_apply (uninit_merge (e.ab 0) 0x160 0x11c0 (by decide))
    ir_enter; ir_branch_bv hbr
    · exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa hsa)
    · exfalso; exact absurd hbr (by decide)
  · ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ⊢
        ⌜dropFlag = 1#64⌝ ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
          ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 by
      simp only [PreResidualOwn, hdf, ↓reduceIte]; exact Entails.rfl)
    ir_pure_left h1; subst h1
    ir_enter; ir_branch_bv hbr
    · exfalso; exact absurd hbr (by decide)
    · ir_enter
      exact IRReaches.conseq (by sep_frame) (cleanup_b88 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B92 [curVnWord, dropFlag, preVnWord]`: drop `OptVnWordOwn` at `ab 0 + 0x160` (via `B93`),
then `PreResidualOwn` via `B94`. -/
theorem cleanup_b92 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 92 [.i64 curVnWord, .i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x1190 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn)
    (by sep_frame; exact Entails.rfl) (fun hslt => ?_) (fun cap bp _ _ hvn hnz hslt => ?_)
  · ir_enter; ir_branch_bv hbr
    · ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) curVnWord)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
      exact IRReaches.conseq (by sep_frame) (cleanup_b94 e hpa hsa)
    · rw [hslt] at hbr; cases hbr
  · subst hvn
    ir_enter; ir_branch_bv hbr
    · rw [hslt] at hbr; cases hbr
    · ir_enter
      have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]; ir_steps
      ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
      ir_steps
      ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) (BitVec.ofNat 64 cap))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x168#64) bp)
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha170]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x168 8 32 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
      exact IRReaches.conseq (by sep_frame) (cleanup_b94 e (by omega) hsa)

set_option linter.unusedSectionVars false in
/-- `B85 [dropFlag, preVnWord]`: drop `OptVnWordOwn` at `ab 0 + 0x160` (via `B86`),
`OptChainPBOwn` at `ab 0 + 0x190` (`B87`), then `PreResidualOwn` via `B51`/`B88`. -/
theorem cleanup_b85 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 85 [.i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) := by
  have hB87 : ∀ (pa1 : Nat), e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1 →
      TopApiReaches e 87 [.i64 dropFlag, .i64 preVnWord]
        (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa1 sa) := by
    intro pa1 hpa1
    ir_enter
    ir_call (dropOptChainPbSpec m.Heap m.Block (e.ab 0 + 0x190#64) curCh pa1 sa d.deallocSN)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x50 0x1140 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
    by_cases hdf : dropFlag = 0#64
    · subst hdf
      ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) 0#64 preVnWord preVn preV1 ⊢ ptsToUninit (e.ab 0) 0x160 by
        simp only [PreResidualOwn, ↓reduceIte]; exact Entails.rfl)
      ir_sep_apply (uninit_merge (e.ab 0) 0x160 0x11c0 (by decide))
      ir_steps; ir_branch_bv hbr
      · exact IRReaches.conseq (by sep_frame) (exit_b51 e hpa1 hsa)
      · exfalso; simp at hbr
    · ir_sep_apply (show PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ⊢
          ⌜dropFlag = 1#64⌝ ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
            ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 by
        simp only [PreResidualOwn, hdf, ↓reduceIte]; exact Entails.rfl)
      ir_pure_left h1; subst h1
      ir_steps; ir_branch_bv hbr
      · exfalso; simp at hbr
      · exact IRReaches.conseq (by sep_frame) (cleanup_b88 e hpa1 hsa)
  refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn)
    (by sep_frame; exact Entails.rfl) (fun hslt => ?_) (fun cap bp _ _ hvn hnz hslt => ?_)
  · ir_enter; ir_steps; ir_branch_bv hbr
    · ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) curVnWord)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      exact IRReaches.conseq (by sep_frame) (hB87 pa hpa)
    · rw [hslt] at hbr; cases hbr
  · subst hvn
    ir_enter; ir_steps; ir_branch_bv hbr
    · rw [hslt] at hbr; cases hbr
    · ir_enter
      have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]; ir_steps
      ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
      ir_steps
      ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) (BitVec.ofNat 64 cap))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x168#64) bp)
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha170]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x168 8 32 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      exact IRReaches.conseq (by sep_frame) (hB87 _ (by omega))

/-- `B35 [sretPtr, dropFlag, preVnWord]`: write `Ok { state := [], key := none }` via `cst16_offb0`,
drop `curVn` (`B36`), `curCh` (`B37`), and `PreResidualOwn` (`B38`). -/
theorem cleanup_b35 (e : TopApiVDecEnv F K m d) {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok { state := [], key := none })
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 35 [.i64 e.sretPtr, .i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  have hB37 : ∀ (pa1 : Nat), e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1 →
      TopApiReaches e 37 [.i64 dropFlag, .i64 preVnWord]
        (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
          ptsToUninit (e.ab 0 + 0x160#64) 0x30 ∗
          OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
          ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
          m.Heap pa1 sa) := by
    intro pa1 hpa1
    ir_enter
    ir_call (dropOptChainPbSpec m.Heap m.Block (e.ab 0 + 0x190#64) curCh pa1 sa d.deallocSN)
    ir_steps
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x190 0x50 0x1140 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide))
    exact IRReaches.conseq (by sep_frame) (cleanup_b38 e hpa1 hsa)
  ir_sep_apply (uninit_split e.sretPtr 0x20 16 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x20#64), keyTail, hkeyTail
  have hpack : (ptsToU64 e.sretPtr .full 0#64 ∗
      ptsToU64 (e.sretPtr + 8#64) .full (BitVec.zeroExtend 64 1#32) ∗
      ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE cst16_offb0Atom.bytes 0)) ∗
      ptsTo (e.sretPtr + 0x20#64) .full keyTail) ⊢
      RecvResultOwn m.Block e.sretPtr .full (.ok { state := [], key := none }) := by
    have h1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
    rw [h1, cst16_offb0_w128_eq]
    have hpair := ptsToU64_pair_eq e.sretPtr 0#64 1#64
    refine Entails.trans (by rw [← sepConj_assoc, hpair]; exact Entails.rfl) ?_
    exact pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
  refine ir_split_optVnWord (block := m.Block) (ptr := e.ab 0 + 0x160#64) (vnWord := curVnWord) (optVn := curVn)
    (by sep_frame; exact Entails.rfl) (fun hslt => ?_) (fun cap bp _ _ hvn hnz hslt => ?_)
  · ir_enter; ir_sep_apply e.frame_ro_b0
    ir_steps; rw [topApiCallees_symAddr_24]; ir_steps
    ir_branch_bv hbr
    · ir_sep_apply hpack; rw [← hrecv]
      ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) curVnWord)
      have ha168 : ptsToUninit ((e.ab 0 + 0x160#64) + 8#64) 40 = ptsToUninit (e.ab 0 + 0x168#64) 40 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      exact IRReaches.conseq (by sep_frame) (hB37 pa hpa)
    · rw [hslt] at hbr; cases hbr
  · subst hvn
    ir_enter; ir_sep_apply e.frame_ro_b0
    ir_steps; rw [topApiCallees_symAddr_24]; ir_steps
    ir_branch_bv hbr
    · rw [hslt] at hbr; cases hbr
    · ir_sep_apply hpack; rw [← hrecv]
      ir_enter
      have ha168 : ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha168]; ir_steps
      ir_call (freeBlockBudgetSpec m.Heap m.Block bp cap pa sa d.deallocSN)
      ir_steps
      ir_sep_apply (forget_u64 (e.ab 0 + 0x160#64) (BitVec.ofNat 64 cap))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x168#64) bp)
      have ha170 : ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 := by
        rw [BitVec.add_assoc]; rfl
      ir_sep_rw [ha170]
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x168 8 32 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 8 40 (by decide))
      exact IRReaches.conseq (by sep_frame) (hB37 _ (by omega))

set_option linter.unusedSectionVars false in
/-- `B84 [sretPtr, w16, w8, dropFlag, preVnWord]`: finish writing 24-byte error to `sretPtr + 8`
and jump to `B85`. -/
theorem cleanup_b84 (e : TopApiVDecEnv F K m d) {w16 : BitVec 128}
    {w8 curVnWord dropFlag preVnWord : BitVec 64} {err : Error} {H : SepProp}
    {curVn preVn : Option VersionNegotiationPB} {curCh : Option ChainPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H) ⊢ SpqrErrorOwn dst .full err)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 84 [.i64 e.sretPtr, .v128 w16, .i64 w8, .i64 dropFlag, .i64 preVnWord]
      (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full curCh ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1140 ∗
        ptsToU64 e.sretPtr .full vecNoneNicheWord ∗
        ptsToUninit (e.sretPtr + 8#64) 40 ∗ H ∗ m.Heap pa sa) := by
  ir_enter; ir_steps
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
  ir_sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack)
  rw [← hrecv]
  exact IRReaches.conseq (by sep_frame) (cleanup_b85 e hpa hsa)

set_option linter.unusedSectionVars false in
/-- `B80 [sretPtr, preVnWord]`: copy 24-byte `SpqrErrorOwn` from `ab 0 + 0xb58` to `sretPtr + 8`
and drop `pre` via `B88`. -/
theorem cleanup_b80 (e : TopApiVDecEnv F K m d) {preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {err : Error} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    TopApiReaches e 80 [.i64 e.sretPtr, .i64 preVnWord]
      (e.frame ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord preVn ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗ V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full preV1 ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        SpqrErrorOwn (e.ab 0 + 0xb58#64) .full err ∗
        ptsToUninit (e.ab 0 + 0xb70#64) 0x7b0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  ir_enter
  ir_open_inv (spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb58#64) err (e.ab0_off_bnd 0xb58 24 (by decide)))
    as [w16, w8, H, hpack]
  have ha_b68 : ptsTo ((e.ab 0 + 0xb58#64) + 0x10#64) .full (leBytes64 w8) =
      ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b68]
  -- Step loads/stores (B80 also writes a scratch copy at ab 0 + 0x12f0..0x1308)
  ir_steps
  have h12f0 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 := by bv_solve
  have h1300 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffe0#64 = e.ab 0 + 0x1300#64 := by bv_solve
  simp only [AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word128OfBytesLE_leBytes128, h12f0, h1300]
  ir_sep_apply (show ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0xb58#64) 16 by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb58#64) (leBytes128 w16))
  ir_sep_apply (show ptsTo (e.ab 0 + 0xb68#64) .full (leBytes64 w8) ⊢ |==> ptsToUninit (e.ab 0 + 0xb68#64) 8 by
    simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (e.ab 0 + 0xb68#64) (leBytes64 w8))
  ir_sep_apply (show ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 w16) ⊢ |==> ptsToUninit (e.ab 0 + 0x12f0#64) 16 by
    simpa [AtomSep.Pure.leBytes128_length] using ptsTo_uninit_of_full (e.ab 0 + 0x12f0#64) (leBytes128 w16))
  ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) w8)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 16 8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 24 0x18 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb70 0x780 0x30 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 16 8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 24 0x7b0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x9f8 0x7c8 (by decide))
  ir_materialize_uninit (e.sretPtr + 0x20#64), resTail, hresTail
  ir_sep_apply (show ptsToU64 (e.sretPtr + 0x18#64) .full w8 ⊢ ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 w8) from Entails.rfl)
  ir_sep_apply (pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H e.hsret_bnd hresTail hpack)
  rw [← hrecv]
  exact IRReaches.conseq (by sep_frame) (cleanup_b88 e hpa hsa)

end CleanupBlocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
