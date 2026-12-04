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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `ChainPB` Niche Init, `params` Init, & Field Lenses (`ProtoDecodeStateChainFrame`)

Proves `0-sorry` initialization and field-lens separation-logic lemmas (`0xfc..0x124`, `0x2fc..0x30c`)
plus `protoPrefixStep_chainPB_mergeField` for Tag 2 (`ChainPB`) of
`_RNvCs9vWyNfiRYgx_4spqr12decode_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step
  bupd_frame_r length_leBytes64 length_leBytes32)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep
  protoPrefixStep_mergeInt32 protoPrefixStep_mergeUint64 protoPrefixStep_mergeBytes
  protoPrefixStep_mergeOptMessage protoPrefixStep_mergeRepeatedMessage protoPrefixStep_skipField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (ChainParamsPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (reaches_bupd_head ChainFlexOwn)

theorem protoPrefixStep_chainPB_mergeField (m : ChainPB) (tag : BitVec 32)
    (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainPB.mergeField m tag wt bs depth) := by
  unfold ChainPB.mergeField
  refine ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_
    (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ ?_)))))
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeInt32 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeRepeatedMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeBytes _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage _ _ _ _)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact protoPrefixStep_skipField _ _ _ _

theorem reaches_optChain_none_prep {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {tail : List (BitVec 8)} (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (htail : tail.length = 72)
    (hsplit : P ⊢ (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : ∀ tail8 : List (BitVec 8), tail8.length = 8 →
      Reaches onExit pc
        ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 8 ∗
          ptsToUninit (ptr + 0x28#64) 8 ∗ ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 4 ∗
          ptsTo (ptr + 0x44#64) .full tail8 ∗ ptsToUninit (ptr + 0x4c#64) 4) ∗ R) post) :
    Reaches onExit pc P post := by
  have _ := hb
  have hs1 : ptsTo (ptr + 8#64) .full tail =
      (ptsTo (ptr + 8#64) .full (tail.take 60) ∗ ptsTo (ptr + 0x44#64) .full (tail.drop 60)) := by
    conv_lhs => rw [← List.take_append_drop 60 tail]
    have h := ptsTo_append (addr := ptr + 8#64) (dq := .full)
      (bs1 := tail.take 60) (bs2 := tail.drop 60)
      (by rw [List.length_take_of_le (by omega), List.length_drop]; omega)
    rw [List.length_take_of_le (by omega),
        show (ptr + 8#64) + BitVec.ofNat 64 60 = ptr + 0x44#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  have hs2 : ptsTo (ptr + 0x44#64) .full (tail.drop 60) =
      (ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
       ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 (tail.drop 60)]
    have h := ptsTo_append (addr := ptr + 0x44#64) (dq := .full)
      (bs1 := (tail.drop 60).take 8) (bs2 := (tail.drop 60).drop 8)
      (by rw [List.length_take_of_le (by rw [List.length_drop]; omega), List.length_drop, List.length_drop]; omega)
    rw [List.length_take_of_le (by rw [List.length_drop]; omega),
        show (ptr + 0x44#64) + BitVec.ofNat 64 8 = ptr + 0x4c#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  have hj68 : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full (tail.take 60)) =
      ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) := by
    dsimp only [ptsToU64]
    have h := (ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 60)
      (by rw [length_leBytes64, List.length_take_of_le (by omega)]; decide)).symm
    rw [length_leBytes64] at h; exact h
  have hu68 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) ⊢ |==> ptsToUninit ptr 68 := by
    have hl : (leBytes64 vecNoneNicheWord ++ tail.take 60).length = 68 := by
      rw [List.length_append, length_leBytes64, List.length_take_of_le (by omega)]
    have h := ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take 60)
    rwa [hl] at h
  have hu4 : ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8) ⊢ |==> ptsToUninit (ptr + 0x4c#64) 4 := by
    have hl : ((tail.drop 60).drop 8).length = 4 := by rw [List.length_drop, List.length_drop]; omega
    have h := ptsTo_uninit_of_full (ptr + 0x4c#64) ((tail.drop 60).drop 8)
    rwa [hl] at h
  have h68_split : ptsToUninit ptr 68 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 8 ∗
       ptsToUninit (ptr + 0x28#64) 8 ∗ ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 4) := by
    have m0 := (ptsToUninit_merge_step (base := ptr) (m := 16) (n := 52) (by decide)).symm
    have m1 : ptsToUninit (ptr + 0x10#64) 52 = ptsToUninit (ptr + 0x10#64) 16 ∗ ptsToUninit (ptr + 0x20#64) 36 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x10#64) (m := 16) (n := 36) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x10#64 + BitVec.ofNat 64 16) = 0x20#64 from rfl] at h
    have m2 : ptsToUninit (ptr + 0x20#64) 36 = ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 28 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x20#64) (m := 8) (n := 28) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x20#64 + BitVec.ofNat 64 8) = 0x28#64 from rfl] at h
    have m3 : ptsToUninit (ptr + 0x28#64) 28 = ptsToUninit (ptr + 0x28#64) 8 ∗ ptsToUninit (ptr + 0x30#64) 20 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x28#64) (m := 8) (n := 20) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x28#64 + BitVec.ofNat 64 8) = 0x30#64 from rfl] at h
    have m4 : ptsToUninit (ptr + 0x30#64) 20 = ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 4 := by
      have h := (ptsToUninit_merge_step (base := ptr + 0x30#64) (m := 16) (n := 4) (by decide)).symm
      rwa [BitVec.add_assoc, show (0x30#64 + BitVec.ofNat 64 16) = 0x40#64 from rfl] at h
    rw [m0, m1, m2, m3, m4]
  have hbupd : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 68 ∗ ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
            ptsToUninit (ptr + 0x4c#64) 4) := by
    rw [hs1, hs2, ← sepConj_assoc, hj68]
    refine Entails.trans (sepConj_mono hu68 (sepConj_mono_right _ hu4)) ?_
    exact Entails.trans (bupd_frame_r _ _)
      (Carbon.bupd_mono (Entails.trans (sepConj_mono_right _ (Carbon.bupd_frame_l _ _))
        (Carbon.bupd_frame_l _ _))) |> fun h => Entails.trans h (Entails.of_eq (Carbon.bupd_trans _))
  refine reaches_bupd_head hsplit hbupd ?_
  rw [h68_split]; simp only [sepConj_assoc]
  exact Reaches.mono_pre (by sep_perm)
    (hk ((tail.drop 60).take 8) (by rw [List.length_take_of_le (by rw [List.length_drop]; omega)]))

theorem chainPB_default_of_writes (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {tail8 : List (BitVec 8)} (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (htail8 : tail8.length = 8) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗
     ptsTo (ptr + 0x44#64) .full tail8 ∗
     ptsTo (ptr + 0x4c#64) .full (leBytes32 0#32)) ⊢
      ChainPBOwn block ptr .full default := by
  have hp0 : ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) =
      (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64) := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 8#64) (by decide)
  have hp10 : ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x10#64) .full 0#64 ∗ ptsToU64 (ptr + 0x18#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 0x10#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    rwa [length_leBytes64, show (ptr + 0x10#64) + BitVec.ofNat 64 8 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h
  have hp30 : ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 0x30#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    rwa [length_leBytes64, show (ptr + 0x30#64) + BitVec.ofNat 64 8 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [hp0, hp10, hp30]
  have hb18 : (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb40 : (ptr + 0x40#64).toNat + 12 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hnr : (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ⊢ SpqrByteVecOwn block (ptr + 0x18#64) .full [] := by
    have hv := spqrByteVecOwn_empty_of_hdr block (ptr + 0x18#64) hb18
    rwa [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
         show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv
  have hcp : (ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8) ⊢
      OptChainParamsPBOwn (ptr + 0x40#64) .full none := by
    unfold OptChainParamsPBOwn
    rw [show (ptr + 0x40#64) + 4#64 = ptr + 0x44#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨hb40, htail8⟩ Entails.rfl
  unfold ChainPBOwn
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [show (default : ChainPB).links = [] from rfl,
             show (default : ChainPB).nextRoot = [] from rfl,
             show (default : ChainPB).currentEpoch = 0#64 from rfl,
             show (default : ChainPB).sendEpoch = 0#64 from rfl,
             show (default : ChainPB).params = none from rfl,
             show (default : ChainPB).direction = 0#32 from rfl,
             List.length_nil, ↓reduceIte, emp_sepConj]
  refine pure_sepConj_intro_left ⟨hb, Nat.le_refl _, by decide, by decide, by decide, by decide⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64 ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ∗
    ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 0#64 ∗
    (ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8) ∗
    ptsToU32 (ptr + 0x4c#64) .full 0#32) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono hnr (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcp))))))

theorem chainPB_expose_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ R_c : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c ∗
        ⌜(ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ⊢ ChainPBOwn block ptr .full pb⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb, hle, hc63, hnz, hal, hbbnd⟩
  dsimp only [ptsToU64]
  let R_c :=
    ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
    ptsTo (ptr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pb.links.length)) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
    ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗
    ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hback : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ⊢ ChainPBOwn block ptr .full pb := by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hb, hle, hc63, hnz, hal, hbbnd⟩ Entails.rfl
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ R_c)
  refine pure_sepConj_intro_left (by omega) ?_
  refine Entails.trans (by dsimp only [R_c]; sep_perm : _ ⊢ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hback)))

theorem chainPB_lens_direction (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x4c#64) .full (leBytes32 pb.direction) ∗ R_f ∗
        ⌜∀ v : BitVec 32, (ptsTo (ptr + 0x4c#64) .full (leBytes32 v) ∗ R_f) ⊢
          ChainPBOwn block ptr .full { pb with direction := v }⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params
  have hset : ∀ v : BitVec 32, (ptsTo (ptr + 0x4c#64) .full (leBytes32 v) ∗ R_f) ⊢
      ChainPBOwn block ptr .full { pb with direction := v } := fun v => by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU32]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU32]; sep_perm : _ ⊢ ptsTo (ptr + 0x4c#64) .full (leBytes32 pb.direction) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainPB_lens_currentEpoch (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗ R_f ∗
        ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x30#64) .full (leBytes64 v) ∗ R_f) ⊢
          ChainPBOwn block ptr .full { pb with currentEpoch := v }⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
    ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : BitVec 64, (ptsTo (ptr + 0x30#64) .full (leBytes64 v) ∗ R_f) ⊢
      ChainPBOwn block ptr .full { pb with currentEpoch := v } := fun v => by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU64]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU64]; sep_perm : _ ⊢ ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainPB_lens_sendEpoch (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ R_f ∗
        ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x38#64) .full (leBytes64 v) ∗ R_f) ⊢
          ChainPBOwn block ptr .full { pb with sendEpoch := v }⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : BitVec 64, (ptsTo (ptr + 0x38#64) .full (leBytes64 v) ∗ R_f) ⊢
      ChainPBOwn block ptr .full { pb with sendEpoch := v } := fun v => by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU64]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU64]; sep_perm : _ ⊢ ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainPB_lens_nextRoot (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ R_f : SepProp,
        SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗ R_f ∗
        ⌜∀ v : List (BitVec 8), (SpqrByteVecOwn block (ptr + 0x18#64) .full v ∗ R_f) ⊢
          ChainPBOwn block ptr .full { pb with nextRoot := v }⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : List (BitVec 8), (SpqrByteVecOwn block (ptr + 0x18#64) .full v ∗ R_f) ⊢
      ChainPBOwn block ptr .full { pb with nextRoot := v } := fun v => by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f]; sep_perm : _ ⊢ SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainPB_lens_params (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ R_f : SepProp,
        OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ R_f ∗
        ⌜∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ptr + 0x40#64) .full v ∗ R_f) ⊢
          ChainPBOwn block ptr .full { pb with params := v }⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ptr + 0x40#64) .full v ∗ R_f) ⊢
      ChainPBOwn block ptr .full { pb with params := v } := fun v => by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f]; sep_perm : _ ⊢ OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem reaches_optChainParams_none_prep {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {tail8 : List (BitVec 8)} (htail8 : tail8.length = 8)
    (hsplit : P ⊢ (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full tail8) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 4) ∗ R) post) :
    Reaches onExit pc P post := by
  have hj : (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full tail8) =
      ptsTo ptr .full (leBytes32 0#32 ++ tail8) := by
    dsimp only [ptsToU32]
    have h := (ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes32 0#32) (bs2 := tail8) (by rw [length_leBytes32, htail8]; decide)).symm
    rwa [length_leBytes32] at h
  have hbupd : (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full tail8) ⊢
      |==> (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 4) := by
    rw [hj]
    have hl : (leBytes32 0#32 ++ tail8).length = 12 := by rw [List.length_append, length_leBytes32, htail8]
    have hu12 : ptsTo ptr .full (leBytes32 0#32 ++ tail8) ⊢ |==> ptsToUninit ptr 12 := by
      simpa [hl] using ptsTo_uninit_of_full ptr (leBytes32 0#32 ++ tail8)
    exact Entails.trans hu12
      (Carbon.bupd_mono (Entails.of_eq (ptsToUninit_merge_step (base := ptr) (m := 8) (n := 4) (by decide)).symm))
  exact reaches_bupd_head hsplit hbupd hk

theorem chainParams_init_of_d8_wzr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hb : (ptr + 4#64).toNat + 8 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 1#64) ∗ ptsTo (ptr + 8#64) .full (leBytes32 0#32)) ⊢
      (ptsToU32 ptr .full 1#32 ∗ ChainParamsPBOwn block (ptr + 4#64) .full default) := by
  have heq : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
  rw [heq]
  have hs := ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
  rw [length_leBytes32] at hs; rw [hs, sepConj_assoc]
  refine sepConj_mono_right _ ?_
  unfold ChainParamsPBOwn
  rw [show (ptr + 4#64) + 4#64 = ptr + 8#64 by rw [BitVec.add_assoc]; rfl]
  exact pure_sepConj_intro_left hb Entails.rfl

/-! ## `ChainFlexOwn` Default Init & Field Lenses -/

theorem chainFlex_default_of_writes (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {tail8 : List (BitVec 8)} (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (htail8 : tail8.length = 8) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗
     ptsTo (ptr + 0x44#64) .full tail8 ∗
     ptsTo (ptr + 0x4c#64) .full (leBytes32 0#32)) ⊢
      ChainFlexOwn exactCap fr block ptr default := by
  have hp0 : ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) =
      (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64) := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 8#64) (by decide)
  have hp10 : ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x10#64) .full 0#64 ∗ ptsToU64 (ptr + 0x18#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 0x10#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    rwa [length_leBytes64, show (ptr + 0x10#64) + BitVec.ofNat 64 8 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h
  have hp30 : ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 0x30#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    rwa [length_leBytes64, show (ptr + 0x30#64) + BitVec.ofNat 64 8 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl] at h
  rw [hp0, hp10, hp30]
  have hb18 : (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb40 : (ptr + 0x40#64).toNat + 12 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hnr : (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
      ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ⊢ MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) [] := by
    have hv := maybeZeroCapByteVec_of_words fr block (ptr + 0x18#64) 1#64 hb18 (by decide)
    rwa [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
         show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv
  have hcp : (ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8) ⊢
      OptChainParamsPBOwn (ptr + 0x40#64) .full none := by
    unfold OptChainParamsPBOwn
    rw [show (ptr + 0x40#64) + 4#64 = ptr + 0x44#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨hb40, htail8⟩ Entails.rfl
  unfold ChainFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [show (default : ChainPB).links = [] from rfl,
             show (default : ChainPB).nextRoot = [] from rfl,
             show (default : ChainPB).currentEpoch = 0#64 from rfl,
             show (default : ChainPB).sendEpoch = 0#64 from rfl,
             show (default : ChainPB).params = none from rfl,
             show (default : ChainPB).direction = 0#32 from rfl,
             List.length_nil, ↓reduceIte, emp_sepConj]
  refine pure_sepConj_intro_left ⟨hb, Nat.le_refl _, by decide, by decide, by decide, by decide, fun _ => trivial⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64 ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes64 0#64)) ∗
    ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 0#64 ∗
    (ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8) ∗
    ptsToU32 (ptr + 0x4c#64) .full 0#32) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono hnr (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcp))))))

theorem chainFlex_lens_direction (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x4c#64) .full (leBytes32 pb.direction) ∗ R_f ∗
        ⌜∀ v : BitVec 32, (ptsTo (ptr + 0x4c#64) .full (leBytes32 v) ∗ R_f) ⊢
          ChainFlexOwn exactCap fr block ptr { pb with direction := v }⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params
  have hset : ∀ v : BitVec 32, (ptsTo (ptr + 0x4c#64) .full (leBytes32 v) ∗ R_f) ⊢
      ChainFlexOwn exactCap fr block ptr { pb with direction := v } := fun v => by
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU32]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU32]; sep_perm : _ ⊢ ptsTo (ptr + 0x4c#64) .full (leBytes32 pb.direction) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainFlex_lens_currentEpoch (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗ R_f ∗
        ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x30#64) .full (leBytes64 v) ∗ R_f) ⊢
          ChainFlexOwn exactCap fr block ptr { pb with currentEpoch := v }⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : BitVec 64, (ptsTo (ptr + 0x30#64) .full (leBytes64 v) ∗ R_f) ⊢
      ChainFlexOwn exactCap fr block ptr { pb with currentEpoch := v } := fun v => by
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU64]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU64]; sep_perm : _ ⊢ ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainFlex_lens_sendEpoch (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp,
        ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ R_f ∗
        ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x38#64) .full (leBytes64 v) ∗ R_f) ⊢
          ChainFlexOwn exactCap fr block ptr { pb with sendEpoch := v }⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : BitVec 64, (ptsTo (ptr + 0x38#64) .full (leBytes64 v) ∗ R_f) ⊢
      ChainFlexOwn exactCap fr block ptr { pb with sendEpoch := v } := fun v => by
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f, ptsToU64]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f, ptsToU64]; sep_perm : _ ⊢ ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainFlex_lens_nextRoot (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp,
        MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗ R_f ∗
        ⌜∀ (fr' : Bool) (v : List (BitVec 8)), (MaybeZeroCapByteVecOwn fr' block (ptr + 0x18#64) v ∗ R_f) ⊢
          ChainFlexOwn exactCap fr' block ptr { pb with nextRoot := v }⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ (fr' : Bool) (v : List (BitVec 8)), (MaybeZeroCapByteVecOwn fr' block (ptr + 0x18#64) v ∗ R_f) ⊢
      ChainFlexOwn exactCap fr' block ptr { pb with nextRoot := v } := fun fr' v => by
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f]; sep_perm : _ ⊢ MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainFlex_lens_params (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp,
        OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ R_f ∗
        ⌜∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ptr + 0x40#64) .full v ∗ R_f) ⊢
          ChainFlexOwn exactCap fr block ptr { pb with params := v }⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let R_f :=
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hset : ∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ptr + 0x40#64) .full v ∗ R_f) ⊢
      ChainFlexOwn exactCap fr block ptr { pb with params := v } := fun v => by
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp ?_
    dsimp only [R_f]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine Entails.trans (by dsimp only [R_f]; sep_perm : _ ⊢ OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ R_f) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame
