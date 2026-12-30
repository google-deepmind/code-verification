/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import

import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Core.V4.WP.Refinement
import GeneratedLean.CryptoAtoms
import GeneratedLean.VDec.MlKemV5Decaps768Decomp
import GeneratedLean.VDec.MlKemV5Decaps768WrapDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase
import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.FastSep

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Decaps

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 (State Step Steps Program)
open AsmCore (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open AsmCore.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent SepNoStop Entails emp Dfrac MachineRegs StackBelow
  ExecAt Reaches stopAllowed partialStopMon stopAllowedMon ptsTo ptsToUninit regsOwn AbiCallOk AbiSpec
  sepConj_assoc sepConj_comm sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_emp sepConj_elim_left sepConj_elim_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim
  sepImp_intro sepImp_elim pers_dup bupd_intro)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (Val W Ty MemW Op Term V4Fn V4Block BlockId VarId SymId CallConvId AllocaId
  CorePureOp BinOp CmpPred OvfPred CallConv CallConvTable V4CallSpec
  envGet envGetList evalCorePureOp wpOps wpTerm wpBlockStep wpBlockPartial wpFnPartial
  wpBlockPartial_fold wpBlockPartial_loop wpBlockPartial_mono wpBlockStep_mono)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg Arm64AtomHints
  Arm64AtomCalleeDesc Arm64DataRefDesc Arm64AtomSymDesc
  arm64V4Arch arm64RawTable arm64RawRel checkArm64Atom checkAtomNoTpidr
  checkArm64AtomPartialProgress FrameChunksAbLayout AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_atomVeneersLoaded atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundPartialMonNoTpidrWith
  arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
  abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith
  fnSpecAt_of_abiLowerSoundPartialMonNoTpidrWith
  callConvToCallSig? readCallConvArgs readCallConvRets
  wpOps_cons_pure_erased wpOps_cons_load_erased wpOps_cons_store_full_erased
  wpOps_cons_isaRaw_erased wpOps_cons_call_erased
  wpTerm_br_erased wpTerm_condBr_true_erased wpTerm_condBr_false_erased)
open ProofLib.Arm64.V4.Bridges (shallow_ptsTo_noWrap shallow_ptsToUninit_noWrap)
open CryptoGames.MLKEM (Mlkem768DecapsTerminates Shake128MatrixTerminates
  Shake128SeedTerminates shake128FirstBlocks parseRej12Candidates)
open CryptoGames.SHA3 (KeccakState keccakF1600 keccakF1600Round keccakPermuteN
  keccakAbsorb keccakExtractRate keccakRoundConstants keccakZeroState)
open LibsignalBinary.Generated.Crypto (cst8_off18Atom cst8_off20Atom cst8_off28Atom cst8_off30Atom
  libcrux_ml_kem_cst16_off3c0Atom libcrux_ml_kem_cst16_off3d0Atom
  libcrux_ml_kem_cst16_off3e0Atom libcrux_ml_kem_cst16_off3f0Atom
  libcrux_ml_kem_cst16_off400Atom libcrux_ml_kem_cst16_off410Atom
  libcrux_ml_kem_cst16_off420Atom libcrux_ml_kem_cst16_off430Atom
  libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_cc mlkemV5Decaps768_ccTable
  mlkemV5Decaps768_hints mlkemV5Decaps768_l1 mlkemV5Decaps768_atom_ok mlkemV5Decaps768_no_tpidr)
open GeneratedLean.VDec.MlKemV5Decaps768WrapDecomp (mlkemV5Decaps768Wrap_cc
  mlkemV5Decaps768Wrap_ccTable mlkemV5Decaps768Wrap_hints mlkemV5Decaps768Wrap_l1
  mlkemV5Decaps768Wrap_atom_ok mlkemV5Decaps768Wrap_no_tpidr)
open VerifiedLibraries.MuslRust (memcpySpec memsetSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (mlkemDecapsSym
  decapsulateWrapperAtom decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx
  decapsCtx_memcpy_ok decapsCtx_memset_ok decapsCtx_deserialize4_ok
  decapsCtx_keccak2_72_06_single_ok decapsCtx_keccak2_136_1f_single_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom keccak2_72_06Atom
  keccak2_136_1fAtom keccakRcAtom_word64 dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes
  keccak2_72_06SingleSpec keccak2_136_1fSingleSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (deserialize4Sym deserialize4Spec
  deserialize4Out)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (ConstantTimeOpsCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
  (parseRej12Chunk24)

/-! ## 1. Shared Byte-Slice, BitVec & `ptsTo` Aliases (`MlKemV5SymEngine`) -/

open ProofLib.Core.V5 (BufCell BufMem interpBufMem interpBufCell updateBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (disjointRange isDfracFull)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  idxTreeOfList get?_idxTreeOfList NatTrie FastEnv memWBeq memWBeq_eq_beq
  disjointRange_iff lookupSlot lookupSlot_mem dropOverlapSlots allDisjoint
  updateBytes_length updateBytes_slice_eq updateBytes_slice_disjoint
  bv64_add_ofNat_add bv64_add_ofNat_sub bv64_add_neg_ofNat bv64_align16_or bv64_add_toNat_le
  ptsTo_split_slice ptsTo_merge_slice ptsTo_split_two_disjoint ptsTo_split_four_disjoint
  ExtVal ExtBuf ExtBufsMatch ExtEnvMatches ExtCfg extEnvGet extEnvAllExact extValIsExact
  extEnvGet_matches extEnvGetList_matches extEnvMatches_map_eval extEnvMatches_eq_map_eval
  extBufsMatch_nil extBufsMatch_cons extBufsMatch_cons_elim
  stepExtPure stepExtOp stepExtOpsFast wpOps_of_stepExtOpsFast_rel wpOps_cons_call_arm64
  StackSeg interpStackSegs interpStackSegs_append stepSegStore stepUninitOp stepUninitOps
  stepUninitOpsFast stepUninitOpsFast_eq wpOps_of_stepUninitOpsFast
  segsContig stackMatchesSegs
)

private abbrev writeSlice := updateBytes
private theorem writeSlice_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) : (writeSlice bs off patch).length = bs.length :=
  updateBytes_length h
private theorem writeSlice_slice_eq {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) : ((writeSlice bs off patch).drop off).take patch.length = patch :=
  updateBytes_slice_eq h
private theorem writeSlice_slice_disjoint {bs patch : List (BitVec 8)} {off q n : Nat}
    (hoff : off + patch.length ≤ bs.length) (hdisj : off + patch.length ≤ q ∨ q + n ≤ off) :
    ((writeSlice bs off patch).drop q).take n = (bs.drop q).take n :=
  updateBytes_slice_disjoint hoff hdisj.symm

private theorem ptsTo_split3 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (h : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  rw [ptsTo_split_slice h h64]; sep_perm

private theorem ptsTo_reassemble3 {base : BitVec 64} {dq : Dfrac} {bs patch : List (BitVec 8)}
    {off : Nat} (h : off + patch.length ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 off) dq patch ∗
     ptsTo base dq (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) dq (bs.drop (off + patch.length))) =
      ptsTo base dq (writeSlice bs off patch) := by
  rw [← ptsTo_merge_slice h h64 rfl]; sep_perm

private theorem bv64_add_noWrap {base : BitVec 64} {len off n : Nat}
    (hNoWrap : base.toNat + len ≤ 2 ^ 64) (hBnd : off + n ≤ len) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
  bv64_add_toNat_le hNoWrap hBnd

private theorem interpBufCell_init_eq (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufCell arm64V4Arch.logic (.init a dq bs) = ptsTo a dq bs := rfl

private theorem interpBufCell_uninit_eq (a : BitVec 64) (n : Nat) :
    interpBufCell arm64V4Arch.logic (.uninit a n) = ptsToUninit a n := rfl

private theorem interpBufMem_nil_eq :
    interpBufMem arm64V4Arch.logic [] = emp := rfl

private theorem interpBufMem_cons_eq (c : BufCell) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (c :: rest) =
      (interpBufCell arm64V4Arch.logic c ∗ interpBufMem arm64V4Arch.logic rest) := rfl

private theorem ptsTo_split_four_upd34 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (hb1 : o1 + l1 ≤ bs.length) (hb2 : o2 + l2 ≤ bs.length)
    (hb3 : o3 + l3 ≤ bs.length) (hb4 : o4 + l4 ≤ bs.length)
    (h12 : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (h13 : o1 + l1 ≤ o3 ∨ o3 + l3 ≤ o1)
    (h14 : o1 + l1 ≤ o4 ∨ o4 + l4 ≤ o1) (h23 : o2 + l2 ≤ o3 ∨ o3 + l3 ≤ o2)
    (h24 : o2 + l2 ≤ o4 ∨ o4 + l4 ≤ o2) (h34 : o3 + l3 ≤ o4 ∨ o4 + l4 ≤ o3)
    (h64 : bs.length ≤ 2 ^ 64) :
    ∃ rest : SepProp,
      ptsTo base .full bs =
        (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
         ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
         ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
         ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗ rest) ∧
      ∀ p3 p4 : List (BitVec 8), p3.length = l3 → p4.length = l4 →
        (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
         ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
         ptsTo (base + BitVec.ofNat 64 o3) .full p3 ∗
         ptsTo (base + BitVec.ofNat 64 o4) .full p4 ∗ rest) =
        ptsTo base .full (updateBytes (updateBytes bs o3 p3) o4 p4) := by
  let segOf (buf : List (BitVec 8)) (p : Nat × Nat) : SepProp :=
    ptsTo (base + BitVec.ofNat 64 p.1) .full ((buf.drop p.1).take (p.2 - p.1))
  let foldSegs (buf : List (BitVec 8)) (segs : List (Nat × Nat)) : SepProp :=
    segs.foldr (fun p acc => segOf buf p ∗ acc) emp
  let disj (a b : Nat × Nat) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1
  have hSplit1 : ∀ (buf : List (BitVec 8)) (a b o l : Nat), a ≤ o → o + l ≤ b → b ≤ buf.length → buf.length ≤ 2 ^ 64 →
      segOf buf (a, b) = (segOf buf (o, o + l) ∗ segOf buf (a, o) ∗ segOf buf (o + l, b)) := fun buf a b o l _ _ _ _ => by
    dsimp only [segOf]
    have hsp := ptsTo_split_slice (base := base + BitVec.ofNat 64 a) (dq := .full)
      (bs := (buf.drop a).take (b - a)) (off := o - a) (len := l) (by simp; omega) (by simp; omega)
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, List.drop_take, List.drop_drop,
        bv64_add_ofNat_add, bv64_add_ofNat_add, show a + (o - a) = o by omega, show a + (o - a + l) = o + l by omega,
        show b - a - (o - a) = b - o by omega, show b - a - (o - a + l) = b - (o + l) by omega,
        List.take_take, Nat.min_eq_left (by omega)] at hsp
    rw [show o + l - o = l by omega, hsp]; sep_perm
  have hExtract : ∀ (segs : List (Nat × Nat)) (o l : Nat),
      (∀ p ∈ segs, p.1 ≤ p.2 ∧ p.2 ≤ bs.length) → segs.Pairwise disj → (∃ p ∈ segs, p.1 ≤ o ∧ o + l ≤ p.2) →
      ∃ segs' : List (Nat × Nat), (∀ p ∈ segs', p.1 ≤ p.2 ∧ p.2 ≤ bs.length) ∧ segs'.Pairwise disj ∧
        (∀ p ∈ segs', (∃ q ∈ segs, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧ (o + l ≤ p.1 ∨ p.2 ≤ o)) ∧
        (∀ q lq, (o + l ≤ q ∨ q + lq ≤ o) → (∃ p ∈ segs, p.1 ≤ q ∧ q + lq ≤ p.2) → ∃ p ∈ segs', p.1 ≤ q ∧ q + lq ≤ p.2) ∧
        (∀ buf : List (BitVec 8), buf.length = bs.length → foldSegs buf segs = (segOf buf (o, o + l) ∗ foldSegs buf segs')) := by
    intro segs o l hW hPw hEx
    induction segs with
    | nil => rcases hEx with ⟨_, hm, _⟩; cases hm
    | cons hd tl ih =>
      obtain ⟨hHdTl, hPwTl⟩ := List.pairwise_cons.mp hPw
      have hhd := hW hd (List.mem_cons_self ..); have htl := fun p hp => hW p (List.mem_cons_of_mem _ hp)
      by_cases hIn : hd.1 ≤ o ∧ o + l ≤ hd.2
      · refine ⟨(hd.1, o) :: (o + l, hd.2) :: tl,
          fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact ⟨hIn.1, by omega⟩; rcases List.mem_cons.mp hp with rfl | hp; exact ⟨hIn.2, hhd.2⟩; exact htl p hp,
          List.pairwise_cons.mpr ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact Or.inl (by omega); rcases hHdTl p hp with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)],
            List.pairwise_cons.mpr ⟨fun p hp => by rcases hHdTl p hp with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)], hPwTl⟩⟩,
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp; exact ⟨⟨hd, List.mem_cons_self .., Nat.le_refl _, by omega⟩, Or.inr (Nat.le_refl _)⟩
            rcases List.mem_cons.mp hp with rfl | hp; exact ⟨⟨hd, List.mem_cons_self .., by omega, Nat.le_refl _⟩, Or.inl (Nat.le_refl _)⟩
            exact ⟨⟨p, List.mem_cons_of_mem _ hp, Nat.le_refl _, Nat.le_refl _⟩, by rcases hHdTl p hp with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]⟩,
          fun q lq hDisj ⟨p, hp, hp1, hp2⟩ => by
            rcases List.mem_cons.mp hp with hpeq | hp
            · rw [hpeq] at hp1 hp2
              rcases hDisj with h | h
              · exact ⟨(o + l, hd.2), List.mem_cons_of_mem _ (List.mem_cons_self ..), h, hp2⟩
              · exact ⟨(hd.1, o), List.mem_cons_self .., hp1, h⟩
            · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), hp1, hp2⟩,
          fun buf hbl => by simp only [foldSegs, List.foldr_cons]; rw [hSplit1 buf hd.1 hd.2 o l hIn.1 hIn.2 (by omega) (by omega)]; sep_perm⟩
      · have hExTl : ∃ p ∈ tl, p.1 ≤ o ∧ o + l ≤ p.2 := by
          rcases hEx with ⟨p, hp, h1, h2⟩; rcases List.mem_cons.mp hp with rfl | hp; exact absurd ⟨h1, h2⟩ hIn; exact ⟨p, hp, h1, h2⟩
        obtain ⟨tl', hW', hPw', hSub', hCov', hEq'⟩ := ih htl hPwTl hExTl
        have hDisjHd : o + l ≤ hd.1 ∨ hd.2 ≤ o := by
          rcases hExTl with ⟨p, hp, _, _⟩; rcases hHdTl p hp with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
        refine ⟨hd :: tl',
          fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact hhd; exact hW' p hp,
          List.pairwise_cons.mpr ⟨fun p hp => by obtain ⟨⟨q, hq, _, _⟩, _⟩ := hSub' p hp; rcases hHdTl q hq with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)], hPw'⟩,
          fun p hp => by
            rcases List.mem_cons.mp hp with hpeq | hp
            · rw [hpeq]; exact ⟨⟨hd, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩, hDisjHd⟩
            · obtain ⟨⟨q, hq, hq1, hq2⟩, hdq⟩ := hSub' p hp; exact ⟨⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩, hdq⟩,
          fun q lq hDisj ⟨p, hp, hp1, hp2⟩ => by
            rcases List.mem_cons.mp hp with hpeq | hp
            · rw [hpeq] at hp1 hp2; exact ⟨hd, List.mem_cons_self .., hp1, hp2⟩
            · obtain ⟨p', hp', h1, h2⟩ := hCov' q lq hDisj ⟨p, hp, hp1, hp2⟩; exact ⟨p', List.mem_cons_of_mem _ hp', h1, h2⟩,
          fun buf hbl => by change (segOf buf hd ∗ foldSegs buf tl) = (segOf buf (o, o + l) ∗ (segOf buf hd ∗ foldSegs buf tl')); rw [hEq' buf hbl]; sep_perm⟩
  obtain ⟨s1, hW1, hP1, _, hC1, hE1⟩ := hExtract [(0, bs.length)] o1 l1 (by simp) (List.pairwise_singleton _ _) ⟨(0, bs.length), by simp, Nat.zero_le _, hb1⟩
  obtain ⟨s2, hW2, hP2, _, hC2, hE2⟩ := hExtract s1 o2 l2 hW1 hP1 (hC1 o2 l2 h12 ⟨(0, bs.length), by simp, Nat.zero_le _, hb2⟩)
  obtain ⟨s3, hW3, hP3, hSub3, hC3, hE3⟩ := hExtract s2 o3 l3 hW2 hP2 (hC2 o3 l3 h23 (hC1 o3 l3 h13 ⟨(0, bs.length), by simp, Nat.zero_le _, hb3⟩))
  obtain ⟨s4, hW4, _, hSub4, _, hE4⟩ := hExtract s3 o4 l4 hW3 hP3 (hC3 o4 l4 h34 (hC2 o4 l4 h24 (hC1 o4 l4 h14 ⟨(0, bs.length), by simp, Nat.zero_le _, hb4⟩)))
  have hAll : ∀ buf : List (BitVec 8), buf.length = bs.length →
      ptsTo base .full buf = (segOf buf (o1, o1 + l1) ∗ segOf buf (o2, o2 + l2) ∗ segOf buf (o3, o3 + l3) ∗ segOf buf (o4, o4 + l4) ∗ foldSegs buf s4) := fun buf hbl => by
    have h0 : ptsTo base .full buf = foldSegs buf [(0, bs.length)] := by
      simp only [foldSegs, List.foldr_cons, List.foldr_nil, segOf, AtomSep.sepConj_emp, List.drop_zero, Nat.sub_zero,
        show base + BitVec.ofNat 64 0 = base by bv_omega, ← hbl, List.take_length]
    rw [h0, hE1 buf hbl, hE2 buf hbl, hE3 buf hbl, hE4 buf hbl]
  refine ⟨foldSegs bs s4, by simpa only [segOf, Nat.add_sub_cancel_left] using hAll bs rfl, fun p3 p4 hp3 hp4 => ?_⟩
  let bs' := updateBytes (updateBytes bs o3 p3) o4 p4
  have hLen1 : (updateBytes bs o3 p3).length = bs.length := updateBytes_length (by rw [hp3]; exact hb3)
  have hLen2 : bs'.length = bs.length := (updateBytes_length (by rw [hLen1, hp4]; exact hb4)).trans hLen1
  have hSegEq : ∀ p : Nat × Nat, (o3 + l3 ≤ p.1 ∨ p.2 ≤ o3) → (o4 + l4 ≤ p.1 ∨ p.2 ≤ o4) → p.1 ≤ p.2 → segOf bs' p = segOf bs p := fun p _ _ _ => by
    dsimp only [segOf]; congr 1
    rw [updateBytes_slice_disjoint (by rw [hLen1]; omega) (by omega : p.1 + (p.2 - p.1) ≤ o4 ∨ o4 + p4.length ≤ p.1),
        updateBytes_slice_disjoint (by omega) (by omega : p.1 + (p.2 - p.1) ≤ o3 ∨ o3 + p3.length ≤ p.1)]
  have hFoldEq : foldSegs bs' s4 = foldSegs bs s4 := by
    have hF : ∀ l : List (Nat × Nat), (∀ p ∈ l, (o3 + l3 ≤ p.1 ∨ p.2 ≤ o3) ∧ (o4 + l4 ≤ p.1 ∨ p.2 ≤ o4) ∧ p.1 ≤ p.2) → foldSegs bs' l = foldSegs bs l := by
      intro l; induction l with | nil => intro _; rfl | cons hd tl ih =>
        intro hD; have hhd := hD hd (List.mem_cons_self ..)
        change (segOf bs' hd ∗ foldSegs bs' tl) = (segOf bs hd ∗ foldSegs bs tl)
        rw [hSegEq hd hhd.1 hhd.2.1 hhd.2.2, ih (fun p hp => hD p (List.mem_cons_of_mem _ hp))]
    exact hF s4 fun p hp => by
      obtain ⟨⟨q, hq, _, _⟩, hd4⟩ := hSub4 p hp; obtain ⟨_, hd3⟩ := hSub3 q hq
      exact ⟨by rcases hd3 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)], hd4, (hW4 p hp).1⟩
  have h3eq : segOf bs' (o3, o3 + l3) = ptsTo (base + BitVec.ofNat 64 o3) .full p3 := by
    dsimp only [segOf]; rw [Nat.add_sub_cancel_left,
      updateBytes_slice_disjoint (by rw [hLen1]; omega) (by omega : o3 + l3 ≤ o4 ∨ o4 + p4.length ≤ o3), ← hp3, updateBytes_slice_eq (by omega)]
  have h4eq : segOf bs' (o4, o4 + l4) = ptsTo (base + BitVec.ofNat 64 o4) .full p4 := by
    dsimp only [segOf]; rw [Nat.add_sub_cancel_left, ← hp4, updateBytes_slice_eq (by rw [hLen1]; omega)]
  rw [hAll bs' hLen2, hSegEq (o1, o1 + l1) h13.symm h14.symm (by omega), hSegEq (o2, o2 + l2) h23.symm h24.symm (by omega), h3eq, h4eq, hFoldEq]
  simp only [segOf, Nat.add_sub_cancel_left]

private theorem entails_pure_frame {p : Prop} {A B F : SepProp} (hp : p) (h : A = B ∗ F) : A ⊢ (⌜p⌝ ∗ B) ∗ F := by
  rw [h, AtomSep.sepConj_assoc]
  exact (AtomSep.Entails.of_eq (AtomSep.emp_sepConj _).symm).trans (AtomSep.sepConj_mono (AtomSep.pure_intro hp) (AtomSep.Entails.refl _))

private def valEq : Val → Val → Bool
  | .int .w8 v1, .int .w8 v2 => Nat.beq v1.toNat v2.toNat | .int .w16 v1, .int .w16 v2 => Nat.beq v1.toNat v2.toNat
  | .int .w32 v1, .int .w32 v2 => Nat.beq v1.toNat v2.toNat | .int .w64 v1, .int .w64 v2 => Nat.beq v1.toNat v2.toNat
  | .v128 v1, .v128 v2 => Nat.beq v1.toNat v2.toNat | .bool b1, .bool b2 => b1 == b2 | _, _ => false

private theorem valEq_sound {a b : Val} (h : valEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [valEq] at h ⊢ <;> try cases h
  · rename_i w1 _ w2 _; cases w1 <;> cases w2 <;> simp only [] at h ⊢ <;> first | cases h | exact congrArg (Val.int _) (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h))
  · exact congrArg Val.v128 (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h))
  · exact congrArg Val.bool (beq_iff_eq.mp h)

private def listEqBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true | x :: xs, y :: ys => eq x y && listEqBy eq xs ys | _, _ => false

private theorem listEqBy_sound {α : Type} {eq : α → α → Bool}
    (hs : ∀ {a b : α}, eq a b = true → a = b) {l1 l2 : List α} (h : listEqBy eq l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [listEqBy] at h ⊢
  | cons x xs ih => cases l2 with | nil => simp [listEqBy] at h | cons y ys => simp only [listEqBy, Bool.and_eq_true] at h; rw [hs h.1, ih h.2]

private def dec768BlocksTree : ProofLib.Arm64.V4.IdxTree V4Block := idxTreeOfList mlkemV5Decaps768_l1.blocks
private theorem dec768BlocksTree_get? (i : Nat) : dec768BlocksTree.get? i = mlkemV5Decaps768_l1.blocks[i]? := get?_idxTreeOfList mlkemV5Decaps768_l1.blocks i

private def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)
private theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

private def forceIdxTree {α β : Type} : ProofLib.Arm64.V4.IdxTree α → (ProofLib.Arm64.V4.IdxTree α → β) → β
  | .empty, k => k .empty
  | .leaf a, k => k (.leaf a)
  | .node s l r, k => forceNat s fun s' => forceIdxTree l fun l' => forceIdxTree r fun r' => k (.node s' l' r')
private theorem forceIdxTree_eq {α β : Type} : ∀ (t : ProofLib.Arm64.V4.IdxTree α) (k : ProofLib.Arm64.V4.IdxTree α → β), forceIdxTree t k = k t
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node s l r, k => by dsimp only [forceIdxTree]; rw [forceNat_eq, forceIdxTree_eq l, forceIdxTree_eq r]

private theorem forceTrie_eq {α β : Type} (t : NatTrie α) (k : NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by cases t <;> rfl

private def forceList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => forceList xs fun xs' => k (x :: xs')
private theorem forceList_eq {α β : Type} : ∀ (l : List α) (k : List α → β), forceList l k = k l
  | [], _ => rfl
  | _ :: _, _ => by simp only [forceList, forceList_eq]

private def fastEnvPushK {α β : Type} (e : FastEnv α) (v : α) (k : FastEnv α → β) : β :=
  forceNat (Nat.add e.depth 1) fun d' =>
    MlKemV5RejKeccak.forceTrie (e.trie.set e.depth (some v)) fun t' =>
      k ⟨d', t'⟩
private theorem fastEnvPushK_eq {α β : Type} (e : FastEnv α) (v : α) (k : FastEnv α → β) :
    fastEnvPushK e v k = k (e.push v) := by
  simp only [fastEnvPushK, FastEnv.push, forceNat_eq, forceTrie_eq]

private def fastEnvPushListK {α β : Type} : FastEnv α → List α → (FastEnv α → β) → β
  | e, [], k => k e
  | e, v :: rest, k => fastEnvPushK e v fun e' => fastEnvPushListK e' rest k
private theorem fastEnvPushListK_eq {α β : Type} :
    ∀ (e : FastEnv α) (xs : List α) (k : FastEnv α → β), fastEnvPushListK e xs k = k (FastEnv.pushList e xs)
  | _, [], _ => rfl
  | _, _ :: _, _ => by simp only [fastEnvPushListK, fastEnvPushK_eq, FastEnv.pushList, fastEnvPushListK_eq]

private def fastEnvOfArgsK {α β : Type} (args : List α) (k : FastEnv α → β) : β :=
  fastEnvPushListK FastEnv.empty args k
private theorem fastEnvOfArgsK_eq {α β : Type} (args : List α) (k : FastEnv α → β) :
    fastEnvOfArgsK args k = k (FastEnv.ofArgs args) :=
  fastEnvPushListK_eq FastEnv.empty args k

private theorem nat_land1_eq (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& 1 = n % 2; simp [Nat.and_two_pow_sub_one_eq_mod n 1]
private theorem nat_land7_eq (n : Nat) : Nat.land n 7 = n % 8 := by
  change n &&& 7 = n % 8; simpa using Nat.and_two_pow_sub_one_eq_mod n 3
private theorem nat_land15_eq (n : Nat) : Nat.land n 15 = n % 16 := by
  change n &&& 15 = n % 16; simpa using Nat.and_two_pow_sub_one_eq_mod n 4
private theorem nat_shr3_eq (n : Nat) : Nat.shiftRight n 3 = n / 8 := by
  change n >>> 3 = n / 8; simpa using Nat.shiftRight_eq_div_pow n 3
private theorem nat_shl3_eq (n : Nat) : Nat.shiftLeft n 3 = 8 * n := by
  change n <<< 3 = 8 * n; rw [Nat.shiftLeft_eq, Nat.mul_comm]
private theorem nat_shl1_eq (n : Nat) : Nat.shiftLeft n 1 = 2 * n := by
  change n <<< 1 = 2 * n; rw [Nat.shiftLeft_eq, Nat.mul_comm]
private theorem nat_shr1_eq (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2; simpa using Nat.shiftRight_eq_div_pow n 1

/-! ## 2. Memory-Safety Prologue Engine (`b0..b85`, backed by `MlKemV5SymEngine`) -/

private def msMemcpyV4Spec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 v0] => ⌜v0 = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
    | _, _ => ⌜False⌝

private def msMemsetV4Spec (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre
    | [.int .w64 dst, .int .w64 _, .int .w64 n] => ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full oldBs
    | _ => ⌜False⌝
  post
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 v0] => ⌜v0 = dst⌝ ∗ ptsTo dst .full (List.replicate n.toNat (c.truncate 8))
    | _, _ => ⌜False⌝

private def msDeser4V4Spec (dq : Dfrac) (inBs oldOut : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre
    | [.int .w64 src, .int .w64 n, .int .w64 dst] => ⌜8 ≤ n.toNat ∧ inBs.length = 8 ∧ oldOut.length = 32⌝ ∗ ptsTo src dq inBs ∗ ptsTo dst .full oldOut
    | _ => ⌜False⌝
  post
    | [.int .w64 src, _, .int .w64 dst], [] => ptsTo src dq inBs ∗ ∃ₛ outBs : List (BitVec 8), ⌜outBs.length = 32⌝ ∗ ptsTo dst .full outBs
    | _, _ => ⌜False⌝

private def msKeccak72V4Spec (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre
    | [.int .w64 desc, .int .w64 out0, .int .w64 out1] =>
      ⌜msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ old0.length = 64 ∧ old1.length = 64⌝ ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗ ptsTo out0 .full old0 ∗ ptsTo out1 .full old1
    | _ => ⌜False⌝
  post
    | [.int .w64 desc, .int .w64 out0, .int .w64 out1], [_] =>
      ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗
      ∃ₛ r0 r1 : List (BitVec 8), ⌜r0.length = 64 ∧ r1.length = 64⌝ ∗ ptsTo out0 .full r0 ∗ ptsTo out1 .full r1
    | _, _ => ⌜False⌝

private def msKeccak136V4Spec (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre
    | [.int .w64 desc, .int .w64 out0, .int .w64 l0, .int .w64 out1, .int .w64 l1] =>
      ⌜(outLen = 32 ∨ outLen = 128) ∧ l0 = BitVec.ofNat 64 outLen ∧ l1 = BitVec.ofNat 64 outLen ∧
        msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ old0.length = outLen ∧ old1.length = outLen⌝ ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗ ptsTo out0 .full old0 ∗ ptsTo out1 .full old1
    | _ => ⌜False⌝
  post
    | [.int .w64 desc, .int .w64 out0, _, .int .w64 out1, _], [_] =>
      ptsTo desc dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗ ptsTo p dq msg ∗
      ∃ₛ r0 r1 : List (BitVec 8), ⌜r0.length = outLen ∧ r1.length = outLen⌝ ∗ ptsTo out0 .full r0 ∗ ptsTo out1 .full r1
    | _, _ => ⌜False⌝

private structure MSCallsOk (envCtx : Arm64EnvCtx) : Prop where
  call_memcpy : ∀ dq dstBs srcBs, envCtx.calls 0 1 (msMemcpyV4Spec dq dstBs srcBs)
  call_memset : ∀ oldBs, envCtx.calls 1 1 (msMemsetV4Spec oldBs)
  call_deser4 : ∀ dq inBs oldOut, envCtx.calls 10 2 (msDeser4V4Spec dq inBs oldOut)
  call_keccak72 : ∀ dqDesc dq p msg old0 old1, envCtx.calls 18 1 (msKeccak72V4Spec dqDesc dq p msg old0 old1)
  call_keccak136 : ∀ outLen dqDesc dq p msg old0 old1, envCtx.calls 19 3 (msKeccak136V4Spec outLen dqDesc dq p msg old0 old1)

private def msSymMap : SymId → Int → Option ExtVal
  | s, .ofNat off =>
    match s with
    | 7 => some (.ptr 4 off) | 11 => some (.ptr 4 (134 + off)) | 13 => some (.ptr 4 (248 + off)) | 15 => some (.ptr 4 (124 + off))
    | 20 => some (.ptr 5 off) | 2 => some (.ptr 6 off) | 3 => some (.ptr 7 off) | 4 => some (.ptr 8 off)
    | 5 => some (.ptr 9 off) | 6 => some (.ptr 10 off) | 8 => some (.ptr 11 off) | 9 => some (.ptr 12 off)
    | 12 => some (.ptr 13 off) | 14 => some (.ptr 14 off) | 16 => some (.ptr 15 off) | 17 => some (.ptr 16 off)
    | 21 => some (.ptr 17 off) | 22 => some (.ptr 18 off) | 23 => some (.ptr 19 off) | _ => none
  | _, .negSucc _ => none

private def msAllocaMap : AllocaId → Int → Option ExtVal
  | 0, .ofNat off => some (.ptr 0 off) | _, _ => none

private abbrev msExtCfg : ExtCfg := { align0 := true, allowAny := true }

private def withBasesGo (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) : Nat → List ExtBuf → List ExtBuf
  | _, [] => []
  | i, eb :: rest => { eb with base := bases i, dq := if i == 0 then eb.dq else dqs i } :: withBasesGo bases dqs (i + 1) rest

private theorem withBasesGo_length (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) :
    ∀ n ebufs, (withBasesGo bases dqs n ebufs).length = ebufs.length
  | _, [] => rfl | n, _ :: rest => by simp [withBasesGo, withBasesGo_length bases dqs (n + 1) rest]

private theorem withBasesGo_getElem? (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) :
    ∀ n (ebufs : List ExtBuf) i, (withBasesGo bases dqs n ebufs)[i]? =
      (ebufs[i]?).map fun (eb : ExtBuf) => { eb with base := bases (n + i), dq := if n + i == 0 then eb.dq else dqs (n + i) }
  | _, [], _ => rfl
  | _, _ :: _, 0 => by simp [withBasesGo]
  | n, _ :: rest, i + 1 => by
    simp only [withBasesGo, List.getElem?_cons_succ, withBasesGo_getElem? bases dqs (n + 1) rest i, show n + 1 + i = n + (i + 1) by omega]

private def withBases (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) (ebufs : List ExtBuf) : List ExtBuf :=
  withBasesGo bases dqs 0 ebufs

private theorem withBases_length (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) (ebufs : List ExtBuf) :
    (withBases bases dqs ebufs).length = ebufs.length := withBasesGo_length bases dqs 0 ebufs

private theorem withBases_getElem? (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) (ebufs : List ExtBuf) (i : Nat) :
    (withBases bases dqs ebufs)[i]? = (ebufs[i]?).map fun eb => { eb with base := bases i, dq := if i == 0 then eb.dq else dqs i } := by
  simpa [withBases] using withBasesGo_getElem? bases dqs 0 ebufs i

private theorem withBases_set (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) (ebufs : List ExtBuf) (i : Nat) (eb : ExtBuf) :
    withBases bases dqs (ebufs.set i eb) = (withBases bases dqs ebufs).set i { eb with base := bases i, dq := if i == 0 then eb.dq else dqs i } := by
  apply List.ext_getElem?; intro j
  by_cases hj : j = i
  · subst hj; by_cases hlt : j < ebufs.length
    · rw [withBases_getElem?, List.getElem?_set_self hlt, List.getElem?_set_self (by rw [withBases_length]; exact hlt)]; rfl
    · rw [withBases_getElem?, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [List.length_set, withBases_length]; omega)]; rfl
  · rw [withBases_getElem?, List.getElem?_set_ne (Ne.symm hj), List.getElem?_set_ne (Ne.symm hj), withBases_getElem?]

private theorem withBases_bases (bases : Nat → BitVec 64) (dqs : Nat → Dfrac) (ebufs : List ExtBuf) :
    ∀ i eb, (withBases bases dqs ebufs)[i]? = some eb → eb.base = bases i := fun i _ h => by
  rw [withBases_getElem?, Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; rfl

private theorem extBufLoad_withBase (allowAny : Bool) (eb : ExtBuf) (b : BitVec 64) (dq : Dfrac) (w : MemW) (off : Nat) :
    MlKemV5SymEngine.extBufLoad allowAny { eb with base := b, dq := dq } w off = MlKemV5SymEngine.extBufLoad allowAny eb w off := rfl

private theorem stepExtOp_withBases_of_some (bases : Nat → BitVec 64) (dqs : Nat → Dfrac)
    {op : Op} {senv senv' : List ExtVal} {ebufs ebufs' : List ExtBuf}
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded)
    (h : stepExtOp msExtCfg msSymMap msAllocaMap op senv ebufs = some (senv', ebufs')) :
    stepExtOp msExtCfg msSymMap msAllocaMap op senv (withBases bases dqs ebufs) = some (senv', withBases bases dqs ebufs') := by
  cases op with
  | pure _ _ => simp only [stepExtOp, Option.map_eq_some_iff] at h ⊢; rcases h with ⟨ev, hp, hEq⟩; cases hEq; exact ⟨ev, hp, rfl⟩
  | assert c =>
    simp only [stepExtOp] at h ⊢; revert h
    cases extEnvGet senv c with
    | val v => cases v with | bool b => cases b <;> (intro h; cases h); rfl | _ => intro h; cases h
    | _ => intro h; cases h
  | isaRaw id vs =>
    simp only [stepExtOp, ↓reduceIte] at h ⊢
    cases h1 : MlKemV5SymEngine.extractExtVals (vs.map (extEnvGet senv)) <;> simp only [h1] at h ⊢
    · cases h3 : arm64RawTable id <;> simp only [h3] at h ⊢ <;> cases h; rfl
    · rename_i vals; cases h2 : MlKemV5BufSim.evalMlKemRaw id vals <;> simp only [h2] at h ⊢
      · cases h3 : arm64RawTable id <;> simp only [h3] at h ⊢ <;> cases h; rfl
      · cases h; rfl
  | load w a =>
    simp only [stepExtOp] at h ⊢; revert h
    cases extEnvGet senv a with
    | ptr i off =>
      intro h; dsimp only at h ⊢; cases hi : ebufs[i]? with | none => simp [hi] at h | some eb =>
      simp only [hi, Option.bind_some, Option.map_eq_some_iff] at h; rcases h with ⟨ev, hld, hEq⟩; cases hEq
      rw [withBases_getElem?, hi]; simp [extBufLoad_withBase, hld]
    | _ => intro h; cases h
  | store w a v =>
    simp only [stepExtOp] at h ⊢; revert h
    cases extEnvGet senv a with
    | ptr i off =>
      intro h; dsimp only at h ⊢; cases hi : ebufs[i]? with | none => simp [hi] at h | some eb =>
      simp only [hi, Option.bind_some, Option.map_eq_some_iff] at h; rcases h with ⟨eb', hst, hEq⟩; cases hEq
      have hi0 : i = 0 := by by_contra hne; have hdq := hDq0 i eb hne hi; unfold MlKemV5SymEngine.extBufStore at hst; simp [hdq, isDfracFull] at hst
      subst hi0; rw [withBases_getElem?, hi]; simp only [Option.map_some, Option.bind_some, beq_self_eq_true, ↓reduceIte]
      have hSt' : MlKemV5SymEngine.extBufStore { eb with base := bases 0 } w off (extEnvGet senv v) = some { eb' with base := bases 0 } := by
        unfold MlKemV5SymEngine.extBufStore at hst ⊢; split at hst <;> cases hst; rename_i hc; simp [hc]
      rw [hSt', Option.map_some, withBases_set]; rfl
    | _ => intro h; cases h
  | _ => cases h

private def pruneW64Slots (eb : ExtBuf) : ExtBuf := { eb with slots := eb.slots.filter fun s => memWBeq s.2.1 .w64 }

private theorem extBuf_matches_pruneW64 {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell}
    (h : eb.Matches bases c) : (pruneW64Slots eb).Matches bases c := by
  rcases h with ⟨bs, hEq, hLen, h64, hC, hCh, hSl⟩
  exact ⟨bs, hEq, hLen, h64, hC, hCh, fun off w ev hm => hSl off w ev (List.mem_of_mem_filter hm)⟩

private def msIsWritable (eb : ExtBuf) : Bool := isDfracFull eb.dq && eb.constBytes.isNone && eb.chunk16.isNone

private theorem isDfracFull_eq_full {dq : Dfrac} (h : isDfracFull dq = true) : dq = .full := by
  unfold isDfracFull at h; split at h <;> first | rfl | cases h

private theorem msIsWritable_spec {eb : ExtBuf} (h : msIsWritable eb = true) :
    eb.dq = .full ∧ eb.constBytes = none ∧ eb.chunk16 = none := by
  unfold msIsWritable at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨isDfracFull_eq_full h.1.1, h.1.2, h.2⟩

private def msStepKeccak (ebufs : List ExtBuf) (oDesc o0 o1 outLen msgLim : Nat) : Option (List ExtBuf) :=
  match ebufs[0]? with
  | none => none
  | some eb0 =>
    match lookupSlot oDesc .w64 eb0.slots, lookupSlot (oDesc + 8) .w64 eb0.slots,
          lookupSlot (oDesc + 16) .w64 eb0.slots, lookupSlot (oDesc + 24) .w64 eb0.slots with
    | some (.ptr bp op), some (.val (.int .w64 l0)), some (.ptr bp' op'), some (.val (.int .w64 l1)) =>
      match ebufs[bp]? with
      | none => none
      | some ebp =>
        let msgLen := l0.toNat
        if bp == bp' && op == op' && l0 == l1 && Nat.blt msgLen msgLim &&
           msIsWritable eb0 && Nat.ble (oDesc + 32) eb0.len && Nat.ble (op + msgLen) ebp.len &&
           Nat.ble (o0 + outLen) eb0.len && Nat.ble (o1 + outLen) eb0.len &&
           disjointRange oDesc 32 o0 outLen && disjointRange oDesc 32 o1 outLen && disjointRange o0 outLen o1 outLen &&
           (bp != 0 || (disjointRange oDesc 32 op msgLen && disjointRange op msgLen o0 outLen && disjointRange op msgLen o1 outLen)) then
          some (ebufs.set 0 { eb0 with slots := dropOverlapSlots o1 outLen (dropOverlapSlots o0 outLen eb0.slots) })
        else none
    | _, _, _, _ => none

private def msStepCall (sym : SymId) (cc : CallConvId) (sargs senv : List ExtVal) (ebufs : List ExtBuf) : Option (List ExtVal × List ExtBuf) :=
  match sym, cc, sargs with
  | 0, 1, [.ptr bd od, .ptr bs os, .val (.int .w64 nv)] => match ebufs[bd]?, ebufs[bs]? with
    | some ebd, some ebs => let n := nv.toNat
      if msIsWritable ebd && Nat.ble (od + n) ebd.len && Nat.ble (os + n) ebs.len && (bd != bs || disjointRange od n os n) then
        some (.ptr bd od :: senv, ebufs.set bd { ebd with slots := dropOverlapSlots od n ebd.slots }) else none
    | _, _ => none
  | 1, 1, [.ptr bd od, .val (.int .w64 _), .val (.int .w64 nv)] => match ebufs[bd]? with
    | some ebd => let n := nv.toNat
      if msIsWritable ebd && Nat.ble (od + n) ebd.len then some (.ptr bd od :: senv, ebufs.set bd { ebd with slots := dropOverlapSlots od n ebd.slots }) else none
    | none => none
  | 10, 2, [.ptr bs os, .val (.int .w64 nv), .ptr bd od] => match ebufs[bs]?, ebufs[bd]? with
    | some ebs, some ebd =>
      if Nat.ble 8 nv.toNat && Nat.ble (os + 8) ebs.len && msIsWritable ebd && Nat.ble (od + 32) ebd.len && (bd != bs || disjointRange od 32 os 8) then
        some (senv, ebufs.set bd { ebd with slots := dropOverlapSlots od 32 ebd.slots }) else none
    | _, _ => none
  | 18, 1, [.ptr 0 oDesc, .ptr 0 o0, .ptr 0 o1] => (msStepKeccak ebufs oDesc o0 o1 64 72).map (.any :: senv, ·)
  | 19, 3, [.ptr 0 oDesc, .ptr 0 o0, .val (.int .w64 ol0), .ptr 0 o1, .val (.int .w64 ol1)] =>
    let outLen := ol0.toNat; if ol0 == ol1 && (outLen == 32 || outLen == 128) then (msStepKeccak ebufs oDesc o0 o1 outLen (2 ^ 32)).map (.any :: senv, ·) else none
  | _, _, _ => none

private def msStepOp (op : Op) (senv : List ExtVal) (ebufs : List ExtBuf) : Option (List ExtVal × List ExtBuf) :=
  match op with
  | .call sym cc argVars => msStepCall sym cc (argVars.map (extEnvGet senv)) senv ebufs
  | .store w a v =>
    match stepExtOp msExtCfg msSymMap msAllocaMap (.store w a v) senv ebufs with
    | none => none
    | some (senv', ebufs') =>
      match extEnvGet senv a with
      | .ptr i _ => match ebufs'[i]? with | some eb' => some (senv', ebufs'.set i (pruneW64Slots eb')) | none => some (senv', ebufs')
      | _ => some (senv', ebufs')
  | .pure p args => match args with
    | [a] => match extEnvGet senv a with | .any => some (.any :: senv, ebufs) | _ => stepExtOp msExtCfg msSymMap msAllocaMap (.pure p [a]) senv ebufs
    | [a, b] => match extEnvGet senv a with
      | .any => some (.any :: senv, ebufs)
      | _ => match extEnvGet senv b with | .any => some (.any :: senv, ebufs) | _ => stepExtOp msExtCfg msSymMap msAllocaMap (.pure p [a, b]) senv ebufs
    | _ => stepExtOp msExtCfg msSymMap msAllocaMap (.pure p args) senv ebufs
  | .load .w128 a => match stepExtOp msExtCfg msSymMap msAllocaMap (.load .w128 a) senv ebufs with | some (_ :: senv', ebufs') => some (.any :: senv', ebufs') | _ => none
  | .isaRaw id _ => match arm64RawTable id with | some (_, _, retTys) => some (List.replicate retTys.length .any ++ senv, ebufs) | none => none
  | _ => stepExtOp msExtCfg msSymMap msAllocaMap op senv ebufs

private def msStepOps : List Op → List ExtVal → List ExtBuf → Option (List ExtVal × List ExtBuf)
  | [], senv, ebufs => some (senv, ebufs)
  | op :: rest, senv, ebufs =>
    match msStepOp op senv ebufs with
    | none => none
    | some (senv', ebufs') =>
      MlKemV5SymEngine.strictExtHead senv' fun senv'' =>
        match ebufs' with | eb0 :: restB => msStepOps rest senv'' (eb0 :: restB) | [] => msStepOps rest senv'' []

private def msStepBlock (fn : V4Fn) (bid : BlockId) (sargs : List ExtVal) (ebufs : List ExtBuf) : Option (BlockId × List ExtVal × List ExtBuf) :=
  match fn.blocks[bid]? with
  | none => none
  | some blk =>
    match msStepOps blk.ops sargs.reverse ebufs with
    | none => none
    | some (senv', ebufs') =>
      match blk.term with
      | .br tgt targs => MlKemV5SymEngine.strictExtValList (targs.map (extEnvGet senv')) fun a' => some (tgt, a', ebufs')
      | .condBr cVar tBlk targs fBlk fargs =>
        match extEnvGet senv' cVar with
        | .val (.bool true) => MlKemV5SymEngine.strictExtValList (targs.map (extEnvGet senv')) fun a' => some (tBlk, a', ebufs')
        | .val (.bool false) => MlKemV5SymEngine.strictExtValList (fargs.map (extEnvGet senv')) fun a' => some (fBlk, a', ebufs')
        | _ => none
      | _ => none

private def msRunN (fn : V4Fn) : Nat → BlockId → List ExtVal → List ExtBuf → Option (BlockId × List ExtVal × List ExtBuf)
  | 0, bid, sargs, ebufs => some (bid, sargs, ebufs)
  | n + 1, bid, sargs, ebufs => match msStepBlock fn bid sargs ebufs with | some (b', a', e') => msRunN fn n b' a' e' | none => none

private abbrev msEb0 (sl : List (Nat × MemW × ExtVal)) : ExtBuf := { base := 0#64, len := 25792, dq := .full, slots := sl }
private def MsSlOk (sl : List (Nat × MemW × ExtVal)) : Prop := ∀ s ∈ sl, s.2.1 = .w64
private def MsRoOk (roTail : List ExtBuf) : Prop := ∀ eb ∈ roTail, eb.dq = .discarded ∧ eb.chunk16 = none ∧ eb.clobbered = [] ∧ eb.slots = []

private theorem dropOverlapSlots_mem {off len : Nat} {sl : List (Nat × MemW × ExtVal)} {s : Nat × MemW × ExtVal} (h : s ∈ dropOverlapSlots off len sl) : s ∈ sl := by
  induction sl with | nil => cases h | cons x xs ih =>
    simp only [dropOverlapSlots] at h; split at h
    · rcases List.mem_cons.mp h with rfl | h'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih h')
    · exact List.mem_cons_of_mem _ (ih h)

private def msRawRetCount (id : Nat) : Option Nat :=
  (arm64RawTable id).map fun (_, _, retTys) => retTys.length

private def msRawRet1Ids : List Nat :=
  [822, 816, 25568, 944, 819, 5153, 25248, 818, 259, 2184, 936, 2594, 48112, 680, 835, 258,
   2090, 20756, 2392, 47885, 935, 2102, 2098, 2094, 515, 5862, 771, 16912, 1074, 30400, 280,
   2111, 30592, 1322, 2332, 4129, 2107, 275, 5219, 5283, 5347, 2328, 2456, 1344, 2097, 899,
   1851, 272, 5248, 5504, 263, 2460, 2136]

private def natSetOfList : List Nat → NatTrie Unit
  | [] => .empty
  | k :: rest => (natSetOfList rest).set k (some ())

private theorem natSetOfList_mem : ∀ {ks : List Nat} {k : Nat}, (natSetOfList ks).get? k = some () → k ∈ ks
  | [], _, h => by cases h
  | x :: rest, k, h => by
    simp only [natSetOfList, NatTrie.get?_set] at h
    by_cases hkx : k = x
    · subst hkx; exact List.mem_cons_self
    · simp only [hkx, ↓reduceIte] at h; exact List.mem_cons_of_mem x (natSetOfList_mem h)

private def msRawRet1Trie : NatTrie Unit := natSetOfList msRawRet1Ids

private theorem msRawRet1Ids_ok :
    msRawRet1Ids.all (fun id => match msRawRetCount id with | some 1 => true | _ => false) = true := by decide

private def msRawRetCountFast (id : Nat) : Option Nat :=
  match msRawRet1Trie.get? id with
  | some () => some 1
  | none => msRawRetCount id

private theorem msRawRetCountFast_eq (id : Nat) : msRawRetCountFast id = msRawRetCount id := by
  unfold msRawRetCountFast
  cases h : msRawRet1Trie.get? id with
  | none => rfl
  | some u =>
    cases u
    have h1 := List.all_eq_true.mp msRawRet1Ids_ok id (natSetOfList_mem h)
    cases hr : msRawRetCount id with
    | none => simp [hr] at h1
    | some n => cases n with | zero => simp [hr] at h1 | succ n' => cases n' with | zero => rfl | succ _ => simp [hr] at h1

private theorem interpBufMem_focus_one {m : BufMem} {i : Nat} {c : BufCell} (h : m[i]? = some c) :
    ∃ R : SepProp, interpBufMem arm64V4Arch.logic m = (interpBufCell arm64V4Arch.logic c ∗ R) ∧
      ∀ c', interpBufMem arm64V4Arch.logic (m.set i c') = (interpBufCell arm64V4Arch.logic c' ∗ R) := by
  induction m generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨interpBufMem arm64V4Arch.logic tl, rfl, fun _ => rfl⟩
    | succ i' =>
      obtain ⟨R, hEq, hSet⟩ := ih (by simpa using h)
      exact ⟨interpBufCell arm64V4Arch.logic hd ∗ R, by simp only [interpBufMem_cons_eq, hEq]; sep_perm, fun c' => by simp only [List.set_cons_succ, interpBufMem_cons_eq, hSet c']; sep_perm⟩

private theorem interpBufMem_focus_two {m : BufMem} {i j : Nat} {ci cj : BufCell}
    (hne : i ≠ j) (hi : m[i]? = some ci) (hj : m[j]? = some cj) :
    ∃ R : SepProp, interpBufMem arm64V4Arch.logic m = (interpBufCell arm64V4Arch.logic ci ∗ interpBufCell arm64V4Arch.logic cj ∗ R) ∧
      ∀ ci', interpBufMem arm64V4Arch.logic (m.set i ci') = (interpBufCell arm64V4Arch.logic ci' ∗ interpBufCell arm64V4Arch.logic cj ∗ R) := by
  induction m generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        obtain ⟨R, hEq, _⟩ := interpBufMem_focus_one (by simpa using hj)
        exact ⟨R, by simp only [interpBufMem_cons_eq, hEq], fun _ => by simp only [List.set_cons_zero, interpBufMem_cons_eq, hEq]⟩
    | succ i' => cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        obtain ⟨R, hEq, hSet⟩ := interpBufMem_focus_one (by simpa using hi)
        exact ⟨R, by simp only [interpBufMem_cons_eq, hEq]; sep_perm, fun ci' => by simp only [List.set_cons_succ, interpBufMem_cons_eq, hSet ci']; sep_perm⟩
      | succ j' =>
        obtain ⟨R, hEq, hSet⟩ := ih (i := i') (j := j') (by omega) (by simpa using hi) (by simpa using hj)
        exact ⟨interpBufCell arm64V4Arch.logic hd ∗ R, by simp only [interpBufMem_cons_eq, hEq]; sep_perm, fun ci' => by simp only [List.set_cons_succ, interpBufMem_cons_eq, hSet ci']; sep_perm⟩

private theorem extBuf_matches_updateBytes {bases : Nat → BitVec 64} {eb : ExtBuf}
    {bs patch : List (BitVec 8)} {off : Nat} (hW : msIsWritable eb = true) (hM : eb.Matches bases (.init eb.base eb.dq bs))
    (hBnd : off + patch.length ≤ eb.len) :
    ({ eb with slots := dropOverlapSlots off patch.length eb.slots }).Matches bases (.init eb.base eb.dq (updateBytes bs off patch)) := by
  obtain ⟨_, hCb, hCh⟩ := msIsWritable_spec hW; rcases hM with ⟨bs', hEq, hLen, h64, _, _, hSl⟩; cases hEq
  refine ⟨updateBytes bs off patch, rfl, by rw [updateBytes_length (by omega), hLen], h64,
    fun _ _ _ h => by simp [hCb] at h, fun _ _ h => by simp [hCh] at h, fun o w ev hmem => ?_⟩
  have hmem' : (o, w, ev) ∈ eb.slots ∧ disjointRange o w.bytes off patch.length = true := by
    have : ∀ l, (o, w, ev) ∈ dropOverlapSlots off patch.length l → (o, w, ev) ∈ l ∧ disjointRange o w.bytes off patch.length = true := by
      intro l; induction l with | nil => intro h; cases h | cons hd tl ih =>
        rcases hd with ⟨o0, w0, ev0⟩; intro h; simp only [dropOverlapSlots] at h; split at h
        · rcases List.mem_cons.mp h with h1 | h2
          · cases h1; exact ⟨List.mem_cons_self .., by assumption⟩
          · obtain ⟨hm, hd⟩ := ih h2; exact ⟨List.mem_cons_of_mem _ hm, hd⟩
        · obtain ⟨hm, hd⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hd⟩
    exact this eb.slots hmem
  have ⟨hLe, hDec⟩ := hSl o w ev hmem'.1
  rw [updateBytes_slice_disjoint (by omega) ((disjointRange_iff ..).mp hmem'.2)]; exact ⟨hLe, hDec⟩

private theorem extBufsMatch_set {bases : Nat → BitVec 64} {ebufs : List ExtBuf} {m : BufMem}
    {i : Nat} {eb' : ExtBuf} {c' : BufCell} (hM : ExtBufsMatch bases ebufs m) (hHead : eb'.Matches bases c') :
    ExtBufsMatch bases (ebufs.set i eb') (m.set i c') := by
  refine ⟨by simp [hM.1], fun j eb hj => ?_⟩
  by_cases hji : j = i
  · subst hji; by_cases hlt : j < ebufs.length
    · rw [List.getElem?_set_self hlt] at hj; cases hj; exact ⟨c', by rw [List.getElem?_set_self (by have := hM.1; omega)], hHead⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hj; obtain ⟨c, hc, hmc⟩ := hM.2 j eb hj; exact ⟨c, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hc, hmc⟩

private theorem extBuf_keccakDesc {bases : Nat → BitVec 64} {eb : ExtBuf} {bs : List (BitVec 8)}
    (hM : eb.Matches bases (.init eb.base eb.dq bs)) {oDesc bp op : Nat} {msgLen : BitVec 64} (_hbnd : oDesc + 32 ≤ eb.len)
    (h0 : lookupSlot oDesc .w64 eb.slots = some (.ptr bp op))
    (h1 : lookupSlot (oDesc + 8) .w64 eb.slots = some (.val (.int .w64 msgLen)))
    (h2 : lookupSlot (oDesc + 16) .w64 eb.slots = some (.ptr bp op))
    (h3 : lookupSlot (oDesc + 24) .w64 eb.slots = some (.val (.int .w64 msgLen))) :
    (bs.drop oDesc).take 32 = keccakSlicePairBytes (bases bp + BitVec.ofNat 64 op) msgLen.toNat (bases bp + BitVec.ofNat 64 op) msgLen.toNat := by
  have hLen : bs.length = eb.len := by rcases hM with ⟨_, hEq, hl, _⟩; cases hEq; exact hl
  have hW : ∀ (off : Nat) (v : BitVec 64) (ev : ExtVal), lookupSlot off .w64 eb.slots = some ev →
      ev.Matches bases (Val.decodeLE .w64 ((bs.drop off).take 8)) ∧ Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 v →
      (bs.drop off).take 8 = leBytes64 v := fun off v ev hLk ⟨_, hV⟩ => by
    have ⟨hLe, _⟩ := hM.get_slot hLk
    rw [← Val.encodeLE_decodeLE .w64 (bs := (bs.drop off).take 8) (by simp [MemW.bytes] at hLe; simp [MemW.bytes, hLen]; omega), hV]; exact ProofLib.V4.Tactics.val_encodeLE_w64 v
  have hWp : ∀ off, lookupSlot off .w64 eb.slots = some (.ptr bp op) → (bs.drop off).take 8 = leBytes64 (bases bp + BitVec.ofNat 64 op) := fun off h =>
    hW off _ _ h ⟨(hM.get_slot h).2, (hM.get_slot h).2⟩
  have hWv : ∀ off, lookupSlot off .w64 eb.slots = some (.val (.int .w64 msgLen)) → (bs.drop off).take 8 = leBytes64 msgLen := fun off h =>
    hW off _ _ h ⟨(hM.get_slot h).2, (hM.get_slot h).2⟩
  have hsp : ∀ (l : List (BitVec 8)) (n : Nat), l.take (n + 8) = l.take n ++ (l.drop n).take 8 := fun l n => by
    rw [← List.take_append_drop n (l.take (n + 8)), List.take_take, Nat.min_eq_left (by omega), List.drop_take]; congr 2; omega
  have h32 : (bs.drop oDesc).take 32 = (bs.drop oDesc).take 8 ++ (bs.drop (oDesc + 8)).take 8 ++ (bs.drop (oDesc + 16)).take 8 ++ (bs.drop (oDesc + 24)).take 8 := by
    rw [hsp (bs.drop oDesc) 24, hsp (bs.drop oDesc) 16, hsp (bs.drop oDesc) 8]; simp [List.drop_drop, List.append_assoc]
  rw [h32, hWp oDesc h0, hWv (oDesc + 8) h1, hWp (oDesc + 16) h2, hWv (oDesc + 24) h3]
  simp [keccakSlicePairBytes, BitVec.ofNat_toNat, List.append_assoc]

private theorem msStepOp_preserves_lens {op : Op} {senv senv' : List ExtVal} {ebufs ebufs' : List ExtBuf}
    (h : msStepOp op senv ebufs = some (senv', ebufs')) :
    ebufs'.map (fun eb => (eb.len, eb.dq)) = ebufs.map (fun eb => (eb.len, eb.dq)) := by
  have hSetSame : ∀ (l : List ExtBuf) (i : Nat) (eb eb' : ExtBuf), l[i]? = some eb → eb'.len = eb.len ∧ eb'.dq = eb.dq →
      (l.set i eb').map (fun e => (e.len, e.dq)) = l.map (fun e => (e.len, e.dq)) := fun l i eb eb' hi hl => by
    apply List.ext_getElem?; intro j; by_cases hj : j = i
    · subst hj; have hlt : j < l.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_self hlt, hi]; simp [hl.1, hl.2]
    · rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_ne (Ne.symm hj)]
  have hExt : ∀ {o e1 b1 e2 b2}, stepExtOp msExtCfg msSymMap msAllocaMap o e1 b1 = some (e2, b2) →
      b2.map (fun e => (e.len, e.dq)) = b1.map (fun e => (e.len, e.dq)) := fun {o e1 b1 e2 b2} hs => by
    cases o with
    | pure _ _ => simp only [stepExtOp, Option.map_eq_some_iff] at hs; rcases hs with ⟨_, _, hEq⟩; cases hEq; rfl
    | assert c =>
      simp only [stepExtOp] at hs
      cases hc : extEnvGet e1 c with
      | val v => rw [hc] at hs; cases v with | bool b => cases b <;> cases hs; rfl | _ => cases hs
      | _ => rw [hc] at hs; cases hs
    | isaRaw id vs =>
      simp only [stepExtOp] at hs
      cases he : MlKemV5SymEngine.extractExtVals (vs.map (extEnvGet e1)) with
      | none => rw [he] at hs; cases ht : arm64RawTable id <;> rw [ht] at hs <;> cases hs; rfl
      | some vals => rw [he] at hs; cases hr : MlKemV5BufSim.evalMlKemRaw id vals with
        | some _ => simp [hr] at hs; rcases hs with ⟨_, rfl⟩; rfl
        | none => simp only [hr] at hs; cases ht : arm64RawTable id <;> simp [ht] at hs; rcases hs with ⟨_, rfl⟩; rfl
    | load _ a =>
      simp only [stepExtOp] at hs; cases ha : extEnvGet e1 a <;> rw [ha] at hs <;> try cases hs
      rename_i i _; cases hb : b1[i]? with | none => simp [hb] at hs | some _ =>
      simp only [hb, Option.bind_some, Option.map_eq_some_iff] at hs; rcases hs with ⟨_, _, hEq⟩; cases hEq; rfl
    | store _ a _ =>
      simp only [stepExtOp] at hs; cases ha : extEnvGet e1 a <;> rw [ha] at hs <;> try cases hs
      rename_i i _; cases hb : b1[i]? with | none => simp [hb] at hs | some eb =>
      simp only [hb, Option.bind_some, Option.map_eq_some_iff] at hs; rcases hs with ⟨eb', hst, hEq⟩; cases hEq
      have hld : eb'.len = eb.len ∧ eb'.dq = eb.dq := by unfold MlKemV5SymEngine.extBufStore at hst; split at hst <;> cases hst; exact ⟨rfl, rfl⟩
      exact hSetSame b1 i eb eb' hb hld
    | _ => simp [stepExtOp] at hs
  have hKeccak : ∀ {oDesc o0 o1 outLen msgLim b'}, msStepKeccak ebufs oDesc o0 o1 outLen msgLim = some b' →
      b'.map (fun e => (e.len, e.dq)) = ebufs.map (fun e => (e.len, e.dq)) := fun hk => by
    unfold msStepKeccak at hk; cases hb0 : ebufs[0]? with | none => simp [hb0] at hk | some eb0 =>
    simp only [hb0] at hk; split at hk; swap; cases hk; split at hk; cases hk
    split at hk; swap; cases hk; cases hk; exact hSetSame ebufs 0 eb0 _ hb0 ⟨rfl, rfl⟩
  cases op with
  | call sym cc argVars =>
    unfold msStepOp msStepCall at h; dsimp only at h; split at h
    · rename_i bd _ bs _ _ _; cases hbd : ebufs[bd]? with | none => simp [hbd] at h | some ebd =>
      cases hbs : ebufs[bs]? with | none => simp [hbd, hbs] at h | some _ =>
      simp only [hbd, hbs] at h; split at h <;> cases h; exact hSetSame ebufs bd ebd _ hbd ⟨rfl, rfl⟩
    · rename_i bd _ _ _ _; cases hbd : ebufs[bd]? with | none => simp [hbd] at h | some ebd =>
      simp only [hbd] at h; split at h <;> cases h; exact hSetSame ebufs bd ebd _ hbd ⟨rfl, rfl⟩
    · rename_i bs _ _ bd _ _; cases hbs : ebufs[bs]? with | none => simp [hbs] at h | some _ =>
      cases hbd : ebufs[bd]? with | none => simp [hbs, hbd] at h | some ebd =>
      simp only [hbs, hbd] at h; split at h <;> cases h; exact hSetSame ebufs bd ebd _ hbd ⟨rfl, rfl⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; rcases h with ⟨b', hk, _, rfl⟩; exact hKeccak hk
    · split at h; swap; cases h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; rcases h with ⟨b', hk, _, rfl⟩; exact hKeccak hk
    · cases h
  | store w a v =>
    unfold msStepOp at h; dsimp only at h
    cases hSt : stepExtOp msExtCfg msSymMap msAllocaMap (.store w a v) senv ebufs with
    | none => simp [hSt] at h
    | some p =>
      rcases p with ⟨e1, b1⟩; simp only [hSt] at h; have hl1 := hExt hSt
      cases ha : extEnvGet senv a <;> (rw [ha] at h; dsimp only at h)
      case ptr i _ => cases hb1 : b1[i]? with
        | none => rw [hb1] at h; cases h; exact hl1
        | some eb' => rw [hb1] at h; cases h; rw [hSetSame b1 i eb' (pruneW64Slots eb') hb1 ⟨rfl, rfl⟩, hl1]
      all_goals cases h; exact hl1
  | pure p args =>
    unfold msStepOp at h; rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> dsimp only at h
    · exact hExt h
    · cases ha : extEnvGet senv a <;> (rw [ha] at h; first | (cases h; rfl) | exact hExt h)
    · cases ha : extEnvGet senv a <;> (rw [ha] at h; first | (cases h; rfl) | (cases hb : extEnvGet senv b <;> (rw [hb] at h; first | (cases h; rfl) | exact hExt h)))
    · exact hExt h
  | load w a => cases w with
    | w128 => unfold msStepOp at h; dsimp only at h; cases h1 : stepExtOp msExtCfg msSymMap msAllocaMap (.load .w128 a) senv ebufs with
      | none => rw [h1] at h; cases h | some p => rcases p with ⟨e1, _⟩; rw [h1] at h; cases e1 with | nil => cases h | cons _ _ => cases h; exact hExt h1
    | _ => unfold msStepOp at h; dsimp only at h; exact hExt h
  | isaRaw id _ => unfold msStepOp at h; dsimp only at h; cases ht : arm64RawTable id <;> (rw [ht] at h; cases h); rfl
  | _ => unfold msStepOp at h; dsimp only at h; exact hExt h

private theorem msLens_carry {bases : Nat → BitVec 64} {ebufs ebufs' : List ExtBuf}
    (hLens : ebufs'.map (fun e => (e.len, e.dq)) = ebufs.map (fun e => (e.len, e.dq)))
    (hNW : ∀ i eb, ebufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded) :
    (∀ i eb, ebufs'[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64) ∧
    (∀ i eb, i ≠ 0 → ebufs'[i]? = some eb → eb.dq = .discarded) := by
  have hAt : ∀ (i : Nat) (eb : ExtBuf), ebufs'[i]? = some eb → ∃ eb0 : ExtBuf, ebufs[i]? = some eb0 ∧ eb0.len = eb.len ∧ eb0.dq = eb.dq := fun i eb hi => by
    have hL : (ebufs.map fun e => (e.len, e.dq))[i]? = some (eb.len, eb.dq) := by rw [← hLens, List.getElem?_map, hi]; rfl
    rw [List.getElem?_map, Option.map_eq_some_iff] at hL; rcases hL with ⟨eb0, heb0, hle⟩; simp only [Prod.mk.injEq] at hle; exact ⟨eb0, heb0, hle⟩
  exact ⟨fun i eb hi => by obtain ⟨eb0, h0, hl, _⟩ := hAt i eb hi; rw [← hl]; exact hNW i eb0 h0,
         fun i eb hne hi => by obtain ⟨eb0, h0, _, hd⟩ := hAt i eb hi; rw [← hd]; exact hDq0 i eb0 hne h0⟩

private theorem sep_pull_exists2 {α β : Type} (A B C : SepProp) (Φ : α → β → SepProp) :
    (A ∗ (B ∗ C ∗ ∃ₛ x y, Φ x y)) = (∃ₛ x y, Φ x y ∗ A ∗ B ∗ C) := by
  have h1 : (A ∗ (B ∗ C ∗ ∃ₛ x y, Φ x y)) = ((∃ₛ x y, Φ x y) ∗ (A ∗ B ∗ C)) := by sep_perm
  rw [h1, AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_congr; intro x; rw [AtomSep.sepExists_sepConj_left]

private theorem wpOps_of_msStepOp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {F : SepProp}
    (hCalls : MSCallsOk envCtx) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    {op : Op} {rest : List Op} {senv senv' : List ExtVal} {env : List Val}
    {ebufs ebufs' : List ExtBuf} {m : BufMem} {k : List Val → SepProp}
    (hNW : ∀ i eb, ebufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded)
    (hStep : msStepOp op senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hBufs : ExtBufsMatch bases (withBases bases dqs ebufs) m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases (withBases bases dqs ebufs') m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (op :: rest) env k := by
  have hNonCall : ∀ {e1 b1}, stepExtOp msExtCfg msSymMap msAllocaMap op senv ebufs = some (e1, b1) →
      (∀ env' m', ExtEnvMatches bases e1 env' → ExtBufsMatch bases (withBases bases dqs b1) m' →
        (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) →
      (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (op :: rest) env k := fun {e1 b1} hExt hc => by
    have hFast : stepExtOpsFast msExtCfg msSymMap msAllocaMap [op] senv (withBases bases dqs ebufs) = some (e1, withBases bases dqs b1) := by
      simp only [stepExtOpsFast]; rw [stepExtOp_withBases_of_some bases dqs hDq0 hExt]
      cases op <;> simp [MlKemV5SymEngine.strictExtHead_eq, MlKemV5SymEngine.strictExtBufs_eq]
    exact wpOps_of_stepExtOpsFast_rel (ops := [op]) (rest := rest) (fun _ => hAlign) (withBases_bases bases dqs ebufs) hSym hAlloca hFast hEnv hBufs hc
  cases op with
  | pure p args =>
    have hPA : ∀ {xs}, (∀ v, interpBufMem arm64V4Arch.logic m ∗ F ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) →
        (interpBufMem arm64V4Arch.logic m ∗ F ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure p xs :: rest) env k) := fun h => by
      simp only [wpOps, ProofLib.V4.wpOp]; cases p with
      | bin bop _ => by_cases hd : bop.isDiv <;> simp only [hd, ↓reduceIte, Bool.false_eq_true]; · change _ ⊢ (emp ∗ _); rw [show ∀ P : SepProp, (emp ∗ P) = P from fun P => by rw [AtomSep.sepConj_comm, AtomSep.sepConj_emp]]; exact h _
                     · exact h _
      | _ => exact h _
    unfold msStepOp at hStep; rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> dsimp only at hStep
    · exact hNonCall hStep hCont
    · cases ha : extEnvGet senv a with | any => rw [ha] at hStep; cases hStep; exact hPA fun _ => hCont _ m (.cons trivial hEnv) hBufs | _ => rw [ha] at hStep; exact hNonCall hStep hCont
    · cases ha : extEnvGet senv a with | any => rw [ha] at hStep; cases hStep; exact hPA fun _ => hCont _ m (.cons trivial hEnv) hBufs | _ =>
      rw [ha] at hStep; cases hb : extEnvGet senv b with | any => rw [hb] at hStep; cases hStep; exact hPA fun _ => hCont _ m (.cons trivial hEnv) hBufs | _ => rw [hb] at hStep; exact hNonCall hStep hCont
    · exact hNonCall hStep hCont
  | load w a =>
    cases w with
    | w128 =>
      unfold msStepOp at hStep; dsimp only at hStep
      cases hLd : stepExtOp msExtCfg msSymMap msAllocaMap (.load .w128 a) senv ebufs with | none => rw [hLd] at hStep; cases hStep | some p =>
      rcases p with ⟨e1, b1⟩; rw [hLd] at hStep; cases e1 with | nil => cases hStep | cons _ e1' =>
      cases hStep; exact hNonCall hLd fun env' m' hE' hB' => by cases hE' with | cons _ hE'' => exact hCont _ m' (.cons trivial hE'') hB'
    | _ => exact hNonCall hStep hCont
  | isaRaw id argVars =>
    unfold msStepOp at hStep; dsimp only at hStep
    cases ht : arm64RawTable id with | none => rw [ht] at hStep; cases hStep | some tup =>
    rcases tup with ⟨eff, tim, retTys⟩; rw [ht] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased ht fun outs _ hLen => hCont _ m ?_ hBufs
    have hRev : outs.reverse.length = retTys.length := by simp [hLen]
    clear hCont hLen ht; generalize outs.reverse = xs at hRev ⊢; revert retTys hRev
    induction xs with
    | nil => intro rts hr; cases rts with | nil => exact hEnv | cons _ _ => cases hr
    | cons _ _ ih => intro rts hr; cases rts with | nil => cases hr | cons _ rts => exact .cons trivial (ih rts (by simpa using hr))
  | store w a v =>
    unfold msStepOp at hStep; dsimp only at hStep
    cases hSt : stepExtOp msExtCfg msSymMap msAllocaMap (.store w a v) senv ebufs with
    | none => simp [hSt] at hStep
    | some p =>
      rcases p with ⟨e1, b1⟩; simp only [hSt] at hStep
      refine hNonCall hSt fun env' m' hE' hB' => ?_
      cases ha : extEnvGet senv a with
      | ptr i _ =>
        simp only [ha] at hStep
        cases hb1 : b1[i]? with
        | none => simp [hb1] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont env' m' hE' hB'
        | some eb' =>
          simp only [hb1, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
          refine hCont env' m' hE' (by
            rw [withBases_set]; refine ⟨by simp [hB'.1], fun j eb hj => ?_⟩
            by_cases hji : j = i
            · subst hji; have hlt : j < (withBases bases dqs b1).length := by rw [withBases_length]; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hb1; cases hb1
              rw [List.getElem?_set_self hlt] at hj; cases hj
              obtain ⟨c, hc, hmc⟩ := hB'.2 j _ (by rw [withBases_getElem?, hb1]; rfl)
              exact ⟨c, hc, extBuf_matches_pruneW64 hmc⟩
            · rw [List.getElem?_set_ne (Ne.symm hji)] at hj; exact hB'.2 j eb hj)
      | _ => simp only [ha, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont env' m' hE' hB'
  | call sym cc argVars =>
    unfold msStepOp msStepCall at hStep; dsimp only at hStep
    have hGetCell : ∀ idx eb, ebufs[idx]? = some eb →
        let dqIdx := if idx == 0 then eb.dq else dqs idx
        ∃ bs, m[idx]? = some (.init (bases idx) dqIdx bs) ∧ ({ eb with base := bases idx, dq := dqIdx }).Matches bases (.init (bases idx) dqIdx bs) ∧
          bs.length = eb.len ∧ eb.len ≤ 2 ^ 64 := fun idx eb hget => by
      obtain ⟨c, hc, ⟨bs, rfl, hlen, h64, hC, hCh, hSl⟩⟩ := hBufs.2 idx _ (by rw [withBases_getElem?, hget]; rfl)
      exact ⟨bs, hc, ⟨bs, rfl, hlen, h64, hC, hCh, hSl⟩, hlen, h64⟩
    have hEvalPtr : ∀ i off, ExtVal.eval bases (.ptr i off) = .int .w64 (bases i + BitVec.ofNat 64 off) := fun i off => by cases off <;> simp [ExtVal.eval]
    have hEvalVal : ∀ v, ExtVal.eval bases (.val v) = v := fun _ => rfl
    have hExactArgs : ∀ {evs : List ExtVal}, argVars.map (extEnvGet senv) = evs → extEnvAllExact evs = true →
        envGetList env argVars = evs.map (ExtVal.eval bases) := fun hEq hEx => by
      have hL := extEnvGetList_matches hEnv argVars; rw [hEq] at hL; exact extEnvMatches_eq_map_eval hEx hL
    have hFocus2 : ∀ {ebd ebs : ExtBuf} {bsIdx od ld os ls : Nat} {dstBs srcBs : List (BitVec 8)},
        ebufs[0]? = some ebd → ebufs[bsIdx]? = some ebs → ebd.dq = .full → m[0]? = some (.init (bases 0) .full dstBs) →
        m[bsIdx]? = some (.init (bases bsIdx) (if bsIdx == 0 then ebs.dq else dqs bsIdx) srcBs) →
        od + ld ≤ dstBs.length → os + ls ≤ srcBs.length → dstBs.length ≤ 2 ^ 64 → srcBs.length ≤ 2 ^ 64 →
        (0 ≠ bsIdx ∨ disjointRange od ld os ls = true) →
        ∃ (dqS : Dfrac) (R : SepProp),
          (interpBufMem arm64V4Arch.logic m ∗ F) =
            (ptsTo (bases 0 + BitVec.ofNat 64 od) .full ((dstBs.drop od).take ld) ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS ((srcBs.drop os).take ls) ∗ R) ∧
          ∀ p : List (BitVec 8), p.length = ld →
            (ptsTo (bases 0 + BitVec.ofNat 64 od) .full p ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS ((srcBs.drop os).take ls) ∗ R) =
            (interpBufMem arm64V4Arch.logic (m.set 0 (.init (bases 0) .full (updateBytes dstBs od p))) ∗ F) := fun {ebd ebs bsIdx od ld os ls dstBs srcBs} hbd hbs hDqD hmD hmS hD hS h64D h64S hDisjOr => by
      by_cases hSame : 0 = bsIdx
      · subst hSame; simp only [beq_self_eq_true, ↓reduceIte] at hmS
        have hEqB : ebs = ebd := Option.some.inj (hbs.symm.trans hbd); subst hEqB; rw [hDqD, hmD] at hmS; cases hmS
        obtain ⟨Rcell, hFoc, hSet⟩ := interpBufMem_focus_one hmD
        obtain ⟨Rbuf, hSp, hMg⟩ := ptsTo_split_two_disjoint (base := bases 0) (dq := .full) (bs := dstBs) hD hS ((disjointRange_iff ..).mp (hDisjOr.resolve_left (not_not.mpr rfl))) h64D
        exact ⟨.full, Rbuf ∗ Rcell ∗ F, by rw [hFoc, interpBufCell_init_eq, hSp]; sep_perm, fun p hp => by rw [hSet, interpBufCell_init_eq, ← hMg p hp]; sep_perm⟩
      · have hne : (bsIdx == 0) = false := beq_false_of_ne (Ne.symm hSame); simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmS
        obtain ⟨Rcell, hFoc, hSet⟩ := interpBufMem_focus_two hSame hmD hmS
        have hSpD := ptsTo_split_slice (base := bases 0) (dq := .full) (bs := dstBs) hD h64D
        have hSpS := ptsTo_split_slice (base := bases bsIdx) (dq := dqs bsIdx) (bs := srcBs) hS h64S
        let Rd := ptsTo (bases 0) .full (dstBs.take od) ∗ ptsTo (bases 0 + BitVec.ofNat 64 (od + ld)) .full (dstBs.drop (od + ld))
        let Rs := ptsTo (bases bsIdx) (dqs bsIdx) (srcBs.take os) ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 (os + ls)) (dqs bsIdx) (srcBs.drop (os + ls))
        refine ⟨dqs bsIdx, Rd ∗ Rs ∗ Rcell ∗ F, by rw [hFoc, interpBufCell_init_eq, interpBufCell_init_eq, hSpD, hSpS]; dsimp only [Rd, Rs]; sep_perm, fun p hp => ?_⟩
        rw [hSet, interpBufCell_init_eq, interpBufCell_init_eq, ← ptsTo_merge_slice hD h64D hp, hSpS]; dsimp only [Rd, Rs]; sep_perm
    have hFocusK4 : ∀ {eb0 ebp : ExtBuf} {bp oDesc op msgLen o0 o1 outLen : Nat} {bs0 bsp : List (BitVec 8)},
        ebufs[0]? = some eb0 → ebufs[bp]? = some ebp → eb0.dq = .full → m[0]? = some (.init (bases 0) .full bs0) →
        m[bp]? = some (.init (bases bp) (if bp == 0 then ebp.dq else dqs bp) bsp) →
        oDesc + 32 ≤ bs0.length → op + msgLen ≤ bsp.length → o0 + outLen ≤ bs0.length → o1 + outLen ≤ bs0.length →
        bs0.length ≤ 2 ^ 64 → bsp.length ≤ 2 ^ 64 →
        disjointRange oDesc 32 o0 outLen = true → disjointRange oDesc 32 o1 outLen = true → disjointRange o0 outLen o1 outLen = true →
        (bp ≠ 0 ∨ (disjointRange oDesc 32 op msgLen = true ∧ disjointRange op msgLen o0 outLen = true) ∧ disjointRange op msgLen o1 outLen = true) →
        ∃ (dqP : Dfrac) (R : SepProp),
          (interpBufMem arm64V4Arch.logic m ∗ F) =
            (ptsTo (bases 0 + BitVec.ofNat 64 oDesc) .full ((bs0.drop oDesc).take 32) ∗ ptsTo (bases bp + BitVec.ofNat 64 op) dqP ((bsp.drop op).take msgLen) ∗
             ptsTo (bases 0 + BitVec.ofNat 64 o0) .full ((bs0.drop o0).take outLen) ∗ ptsTo (bases 0 + BitVec.ofNat 64 o1) .full ((bs0.drop o1).take outLen) ∗ R) ∧
          ∀ r0 r1 : List (BitVec 8), r0.length = outLen → r1.length = outLen →
            (ptsTo (bases 0 + BitVec.ofNat 64 oDesc) .full ((bs0.drop oDesc).take 32) ∗ ptsTo (bases bp + BitVec.ofNat 64 op) dqP ((bsp.drop op).take msgLen) ∗
             ptsTo (bases 0 + BitVec.ofNat 64 o0) .full r0 ∗ ptsTo (bases 0 + BitVec.ofNat 64 o1) .full r1 ∗ R) =
            (interpBufMem arm64V4Arch.logic (m.set 0 (.init (bases 0) .full (updateBytes (updateBytes bs0 o0 r0) o1 r1))) ∗ F) := fun {eb0 ebp bp oDesc op msgLen o0 o1 outLen bs0 bsp} hb0 hbp hDq0 hm0 hmp hDesc hMsg hO0 hO1 h640 h64p hD0 hD1 hD01 hSameD => by
      by_cases hbp0 : bp = 0
      · subst hbp0; simp only [beq_self_eq_true, ↓reduceIte] at hmp
        have hEqB : ebp = eb0 := Option.some.inj (hbp.symm.trans hb0); subst hEqB; rw [hDq0, hm0] at hmp; cases hmp
        have hSD := hSameD.resolve_left (not_not.mpr rfl)
        obtain ⟨Rcell, hFoc, hSet⟩ := interpBufMem_focus_one hm0
        obtain ⟨Rbuf, hSp, hMg⟩ := ptsTo_split_four_upd34 (base := bases 0) (bs := bs0) hDesc hMsg hO0 hO1
          ((disjointRange_iff ..).mp hSD.1.1) ((disjointRange_iff ..).mp hD0) ((disjointRange_iff ..).mp hD1)
          ((disjointRange_iff ..).mp hSD.1.2) ((disjointRange_iff ..).mp hSD.2) ((disjointRange_iff ..).mp hD01) h640
        exact ⟨.full, Rbuf ∗ Rcell ∗ F, by rw [hFoc, interpBufCell_init_eq, hSp]; sep_perm, fun r0 r1 hr0 hr1 => by rw [hSet, interpBufCell_init_eq, ← hMg r0 r1 hr0 hr1]; sep_perm⟩
      · have hne : (bp == 0) = false := beq_false_of_ne hbp0; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmp
        obtain ⟨Rcell, hFoc, hSet⟩ := interpBufMem_focus_two (Ne.symm hbp0) hm0 hmp
        have hSpP := ptsTo_split_slice (base := bases bp) (dq := dqs bp) (bs := bsp) hMsg h64p
        let Rp := ptsTo (bases bp) (dqs bp) (bsp.take op) ∗ ptsTo (bases bp + BitVec.ofNat 64 (op + msgLen)) (dqs bp) (bsp.drop (op + msgLen))
        obtain ⟨Rbuf, hSp, hMg⟩ := ptsTo_split_four_upd34 (base := bases 0) (bs := bs0) (o2 := 0) (l2 := 0)
          hDesc (by omega) hO0 hO1 (Or.inr (by omega)) ((disjointRange_iff ..).mp hD0) ((disjointRange_iff ..).mp hD1)
          (Or.inl (by omega)) (Or.inl (by omega)) ((disjointRange_iff ..).mp hD01) h640
        exact ⟨dqs bp, ptsTo (bases 0 + BitVec.ofNat 64 0) .full ((bs0.drop 0).take 0) ∗ Rbuf ∗ Rp ∗ Rcell ∗ F,
          by rw [hFoc, interpBufCell_init_eq, interpBufCell_init_eq, hSp, hSpP]; dsimp only [Rp]; sep_perm,
          fun r0 r1 hr0 hr1 => by rw [hSet, interpBufCell_init_eq, interpBufCell_init_eq, ← hMg r0 r1 hr0 hr1, hSpP]; dsimp only [Rp]; sep_perm⟩
    have hKeccakStep : ∀ {oDesc o0 o1 outLen msgLim : Nat} {b' : List ExtBuf},
        msStepKeccak ebufs oDesc o0 o1 outLen msgLim = some b' →
        ∃ (eb0 ebp : ExtBuf) (bp op : Nat) (l0 : BitVec 64) (bs0 bsp : List (BitVec 8)) (dqP : Dfrac) (R : SepProp),
          let msgSl := (bsp.drop op).take l0.toNat
          let old0 := (bs0.drop o0).take outLen
          let old1 := (bs0.drop o1).take outLen
          ebufs[0]? = some eb0 ∧ ebufs[bp]? = some ebp ∧ b' = ebufs.set 0 { eb0 with slots := dropOverlapSlots o1 outLen (dropOverlapSlots o0 outLen eb0.slots) } ∧
          msgSl.length = l0.toNat ∧ l0.toNat < msgLim ∧ (bases bp + BitVec.ofNat 64 op).toNat + msgSl.length ≤ 2 ^ 64 ∧
          old0.length = outLen ∧ old1.length = outLen ∧
          (interpBufMem arm64V4Arch.logic m ∗ F) =
            (ptsTo (bases 0 + BitVec.ofNat 64 oDesc) .full (keccakSlicePairBytes (bases bp + BitVec.ofNat 64 op) msgSl.length (bases bp + BitVec.ofNat 64 op) msgSl.length) ∗
             ptsTo (bases bp + BitVec.ofNat 64 op) dqP msgSl ∗ ptsTo (bases 0 + BitVec.ofNat 64 o0) .full old0 ∗ ptsTo (bases 0 + BitVec.ofNat 64 o1) .full old1 ∗ R) ∧
          ∀ r0 r1 : List (BitVec 8), r0.length = outLen → r1.length = outLen →
            (ptsTo (bases 0 + BitVec.ofNat 64 o0) .full r0 ∗ ptsTo (bases 0 + BitVec.ofNat 64 o1) .full r1) ∗ R ∗
              ptsTo (bases 0 + BitVec.ofNat 64 oDesc) .full (keccakSlicePairBytes (bases bp + BitVec.ofNat 64 op) msgSl.length (bases bp + BitVec.ofNat 64 op) msgSl.length) ∗
              ptsTo (bases bp + BitVec.ofNat 64 op) dqP msgSl =
              (interpBufMem arm64V4Arch.logic (m.set 0 (.init (bases 0) .full (updateBytes (updateBytes bs0 o0 r0) o1 r1))) ∗ F) ∧
            ExtBufsMatch bases (withBases bases dqs b') (m.set 0 (.init (bases 0) .full (updateBytes (updateBytes bs0 o0 r0) o1 r1))) := by
      intro oDesc o0 o1 outLen msgLim b' hk; unfold msStepKeccak at hk
      cases hb0 : ebufs[0]? with | none => simp [hb0] at hk | some eb0 =>
      simp only [hb0] at hk; split at hk; swap; cases hk
      rename_i bp op l0 bp' op' l1 hl0 hl1 hl2 hl3
      cases hbp : ebufs[bp]? with | none => rw [hbp] at hk; cases hk | some ebp =>
      simp only [hbp] at hk; split at hk; swap; cases hk
      rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hMsgLim⟩, hWr⟩, hDescBnd⟩, hMsgBnd⟩, hO0Bnd⟩, hO1Bnd⟩, hD0⟩, hD1⟩, hD01⟩, hSameD⟩
      cases hk; obtain ⟨hDq0, _, _⟩ := msIsWritable_spec hWr
      obtain ⟨bs0, hm0, hM0, hLen0, h640⟩ := hGetCell 0 eb0 hb0; simp only [beq_self_eq_true, ↓reduceIte] at hm0 hM0; rw [hDq0] at hm0
      obtain ⟨bsp, hmp, _, hLenp, h64p⟩ := hGetCell bp ebp hbp
      have hML : ((bsp.drop op).take l0.toNat).length = l0.toNat := by simp [hLenp]; omega
      have hDescEq : (bs0.drop oDesc).take 32 = keccakSlicePairBytes (bases bp + BitVec.ofNat 64 op) ((bsp.drop op).take l0.toNat).length (bases bp + BitVec.ofNat 64 op) ((bsp.drop op).take l0.toNat).length := by
        rw [hML]; exact extBuf_keccakDesc hM0 hDescBnd hl0 hl1 hl2 hl3
      obtain ⟨dqP, R, hFoc, hMg⟩ := hFocusK4 hb0 hbp hDq0 hm0 hmp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hD0 hD1 hD01 hSameD
      refine ⟨eb0, ebp, bp, op, l0, bs0, bsp, dqP, R, rfl, hbp, rfl, hML, hMsgLim,
        by rw [hML]; exact bv64_add_noWrap (hNW bp ebp hbp) hMsgBnd, by simp [hLen0]; omega, by simp [hLen0]; omega,
        by rw [← hDescEq]; exact hFoc, fun r0 r1 hr0 hr1 => ⟨by rw [← hDescEq, ← hMg r0 r1 hr0 hr1]; sep_perm, ?_⟩⟩
      rw [withBases_set]; exact extBufsMatch_set hBufs (by
        have h1 := extBuf_matches_updateBytes (eb := { eb0 with base := bases 0 }) (off := o0) (patch := r0) hWr hM0 (by rw [hr0]; exact hO0Bnd)
        rw [hr0] at h1
        simpa [hr1, hDq0] using extBuf_matches_updateBytes (eb := { eb0 with base := bases 0, slots := dropOverlapSlots o0 outLen eb0.slots }) (off := o1) (patch := r1) hWr h1 (by rw [hr1]; exact hO1Bnd))
    split at hStep
    · -- memcpy (sym 0, cc 1)
      rename_i bd od bsIdx os nv hEqArgs
      cases hbd : ebufs[bd]? with | none => simp [hbd] at hStep | some ebd =>
      cases hbs : ebufs[bsIdx]? with | none => simp [hbd, hbs] at hStep | some ebs =>
      simp only [hbd, hbs] at hStep; split at hStep; swap; cases hStep
      rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨hWr, hDstBnd⟩, hSrcBnd⟩, hDisjOr⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      obtain ⟨hDqD, _, _⟩ := msIsWritable_spec hWr
      have hbd0 : bd = 0 := by by_contra hne; rw [hDq0 bd ebd hne hbd] at hDqD; cases hDqD
      subst hbd0
      obtain ⟨dstBs, hmDst, hMDst, hLenDst, h64Dst⟩ := hGetCell 0 ebd hbd; simp only [beq_self_eq_true, ↓reduceIte] at hmDst hMDst; rw [hDqD] at hmDst
      obtain ⟨srcBs, hmSrc, _, hLenSrc, h64Src⟩ := hGetCell bsIdx ebs hbs
      have hArgsEq : envGetList env argVars = [.int .w64 (bases 0 + BitVec.ofNat 64 od), .int .w64 (bases bsIdx + BitVec.ofNat 64 os), .int .w64 nv] := by
        simpa [hEvalPtr, hEvalVal] using hExactArgs hEqArgs (by simp [extEnvAllExact, extValIsExact])
      let dstSl := (dstBs.drop od).take nv.toNat; let srcSl := (srcBs.drop os).take nv.toNat
      have hSL : srcSl.length = nv.toNat := by simp [srcSl, hLenSrc]; omega
      obtain ⟨dqS, R, hFoc, hMg⟩ := hFocus2 hbd hbs hDqD hmDst hmSrc (by omega) (by omega) (by omega) (by omega) hDisjOr
      refine wpOps_cons_call_arm64 (F := R) (msMemcpyV4Spec dqS dstSl srcSl) (hCalls.call_memcpy dqS dstSl srcSl) ?_ fun rets => ?_
      · rw [hArgsEq, hFoc]; simp only [msMemcpyV4Spec]
        exact entails_pure_frame ⟨by simp [dstSl, hLenDst]; omega, hSL, bv64_add_noWrap (hNW 0 ebd hbd) hDstBnd, bv64_add_noWrap (hNW bsIdx ebs hbs) hSrcBnd⟩ (by sep_perm)
      · rw [hArgsEq]; rcases rets with _ | ⟨r0, _ | _⟩
        · simp only [msMemcpyV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · cases r0 with
          | int w0 v0 =>
            cases w0 <;> try (simp only [msMemcpyV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim)
            simp only [msMemcpyV4Spec]
            rw [show (R ∗ ⌜v0 = bases 0 + BitVec.ofNat 64 od⌝ ∗ ptsTo (bases 0 + BitVec.ofNat 64 od) .full srcSl ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS srcSl) =
              (⌜v0 = bases 0 + BitVec.ofNat 64 od⌝ ∗ (ptsTo (bases 0 + BitVec.ofNat 64 od) .full srcSl ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS srcSl ∗ R)) by sep_perm]
            refine AtomSep.pure_sepConj_elim_left fun hv0 => ?_; rw [hMg srcSl hSL]
            refine hCont _ _ (.cons (by simp [ExtVal.Matches, hv0]) hEnv) ?_
            rw [withBases_set]; exact extBufsMatch_set hBufs (by simpa [hSL, hDqD] using extBuf_matches_updateBytes (eb := { ebd with base := bases 0 }) (off := od) (patch := srcSl) hWr hMDst (by rw [hSL]; exact hDstBnd))
          | _ => simp only [msMemcpyV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · simp only [msMemcpyV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
    · -- memset (sym 1, cc 1)
      rename_i bd od ch nv hEqArgs
      cases hbd : ebufs[bd]? with | none => simp [hbd] at hStep | some ebd =>
      simp only [hbd] at hStep; split at hStep; swap; cases hStep
      rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hWr, hDstBnd⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      obtain ⟨hDqD, _, _⟩ := msIsWritable_spec hWr
      have hbd0 : bd = 0 := by by_contra hne; rw [hDq0 bd ebd hne hbd] at hDqD; cases hDqD
      subst hbd0
      obtain ⟨dstBs, hmDst, hMDst, hLenDst, h64Dst⟩ := hGetCell 0 ebd hbd; simp only [beq_self_eq_true, ↓reduceIte] at hmDst hMDst; rw [hDqD] at hmDst
      have hArgsEq : envGetList env argVars = [.int .w64 (bases 0 + BitVec.ofNat 64 od), .int .w64 ch, .int .w64 nv] := by
        simpa [hEvalPtr, hEvalVal] using hExactArgs hEqArgs (by simp [extEnvAllExact, extValIsExact])
      let oldSl := (dstBs.drop od).take nv.toNat; let rep := List.replicate nv.toNat (ch.truncate 8)
      obtain ⟨Rcell, hFoc, hSet⟩ := interpBufMem_focus_one hmDst
      have hSpD := ptsTo_split_slice (base := bases 0) (dq := .full) (bs := dstBs) (off := od) (len := nv.toNat) (by omega) (by omega)
      let Rd := ptsTo (bases 0) .full (dstBs.take od) ∗ ptsTo (bases 0 + BitVec.ofNat 64 (od + nv.toNat)) .full (dstBs.drop (od + nv.toNat))
      refine wpOps_cons_call_arm64 (F := Rd ∗ Rcell ∗ F) (msMemsetV4Spec oldSl) (hCalls.call_memset oldSl) ?_ fun rets => ?_
      · rw [hArgsEq, hFoc]; simp only [interpBufCell_init_eq, msMemsetV4Spec]; rw [hSpD]
        exact entails_pure_frame ⟨by simp [oldSl, hLenDst]; omega, bv64_add_noWrap (hNW 0 ebd hbd) hDstBnd⟩ (by dsimp only [Rd]; sep_perm)
      · rw [hArgsEq]; rcases rets with _ | ⟨r0, _ | _⟩
        · simp only [msMemsetV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · cases r0 with
          | int w0 v0 =>
            cases w0 <;> try (simp only [msMemsetV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim)
            simp only [msMemsetV4Spec]
            rw [show ((Rd ∗ Rcell ∗ F) ∗ ⌜v0 = bases 0 + BitVec.ofNat 64 od⌝ ∗ ptsTo (bases 0 + BitVec.ofNat 64 od) .full rep) =
              (⌜v0 = bases 0 + BitVec.ofNat 64 od⌝ ∗ ((ptsTo (bases 0) .full (dstBs.take od) ∗ ptsTo (bases 0 + BitVec.ofNat 64 od) .full rep ∗
                ptsTo (bases 0 + BitVec.ofNat 64 (od + nv.toNat)) .full (dstBs.drop (od + nv.toNat))) ∗ Rcell ∗ F)) by dsimp only [Rd]; sep_perm]
            refine AtomSep.pure_sepConj_elim_left fun hv0 => ?_
            rw [ptsTo_merge_slice (by omega) (by omega) List.length_replicate,
              show (ptsTo (bases 0) .full (updateBytes dstBs od rep) ∗ Rcell ∗ F) = (interpBufMem arm64V4Arch.logic (m.set 0 (.init (bases 0) .full (updateBytes dstBs od rep))) ∗ F) by rw [hSet, interpBufCell_init_eq]; sep_perm]
            refine hCont _ _ (.cons (by simp [ExtVal.Matches, hv0]) hEnv) ?_
            rw [withBases_set]; exact extBufsMatch_set hBufs (by simpa [rep, hDqD] using extBuf_matches_updateBytes (eb := { ebd with base := bases 0 }) (off := od) (patch := rep) hWr hMDst (by simp [rep]; exact hDstBnd))
          | _ => simp only [msMemsetV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · simp only [msMemsetV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
    · -- deserialize4 (sym 10, cc 2)
      rename_i bsIdx os nv bd od hEqArgs
      cases hbs : ebufs[bsIdx]? with | none => simp [hbs] at hStep | some ebs =>
      cases hbd : ebufs[bd]? with | none => simp [hbs, hbd] at hStep | some ebd =>
      simp only [hbs, hbd] at hStep; split at hStep; swap; cases hStep
      rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne] at hCond
      rcases hCond with ⟨⟨⟨⟨hN8, hSrcBnd⟩, hWr⟩, hDstBnd⟩, hDisjOr⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
      obtain ⟨hDqD, _, _⟩ := msIsWritable_spec hWr
      have hbd0 : bd = 0 := by by_contra hne; rw [hDq0 bd ebd hne hbd] at hDqD; cases hDqD
      subst hbd0
      obtain ⟨dstBs, hmDst, hMDst, hLenDst, h64Dst⟩ := hGetCell 0 ebd hbd; simp only [beq_self_eq_true, ↓reduceIte] at hmDst hMDst; rw [hDqD] at hmDst
      obtain ⟨srcBs, hmSrc, _, hLenSrc, h64Src⟩ := hGetCell bsIdx ebs hbs
      have hArgsEq : envGetList env argVars = [.int .w64 (bases bsIdx + BitVec.ofNat 64 os), .int .w64 nv, .int .w64 (bases 0 + BitVec.ofNat 64 od)] := by
        simpa [hEvalPtr, hEvalVal] using hExactArgs hEqArgs (by simp [extEnvAllExact, extValIsExact])
      let inSl := (srcBs.drop os).take 8; let oldOut := (dstBs.drop od).take 32
      obtain ⟨dqS, R, hFoc, hMg⟩ := hFocus2 hbd hbs hDqD hmDst hmSrc (by omega) (by omega) (by omega) (by omega) hDisjOr
      refine wpOps_cons_call_arm64 (F := R) (msDeser4V4Spec dqS inSl oldOut) (hCalls.call_deser4 dqS inSl oldOut) ?_ fun rets => ?_
      · rw [hArgsEq, hFoc]; simp only [msDeser4V4Spec]
        exact entails_pure_frame ⟨hN8, by simp [inSl, hLenSrc]; omega, by simp [oldOut, hLenDst]; omega⟩ (by sep_perm)
      · rw [hArgsEq]; simp only [msDeser4V4Spec]
        cases rets with
        | cons _ _ => rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        | nil =>
          rw [show (R ∗ ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS inSl ∗ ∃ₛ outBs : List (BitVec 8), ⌜outBs.length = 32⌝ ∗ ptsTo (bases 0 + BitVec.ofNat 64 od) .full outBs) =
            ((∃ₛ outBs : List (BitVec 8), ⌜outBs.length = 32⌝ ∗ ptsTo (bases 0 + BitVec.ofNat 64 od) .full outBs) ∗ (ptsTo (bases bsIdx + BitVec.ofNat 64 os) dqS inSl ∗ R)) by sep_perm]
          refine (AtomSep.Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)).trans (AtomSep.sepExists_elim fun outBs => ?_)
          rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hOutL => ?_; rw [hMg outBs hOutL]
          refine hCont _ _ (by simpa using hEnv) ?_
          rw [withBases_set]; exact extBufsMatch_set hBufs (by simpa [hOutL, hDqD] using extBuf_matches_updateBytes (eb := { ebd with base := bases 0 }) (off := od) (patch := outBs) hWr hMDst (by rw [hOutL]; exact hDstBnd))
    · -- keccak2_72_06 (sym 18, cc 1)
      rename_i oDesc o0 o1 hEqArgs
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hStep; rcases hStep with ⟨b', hk, rfl, rfl⟩
      obtain ⟨eb0, ebp, bp, op, l0, bs0, bsp, dqP, R, _, _, _, hML, hMsg72, hP64, hO0L, hO1L, hFoc, hPost⟩ := hKeccakStep hk
      have hArgsEq : envGetList env argVars = [.int .w64 (bases 0 + BitVec.ofNat 64 oDesc), .int .w64 (bases 0 + BitVec.ofNat 64 o0), .int .w64 (bases 0 + BitVec.ofNat 64 o1)] := by
        simpa [hEvalPtr, hEvalVal] using hExactArgs hEqArgs (by simp [extEnvAllExact, extValIsExact])
      refine wpOps_cons_call_arm64 (F := R) (msKeccak72V4Spec .full dqP (bases bp + BitVec.ofNat 64 op) ((bsp.drop op).take l0.toNat) ((bs0.drop o0).take 64) ((bs0.drop o1).take 64))
        (hCalls.call_keccak72 .full dqP _ _ _ _) ?_ fun rets => ?_
      · rw [hArgsEq, hFoc]; simp only [msKeccak72V4Spec]; exact entails_pure_frame ⟨by omega, hP64, hO0L, hO1L⟩ (by sep_perm)
      · rw [hArgsEq]; simp only [msKeccak72V4Spec]; rcases rets with _ | ⟨_, _ | _⟩
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · rw [sep_pull_exists2]; refine AtomSep.sepExists_elim fun r0 => AtomSep.sepExists_elim fun r1 => ?_
          rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
          obtain ⟨hEq, hBM⟩ := hPost r0 r1 hr0 hr1; rw [hEq]; exact hCont _ _ (.cons trivial hEnv) hBM
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
    · -- keccak2_136_1f (sym 19, cc 3)
      rename_i oDesc o0 ol0 o1 ol1 hEqArgs
      split at hStep; swap; cases hStep; rename_i hOl
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOl; rcases hOl with ⟨rfl, hOutOk⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hStep; rcases hStep with ⟨b', hk, rfl, rfl⟩
      obtain ⟨eb0, ebp, bp, op, l0, bs0, bsp, dqP, R, _, _, _, hML, hMsgB, hP64, hO0L, hO1L, hFoc, hPost⟩ := hKeccakStep hk
      have hArgsEq : envGetList env argVars = [.int .w64 (bases 0 + BitVec.ofNat 64 oDesc), .int .w64 (bases 0 + BitVec.ofNat 64 o0), .int .w64 ol0, .int .w64 (bases 0 + BitVec.ofNat 64 o1), .int .w64 ol0] := by
        simpa [hEvalPtr, hEvalVal] using hExactArgs hEqArgs (by simp [extEnvAllExact, extValIsExact])
      have hOlEq : ol0 = BitVec.ofNat 64 ol0.toNat := by apply BitVec.eq_of_toNat_eq; simp
      refine wpOps_cons_call_arm64 (F := R) (msKeccak136V4Spec ol0.toNat .full dqP (bases bp + BitVec.ofNat 64 op) ((bsp.drop op).take l0.toNat) ((bs0.drop o0).take ol0.toNat) ((bs0.drop o1).take ol0.toNat))
        (hCalls.call_keccak136 ol0.toNat .full dqP _ _ _ _) ?_ fun rets => ?_
      · rw [hArgsEq, hFoc]; simp only [msKeccak136V4Spec]; exact entails_pure_frame ⟨hOutOk, hOlEq, hOlEq, by omega, hP64, hO0L, hO1L⟩ (by sep_perm)
      · rw [hArgsEq]; simp only [msKeccak136V4Spec]; rcases rets with _ | ⟨_, _ | _⟩
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · rw [sep_pull_exists2]; refine AtomSep.sepExists_elim fun r0 => AtomSep.sepExists_elim fun r1 => ?_
          rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
          obtain ⟨hEq, hBM⟩ := hPost r0 r1 hr0 hr1; rw [hEq]; exact hCont _ _ (.cons trivial hEnv) hBM
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
    · cases hStep
  | _ => exact hNonCall hStep hCont

private theorem wpOps_of_msStepOps {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {F : SepProp}
    (hCalls : MSCallsOk envCtx) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (ops : List Op) {senv senv' : List ExtVal} {env : List Val} {ebufs ebufs' : List ExtBuf} {m : BufMem} {k : List Val → SepProp}
    (hNW : ∀ i eb, ebufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded)
    (hStep : msStepOps ops senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hBufs : ExtBufsMatch bases (withBases bases dqs ebufs) m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases (withBases bases dqs ebufs') m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ k env') :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing senv env ebufs m with
  | nil => simp only [msStepOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact (hCont env m hEnv hBufs).trans (ProofLib.Arm64.V4.wpOps_nil_erased (AtomSep.Entails.refl _))
  | cons op rest ih =>
    simp only [msStepOps] at hStep; cases h1 : msStepOp op senv ebufs with | none => rw [h1] at hStep; cases hStep | some p =>
    rcases p with ⟨s1, b1⟩; simp only [h1, MlKemV5SymEngine.strictExtHead_eq] at hStep
    have hStep' : msStepOps rest s1 b1 = some (senv', ebufs') := by cases b1 <;> exact hStep
    obtain ⟨hNW1, hDq1⟩ := msLens_carry (msStepOp_preserves_lens h1) hNW hDq0
    exact wpOps_of_msStepOp hCalls hAlign hSym hAlloca hNW hDq0 h1 hEnv hBufs (fun e1 m1 hE1 hB1 => ih hNW1 hDq1 hStep' hE1 hB1)

private theorem wpBlockPartial_of_msStepBlock {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {F : SepProp}
    (hCalls : MSCallsOk envCtx) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    {bid bid' : BlockId} {sargs sargs' : List ExtVal} {args : List Val} {ebufs ebufs' : List ExtBuf} {m : BufMem}
    (hNW : ∀ i eb, ebufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded)
    (hStep : msStepBlock fn bid sargs ebufs = some (bid', sargs', ebufs'))
    (hArgs : ExtEnvMatches bases sargs args) (hBufs : ExtBufsMatch bases (withBases bases dqs ebufs) m)
    (hCont : ∀ args' m', ExtEnvMatches bases sargs' args' → ExtBufsMatch bases (withBases bases dqs ebufs') m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid' args') :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args := by
  unfold msStepBlock at hStep; cases hblk : fn.blocks[bid]? with | none => simp [hblk] at hStep | some blk =>
  simp only [hblk] at hStep; cases hops : msStepOps blk.ops sargs.reverse ebufs with | none => simp [hops] at hStep | some p =>
  rcases p with ⟨senv', e1⟩; simp only [hops] at hStep
  refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args)
  simp only [ProofLib.V4.wpBlockStep, hblk, arm64V4Arch.emitLeak_erased]; change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  refine wpOps_of_msStepOps hCalls hAlign hSym hAlloca blk.ops hNW hDq0 hops (List.forall₂_reverse_iff.mpr hArgs) hBufs fun env' m' hEnv' hBufs' => ?_
  cases hterm : blk.term with
  | br tgt targs =>
    simp only [hterm, MlKemV5SymEngine.strictExtValList_eq, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩
    exact ProofLib.Arm64.V4.wpTerm_br_erased (hCont _ m' (extEnvGetList_matches hEnv' targs) hBufs')
  | condBr cVar tBlk targs fBlk fargs =>
    simp only [hterm] at hStep; have hc := extEnvGet_matches hEnv' cVar
    cases hcv : extEnvGet senv' cVar with
    | val v => cases v with
      | bool b => cases b with
        | true => simp only [hcv, MlKemV5SymEngine.strictExtValList_eq, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩; rw [hcv] at hc; exact ProofLib.Arm64.V4.wpTerm_condBr_true_erased (by change envGet env' cVar = _ at hc; rw [hc]) (hCont _ m' (extEnvGetList_matches hEnv' targs) hBufs')
        | false => simp only [hcv, MlKemV5SymEngine.strictExtValList_eq, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩; rw [hcv] at hc; exact ProofLib.Arm64.V4.wpTerm_condBr_false_erased (by change envGet env' cVar = _ at hc; rw [hc]) (hCont _ m' (extEnvGetList_matches hEnv' fargs) hBufs')
      | _ => simp [hcv] at hStep
    | _ => simp [hcv] at hStep
  | _ => simp [hterm] at hStep

private theorem msStepOps_preserves_lens {ops : List Op} {senv senv' : List ExtVal} {ebufs ebufs' : List ExtBuf}
    (h : msStepOps ops senv ebufs = some (senv', ebufs')) : ebufs'.map (fun eb => (eb.len, eb.dq)) = ebufs.map (fun eb => (eb.len, eb.dq)) := by
  induction ops generalizing senv ebufs with
  | nil => simp only [msStepOps, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
  | cons op rest ih =>
    simp only [msStepOps] at h; cases h1 : msStepOp op senv ebufs with | none => rw [h1] at h; cases h | some p =>
    rcases p with ⟨s1, b1⟩; simp only [h1, MlKemV5SymEngine.strictExtHead_eq] at h
    exact (ih (by cases b1 <;> exact h)).trans (msStepOp_preserves_lens h1)

private theorem msStepBlock_preserves_lens {fn : V4Fn} {bid bid' : BlockId} {sargs sargs' : List ExtVal} {ebufs ebufs' : List ExtBuf}
    (h : msStepBlock fn bid sargs ebufs = some (bid', sargs', ebufs')) : ebufs'.map (fun eb => (eb.len, eb.dq)) = ebufs.map (fun eb => (eb.len, eb.dq)) := by
  unfold msStepBlock at h; cases hblk : fn.blocks[bid]? with | none => simp [hblk] at h | some blk =>
  simp only [hblk] at h; cases hops : msStepOps blk.ops sargs.reverse ebufs with | none => simp [hops] at h | some p =>
  rcases p with ⟨senv', e1⟩; simp only [hops] at h; have hl := msStepOps_preserves_lens hops
  cases hterm : blk.term with
  | br _ _ => simp only [hterm, MlKemV5SymEngine.strictExtValList_eq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact hl
  | condBr c _ _ _ _ =>
    simp only [hterm] at h
    cases hcv : extEnvGet senv' c with
    | val v => rw [hcv] at h; cases v with | bool b => cases b <;> (simp only [MlKemV5SymEngine.strictExtValList_eq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩; exact hl) | _ => cases h
    | _ => rw [hcv] at h; cases h
  | _ => simp [hterm] at h

private theorem wpBlockPartial_of_msRunN {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {F : SepProp}
    (hCalls : MSCallsOk envCtx) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (n : Nat) {bid bid' : BlockId} {sargs sargs' : List ExtVal} {args : List Val} {ebufs ebufs' : List ExtBuf} {m : BufMem}
    (hNW : ∀ i eb, ebufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → ebufs[i]? = some eb → eb.dq = .discarded)
    (hRun : msRunN fn n bid sargs ebufs = some (bid', sargs', ebufs'))
    (hArgs : ExtEnvMatches bases sargs args) (hBufs : ExtBufsMatch bases (withBases bases dqs ebufs) m)
    (hCont : ∀ args' m', ExtEnvMatches bases sargs' args' → ExtBufsMatch bases (withBases bases dqs ebufs') m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid' args') :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args := by
  induction n generalizing bid sargs args ebufs m with
  | zero => simp only [msRunN, Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args m hArgs hBufs
  | succ n' ih =>
    simp only [msRunN] at hRun; cases h1 : msStepBlock fn bid sargs ebufs with | none => rw [h1] at hRun; cases hRun | some p =>
    rcases p with ⟨bid1, sargs1, ebufs1⟩; rw [h1] at hRun
    obtain ⟨hNW1, hDq1⟩ := msLens_carry (msStepBlock_preserves_lens h1) hNW hDq0
    exact wpBlockPartial_of_msStepBlock hCalls hAlign hSym hAlloca hNW hDq0 h1 hArgs hBufs (fun a1 m1 ha1 hm1 => ih hNW1 hDq1 hRun ha1 hm1)

private def extValSub : ExtVal → ExtVal → Bool
  | _, .any => true | .val v1, .val v2 => valEq v1 v2
  | .ptr b1 o1, .ptr b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2 | .ptrPage b1 o1, .ptrPage b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2
  | .ptrPageOff b1 o1, .ptrPageOff b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2 | _, _ => false

private theorem extValSub_sound {bases : Nat → BitVec 64} {a b : ExtVal} {v : Val} (h : extValSub a b = true) (hm : a.Matches bases v) : b.Matches bases v := by
  cases b with
  | any => trivial
  | val _ => cases a <;> simp [extValSub] at h; rw [← valEq_sound h]; exact hm
  | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ =>
    cases a <;> simp only [extValSub, Bool.and_eq_true, Nat.beq_eq] at h <;> first | (cases h; done) | (rcases h with ⟨rfl, rfl⟩; exact hm)

private theorem extEnvSub_sound {bases : Nat → BitVec 64} {l1 l2 : List ExtVal} {vs : List Val}
    (h : listEqBy extValSub l1 l2 = true) (hm : ExtEnvMatches bases l1 vs) : ExtEnvMatches bases l2 vs := by
  induction hm generalizing l2 with
  | nil => cases l2 <;> simp [listEqBy] at h; exact .nil
  | cons ha _ ih => cases l2 with | nil => simp [listEqBy] at h | cons _ _ => simp only [listEqBy, Bool.and_eq_true] at h; exact .cons (extValSub_sound h.1 ha) (ih h.2)

private def slotsSub (s1 s2 : List (Nat × MemW × ExtVal)) : Bool :=
  s2.all fun (o, w, ev) => match lookupSlot o w s1 with | some ev' => extValSub ev' ev | none => false

private def optBytesEq : Option (List (BitVec 8)) → Option (List (BitVec 8)) → Bool
  | none, none => true | some a, some b => a == b | _, _ => false

private def msDqEq (a b : Dfrac) : Bool := (isDfracFull a && isDfracFull b) || (match a, b with | .discarded, .discarded => true | _, _ => false)

private theorem msDqEq_sound {a b : Dfrac} (h : msDqEq a b = true) : a = b := by
  unfold msDqEq at h; simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨ha, hb⟩ | hd
  · rw [isDfracFull_eq_full ha, isDfracFull_eq_full hb]
  · cases a <;> cases b <;> first | rfl | cases hd

private def msBufSub (a b : ExtBuf) : Bool :=
  Nat.beq a.len b.len && msDqEq a.dq b.dq && optBytesEq a.constBytes b.constBytes && (a.readConst == b.readConst) &&
  a.chunk16.isNone && b.chunk16.isNone && a.clobbered.isEmpty && b.clobbered.isEmpty && slotsSub a.slots b.slots

private theorem msBufSub_sound {bases : Nat → BitVec 64} {a b : ExtBuf} {c : BufCell} {base : BitVec 64} {dq : Dfrac}
    (h : msBufSub a b = true) (hm : ({ a with base := base, dq := dq }).Matches bases c) : ({ b with base := base, dq := dq }).Matches bases c := by
  unfold msBufSub at h; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hLen, _⟩, hCb⟩, _⟩, _⟩, hChB⟩, hClA⟩, _⟩, hSl⟩
  have hCbEq : a.constBytes = b.constBytes := by cases ha : a.constBytes <;> cases hb : b.constBytes <;> simp [ha, hb, optBytesEq] at hCb ⊢; exact hCb
  rcases hm with ⟨bs, rfl, hBsLen, h64, hConst, _, hSlots⟩
  refine ⟨bs, rfl, by rw [← hLen, hBsLen], by rw [← hLen]; exact h64,
    fun cb qOff qLen hcb _ => hConst cb qOff qLen (by rw [hCbEq]; exact hcb) (by simp [hClA, allDisjoint]),
    fun _ _ h => by simp [hChB] at h, fun off w ev hmem => ?_⟩
  have hOne := List.all_eq_true.mp hSl (off, w, ev) hmem; dsimp only at hOne
  cases hLk : lookupSlot off w a.slots with | none => rw [hLk] at hOne; cases hOne | some ev' =>
  rw [hLk] at hOne; have ⟨hLe, hM'⟩ := hSlots off w ev' (lookupSlot_mem hLk); exact ⟨by simpa [hLen] using hLe, extValSub_sound hOne hM'⟩

private def msCheckStep (fn : V4Fn) (n : Nat) (b0 : BlockId) (a0 : List ExtVal) (e0 : List ExtBuf) (b1 : BlockId) (a1 : List ExtVal) (e1 : List ExtBuf) : Bool :=
  match msRunN fn n b0 a0 e0 with | some (b', a', e') => b' == b1 && listEqBy extValSub a' a1 && listEqBy msBufSub e' e1 | none => false

private theorem wpBlockPartial_of_msCheckStep {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {F : SepProp}
    (hCalls : MSCallsOk envCtx) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    {n : Nat} {b0 b1 : BlockId} {a0 a1 : List ExtVal} {e0 e1 : List ExtBuf} {args : List Val} {m : BufMem}
    (hNW : ∀ i eb, e0[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hDq0 : ∀ i eb, i ≠ 0 → e0[i]? = some eb → eb.dq = .discarded)
    (hChk : msCheckStep fn n b0 a0 e0 b1 a1 e1 = true)
    (hArgs : ExtEnvMatches bases a0 args) (hBufs : ExtBufsMatch bases (withBases bases dqs e0) m)
    (hCont : ∀ args' m', ExtEnvMatches bases a1 args' → ExtBufsMatch bases (withBases bases dqs e1) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b1 args') :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b0 args := by
  unfold msCheckStep at hChk; cases hRun : msRunN fn n b0 a0 e0 with | none => rw [hRun] at hChk; cases hChk | some p =>
  rcases p with ⟨b', a', e'⟩; rw [hRun] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk; rcases hChk with ⟨⟨rfl, hA⟩, hE⟩
  refine wpBlockPartial_of_msRunN hCalls hAlign hSym hAlloca n hNW hDq0 hRun hArgs hBufs fun args' m' ha' hm' => hCont args' m' (extEnvSub_sound hA ha') ?_
  have hSubAll : ∀ (l1 l2 : List ExtBuf), listEqBy msBufSub l1 l2 = true → l1.length = l2.length ∧ ∀ (i : Nat) (eb1 eb2 : ExtBuf), l1[i]? = some eb1 → l2[i]? = some eb2 → msBufSub eb1 eb2 = true := by
    intro l1; induction l1 with
    | nil => intro l2 h; cases l2 <;> simp [listEqBy] at h; exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | cons x xs ih =>
      intro l2 h; cases l2 with | nil => simp [listEqBy] at h | cons y ys =>
      simp only [listEqBy, Bool.and_eq_true] at h; obtain ⟨hl, hall⟩ := ih ys h.2
      exact ⟨by simp [hl], fun i eb1 eb2 h1 h2 => by cases i with | zero => simp at h1 h2; subst h1; subst h2; exact h.1 | succ j => exact hall j eb1 eb2 h1 h2⟩
  obtain ⟨hLenE, hAllE⟩ := hSubAll e' e1 hE
  refine ⟨by rw [hm'.1, withBases_length, withBases_length, hLenE], fun i eb hi => ?_⟩
  rw [withBases_getElem?, Option.map_eq_some_iff] at hi; rcases hi with ⟨eb1, heb1, rfl⟩
  have hlt : i < e'.length := by rw [hLenE]; by_contra hge; rw [List.getElem?_eq_none (by omega)] at heb1; cases heb1
  obtain ⟨eb', heb'⟩ : ∃ eb', e'[i]? = some eb' := ⟨e'[i], List.getElem?_eq_getElem hlt⟩
  obtain ⟨c, hc, hmc⟩ := hm'.2 i _ (by rw [withBases_getElem?, heb']; rfl)
  have hSubI := hAllE i eb' eb1 heb' heb1
  have hDqSub : (if i == 0 then eb'.dq else dqs i) = (if i == 0 then eb1.dq else dqs i) := by
    by_cases hi0 : i = 0
    · subst hi0; simp only [beq_self_eq_true, ↓reduceIte]; unfold msBufSub at hSubI; simp only [Bool.and_eq_true] at hSubI; exact msDqEq_sound hSubI.1.1.1.1.1.1.1.2
    · simp [beq_false_of_ne hi0]
  rw [← hDqSub]; exact ⟨c, hc, msBufSub_sound hSubI hmc⟩

private abbrev msRoBuf (n : Nat) : ExtBuf := { base := 0#64, len := n, dq := .discarded, readConst := false }

private def initMSBufs : List ExtBuf :=
  [ { base := 0#64, len := 25792, dq := .full }, msRoBuf 2400, msRoBuf 960, msRoBuf 128,
    { base := 0#64, len := 256, dq := .discarded, constBytes := some zetasAtom.bytes, readConst := true },
    msRoBuf 192, msRoBuf 16, msRoBuf 8, msRoBuf 8, msRoBuf 8, msRoBuf 8,
    msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16, msRoBuf 16 ]

private def msBufsWithSlots (slots : List (Nat × MemW × ExtVal)) : List ExtBuf :=
  { base := 0#64, len := 25792, dq := .full, slots := slots } :: initMSBufs.tail

private def slotsB9 : List (Nat × MemW × ExtVal) :=
  [ (2064, .w64, .ptr 1 384), (2080, .w64, .ptr 1 0), (2048, .w64, .ptr 1 2368),
    (2032, .w64, .ptr 1 2336), (248, .w64, .ptr 0 22792),
    (0, .w64, .val (.int .w64 0#64)), (1216, .w64, .val (.int .w64 0#64)),
    (5312, .w64, .val (.int .w64 0#64)), (9408, .w64, .val (.int .w64 0#64)),
    (17600, .w64, .val (.int .w64 0#64)), (21696, .w64, .val (.int .w64 0#64)) ]

private def slotsB85 : List (Nat × MemW × ExtVal) :=
  [ (240, .w64, .ptr 0 13520), (248, .w64, .ptr 0 22792), (2080, .w64, .ptr 1 0) ]

private def argsB9 (i oA oB : Nat) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 i)), .val (.int .w64 62209#64), .ptr 4 0,
    .ptr 0 oA, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856,
    .val (.int .w64 20159#64), .ptr 0 oB, .ptr 0 5808,
    .any, .any, .any, .any, .val (.v128 81050410270963436549994084041727#128), .any ]

private def argsB32 : List ExtVal := [.ptr 4 0, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]

/-! ### Section 2b: Affine Loop-Collapsing Memory-Safety Engine (`b9..b85`, 76 distinct blocks) -/

private def checkPairsNe32768 : List (BitVec 8) → Bool
  | b0 :: b1 :: rest => !Nat.beq (AsmCore.word16OfBytesLE [b0, b1] 0).toNat 32768 && checkPairsNe32768 rest
  | [] => true
  | [_] => false

private theorem zetasAtom_pairs_ne_32768 : checkPairsNe32768 zetasAtom.bytes = true := by decide +kernel

private theorem decodeW16_pair_ne_32768 : ∀ {bs : List (BitVec 8)} {off : Nat},
    checkPairsNe32768 bs = true → off % 2 = 0 → off + 2 ≤ bs.length →
      ∃ v : BitVec 16, Val.decodeLE .w16 ((bs.drop off).take 2) = .int .w16 v ∧ v.toNat ≠ 32768
  | [], _, _, _, hle => by simp at hle
  | [_], _, h, _, _ => by cases h
  | b0 :: b1 :: rest, 0, h, _, _ => by
    simp only [checkPairsNe32768, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨AsmCore.word16OfBytesLE [b0, b1] 0, rfl, by intro hv; simp [hv] at h⟩
  | _ :: _ :: _, 1, _, hev, _ => by omega
  | _ :: _ :: rest, o + 2, h, hev, hle => by
    simp only [checkPairsNe32768, Bool.and_eq_true] at h
    simpa using decodeW16_pair_ne_32768 (bs := rest) h.2 (by omega) (by simp at hle; omega)

private theorem zetasAtom_decodeW16_ne_32768 {off : Nat} (hev : off % 2 = 0) (hbnd : off + 2 ≤ 256) :
    ∃ v : BitVec 16, Val.decodeLE .w16 ((zetasAtom.bytes.drop off).take 2) = .int .w16 v ∧ v.toNat ≠ 32768 :=
  decodeW16_pair_ne_32768 zetasAtom_pairs_ne_32768 hev (by rw [show zetasAtom.bytes.length = 256 by decide +kernel]; exact hbnd)

private structure Aff where
  c : Nat
  dr : Nat
  dk : Nat
  dkNeg : Bool := false
  deriving BEq, DecidableEq

private def Aff.const (n : Nat) : Aff := { c := n, dr := 0, dk := 0, dkNeg := false }
private def Aff.eval (r k : Nat) (a : Aff) : Nat :=
  if a.dkNeg then a.c + a.dr * r - a.dk * k else a.c + a.dr * r + a.dk * k
private def Aff.minVal (kMax : Nat) (a : Aff) : Nat :=
  if a.dkNeg then Nat.sub a.c (Nat.mul a.dk kMax) else a.c
private def Aff.maxVal (rMax kMax : Nat) (a : Aff) : Nat :=
  if a.dkNeg then Nat.add a.c (Nat.mul a.dr rMax) else Nat.add (Nat.add a.c (Nat.mul a.dr rMax)) (Nat.mul a.dk kMax)
private def Aff.wf (kMax : Nat) (a : Aff) : Bool := !a.dkNeg || Nat.ble (Nat.mul a.dk kMax) a.c
private def Aff.isConst (a : Aff) : Bool := Nat.beq a.dr 0 && Nat.beq a.dk 0
private def Aff.beq (a b : Aff) : Bool := Nat.beq a.c b.c && Nat.beq a.dr b.dr && Nat.beq a.dk b.dk && (a.dkNeg == b.dkNeg)
private def Aff.shiftK (a : Aff) : Aff := if a.dkNeg then { a with c := Nat.sub a.c a.dk } else { a with c := Nat.add a.c a.dk }
private def Aff.shiftR (a : Aff) : Aff := { a with c := Nat.add a.c a.dr }
private def Aff.substK (kVal : Nat) (a : Aff) : Aff :=
  if a.dkNeg then { c := Nat.sub a.c (Nat.mul a.dk kVal), dr := a.dr, dk := 0, dkNeg := false }
  else { c := Nat.add a.c (Nat.mul a.dk kVal), dr := a.dr, dk := 0, dkNeg := false }
private def Aff.substR (rVal : Nat) (a : Aff) : Aff := { a with c := Nat.add a.c (Nat.mul a.dr rVal), dr := 0 }
private def Aff.addConst64 (kMax : Nat) (a : Aff) (k : Nat) : Option Aff :=
  if Nat.blt k 0x8000000000000000 then some { a with c := Nat.add a.c k }
  else let neg := Nat.sub 0x10000000000000000 k; if Nat.ble neg (a.minVal kMax) then some { a with c := Nat.sub a.c neg } else none

private theorem Aff.beq_sound {a b : Aff} (h : a.beq b = true) : a = b := by
  cases a; cases b; simp only [Aff.beq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
private theorem Aff.minVal_le_eval {r k kMax : Nat} {a : Aff} (hk : k ≤ kMax) : a.minVal kMax ≤ a.eval r k := by
  unfold Aff.minVal Aff.eval; cases a.dkNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq, Nat.mul_eq]
  · omega
  · have := Nat.mul_le_mul_left a.dk hk; omega
private theorem Aff.eval_le_maxVal {r k rMax kMax : Nat} {a : Aff} (hr : r ≤ rMax) (hk : k ≤ kMax) : a.eval r k ≤ a.maxVal rMax kMax := by
  unfold Aff.eval Aff.maxVal; cases a.dkNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq]
  · have := Nat.mul_le_mul_left a.dr hr; have := Nat.mul_le_mul_left a.dk hk; omega
  · have := Nat.mul_le_mul_left a.dr hr; omega
private theorem Aff.eval_shiftK {r k kMax : Nat} {a : Aff} (hk : k < kMax) (hwf : a.wf kMax = true) : a.shiftK.eval r k = a.eval r (k + 1) := by
  unfold Aff.shiftK Aff.eval; unfold Aff.wf at hwf; cases hneg : a.dkNeg <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · have h1 : a.dk * (k + 1) ≤ a.c := Nat.le_trans (Nat.mul_le_mul_left a.dk (Nat.succ_le_of_lt hk)) hwf
    rw [Nat.mul_add, Nat.mul_one] at h1 ⊢; omega
private theorem Aff.eval_shiftR {r k : Nat} {a : Aff} : a.shiftR.eval r k = a.eval (r + 1) k := by
  unfold Aff.shiftR Aff.eval; cases a.dkNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_add, Nat.mul_one] <;> omega
private theorem Aff.eval_substK_wf {r k kVal : Nat} {a : Aff} (hwf : a.wf kVal = true) : (a.substK kVal).eval r k = a.eval r kVal := by
  unfold Aff.substK Aff.eval; unfold Aff.wf at hwf
  cases hneg : a.dkNeg <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero] <;> omega
private theorem Aff.eval_substR {r k rVal : Nat} {a : Aff} : (a.substR rVal).eval r k = a.eval rVal k := by
  unfold Aff.substR Aff.eval; cases a.dkNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]

private inductive AffVal where
  | any
  | val (v : Val)
  | u64 (a : Aff)
  | ptr (buf : Nat) (a : Aff)
  | ptrPage (buf : Nat) (a : Aff)
  | ptrPageOff (buf : Nat) (a : Aff)
  | ne32768 (w : W)
  | subNe032
  | subKLast
  | subRLast
  | boolK (neg : Bool)
  | boolR (neg : Bool)

private def AffVal.Refines (r k rMax kMax : Nat) : AffVal → ExtVal → Prop
  | .any, _ => True
  | .val v, ev => ev = .val v
  | .u64 a, ev => a.wf kMax = true ∧ a.maxVal rMax kMax < 2 ^ 64 ∧ ev = .val (.int .w64 (BitVec.ofNat 64 (a.eval r k)))
  | .ptr b a, ev => a.wf kMax = true ∧ ev = .ptr b (a.eval r k)
  | .ptrPage b a, ev => a.wf kMax = true ∧ ev = .ptrPage b (a.eval r k)
  | .ptrPageOff b a, ev => a.wf kMax = true ∧ ev = .ptrPageOff b (a.eval r k)
  | .ne32768 w, ev => ∃ v : BitVec w.bits, ev = .val (.int w v) ∧ v.toNat < 65536 ∧ v.toNat ≠ 32768
  | .subNe032, ev => ∃ v : BitVec 32, ev = .val (.int .w32 v) ∧ v ≠ 0#32
  | .subKLast, ev => ∃ v : BitVec 64, ev = .val (.int .w64 v) ∧ (v = 0#64 ↔ k = kMax)
  | .subRLast, ev => ∃ v : BitVec 64, ev = .val (.int .w64 v) ∧ (v = 0#64 ↔ r = rMax)
  | .boolK neg, ev => ev = .val (.bool (if neg then decide (k ≠ kMax) else decide (k = kMax)))
  | .boolR neg, ev => ev = .val (.bool (if neg then decide (r ≠ rMax) else decide (r = rMax)))

private def AffVal.wf (rMax kMax : Nat) : AffVal → Bool
  | .any | .val _ => true
  | .u64 a => a.wf kMax && Nat.blt (a.maxVal rMax kMax) 0x10000000000000000
  | .ptr _ a | .ptrPage _ a | .ptrPageOff _ a => a.wf kMax
  | _ => false

private def AffVal.sub : AffVal → AffVal → Bool
  | _, .any => true
  | .val v1, .val v2 => valEq v1 v2
  | .u64 a1, .u64 a2 => a1.beq a2
  | .ptr b1 a1, .ptr b2 a2 => Nat.beq b1 b2 && a1.beq a2
  | .ptrPage b1 a1, .ptrPage b2 a2 => Nat.beq b1 b2 && a1.beq a2
  | .ptrPageOff b1 a1, .ptrPageOff b2 a2 => Nat.beq b1 b2 && a1.beq a2
  | _, _ => false

private def AffVal.shiftK : AffVal → AffVal
  | .u64 a => .u64 a.shiftK | .ptr b a => .ptr b a.shiftK
  | .ptrPage b a => .ptrPage b a.shiftK | .ptrPageOff b a => .ptrPageOff b a.shiftK | v => v
private def AffVal.shiftR : AffVal → AffVal
  | .u64 a => .u64 a.shiftR | .ptr b a => .ptr b a.shiftR
  | .ptrPage b a => .ptrPage b a.shiftR | .ptrPageOff b a => .ptrPageOff b a.shiftR | v => v
private def AffVal.substK (kVal : Nat) : AffVal → AffVal
  | .u64 a => .u64 (a.substK kVal) | .ptr b a => .ptr b (a.substK kVal)
  | .ptrPage b a => .ptrPage b (a.substK kVal) | .ptrPageOff b a => .ptrPageOff b (a.substK kVal)
  | .val v => .val v | .ne32768 w => .ne32768 w | .subNe032 => .subNe032 | _ => .any
private def AffVal.substR (rVal : Nat) : AffVal → AffVal
  | .u64 a => .u64 (a.substR rVal) | .ptr b a => .ptr b (a.substR rVal)
  | .ptrPage b a => .ptrPage b (a.substR rVal) | .ptrPageOff b a => .ptrPageOff b (a.substR rVal)
  | .val v => .val v | .ne32768 w => .ne32768 w | .subNe032 => .subNe032 | _ => .any
private def AffVal.noK : AffVal → Bool
  | .any | .val _ => true
  | .u64 a | .ptr _ a | .ptrPage _ a | .ptrPageOff _ a => Nat.beq a.dk 0 && !a.dkNeg
  | _ => false
private def AffVal.noRK : AffVal → Bool
  | .any | .val _ => true
  | .u64 a | .ptr _ a | .ptrPage _ a | .ptrPageOff _ a => Nat.beq a.dr 0 && Nat.beq a.dk 0 && !a.dkNeg
  | _ => false
private def AffVal.ofExt : ExtVal → AffVal
  | .any => .any
  | .val (.int .w64 v) => .u64 (Aff.const v.toNat)
  | .val v => .val v
  | .ptr b o => .ptr b (Aff.const o)
  | .ptrPage b o => .ptrPage b (Aff.const o)
  | .ptrPageOff b o => .ptrPageOff b (Aff.const o)

private theorem AffVal.ofExt_refines (ev : ExtVal) : (AffVal.ofExt ev).Refines 0 0 0 0 ev := by
  cases ev with
  | any | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => simp [AffVal.ofExt, AffVal.Refines, Aff.const, Aff.wf, Aff.eval]
  | val v => cases v with
    | int w x => cases w with
      | w64 => simp [AffVal.ofExt, AffVal.Refines, Aff.const, Aff.wf, Aff.maxVal, Aff.eval, Nat.add_eq, Nat.mul_eq]; exact x.isLt
      | w8 | w16 | w32 => rfl
    | v128 _ | bool _ => rfl

private theorem AffVal.refines_extValSub {av : AffVal} {target ev : ExtVal}
    (hSub : AffVal.sub av (AffVal.ofExt target) = true) (hRef : av.Refines 0 0 0 0 ev) : extValSub ev target = true := by
  cases target with
  | any => rfl
  | ptr b o =>
    cases av with
    | ptr b1 a1 =>
      simp only [AffVal.ofExt, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; rcases hRef with ⟨_, rfl⟩
      simp [extValSub, Aff.const, Aff.eval]
    | _ => cases hSub
  | ptrPage b o =>
    cases av with
    | ptrPage b1 a1 =>
      simp only [AffVal.ofExt, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; rcases hRef with ⟨_, rfl⟩
      simp [extValSub, Aff.const, Aff.eval]
    | _ => cases hSub
  | ptrPageOff b o =>
    cases av with
    | ptrPageOff b1 a1 =>
      simp only [AffVal.ofExt, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; rcases hRef with ⟨_, rfl⟩
      simp [extValSub, Aff.const, Aff.eval]
    | _ => cases hSub
  | val v => cases v with
    | int w x => cases w with
      | w64 =>
        cases av with
        | u64 a1 =>
          simp only [AffVal.ofExt, AffVal.sub] at hSub
          rw [Aff.beq_sound hSub] at hRef; rcases hRef with ⟨_, _, rfl⟩
          simp [extValSub, valEq, Aff.const, Aff.eval]
        | _ => cases hSub
      | w8 | w16 | w32 =>
        cases av with
        | val v1 =>
          simp only [AffVal.ofExt, AffVal.sub] at hSub
          simp only [AffVal.Refines] at hRef; rw [hRef]; simp [extValSub, hSub]
        | _ => cases hSub
    | v128 _ | bool _ =>
      cases av with
      | val v1 =>
        simp only [AffVal.ofExt, AffVal.sub] at hSub
        simp only [AffVal.Refines] at hRef; rw [hRef]; simp [extValSub, hSub]
      | _ => cases hSub

private theorem AffVal.sub_refines {r k rMax kMax : Nat} {a b : AffVal} {ev : ExtVal}
    (hSub : a.sub b = true) (hRef : a.Refines r k rMax kMax ev) : b.Refines r k rMax kMax ev := by
  cases b with
  | any => trivial
  | val v2 => cases a with | val v1 => rw [valEq_sound hSub] at hRef; exact hRef | _ => cases hSub
  | u64 a2 => cases a with | u64 a1 => rw [Aff.beq_sound hSub] at hRef; exact hRef | _ => cases hSub
  | ptr b2 a2 => cases a with | ptr b1 a1 => simp only [AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub; rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; exact hRef | _ => cases hSub
  | ptrPage b2 a2 => cases a with | ptrPage b1 a1 => simp only [AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub; rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; exact hRef | _ => cases hSub
  | ptrPageOff b2 a2 => cases a with | ptrPageOff b1 a1 => simp only [AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub; rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; exact hRef | _ => cases hSub
  | _ => cases a <;> cases hSub

private theorem AffVal.sub_shiftK_refines {r k rMax kMax : Nat} {a b : AffVal} {ev : ExtVal}
    (hk : k < kMax) (hWf : b.wf rMax kMax = true) (hSub : a.sub b.shiftK = true) (hRef : a.Refines r k rMax kMax ev) :
    b.Refines r (k + 1) rMax kMax ev := by
  cases b with
  | any => trivial
  | val _ => simpa [AffVal.Refines, AffVal.shiftK] using AffVal.sub_refines hSub hRef
  | u64 ab =>
    cases a with
    | u64 a1 =>
      simp only [AffVal.shiftK, AffVal.sub] at hSub; rw [Aff.beq_sound hSub] at hRef
      simp only [AffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf
      exact ⟨hWf.1, hWf.2, by rw [hRef.2.2, Aff.eval_shiftK hk hWf.1]⟩
    | _ => cases hSub
  | ptr bb ab =>
    cases a with
    | ptr b1 a1 =>
      simp only [AffVal.shiftK, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftK hk hWf]⟩
    | _ => cases hSub
  | ptrPage bb ab =>
    cases a with
    | ptrPage b1 a1 =>
      simp only [AffVal.shiftK, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftK hk hWf]⟩
    | _ => cases hSub
  | ptrPageOff bb ab =>
    cases a with
    | ptrPageOff b1 a1 =>
      simp only [AffVal.shiftK, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftK hk hWf]⟩
    | _ => cases hSub
  | _ => cases hWf

private theorem AffVal.sub_shiftR_refines {r k rMax kMax : Nat} {a b : AffVal} {ev : ExtVal}
    (hWf : b.wf rMax kMax = true) (hSub : a.sub b.shiftR = true) (hRef : a.Refines r k rMax kMax ev) :
    b.Refines (r + 1) k rMax kMax ev := by
  cases b with
  | any => trivial
  | val _ => simpa [AffVal.Refines, AffVal.shiftR] using AffVal.sub_refines hSub hRef
  | u64 ab =>
    cases a with
    | u64 a1 =>
      simp only [AffVal.shiftR, AffVal.sub] at hSub; rw [Aff.beq_sound hSub] at hRef
      simp only [AffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf
      exact ⟨hWf.1, hWf.2, by rw [hRef.2.2, Aff.eval_shiftR]⟩
    | _ => cases hSub
  | ptr bb ab =>
    cases a with
    | ptr b1 a1 =>
      simp only [AffVal.shiftR, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftR]⟩
    | _ => cases hSub
  | ptrPage bb ab =>
    cases a with
    | ptrPage b1 a1 =>
      simp only [AffVal.shiftR, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftR]⟩
    | _ => cases hSub
  | ptrPageOff bb ab =>
    cases a with
    | ptrPageOff b1 a1 =>
      simp only [AffVal.shiftR, AffVal.sub, Bool.and_eq_true, Nat.beq_eq] at hSub
      rcases hSub with ⟨rfl, ha⟩; rw [Aff.beq_sound ha] at hRef; simp only [AffVal.wf] at hWf
      exact ⟨hWf, by rw [hRef.2, Aff.eval_shiftR]⟩
    | _ => cases hSub
  | _ => cases hWf

private theorem AffVal.substK_refines {r rMax kMax : Nat} {a : AffVal} {ev : ExtVal}
    (hRef : a.Refines r kMax rMax kMax ev) : (a.substK kMax).Refines r 0 rMax 0 ev := by
  cases a with
  | any | val _ | ne32768 _ | subNe032 => exact hRef
  | subKLast | subRLast | boolK _ | boolR _ => trivial
  | u64 aa =>
    rcases aa with ⟨c, dr, dk, dkNeg⟩; rcases hRef with ⟨hwf, hmax, heq⟩
    refine ⟨by cases dkNeg <;> simp [Aff.substK, Aff.wf], ?_, by rw [heq, Aff.eval_substK_wf hwf]⟩
    cases dkNeg <;> simp only [Aff.substK, Aff.maxVal, Aff.wf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero] at hwf hmax ⊢ <;> omega
  | ptr _ aa | ptrPage _ aa | ptrPageOff _ aa =>
    rcases aa with ⟨c, dr, dk, dkNeg⟩; rcases hRef with ⟨hwf, heq⟩
    exact ⟨by cases dkNeg <;> simp [Aff.substK, Aff.wf], by rw [heq, Aff.eval_substK_wf hwf]⟩

private theorem AffVal.substR_refines {rMax : Nat} {a : AffVal} {ev : ExtVal}
    (hRef : a.Refines rMax 0 rMax 0 ev) : (a.substR rMax).Refines 0 0 0 0 ev := by
  cases a with
  | any | val _ | ne32768 _ | subNe032 => exact hRef
  | subKLast | subRLast | boolK _ | boolR _ => trivial
  | u64 aa =>
    rcases aa with ⟨c, dr, dk, dkNeg⟩; rcases hRef with ⟨hwf, hmax, heq⟩
    refine ⟨?_, ?_, by rw [heq, Aff.eval_substR]⟩
    · cases dkNeg <;> simp [Aff.substR, Aff.wf] at hwf ⊢
    · cases dkNeg <;> simp only [Aff.substR, Aff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.mul_zero, Nat.add_zero] at hmax ⊢ <;> omega
  | ptr _ aa | ptrPage _ aa | ptrPageOff _ aa =>
    rcases aa with ⟨c, dr, dk, dkNeg⟩; rcases hRef with ⟨hwf, heq⟩
    refine ⟨?_, by rw [heq, Aff.eval_substR]⟩
    cases dkNeg <;> simp [Aff.substR, Aff.wf] at hwf ⊢

private theorem AffVal.noK_refines_anyK {r k rMax kMax : Nat} {a : AffVal} {ev : ExtVal}
    (hNoK : a.noK = true) (hRef : a.Refines r 0 rMax 0 ev) : a.Refines r k rMax kMax ev := by
  cases a with
  | any | val _ => exact hRef
  | u64 aa =>
    simp only [AffVal.noK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hNoK; rcases hNoK with ⟨hdk, hneg⟩
    rcases hRef with ⟨_, hmax, heq⟩
    refine ⟨by simp [Aff.wf, hneg], ?_, ?_⟩
    · unfold Aff.maxVal at hmax ⊢; simp [hneg, hdk] at hmax ⊢; exact hmax
    · unfold Aff.eval at heq ⊢; simp [hneg, hdk] at heq ⊢; exact heq
  | ptr _ aa | ptrPage _ aa | ptrPageOff _ aa =>
    simp only [AffVal.noK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hNoK; rcases hNoK with ⟨hdk, hneg⟩
    rcases hRef with ⟨_, heq⟩
    refine ⟨by simp [Aff.wf, hneg], ?_⟩; unfold Aff.eval at heq ⊢; simp [hneg, hdk] at heq ⊢; exact heq
  | _ => cases hNoK

private theorem AffVal.noRK_refines_any {r k rMax kMax r' k' rMax' kMax' : Nat} {a : AffVal} {ev : ExtVal}
    (hNoRK : a.noRK = true) (hRef : a.Refines r k rMax kMax ev) : a.Refines r' k' rMax' kMax' ev := by
  cases a with
  | any | val _ => exact hRef
  | u64 aa =>
    simp only [AffVal.noRK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hNoRK; rcases hNoRK with ⟨⟨hdr, hdk⟩, hneg⟩
    rcases hRef with ⟨_, hmax, heq⟩
    refine ⟨by simp [Aff.wf, hneg], ?_, ?_⟩
    · unfold Aff.maxVal at hmax ⊢; simp [hneg, hdr, hdk] at hmax ⊢; exact hmax
    · unfold Aff.eval at heq ⊢; simp [hneg, hdr, hdk] at heq ⊢; exact heq
  | ptr _ aa | ptrPage _ aa | ptrPageOff _ aa =>
    simp only [AffVal.noRK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hNoRK; rcases hNoRK with ⟨⟨hdr, hdk⟩, hneg⟩
    rcases hRef with ⟨_, heq⟩
    refine ⟨by simp [Aff.wf, hneg], ?_⟩; unfold Aff.eval at heq ⊢; simp [hneg, hdr, hdk] at heq ⊢; exact heq
  | _ => cases hNoRK

private def msAffEnvGet (d : Nat) (et : NatTrie AffVal) (i : Nat) : AffVal :=
  match Nat.blt i d with | true => (et.get? (Nat.sub (Nat.sub d 1) i)).getD .any | false => .u64 (Aff.const 0)
private def MsAffEnvRefines (r k rMax kMax d : Nat) (et : NatTrie AffVal) (senv : List ExtVal) : Prop :=
  d = senv.length ∧ (∀ j ≥ d, et.get? j = none) ∧ (∀ i, (msAffEnvGet d et i).Refines r k rMax kMax (extEnvGet senv i))
private def msAffEnvOfArgsAux : List AffVal → Nat → NatTrie AffVal → Nat × NatTrie AffVal
  | [], d, et => (d, et)
  | .any :: vs, d, et => msAffEnvOfArgsAux vs (Nat.add d 1) et
  | av :: vs, d, et => msAffEnvOfArgsAux vs (Nat.add d 1) (et.set d (some av))
private def msAffEnvOfArgs (args : List AffVal) : Nat × NatTrie AffVal := msAffEnvOfArgsAux args 0 .empty

private theorem msAffEnvRefines_cons {r k rMax kMax d : Nat} {et t' : NatTrie AffVal} {senv : List ExtVal} {ev : ExtVal}
    (h : MsAffEnvRefines r k rMax kMax d et senv) (hGt : ∀ j ≥ d + 1, t'.get? j = none)
    (hAt : ((t'.get? d).getD .any).Refines r k rMax kMax ev) (hLt : ∀ j < d, t'.get? j = et.get? j) :
    MsAffEnvRefines r k rMax kMax (Nat.add d 1) t' (ev :: senv) := by
  rcases h with ⟨hLen, _, hGet⟩; refine ⟨by change d + 1 = senv.length + 1; omega, hGt, fun i => ?_⟩
  cases i with
  | zero => simp only [msAffEnvGet, extEnvGet, show Nat.blt 0 (Nat.add d 1) = true from Nat.blt_eq.mpr (by change 0 < d + 1; omega), show Nat.sub (Nat.sub (Nat.add d 1) 1) 0 = d by change (d + 1) - 1 - 0 = d; omega]; exact hAt
  | succ j =>
    have hj := hGet j; simp only [msAffEnvGet, extEnvGet] at hj ⊢
    rw [show Nat.blt (j + 1) (Nat.add d 1) = Nat.blt j d from Bool.eq_iff_iff.mpr (by simp only [Nat.blt_eq]; change j + 1 < d + 1 ↔ j < d; omega)]
    cases hb : Nat.blt j d <;> rw [hb] at hj
    · exact hj
    · have := Nat.blt_eq.mp hb; rw [show Nat.sub (Nat.sub (Nat.add d 1) 1) (j + 1) = Nat.sub (Nat.sub d 1) j by change (d + 1) - 1 - (j + 1) = d - 1 - j; omega, hLt _ (by change d - 1 - j < d; omega)]; exact hj

private theorem msAffEnvRefines_pushAny1 {r k rMax kMax d : Nat} {et : NatTrie AffVal} {senv : List ExtVal} (h : MsAffEnvRefines r k rMax kMax d et senv) (ev : ExtVal) :
    MsAffEnvRefines r k rMax kMax (Nat.add d 1) et (ev :: senv) :=
  msAffEnvRefines_cons h (fun j hj => h.2.1 j (by omega)) (by rw [h.2.1 d le_rfl]; trivial) (fun _ _ => rfl)
private theorem msAffEnvRefines_pushAny {r k rMax kMax d : Nat} {et : NatTrie AffVal} {senv : List ExtVal} (h : MsAffEnvRefines r k rMax kMax d et senv) :
    ∀ n, MsAffEnvRefines r k rMax kMax (Nat.add d n) et (List.replicate n .any ++ senv)
  | 0 => by simpa using h | n + 1 => by simpa [Nat.add_assoc, List.replicate_succ] using msAffEnvRefines_pushAny1 (msAffEnvRefines_pushAny h n) .any
private theorem msAffEnvRefines_set {r k rMax kMax d : Nat} {et : NatTrie AffVal} {senv : List ExtVal}
    (h : MsAffEnvRefines r k rMax kMax d et senv) {av : AffVal} {ev : ExtVal} (hv : av.Refines r k rMax kMax ev) :
    MsAffEnvRefines r k rMax kMax (Nat.add d 1) (et.set d (some av)) (ev :: senv) :=
  msAffEnvRefines_cons h (fun j hj => by rw [NatTrie.get?_set]; simp [show j ≠ d by omega, h.2.1 j (by omega)]) (by rw [NatTrie.get?_set]; simpa using hv) (fun j hj => by rw [NatTrie.get?_set]; simp [show j ≠ d by omega])
private theorem msAffEnvRefines_ofArgs {r k rMax kMax : Nat} {aArgs : List AffVal} {sArgs : List ExtVal}
    (hArgs : List.Forall₂ (AffVal.Refines r k rMax kMax) aArgs sArgs) :
    MsAffEnvRefines r k rMax kMax (msAffEnvOfArgs aArgs).1 (msAffEnvOfArgs aArgs).2 sArgs.reverse := by
  have hgo : ∀ {avs : List AffVal} {ss senv : List ExtVal} {d : Nat} {et : NatTrie AffVal},
      List.Forall₂ (AffVal.Refines r k rMax kMax) avs ss → MsAffEnvRefines r k rMax kMax d et senv →
      MsAffEnvRefines r k rMax kMax (msAffEnvOfArgsAux avs d et).1 (msAffEnvOfArgsAux avs d et).2 (ss.reverse ++ senv) := by
    intro avs; induction avs with
    | nil => intro ss _ _ _ hfa he; cases hfa; exact he
    | cons av avs' ih =>
      intro ss senv d et hfa he; cases hfa with | cons hav htl =>
      cases av with
      | any => simpa [msAffEnvOfArgsAux, List.reverse_cons, List.append_assoc] using ih htl (msAffEnvRefines_pushAny1 he _)
      | _ => simpa [msAffEnvOfArgsAux, List.reverse_cons, List.append_assoc] using ih htl (msAffEnvRefines_set he hav)
  have hEmpty : MsAffEnvRefines r k rMax kMax 0 .empty [] :=
    ⟨rfl, fun j _ => by cases j <;> rfl, fun i => by
      have h0 : Nat.blt i 0 = false := Bool.eq_false_iff.mpr fun h => Nat.not_lt_zero i (Nat.blt_eq.mp h)
      simp [msAffEnvGet, h0, extEnvGet, AffVal.Refines, Aff.const, Aff.wf, Aff.maxVal, Aff.eval, Nat.add_eq, Nat.mul_eq]⟩
  simpa [msAffEnvOfArgs] using hgo hArgs hEmpty

private abbrev AffSlots := List (Nat × AffVal)
private def affSlotLookup (off : Nat) : AffSlots → Option AffVal
  | [] => none | (o, av) :: rest => if Nat.beq o off then some av else affSlotLookup off rest
private def affDropOverlap (lo hi : Nat) (asl : AffSlots) : AffSlots :=
  asl.filter fun (o, _) => Nat.ble (Nat.add o 8) lo || Nat.ble hi o
private def affSlotsSub (a b : AffSlots) : Bool :=
  b.all fun (o, av) => match affSlotLookup o a with | some av' => AffVal.sub av' av | none => false
private def MsAffSlotsRefines (r k rMax kMax : Nat) (asl : AffSlots) (sl : List (Nat × MemW × ExtVal)) : Prop :=
  ∀ o av, affSlotLookup o asl = some av → ∃ ev, lookupSlot o .w64 sl = some ev ∧ av.Refines r k rMax kMax ev

private theorem affSlotLookup_dropOverlap {off lo hi : Nat} {asl : AffSlots} {av : AffVal}
    (h : affSlotLookup off (affDropOverlap lo hi asl) = some av) :
    (off + 8 ≤ lo ∨ hi ≤ off) ∧ ∃ av0, affSlotLookup off asl = some av0 ∧ av0 = av := by
  induction asl with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨o, v⟩; simp only [affDropOverlap, List.filter_cons] at h
    by_cases hkB : (Nat.ble (Nat.add o 8) lo || Nat.ble hi o) = true
    · simp only [hkB, ↓reduceIte, affSlotLookup] at h ⊢
      by_cases ho : o = off
      · subst ho; simp only [Nat.beq_refl, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
        simp only [Bool.or_eq_true, Nat.ble_eq, Nat.add_eq] at hkB; exact ⟨hkB, v, rfl, rfl⟩
      · have hne : Nat.beq o off = false := Bool.eq_false_iff.mpr fun h0 => ho (Nat.beq_eq.mp h0)
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h
    · simp only [hkB, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hd', av0, hlk, rfl⟩ := ih h
      have ho : o ≠ off := by
        intro hEq; subst hEq; apply hkB; simp only [Bool.or_eq_true, Nat.ble_eq, Nat.add_eq]; exact hd'
      exact ⟨hd', av0, by simp [affSlotLookup, Bool.eq_false_iff.mpr fun h0 => ho (Nat.beq_eq.mp h0), hlk], rfl⟩

private theorem affSlotLookup_mem : ∀ {l : AffSlots} {o : Nat} {av : AffVal}, affSlotLookup o l = some av → (o, av) ∈ l
  | [], _, _, h => by cases h
  | (o', av') :: rest, o, av, h => by
    simp only [affSlotLookup] at h; split at h
    · rename_i heq; cases h; rw [Nat.beq_eq.mp heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (affSlotLookup_mem h)

private theorem lookupSlot_dropOverlap_of_disj {off stOff stLen : Nat} {w : MemW} {sl : List (Nat × MemW × ExtVal)}
    (hd : off + w.bytes ≤ stOff ∨ stOff + stLen ≤ off) :
    lookupSlot off w (dropOverlapSlots stOff stLen sl) = lookupSlot off w sl := by
  induction sl with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨o, w', ev⟩; simp only [dropOverlapSlots]; split
    · rename_i hdisj; simp only [lookupSlot]; by_cases hEq : Nat.beq o off && (w' == w)
      · simp [hEq]
      · simp [hEq, ih]
    · rename_i hnd; simp only [lookupSlot]
      have hne : (Nat.beq o off && (w' == w)) = false := by
        by_contra h1; simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact hnd ((disjointRange_iff ..).mpr hd)
      simp [hne, ih]

private theorem msAffSlotsRefines_dropOverlap {r k rMax kMax lo hi stOff stLen : Nat} {asl : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hLo : lo ≤ stOff) (hHi : stOff + stLen ≤ hi) (hRef : MsAffSlotsRefines r k rMax kMax asl sl) :
    MsAffSlotsRefines r k rMax kMax (affDropOverlap lo hi asl) (dropOverlapSlots stOff stLen sl) := by
  intro o av hlk
  obtain ⟨hd, av0, hlk0, rfl⟩ := affSlotLookup_dropOverlap hlk
  obtain ⟨ev, hSl, hR⟩ := hRef o av0 hlk0
  exact ⟨ev, by rw [lookupSlot_dropOverlap_of_disj (by simp [MemW.bytes]; omega)]; exact hSl, hR⟩

private theorem msAffSlotsRefines_sub {r k rMax kMax : Nat} {a b : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hSub : affSlotsSub a b = true) (hRef : MsAffSlotsRefines r k rMax kMax a sl) :
    MsAffSlotsRefines r k rMax kMax b sl := by
  intro o av hlk
  have hall := List.all_eq_true.mp hSub (o, av) (affSlotLookup_mem hlk); dsimp only at hall
  cases h1 : affSlotLookup o a with
  | none => rw [h1] at hall; cases hall
  | some av' => rw [h1] at hall; obtain ⟨ev, hEv, hR⟩ := hRef o av' h1; exact ⟨ev, hEv, AffVal.sub_refines hall hR⟩

private theorem msStepOp_pure_isSome (p : CorePureOp) (args : List VarId) (senv : List ExtVal) (ebufs : List ExtBuf) :
    ∃ ev, msStepOp (.pure p args) senv ebufs = some (ev :: senv, ebufs) := by
  have hFb : ∀ p' sargs, ∃ ev, MlKemV5SymEngine.stepExtPureFallback true p' sargs = some ev := fun p' sargs => by
    unfold MlKemV5SymEngine.stepExtPureFallback
    cases MlKemV5SymEngine.extractExtVals sargs with | none => exact ⟨.any, rfl⟩ | some _ => cases p' <;> exact ⟨_, rfl⟩
  have hPure : ∀ sargs, ∃ ev, stepExtPure msExtCfg msSymMap msAllocaMap p sargs = some ev := fun sargs => by
    cases p with
    | symAddr s a => simp only [stepExtPure]; cases msSymMap s a <;> simp
    | allocaAddr s o => simp only [stepExtPure]; cases msAllocaMap s o <;> simp
    | tlsBase => exact ⟨.any, rfl⟩
    | bin bop w =>
      cases w with
      | w64 => simp only [stepExtPure]; cases bop <;> (dsimp only; repeat' (first | exact ⟨_, rfl⟩ | exact hFb _ _ | split))
      | _ => simp only [stepExtPure]; exact hFb _ _
    | cmp cp w =>
      cases w with
      | w64 => simp only [stepExtPure]; cases cp <;> (dsimp only; repeat' (first | exact ⟨_, rfl⟩ | exact hFb _ _ | split))
      | _ => simp only [stepExtPure]; exact hFb _ _
    | _ => simp only [stepExtPure]; exact hFb _ _
  have hOp : ∃ ev, stepExtOp msExtCfg msSymMap msAllocaMap (.pure p args) senv ebufs = some (ev :: senv, ebufs) := by
    obtain ⟨ev, hev⟩ := hPure (args.map (extEnvGet senv)); exact ⟨ev, by simp [stepExtOp, hev]⟩
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · exact hOp
  · simp only [msStepOp]; cases extEnvGet senv a with | any => exact ⟨.any, rfl⟩ | _ => exact hOp
  · simp only [msStepOp]; cases extEnvGet senv a with | any => exact ⟨.any, rfl⟩ | _ => cases extEnvGet senv b with | any => exact ⟨.any, rfl⟩ | _ => exact hOp
  · exact hOp

private theorem Aff.isConst_eval {r k : Nat} {a : Aff} (h : a.isConst = true) : a.eval r k = a.c := by
  simp only [Aff.isConst, Bool.and_eq_true, Nat.beq_eq] at h; unfold Aff.eval; cases a.dkNeg <;> simp [h.1, h.2]

private def affAddPtrU64 (rMax kMax buf : Nat) (pa kb : Aff) : AffVal :=
  if kb.isConst then match pa.addConst64 kMax kb.c with | some pa' => .ptr buf pa' | none => .any
  else if !pa.dkNeg && !kb.dkNeg && Nat.blt (kb.maxVal rMax kMax) 0x8000000000000000 then
    .ptr buf { c := Nat.add pa.c kb.c, dr := Nat.add pa.dr kb.dr, dk := Nat.add pa.dk kb.dk, dkNeg := false }
  else .any

private def affAddU64Neg (rMax kMax : Nat) (xa xb : Aff) : AffVal :=
  match xa.addConst64 kMax xb.c with
  | some xa' => if Nat.blt (xa'.maxVal rMax kMax) 0x10000000000000000 then .u64 xa' else .any
  | none => .any

private def affAndPtrU64 (buf : Nat) (pa kb : Aff) : AffVal :=
  if kb.isConst then
    if Nat.beq kb.c 0xfffffffffffff000 then .ptrPage buf pa
    else if Nat.beq kb.c 0x0000000000000fff then .ptrPageOff buf pa else .any
  else .any

private def affOrU64 (kb : Aff) (x : AffVal) : AffVal :=
  if kb.isConst && Nat.beq kb.c 0 then match x with | .ptr _ _ | .u64 _ | .ptrPage _ _ | .ptrPageOff _ _ => x | _ => .any
  else match x with
    | .ptr 0 pa => if kb.isConst && Nat.blt kb.c 16 && Nat.beq (Nat.land pa.c 15) 0 && Nat.beq (Nat.land pa.dr 15) 0 && Nat.beq (Nat.land pa.dk 15) 0 then .ptr 0 { pa with c := Nat.add pa.c kb.c } else .any
    | _ => .any

private def msAffStepPure (rMax kMax : Nat) (d : Nat) (et : NatTrie AffVal) (p : CorePureOp) (args : List VarId) : AffVal :=
  match p, args with
  | .const .w64 v, [] => .u64 (Aff.const v.toNat)
  | .const w v, [] => .val (.int w v)
  | .const128 v, [] => .val (.v128 v)
  | .constBool b, [] => .val (.bool b)
  | .allocaAddr 0 (.ofNat off), [] => .ptr 0 (Aff.const off)
  | .symAddr s (.ofNat off), [] =>
    match msSymMap s (.ofNat off) with | some (.ptr b o) => .ptr b (Aff.const o) | _ => .any
  | .bin .add .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .ptr buf pa, .u64 kb | .u64 kb, .ptr buf pa => affAddPtrU64 rMax kMax buf pa kb
    | .u64 xa, .u64 xb =>
      if xb.isConst && Nat.ble 0x8000000000000000 xb.c then affAddU64Neg rMax kMax xa xb
      else if xa.isConst && Nat.ble 0x8000000000000000 xa.c then affAddU64Neg rMax kMax xb xa
      else if !xa.dkNeg && !xb.dkNeg then
        let res : Aff := { c := Nat.add xa.c xb.c, dr := Nat.add xa.dr xb.dr, dk := Nat.add xa.dk xb.dk, dkNeg := false }
        if Nat.blt (res.maxVal rMax kMax) 0x10000000000000000 then .u64 res else .any
      else .any
    | .ptrPage b1 a1, .ptrPageOff b2 a2 | .ptrPageOff b2 a2, .ptrPage b1 a1 =>
      if Nat.beq b1 b2 && a1.beq a2 then .ptr b1 a1 else .any
    | _, _ => .any
  | .bin .sub .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .ptr buf pa, .u64 kb =>
      if kb.isConst && Nat.ble kb.c (pa.minVal kMax) then .ptr buf { pa with c := Nat.sub pa.c kb.c } else .any
    | .u64 xa, .u64 xb =>
      if xb.isConst then
        if xa.isConst then .u64 (Aff.const ((BitVec.ofNat 64 xa.c - BitVec.ofNat 64 xb.c).toNat))
        else if Nat.beq xa.dr 0 && !xa.dkNeg && Nat.blt 0 xa.dk && Nat.beq (Nat.add xa.c (Nat.mul xa.dk kMax)) xb.c then .subKLast
        else if Nat.beq xa.dk 0 && !xa.dkNeg && Nat.blt 0 xa.dr && Nat.beq (Nat.add xa.c (Nat.mul xa.dr rMax)) xb.c then .subRLast
        else .any
      else .any
    | _, _ => .any
  | .bin .sub .w32, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .ne32768 .w32, .val (.int .w32 v) => if Nat.beq v.toNat 32768 then .subNe032 else .any
    | _, _ => .any
  | .bin .and .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .ptr buf pa, .u64 kb | .u64 kb, .ptr buf pa => affAndPtrU64 buf pa kb
    | _, _ => .any
  | .bin .or .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .u64 kb, x => affOrU64 kb x
    | x, .u64 kb => affOrU64 kb x
    | _, _ => .any
  | .bin .or .w32, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .val (.int .w32 va), .val (.int .w32 vb) => .val (.int .w32 (va ||| vb))
    | _, _ => .any
  | .bin .shl .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .u64 xa, .u64 kb =>
      if !xa.dkNeg && kb.isConst && Nat.blt kb.c 64 then
        let res : Aff := { c := Nat.shiftLeft xa.c kb.c, dr := Nat.shiftLeft xa.dr kb.c, dk := Nat.shiftLeft xa.dk kb.c, dkNeg := false }
        if Nat.blt (res.maxVal rMax kMax) 0x10000000000000000 then .u64 res else .any
      else .any
    | _, _ => .any
  | .zext .w16 .w64, [a] => match msAffEnvGet d et a with | .ne32768 .w16 => .ne32768 .w64 | _ => .any
  | .zext .w32 .w64, [a] => match msAffEnvGet d et a with | .val (.int .w32 v) => .u64 (Aff.const v.toNat) | _ => .any
  | .trunc .w64 .w32, [a] => match msAffEnvGet d et a with | .ne32768 .w64 => .ne32768 .w32 | _ => .any
  | .cmp .eq .w32, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .subNe032, .val (.int .w32 v) => if Nat.beq v.toNat 0 then .val (.bool false) else .any
    | _, _ => .any
  | .cmp .eq .w64, [a, b] =>
    match msAffEnvGet d et a, msAffEnvGet d et b with
    | .subKLast, .u64 kb => if kb.isConst && Nat.beq kb.c 0 then .boolK false else .any
    | .subRLast, .u64 kb => if kb.isConst && Nat.beq kb.c 0 then .boolR false else .any
    | _, _ => .any
  | .boolNot, [a] =>
    match msAffEnvGet d et a with
    | .val (.bool b) => .val (.bool (!b))
    | .boolK neg => .boolK (!neg)
    | .boolR neg => .boolR (!neg)
    | _ => .any
  | _, _ => .any

private theorem Aff.addConst64_spec {r k kMax c : Nat} {pa pa' : Aff}
    (hk : k ≤ kMax) (hwf : pa.wf kMax = true) (h : pa.addConst64 kMax c = some pa') :
    pa'.wf kMax = true ∧
    (c < 0x8000000000000000 → pa'.eval r k = pa.eval r k + c) ∧
    (0x8000000000000000 ≤ c → 0x10000000000000000 - c ≤ pa.eval r k ∧ pa'.eval r k = pa.eval r k - (0x10000000000000000 - c)) := by
  rcases pa with ⟨c0, dr0, dk0, dkNeg0⟩
  unfold Aff.addConst64 at h; split at h
  · rename_i hlt; cases h; have hlt' := Nat.blt_eq.mp hlt
    refine ⟨?_, fun _ => ?_, fun hge => by omega⟩
    · cases dkNeg0 <;> simp_all only [Aff.wf, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]; omega
    · cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]
      · omega
      · have := Nat.mul_le_mul_left dk0 hk; omega
  · rename_i hnlt; dsimp only at h; split at h; swap; cases h; rename_i hmin; cases h
    have hge : 0x8000000000000000 ≤ c := by have : ¬ c < 0x8000000000000000 := fun h0 => hnlt (Nat.blt_eq.mpr h0); omega
    have hmin' : 0x10000000000000000 - c ≤ (Aff.mk c0 dr0 dk0 dkNeg0).minVal kMax := by simpa only [Nat.sub_eq] using Nat.ble_eq.mp hmin
    have hleEv : 0x10000000000000000 - c ≤ (Aff.mk c0 dr0 dk0 dkNeg0).eval r k := Nat.le_trans hmin' (Aff.minVal_le_eval hk)
    refine ⟨?_, fun hlt => by omega, fun _ => ⟨hleEv, ?_⟩⟩
    · cases dkNeg0 <;> simp_all only [Aff.wf, Aff.minVal, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq]; omega
    · cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Aff.minVal, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq]
      · omega
      · have := Nat.mul_le_mul_left dk0 hk; omega

private theorem affAddPtrU64_sound {r k rMax kMax buf : Nat} {pa kb : Aff}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hwa : pa.wf kMax = true) (hmb : kb.maxVal rMax kMax < 2 ^ 64) :
    affAddPtrU64 rMax kMax buf pa kb = .any ∨
    (affAddPtrU64 rMax kMax buf pa kb).Refines r k rMax kMax (MlKemV5SymEngine.addExtPtrU64 buf (pa.eval r k) (BitVec.ofNat 64 (kb.eval r k))) := by
  unfold affAddPtrU64; split
  · rename_i hkc; rw [Aff.isConst_eval hkc]
    cases hadd : pa.addConst64 kMax kb.c with
    | none => exact Or.inl rfl
    | some pa' =>
      right; have hclt : kb.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← Aff.isConst_eval (r := r) (k := k) hkc]; exact Aff.eval_le_maxVal hr hk) hmb
      obtain ⟨hw', hPos, hNeg⟩ := Aff.addConst64_spec (r := r) hk hwa hadd
      refine ⟨hw', ?_⟩; unfold MlKemV5SymEngine.addExtPtrU64; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]
      by_cases hlt : kb.c < 0x8000000000000000
      · have hnb : Nat.ble 0x8000000000000000 kb.c = false := Bool.eq_false_iff.mpr fun h0 => by have := Nat.ble_eq.mp h0; omega
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, hPos hlt]
      · have hge : 0x8000000000000000 ≤ kb.c := by omega
        obtain ⟨hle, heq⟩ := hNeg hge; simp only [Nat.ble_eq.mpr hge, ↓reduceIte, Nat.ble_eq.mpr hle, heq]
  · split
    · rename_i hcond; right; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hcond
      have hlt63 : kb.eval r k < 0x8000000000000000 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hcond.2
      have hnb : Nat.ble 0x8000000000000000 (BitVec.ofNat 64 (kb.eval r k)).toNat = false := Bool.eq_false_iff.mpr fun h0 => by
        have := Nat.ble_eq.mp h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kb.eval r k < 2 ^ 64)] at this; omega
      refine ⟨by simp [Aff.wf], ?_⟩
      unfold MlKemV5SymEngine.addExtPtrU64; rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : kb.eval r k < 2 ^ 64)]
      unfold Aff.eval; simp only [hcond.1.1, hcond.1.2, Bool.false_eq_true, ↓reduceIte, Nat.add_eq]; congr 1; rw [Nat.add_mul, Nat.add_mul]; omega
    · exact Or.inl rfl

private theorem affAddU64Neg_sound {r k rMax kMax : Nat} {xa xb : Aff}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hwa : xa.wf kMax = true) (hma : xa.maxVal rMax kMax < 2 ^ 64)
    (hmb : xb.maxVal rMax kMax < 2 ^ 64) (hbc : xb.isConst = true) (hge : 0x8000000000000000 ≤ xb.c) :
    affAddU64Neg rMax kMax xa xb = .any ∨
    (affAddU64Neg rMax kMax xa xb).Refines r k rMax kMax (.val (.int .w64 (BitVec.ofNat 64 (xa.eval r k) + BitVec.ofNat 64 (xb.eval r k)))) := by
  unfold affAddU64Neg; cases hadd : xa.addConst64 kMax xb.c with
  | none => exact Or.inl rfl
  | some xa' =>
    dsimp only; split; swap; exact Or.inl rfl; rename_i hlt'; right
    have hbe := Aff.isConst_eval (r := r) (k := k) hbc
    have hclt : xb.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← hbe]; exact Aff.eval_le_maxVal hr hk) hmb
    obtain ⟨hw', _, hNeg⟩ := Aff.addConst64_spec (r := r) hk hwa hadd
    obtain ⟨hle, heq⟩ := hNeg hge
    refine ⟨hw', Nat.blt_eq.mp hlt', ?_⟩
    congr 2; apply BitVec.eq_of_toNat_eq
    have h1 : xa.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hma
    have h2 : xa'.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) (Nat.blt_eq.mp hlt')
    rw [hbe, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hclt, Nat.mod_eq_of_lt h2, heq]; omega

private theorem affAndPtrU64_sound {r k rMax kMax buf : Nat} {pa kb : Aff}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hwa : pa.wf kMax = true) (hmb : kb.maxVal rMax kMax < 2 ^ 64) :
    affAndPtrU64 buf pa kb = .any ∨
    ∃ ev', stepExtPure msExtCfg msSymMap msAllocaMap (.bin .and .w64) [.ptr buf (pa.eval r k), .val (.int .w64 (BitVec.ofNat 64 (kb.eval r k)))] = some ev' ∧
      stepExtPure msExtCfg msSymMap msAllocaMap (.bin .and .w64) [.val (.int .w64 (BitVec.ofNat 64 (kb.eval r k))), .ptr buf (pa.eval r k)] = some ev' ∧
      (affAndPtrU64 buf pa kb).Refines r k rMax kMax ev' := by
  unfold affAndPtrU64; split; swap; exact Or.inl rfl; rename_i hkc
  have hbe := Aff.isConst_eval (r := r) (k := k) hkc
  have hclt : kb.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← hbe]; exact Aff.eval_le_maxVal hr hk) hmb
  rw [hbe]; split
  · rename_i hm; right; have htn : (BitVec.ofNat 64 kb.c).toNat = 0xfffffffffffff000 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]; exact Nat.beq_eq.mp hm
    exact ⟨.ptrPage buf (pa.eval r k), by simp [stepExtPure, htn], by simp [stepExtPure, htn], hwa, rfl⟩
  · split
    · rename_i _ hm; right; have htn : (BitVec.ofNat 64 kb.c).toNat = 0xfff := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]; exact Nat.beq_eq.mp hm
      exact ⟨.ptrPageOff buf (pa.eval r k), by simp [stepExtPure, htn], by simp [stepExtPure, htn], hwa, rfl⟩
    · exact Or.inl rfl

private theorem affOrU64_sound {r k rMax kMax : Nat} {kb : Aff} {x : AffVal} {evX : ExtVal}
    (hk : k ≤ kMax) (hRefX : x.Refines r k rMax kMax evX) :
    affOrU64 kb x = .any ∨
    ∃ ev', evX ≠ .any ∧
      stepExtPure msExtCfg msSymMap msAllocaMap (.bin .or .w64) [.val (.int .w64 (BitVec.ofNat 64 (kb.eval r k))), evX] = some ev' ∧
      stepExtPure msExtCfg msSymMap msAllocaMap (.bin .or .w64) [evX, .val (.int .w64 (BitVec.ofNat 64 (kb.eval r k)))] = some ev' ∧
      (affOrU64 kb x).Refines r k rMax kMax ev' := by
  unfold affOrU64; split
  · rename_i h0; simp only [Bool.and_eq_true, Nat.beq_eq] at h0; rw [Aff.isConst_eval h0.1, h0.2]
    cases x with
    | u64 a0 =>
      rcases hRefX with ⟨hw, hm, rfl⟩
      refine Or.inr ⟨_, by simp, by simp [stepExtPure, MlKemV5SymEngine.extValIsW64], ?_, hw, hm, rfl⟩
      by_cases hz : BitVec.ofNat 64 (a0.eval r k) = 0#64 <;> simp [stepExtPure, MlKemV5SymEngine.extValIsW64, hz]
    | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => rcases hRefX with ⟨hw, rfl⟩; exact Or.inr ⟨_, by simp, by simp [stepExtPure, MlKemV5SymEngine.extValIsW64], by simp [stepExtPure, MlKemV5SymEngine.extValIsW64], hw, rfl⟩
    | _ => exact Or.inl rfl
  · cases x with
    | ptr buf pa => cases buf with
      | succ _ => exact Or.inl rfl
      | zero =>
        simp only; split; swap; exact Or.inl rfl; rename_i hc; right
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc; rcases hRefX with ⟨hwb, rfl⟩
        rw [Aff.isConst_eval hc.1.1.1.1]
        have h16 : pa.eval r k % 16 = 0 := by
          rcases pa with ⟨c0, dr0, dk0, dkNeg0⟩
          have hc0 : c0 % 16 = 0 := by rw [← nat_land15_eq]; exact hc.1.1.2
          have hdr0 : (dr0 * r) % 16 = 0 := by rw [Nat.mul_mod, show dr0 % 16 = 0 by rw [← nat_land15_eq]; exact hc.1.2]; simp
          have hdk0 : (dk0 * k) % 16 = 0 := by rw [Nat.mul_mod, show dk0 % 16 = 0 by rw [← nat_land15_eq]; exact hc.2]; simp
          cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq]
          · omega
          · have hle : dk0 * k ≤ c0 := Nat.le_trans (Nat.mul_le_mul_left dk0 hk) hwb; omega
        have hlt16 : (BitVec.ofNat 64 kb.c).toNat = kb.c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kb.c < 2 ^ 64)]
        have hEv : ({ pa with c := Nat.add pa.c kb.c } : Aff).eval r k = pa.eval r k + kb.c ∧ ({ pa with c := Nat.add pa.c kb.c } : Aff).wf kMax = true := by
          rcases pa with ⟨c0, dr0, dk0, dkNeg0⟩
          cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]
          · exact ⟨by omega, trivial⟩
          · have := Nat.mul_le_mul_left dk0 hk; exact ⟨by omega, by omega⟩
        have hOrL : stepExtPure msExtCfg msSymMap msAllocaMap (.bin .or .w64) [.val (.int .w64 (BitVec.ofNat 64 kb.c)), .ptr 0 (pa.eval r k)] = some (.ptr 0 (pa.eval r k + kb.c)) := by
          by_cases hz : BitVec.ofNat 64 kb.c = 0#64
          · have hkb0 : kb.c = 0 := by rw [← hlt16, hz]; rfl
            simp [stepExtPure, hkb0, MlKemV5SymEngine.extValIsW64]
          · simp only [stepExtPure]; rw [h16, hlt16, Nat.blt_eq.mpr hc.1.1.1.2]; rfl
        have hOrR : stepExtPure msExtCfg msSymMap msAllocaMap (.bin .or .w64) [.ptr 0 (pa.eval r k), .val (.int .w64 (BitVec.ofNat 64 kb.c))] = some (.ptr 0 (pa.eval r k + kb.c)) := by
          by_cases hz : BitVec.ofNat 64 kb.c = 0#64
          · have hkb0 : kb.c = 0 := by rw [← hlt16, hz]; rfl
            simp [stepExtPure, hkb0, MlKemV5SymEngine.extValIsW64]
          · simp only [stepExtPure]; rw [h16, hlt16, Nat.blt_eq.mpr hc.1.1.1.2]; rfl
        exact ⟨.ptr 0 (pa.eval r k + kb.c), by simp, hOrL, hOrR, hEv.2, by rw [hEv.1]⟩
    | _ => exact Or.inl rfl

private theorem msAffStepPure_sound {r k rMax kMax d : Nat} {et : NatTrie AffVal} {senv : List ExtVal} {ebufs : List ExtBuf}
    {p : CorePureOp} {args : List VarId} (hr : r ≤ rMax) (hk : k ≤ kMax) (hEnv : MsAffEnvRefines r k rMax kMax d et senv) :
    ∃ ev, msStepOp (.pure p args) senv ebufs = some (ev :: senv, ebufs) ∧ (msAffStepPure rMax kMax d et p args).Refines r k rMax kMax ev := by
  have hAny : ∀ {av : AffVal}, av = .any → ∃ ev, msStepOp (.pure p args) senv ebufs = some (ev :: senv, ebufs) ∧ av.Refines r k rMax kMax ev := fun h => by
    subst h; obtain ⟨ev, hev⟩ := msStepOp_pure_isSome p args senv ebufs; exact ⟨ev, hev, trivial⟩
  have hG := hEnv.2.2
  have hStep2 : ∀ {a b : VarId} {va vb : ExtVal}, extEnvGet senv a = va → extEnvGet senv b = vb → va ≠ .any → vb ≠ .any →
      ∀ {ev}, stepExtPure msExtCfg msSymMap msAllocaMap p [va, vb] = some ev →
      msStepOp (.pure p [a, b]) senv ebufs = some (ev :: senv, ebufs) := fun {a b va vb} ha hb hna hnb {_} hp => by
    cases va with | any => exact absurd rfl hna | _ => cases vb with | any => exact absurd rfl hnb | _ => simp [msStepOp, stepExtOp, ha, hb, hp]
  have hStep1 : ∀ {a : VarId} {va : ExtVal}, extEnvGet senv a = va → va ≠ .any →
      ∀ {ev}, stepExtPure msExtCfg msSymMap msAllocaMap p [va] = some ev →
      msStepOp (.pure p [a]) senv ebufs = some (ev :: senv, ebufs) := fun {a va} ha hna {_} hp => by
    cases va with | any => exact absurd rfl hna | _ => simp [msStepOp, stepExtOp, ha, hp]
  unfold msAffStepPure; split
  · rename_i v; exact ⟨.val (.int .w64 v), by simp [msStepOp, stepExtOp, stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp],
      by simp [AffVal.Refines, Aff.const, Aff.wf, Aff.maxVal, Aff.eval, Nat.add_eq, Nat.mul_eq]; exact v.isLt⟩
  · rename_i w v _; exact ⟨.val (.int w v), by simp [msStepOp, stepExtOp, stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp], rfl⟩
  · rename_i v; exact ⟨.val (.v128 v), by simp [msStepOp, stepExtOp, stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp], rfl⟩
  · rename_i b; exact ⟨.val (.bool b), by simp [msStepOp, stepExtOp, stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp], rfl⟩
  · rename_i off; exact ⟨.ptr 0 off, by simp only [msStepOp, stepExtOp, stepExtPure, msAllocaMap, Option.map_some], by simp [AffVal.Refines, Aff.const, Aff.wf, Aff.eval]⟩
  · rename_i s off; cases hm : msSymMap s (.ofNat off) with
    | none => exact hAny rfl
    | some ev => cases ev with
      | ptr b o => exact ⟨.ptr b o, by simp only [msStepOp, stepExtOp, stepExtPure, hm, Option.map_some], by simp [AffVal.Refines, Aff.const, Aff.wf, Aff.eval]⟩
      | _ => exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i buf pa kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨hwa, hea⟩; rcases hgb with ⟨_, hmbx, heb⟩
      rcases affAddPtrU64_sound (buf := buf) hr hk hwa hmbx with h | hR
      · exact hAny h
      · exact ⟨_, hStep2 hea heb (by simp) (by simp) (by simp [stepExtPure]), hR⟩
    · rename_i kb buf pa hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨_, hmbx, hea⟩; rcases hgb with ⟨hwa, heb⟩
      rcases affAddPtrU64_sound (buf := buf) hr hk hwa hmbx with h | hR
      · exact hAny h
      · exact ⟨_, hStep2 hea heb (by simp) (by simp) (by simp [stepExtPure]), hR⟩
    · rename_i xa xb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨hwa, hma64, hea⟩; rcases hgb with ⟨hwb, hmb64, heb⟩
      have hAddVal : ∀ (x y : BitVec 64), stepExtPure msExtCfg msSymMap msAllocaMap (.bin .add .w64) [.val (.int .w64 x), .val (.int .w64 y)] = some (.val (.int .w64 (x + y))) := fun _ _ => by
        simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalBinOp]
      split
      · rename_i hc1; simp only [Bool.and_eq_true, Nat.ble_eq] at hc1
        rcases affAddU64Neg_sound hr hk hwa hma64 hmb64 hc1.1 hc1.2 with h | hR
        · exact hAny h
        · exact ⟨_, hStep2 hea heb (by simp) (by simp) (hAddVal _ _), hR⟩
      · split
        · rename_i hc1; simp only [Bool.and_eq_true, Nat.ble_eq] at hc1
          rcases affAddU64Neg_sound hr hk hwb hmb64 hma64 hc1.1 hc1.2 with h | hR
          · exact hAny h
          · rw [BitVec.add_comm] at hR; exact ⟨_, hStep2 hea heb (by simp) (by simp) (hAddVal _ _), hR⟩
        · split
          · rename_i hnn; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn; dsimp only
            split; swap; exact hAny rfl; rename_i hlt'
            refine ⟨_, hStep2 hea heb (by simp) (by simp) (hAddVal _ _), by simp [Aff.wf], Nat.blt_eq.mp hlt', ?_⟩
            congr 2; apply BitVec.eq_of_toNat_eq
            have h1 : xa.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hma64
            have h2 : xb.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hmb64
            have h3 : (Aff.mk (Nat.add xa.c xb.c) (Nat.add xa.dr xb.dr) (Nat.add xa.dk xb.dk) false).eval r k = xa.eval r k + xb.eval r k := by
              unfold Aff.eval; simp only [hnn.1, hnn.2, Bool.false_eq_true, ↓reduceIte, Nat.add_eq]; rw [Nat.add_mul, Nat.add_mul]; omega
            have h4 : xa.eval r k + xb.eval r k < 2 ^ 64 := by rw [← h3]; exact Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) (Nat.blt_eq.mp hlt')
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h3, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h4]
          · exact hAny rfl
    · rename_i b1 a1 b2 a2 hma hmb; rw [hma] at hga; rw [hmb] at hgb; split; swap; exact hAny rfl
      rename_i hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, ha⟩; have hae := Aff.beq_sound ha; subst hae
      exact ⟨_, hStep2 hga.2 hgb.2 (by simp) (by simp) (by simp [stepExtPure, Nat.beq_refl]), hga.1, rfl⟩
    · rename_i b2 a2 b1 a1 hma hmb; rw [hma] at hga; rw [hmb] at hgb; split; swap; exact hAny rfl
      rename_i hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, ha⟩; have hae := Aff.beq_sound ha; subst hae
      exact ⟨_, hStep2 hga.2 hgb.2 (by simp) (by simp) (by simp [stepExtPure, Nat.beq_refl]), hgb.1, rfl⟩
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i buf pa kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨hwa, hea⟩; rcases hgb with ⟨_, hmb64, heb⟩
      split; swap; exact hAny rfl; rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      have hke := Aff.isConst_eval (r := r) (k := k) hc.1; rw [hke] at heb
      have hclt : kb.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← hke]; exact Aff.eval_le_maxVal hr hk) hmb64
      have hleEv : kb.c ≤ pa.eval r k := Nat.le_trans hc.2 (Aff.minVal_le_eval hk)
      have hSubEq : stepExtPure msExtCfg msSymMap msAllocaMap (.bin .sub .w64) [.ptr buf (pa.eval r k), .val (.int .w64 (BitVec.ofNat 64 kb.c))] = some (.ptr buf (pa.eval r k - kb.c)) := by
        simp [stepExtPure, Nat.mod_eq_of_lt hclt, Nat.ble_eq.mpr hleEv]
      have hEvEq : ({ pa with c := Nat.sub pa.c kb.c } : Aff).eval r k = pa.eval r k - kb.c ∧ ({ pa with c := Nat.sub pa.c kb.c } : Aff).wf kMax = true := by
        have hmin' := hc.2; rcases pa with ⟨c0, dr0, dk0, dkNeg0⟩
        cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Aff.minVal, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq]
        · exact ⟨by omega, trivial⟩
        · have := Nat.mul_le_mul_left dk0 hk; exact ⟨by omega, by omega⟩
      exact ⟨_, hStep2 hea heb (by simp) (by simp) hSubEq, hEvEq.2, by rw [hEvEq.1]⟩
    · rename_i xa xb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨_, hma64, hea⟩; rcases hgb with ⟨_, hmb64, heb⟩
      have hSubVal : ∀ (x y : BitVec 64), stepExtPure msExtCfg msSymMap msAllocaMap (.bin .sub .w64) [.val (.int .w64 x), .val (.int .w64 y)] = some (.val (.int .w64 (x - y))) := fun _ _ => by
        simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalBinOp]
      split; swap; exact hAny rfl; rename_i hbc; have hbe := Aff.isConst_eval (r := r) (k := k) hbc; rw [hbe] at heb
      have hclt : xb.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← hbe]; exact Aff.eval_le_maxVal hr hk) hmb64
      split
      · rename_i hac; rw [Aff.isConst_eval hac] at hea
        refine ⟨_, hStep2 hea heb (by simp) (by simp) (hSubVal _ _), by simp [Aff.const, Aff.wf], ?_, by unfold Aff.const Aff.eval; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
        simp only [Aff.const, Aff.maxVal, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq, Nat.zero_mul, Nat.add_zero]
        exact (BitVec.ofNat 64 xa.c - BitVec.ofNat 64 xb.c).isLt
      · split
        · rename_i hK; simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hK
          rcases hK with ⟨⟨⟨hdr, hneg⟩, hdkPos⟩, hLim⟩
          refine ⟨_, hStep2 hea heb (by simp) (by simp) (hSubVal _ _), _, rfl, ?_⟩
          have haEv : xa.eval r k = xa.c + xa.dk * k := by unfold Aff.eval; simp [hneg, hdr]
          have halt : xa.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hma64
          constructor
          · intro h0; have htn := congrArg BitVec.toNat h0
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hclt] at htn
            simp only [BitVec.toNat_ofNat, Nat.zero_mod] at htn
            have : xa.eval r k = xb.c := by omega
            rw [haEv, ← hLim] at this; exact Nat.eq_of_mul_eq_mul_left hdkPos (by omega)
          · intro hkk; subst hkk; rw [haEv, hLim]; exact BitVec.sub_self _
        · split
          · rename_i hR; simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hR
            rcases hR with ⟨⟨⟨hdk, hneg⟩, hdrPos⟩, hLim⟩
            refine ⟨_, hStep2 hea heb (by simp) (by simp) (hSubVal _ _), _, rfl, ?_⟩
            have haEv : xa.eval r k = xa.c + xa.dr * r := by unfold Aff.eval; simp [hneg, hdk]
            have halt : xa.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hma64
            constructor
            · intro h0; have htn := congrArg BitVec.toNat h0
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hclt] at htn
              simp only [BitVec.toNat_ofNat, Nat.zero_mod] at htn
              have : xa.eval r k = xb.c := by omega
              rw [haEv, ← hLim] at this; exact Nat.eq_of_mul_eq_mul_left hdrPos (by omega)
            · intro hrr; subst hrr; rw [haEv, hLim]; exact BitVec.sub_self _
          · exact hAny rfl
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i v hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨va, hea, _, hne⟩
      split; swap; exact hAny rfl; rename_i hv32; have hvEq : v = 32768#32 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hv32)
      refine ⟨_, hStep2 hea hgb (by simp) (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalBinOp]), va - v, rfl, ?_⟩
      intro h0; have htn := congrArg BitVec.toNat h0; rw [BitVec.toNat_sub, hvEq] at htn; have hlt : va.toNat < 2 ^ 32 := va.isLt; exact hne (by simp [W.bits] at htn; omega)
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i buf pa kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨hwa, hea⟩; rcases hgb with ⟨_, hmb64, heb⟩
      rcases affAndPtrU64_sound (buf := buf) hr hk hwa hmb64 with h | ⟨ev', hs, _, hR⟩
      · exact hAny h
      · exact ⟨ev', hStep2 hea heb (by simp) (by simp) hs, hR⟩
    · rename_i kb buf pa hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨_, hma64, hea⟩; rcases hgb with ⟨hwb, heb⟩
      rcases affAndPtrU64_sound (buf := buf) hr hk hwb hma64 with h | ⟨ev', _, hs, hR⟩
      · exact hAny h
      · exact ⟨ev', hStep2 hea heb (by simp) (by simp) hs, hR⟩
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b
    cases hma : msAffEnvGet d et a with
    | u64 kb =>
      rw [hma] at hga; rcases hga with ⟨_, _, hea⟩
      rcases affOrU64_sound hk hgb with h | ⟨ev', hnx, hs, _, hR⟩
      · exact hAny h
      · exact ⟨ev', hStep2 hea rfl (by simp) hnx hs, hR⟩
    | _ =>
      cases hmb : msAffEnvGet d et b with
      | u64 kb =>
        rw [hma] at hga; rw [hmb] at hgb; rcases hgb with ⟨_, _, heb⟩
        rcases affOrU64_sound hk hga with h | ⟨ev', hnx, _, hs, hR⟩
        · exact hAny h
        · exact ⟨ev', hStep2 rfl heb hnx (by simp) hs, hR⟩
      | _ => exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i va vb hma hmb; rw [hma] at hga; rw [hmb] at hgb
      exact ⟨_, hStep2 hga hgb (by simp) (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalBinOp]), rfl⟩
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i xa kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨_, hma64, hea⟩; rcases hgb with ⟨_, _, heb⟩
      split; swap; exact hAny rfl; rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
      dsimp only; split; swap; exact hAny rfl; rename_i hlt'
      rw [Aff.isConst_eval hc.1.2] at heb
      have hk64 : kb.c < 2 ^ 64 := by omega
      have hShEq : stepExtPure msExtCfg msSymMap msAllocaMap (.bin .shl .w64) [.val (.int .w64 (BitVec.ofNat 64 (xa.eval r k))), .val (.int .w64 (BitVec.ofNat 64 kb.c))] =
          some (.val (.int .w64 (BitVec.ofNat 64 (xa.eval r k) <<< (BitVec.ofNat 64 kb.c).toNat))) := by
        simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalBinOp, W.bits, Nat.mod_eq_of_lt (by omega : kb.c < 64), Nat.mod_eq_of_lt (by omega : kb.c < 18446744073709551616)]
      refine ⟨_, hStep2 hea heb (by simp) (by simp) hShEq, by simp [Aff.wf], Nat.blt_eq.mp hlt', ?_⟩
      congr 2; apply BitVec.eq_of_toNat_eq
      have h1 : xa.eval r k < 2 ^ 64 := Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) hma64
      have hEv : (Aff.mk (Nat.shiftLeft xa.c kb.c) (Nat.shiftLeft xa.dr kb.c) (Nat.shiftLeft xa.dk kb.c) false).eval r k = xa.eval r k * 2 ^ kb.c := by
        unfold Aff.eval; simp only [hc.1.1, Bool.false_eq_true, ↓reduceIte, show ∀ x y, Nat.shiftLeft x y = x * 2 ^ y from fun x y => Nat.shiftLeft_eq x y]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm xa.dr, Nat.mul_right_comm xa.dk]
      have h2 : xa.eval r k * 2 ^ kb.c < 2 ^ 64 := by rw [← hEv]; exact Nat.lt_of_le_of_lt (Aff.eval_le_maxVal hr hk) (Nat.blt_eq.mp hlt')
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk64, hEv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2]
    · exact hAny rfl
  · rename_i a; have hga := hG a; split
    · rename_i hma; rw [hma] at hga; rcases hga with ⟨v, hea, hv16, hne⟩
      refine ⟨.val (.int .w64 (v.zeroExtend 64)), hStep1 hea (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]), v.zeroExtend 64, rfl, ?_, ?_⟩
      · simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)] using hv16
      · simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)] using hne
    · exact hAny rfl
  · rename_i a; have hga := hG a; split
    · rename_i v hma; rw [hma] at hga
      have hvlt : v.toNat < 2 ^ 32 := v.isLt
      refine ⟨.val (.int .w64 (v.zeroExtend 64)), hStep1 hga (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]), by simp [Aff.const, Aff.wf], by simp [Aff.const, Aff.maxVal, Nat.add_eq, Nat.mul_eq]; omega, ?_⟩
      congr 2; apply BitVec.eq_of_toNat_eq; simp [Aff.const, Aff.eval, BitVec.toNat_setWidth]
    · exact hAny rfl
  · rename_i a; have hga := hG a; split
    · rename_i hma; rw [hma] at hga; rcases hga with ⟨v, hea, hv16, hne⟩
      refine ⟨.val (.int .w32 (v.truncate 32)), hStep1 hea (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]), v.truncate 32, rfl, ?_, ?_⟩
      · simpa [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] using hv16
      · simpa [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] using hne
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i v hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨va, hea, hne⟩
      split; swap; exact hAny rfl; rename_i hv0; have hvEq : v = 0#32 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hv0)
      refine ⟨.val (.bool (va == v)), hStep2 hea hgb (by simp) (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalCmpPred]), ?_⟩
      simp [AffVal.Refines, hvEq, beq_eq_false_iff_ne.mpr hne]
    · exact hAny rfl
  · rename_i a b; have hga := hG a; have hgb := hG b; split
    · rename_i kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨va, hea, hiff⟩; rcases hgb with ⟨_, _, heb⟩
      split; swap; exact hAny rfl; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      rw [Aff.isConst_eval hc.1, hc.2] at heb
      refine ⟨.val (.bool (va == 0#64)), hStep2 hea heb (by simp) (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalCmpPred]), ?_⟩
      simp only [AffVal.Refines, Bool.false_eq_true, ↓reduceIte]; congr 2; apply Bool.eq_iff_iff.mpr; simp [hiff]
    · rename_i kb hma hmb; rw [hma] at hga; rw [hmb] at hgb; rcases hga with ⟨va, hea, hiff⟩; rcases hgb with ⟨_, _, heb⟩
      split; swap; exact hAny rfl; rename_i hc; simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      rw [Aff.isConst_eval hc.1, hc.2] at heb
      refine ⟨.val (.bool (va == 0#64)), hStep2 hea heb (by simp) (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asInt, ProofLib.V4.evalCmpPred]), ?_⟩
      simp only [AffVal.Refines, Bool.false_eq_true, ↓reduceIte]; congr 2; apply Bool.eq_iff_iff.mpr; simp [hiff]
    · exact hAny rfl
  · rename_i a; have hga := hG a; split
    · rename_i bv hma; rw [hma] at hga
      exact ⟨.val (.bool (!bv)), hStep1 hga (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asBool]), rfl⟩
    · rename_i neg hma; rw [hma] at hga
      refine ⟨.val (.bool (!(if neg then decide (k ≠ kMax) else decide (k = kMax)))), hStep1 hga (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asBool]), ?_⟩
      cases neg <;> simp [AffVal.Refines]
    · rename_i neg hma; rw [hma] at hga
      refine ⟨.val (.bool (!(if neg then decide (r ≠ rMax) else decide (r = rMax)))), hStep1 hga (by simp) (by simp [stepExtPure, MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extractExtVals, evalCorePureOp, ProofLib.V4.argAt, Val.asBool]), ?_⟩
      cases neg <;> simp [AffVal.Refines]
    · exact hAny rfl
  · exact hAny rfl

private def initMSRoLens : List Nat := initMSBufs.tail.map ExtBuf.len
private def initMSRoLensTree : ProofLib.Arm64.V4.IdxTree Nat := idxTreeOfList initMSRoLens
private def initMSBufLen (b : Nat) : Option Nat := match b with | 0 => some 25792 | j + 1 => initMSRoLensTree.get? j

private theorem initMSBufLen_eq (b : Nat) (sl : List (Nat × MemW × ExtVal)) :
    initMSBufLen b = ((msEb0 sl :: initMSBufs.tail)[b]?).map ExtBuf.len := by
  cases b with
  | zero => rfl
  | succ j => simp [initMSBufLen, initMSRoLensTree, get?_idxTreeOfList, initMSRoLens, List.getElem?_map]

private def msAffStepKeccak (asl : AffSlots) (oDesc o0 o1 outLen msgLim : Nat) : Option AffSlots :=
  match affSlotLookup oDesc asl, affSlotLookup (Nat.add oDesc 8) asl,
        affSlotLookup (Nat.add oDesc 16) asl, affSlotLookup (Nat.add oDesc 24) asl with
  | some (.ptr bp ap), some (.u64 al0), some (.ptr bp' ap'), some (.u64 al1) =>
    if Nat.beq bp bp' && ap.isConst && ap'.isConst && Nat.beq ap.c ap'.c && al0.isConst && al1.isConst && Nat.beq al0.c al1.c then
      match initMSBufLen bp with
      | none => none
      | some bpLen =>
        let msgLen := al0.c
        if Nat.blt msgLen msgLim && Nat.ble (Nat.add oDesc 32) 25792 && Nat.ble (Nat.add ap.c msgLen) bpLen &&
           Nat.ble (Nat.add o0 outLen) 25792 && Nat.ble (Nat.add o1 outLen) 25792 &&
           disjointRange oDesc 32 o0 outLen && disjointRange oDesc 32 o1 outLen && disjointRange o0 outLen o1 outLen &&
           (bp != 0 || (disjointRange oDesc 32 ap.c msgLen && disjointRange ap.c msgLen o0 outLen && disjointRange ap.c msgLen o1 outLen)) then
          some (affDropOverlap o1 (Nat.add o1 outLen) (affDropOverlap o0 (Nat.add o0 outLen) asl))
        else none
    else none
  | _, _, _, _ => none

private def msAffStepCall (rMax kMax : Nat) (sym : SymId) (cc : CallConvId) (aargs : List AffVal) (asl : AffSlots) : Option (Option AffVal × AffSlots) :=
  match sym, cc, aargs with
  | 0, 1, [.ptr 0 ad, .ptr bs asrc, .u64 an] =>
    if an.isConst then
      match initMSBufLen bs with
      | none => none
      | some sLen =>
        let n := an.c
        let dlo := ad.minVal kMax; let dhi := Nat.add (ad.maxVal rMax kMax) n
        let slo := asrc.minVal kMax; let shi := Nat.add (asrc.maxVal rMax kMax) n
        if Nat.ble dhi 25792 && Nat.ble shi sLen && (bs != 0 || (Nat.ble dhi slo || Nat.ble shi dlo)) then
          some (some (.ptr 0 ad), affDropOverlap dlo dhi asl) else none
    else none
  | 1, 1, [.ptr 0 ad, .u64 _, .u64 an] =>
    if an.isConst then
      let n := an.c; let dlo := ad.minVal kMax; let dhi := Nat.add (ad.maxVal rMax kMax) n
      if Nat.ble dhi 25792 then some (some (.ptr 0 ad), affDropOverlap dlo dhi asl) else none
    else none
  | 10, 2, [.ptr bs asrc, .u64 an, .ptr 0 ad] =>
    if an.isConst then
      match initMSBufLen bs with
      | none => none
      | some sLen =>
        let dlo := ad.minVal kMax; let dhi := Nat.add (ad.maxVal rMax kMax) 32
        let slo := asrc.minVal kMax; let shi := Nat.add (asrc.maxVal rMax kMax) 8
        if Nat.ble 8 an.c && Nat.ble shi sLen && Nat.ble dhi 25792 && (bs != 0 || (Nat.ble dhi slo || Nat.ble shi dlo)) then
          some (none, affDropOverlap dlo dhi asl) else none
    else none
  | 18, 1, [.ptr 0 ad, .ptr 0 a0, .ptr 0 a1] =>
    if ad.isConst && a0.isConst && a1.isConst then (msAffStepKeccak asl ad.c a0.c a1.c 64 72).map (some .any, ·) else none
  | 19, 3, [.ptr 0 ad, .ptr 0 a0, .u64 al0, .ptr 0 a1, .u64 al1] =>
    if ad.isConst && a0.isConst && a1.isConst && al0.isConst && al1.isConst && Nat.beq al0.c al1.c && (Nat.beq al0.c 32 || Nat.beq al0.c 128) then
      (msAffStepKeccak asl ad.c a0.c a1.c al0.c (2 ^ 32)).map (some .any, ·) else none
  | _, _, _ => none

private theorem msAffStepKeccak_sound {r k rMax kMax oDesc o0 o1 outLen msgLim : Nat} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hSl : MsSlOk sl) (hRef : MsAffSlotsRefines r k rMax kMax asl sl)
    (h : msAffStepKeccak asl oDesc o0 o1 outLen msgLim = some asl') :
    ∃ sl', msStepKeccak (msEb0 sl :: initMSBufs.tail) oDesc o0 o1 outLen msgLim = some (msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ MsAffSlotsRefines r k rMax kMax asl' sl' := by
  unfold msAffStepKeccak at h
  split at h; swap; cases h
  rename_i bp ap al0 bp' ap' al1 hl0 hl1 hl2 hl3
  split at h; swap; cases h; rename_i hEq
  simp only [Bool.and_eq_true, Nat.beq_eq] at hEq
  rcases hEq with ⟨⟨⟨⟨⟨⟨rfl, hapC⟩, hap'C⟩, hapEq⟩, hal0C⟩, hal1C⟩, halEq⟩
  rw [initMSBufLen_eq bp sl] at h
  cases hbp : (msEb0 sl :: initMSBufs.tail)[bp]? with | none => rw [hbp] at h; cases h | some ebp =>
  rw [hbp] at h; simp only [Option.map_some] at h
  split at h; swap; cases h; rename_i hCond; cases h
  obtain ⟨ev0, hsl0, hr0⟩ := hRef _ _ hl0; obtain ⟨ev1, hsl1, hr1⟩ := hRef _ _ hl1
  obtain ⟨ev2, hsl2, hr2⟩ := hRef _ _ hl2; obtain ⟨ev3, hsl3, hr3⟩ := hRef _ _ hl3
  rw [hr0.2, Aff.isConst_eval hapC] at hsl0
  rw [hr1.2.2, Aff.isConst_eval hal0C] at hsl1
  rw [hr2.2, Aff.isConst_eval hap'C, ← hapEq] at hsl2
  rw [hr3.2.2, Aff.isConst_eval hal1C, ← halEq] at hsl3
  simp only [Nat.add_eq] at hsl1 hsl2 hsl3 hCond
  have hl0Lt : al0.c < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [← Aff.isConst_eval (r := r) (k := k) hal0C]; exact Aff.eval_le_maxVal hr hk) hr1.2.1
  have hl0Tn : (BitVec.ofNat 64 al0.c).toNat = al0.c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0Lt]
  refine ⟨dropOverlapSlots o1 outLen (dropOverlapSlots o0 outLen sl), ?_, fun s hs => hSl s (dropOverlapSlots_mem (dropOverlapSlots_mem hs)),
    msAffSlotsRefines_dropOverlap le_rfl (by simp only [Nat.add_eq]; exact le_rfl) (msAffSlotsRefines_dropOverlap le_rfl (by simp only [Nat.add_eq]; exact le_rfl) hRef)⟩
  simp only [Bool.and_eq_true] at hCond
  unfold msStepKeccak
  simp only [List.getElem?_cons_zero, hsl0, hsl1, hsl2, hsl3, hbp, hl0Tn, beq_self_eq_true, show msIsWritable (msEb0 sl) = true from rfl,
    hCond.1.1.1.1.1.1.1.1, hCond.1.1.1.1.1.1.1.2, hCond.1.1.1.1.1.1.2, hCond.1.1.1.1.1.2, hCond.1.1.1.1.2, hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2, Bool.and_self, ↓reduceIte]; rfl

private theorem msAffStepCall_sound {r k rMax kMax : Nat} {sym : SymId} {cc : CallConvId}
    {aargs : List AffVal} {sargs senv : List ExtVal} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)} {ret? : Option AffVal}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hSl : MsSlOk sl) (hArgs : List.Forall₂ (AffVal.Refines r k rMax kMax) aargs sargs)
    (hRef : MsAffSlotsRefines r k rMax kMax asl sl) (h : msAffStepCall rMax kMax sym cc aargs asl = some (ret?, asl')) :
    ∃ rets sl', msStepCall sym cc sargs senv (msEb0 sl :: initMSBufs.tail) = some (rets ++ senv, msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ MsAffSlotsRefines r k rMax kMax asl' sl' ∧
      match ret? with | none => rets = [] | some av => ∃ ev, rets = [ev] ∧ av.Refines r k rMax kMax ev := by
  unfold msAffStepCall at h; split at h
  · rename_i ad bs asrc an; rcases hArgs with _ | ⟨hd, _ | ⟨hs, _ | ⟨hn, _ | _⟩⟩⟩
    split at h; swap; cases h; rename_i hnc; rw [initMSBufLen_eq bs sl] at h
    cases hbs : (msEb0 sl :: initMSBufs.tail)[bs]? with | none => rw [hbs] at h; cases h | some ebs =>
    rw [hbs] at h; simp only [Option.map_some] at h; split at h; swap; cases h; rename_i hCond; cases h
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne, Nat.add_eq] at hCond
    have hnTn : (BitVec.ofNat 64 (an.eval r k)).toNat = an.c := by
      rw [Aff.isConst_eval hnc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [← Aff.isConst_eval (r := r) (k := k) hnc]; exact Aff.eval_le_maxVal hr hk) hn.2.1)]
    have hdLo := Aff.minVal_le_eval (r := r) (a := ad) hk; have hdHi := Aff.eval_le_maxVal (a := ad) hr hk
    have hsLo := Aff.minVal_le_eval (r := r) (a := asrc) hk; have hsHi := Aff.eval_le_maxVal (a := asrc) hr hk
    have hDisj : (0 != bs || disjointRange (ad.eval r k) an.c (asrc.eval r k) an.c) = true := by
      rcases hCond.2 with hne | hle
      · simp [bne_iff_ne, Ne.symm hne]
      · simp only [Bool.or_eq_true, disjointRange_iff]; right; rcases hle with h1 | h2 <;> [left; right] <;> omega
    refine ⟨[.ptr 0 (ad.eval r k)], dropOverlapSlots (ad.eval r k) an.c sl, ?_, fun s hm => hSl s (dropOverlapSlots_mem hm),
      msAffSlotsRefines_dropOverlap hdLo (by simp only [Nat.add_eq]; omega) hRef, .ptr 0 (ad.eval r k), rfl, hd.1, rfl⟩
    rw [hd.2, hs.2, hn.2.2]; simp only [msStepCall, List.getElem?_cons_zero, hbs, hnTn, show msIsWritable (msEb0 sl) = true from rfl,
      Nat.ble_eq.mpr (by omega : ad.eval r k + an.c ≤ 25792), Nat.ble_eq.mpr (by omega : asrc.eval r k + an.c ≤ ebs.len), hDisj, Bool.and_self, ↓reduceIte, List.singleton_append]; rfl
  · rename_i ad ach an; rcases hArgs with _ | ⟨hd, _ | ⟨hch, _ | ⟨hn, _ | _⟩⟩⟩
    split at h; swap; cases h; rename_i hnc; dsimp only at h; split at h; swap; cases h; rename_i hBnd; cases h
    have hnTn : (BitVec.ofNat 64 (an.eval r k)).toNat = an.c := by
      rw [Aff.isConst_eval hnc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [← Aff.isConst_eval (r := r) (k := k) hnc]; exact Aff.eval_le_maxVal hr hk) hn.2.1)]
    have hdLo := Aff.minVal_le_eval (r := r) (a := ad) hk; have hdHi := Aff.eval_le_maxVal (a := ad) hr hk
    have hBnd' : ad.maxVal rMax kMax + an.c ≤ 25792 := by simpa only [Nat.add_eq] using Nat.ble_eq.mp hBnd
    refine ⟨[.ptr 0 (ad.eval r k)], dropOverlapSlots (ad.eval r k) an.c sl, ?_, fun s hm => hSl s (dropOverlapSlots_mem hm),
      msAffSlotsRefines_dropOverlap hdLo (by simp only [Nat.add_eq]; omega) hRef, .ptr 0 (ad.eval r k), rfl, hd.1, rfl⟩
    rw [hd.2, hch.2.2, hn.2.2]; simp only [msStepCall, List.getElem?_cons_zero, hnTn, show msIsWritable (msEb0 sl) = true from rfl,
      Nat.ble_eq.mpr (by omega : ad.eval r k + an.c ≤ 25792), Bool.and_self, ↓reduceIte, List.singleton_append]; rfl
  · rename_i bs asrc an ad; rcases hArgs with _ | ⟨hs, _ | ⟨hn, _ | ⟨hd, _ | _⟩⟩⟩
    split at h; swap; cases h; rename_i hnc; rw [initMSBufLen_eq bs sl] at h
    cases hbs : (msEb0 sl :: initMSBufs.tail)[bs]? with | none => rw [hbs] at h; cases h | some ebs =>
    rw [hbs] at h; simp only [Option.map_some] at h; split at h; swap; cases h; rename_i hCond; cases h
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne, Nat.add_eq] at hCond
    have hnTn : (BitVec.ofNat 64 (an.eval r k)).toNat = an.c := by
      rw [Aff.isConst_eval hnc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by rw [← Aff.isConst_eval (r := r) (k := k) hnc]; exact Aff.eval_le_maxVal hr hk) hn.2.1)]
    have hdLo := Aff.minVal_le_eval (r := r) (a := ad) hk; have hdHi := Aff.eval_le_maxVal (a := ad) hr hk
    have hsLo := Aff.minVal_le_eval (r := r) (a := asrc) hk; have hsHi := Aff.eval_le_maxVal (a := asrc) hr hk
    have hDisj : (0 != bs || disjointRange (ad.eval r k) 32 (asrc.eval r k) 8) = true := by
      rcases hCond.2 with hne | hle
      · simp [bne_iff_ne, Ne.symm hne]
      · simp only [Bool.or_eq_true, disjointRange_iff]; right; rcases hle with h1 | h2 <;> [left; right] <;> omega
    refine ⟨[], dropOverlapSlots (ad.eval r k) 32 sl, ?_, fun s hm => hSl s (dropOverlapSlots_mem hm),
      msAffSlotsRefines_dropOverlap hdLo (by simp only [Nat.add_eq]; omega) hRef, rfl⟩
    rw [hs.2, hn.2.2, hd.2]; simp only [msStepCall, List.getElem?_cons_zero, hbs, hnTn, show msIsWritable (msEb0 sl) = true from rfl,
      Nat.ble_eq.mpr hCond.1.1.1, Nat.ble_eq.mpr (by omega : asrc.eval r k + 8 ≤ ebs.len),
      Nat.ble_eq.mpr (by omega : ad.eval r k + 32 ≤ 25792), hDisj, Bool.and_self, ↓reduceIte, List.nil_append]; rfl
  · rename_i ad a0 a1; rcases hArgs with _ | ⟨hd, _ | ⟨h0, _ | ⟨h1, _ | _⟩⟩⟩
    split at h; swap; cases h; rename_i hc; simp only [Bool.and_eq_true] at hc
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; rcases h with ⟨asl1, hkStep, rfl, rfl⟩
    obtain ⟨sl', hK, hSl', hRef'⟩ := msAffStepKeccak_sound hr hk hSl hRef hkStep
    rw [hd.2, h0.2, h1.2, Aff.isConst_eval hc.1.1, Aff.isConst_eval hc.1.2, Aff.isConst_eval hc.2]
    exact ⟨[.any], sl', by simp [msStepCall, hK], hSl', hRef', .any, rfl, trivial⟩
  · rename_i ad a0 al0 a1 al1; rcases hArgs with _ | ⟨hd, _ | ⟨h0, _ | ⟨hl0, _ | ⟨h1, _ | ⟨hl1, _ | _⟩⟩⟩⟩⟩
    split at h; swap; cases h; rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨hadC, ha0C⟩, ha1C⟩, hl0C⟩, hl1C⟩, hlEq⟩, hlOut⟩
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; rcases h with ⟨asl1, hkStep, rfl, rfl⟩
    obtain ⟨sl', hK, hSl', hRef'⟩ := msAffStepKeccak_sound hr hk hSl hRef hkStep
    have hl0Lt : al0.c < 2 ^ 64 := by rcases hlOut with h1 | h1 <;> omega
    have hl0Tn : (BitVec.ofNat 64 al0.c).toNat = al0.c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0Lt]
    have hOutB : (al0.c == 32 || al0.c == 128) = true := by rcases hlOut with h1 | h1 <;> simp [h1]
    have hStepEq : msStepCall 19 3 [.ptr 0 ad.c, .ptr 0 a0.c, .val (.int .w64 (BitVec.ofNat 64 al0.c)), .ptr 0 a1.c, .val (.int .w64 (BitVec.ofNat 64 al0.c))] senv (msEb0 sl :: initMSBufs.tail) =
        some ([.any] ++ senv, msEb0 sl' :: initMSBufs.tail) := by simp [msStepCall, hl0Tn, hOutB]; simpa using hK
    have h1l := hl1.2.2; rw [Aff.isConst_eval hl1C, ← hlEq] at h1l
    rw [hd.2, h0.2, hl0.2.2, h1.2, h1l, Aff.isConst_eval hadC, Aff.isConst_eval ha0C, Aff.isConst_eval ha1C, Aff.isConst_eval hl0C]
    exact ⟨[.any], sl', hStepEq, hSl', hRef', .any, rfl, trivial⟩
  · cases h

private def msAffStepOps (rMax kMax : Nat) :
    List Op → Nat → NatTrie AffVal → AffSlots → Option (Nat × NatTrie AffVal × AffSlots)
  | [], d, et, asl => some (d, et, asl)
  | op :: rest, d, et, asl =>
    match op with
    | .pure p args =>
      match msAffStepPure rMax kMax d et p args with
      | .any => forceNat (Nat.add d 1) fun d' => msAffStepOps rMax kMax rest d' et asl
      | av => forceNat (Nat.add d 1) fun d' => MlKemV5RejKeccak.forceTrie (et.set d (some av)) fun et' => msAffStepOps rMax kMax rest d' et' asl
    | .isaRaw id _ =>
      match msRawRetCountFast id with | some n => forceNat (Nat.add d n) fun d' => msAffStepOps rMax kMax rest d' et asl | none => none
    | .load w a =>
      match msAffEnvGet d et a with
      | .ptr 0 pa =>
        if Nat.ble (Nat.add (pa.maxVal rMax kMax) w.bytes) 25792 then
          match w with
          | .w64 =>
            if pa.isConst then
              match affSlotLookup pa.c asl with
              | some .any | none => forceNat (Nat.add d 1) fun d' => msAffStepOps rMax kMax rest d' et asl
              | some av => forceNat (Nat.add d 1) fun d' => MlKemV5RejKeccak.forceTrie (et.set d (some av)) fun et' => msAffStepOps rMax kMax rest d' et' asl
            else forceNat (Nat.add d 1) fun d' => msAffStepOps rMax kMax rest d' et asl
          | _ => forceNat (Nat.add d 1) fun d' => msAffStepOps rMax kMax rest d' et asl
        else none
      | .ptr (j + 1) pa =>
        match initMSRoLensTree.get? j with
        | some len =>
          if Nat.ble (Nat.add (pa.maxVal rMax kMax) w.bytes) len then
            if Nat.beq j 3 && memWBeq w .w16 && Nat.beq (Nat.land pa.c 1) 0 && Nat.beq (Nat.land pa.dr 1) 0 && Nat.beq (Nat.land pa.dk 1) 0 then
              forceNat (Nat.add d 1) fun d' => MlKemV5RejKeccak.forceTrie (et.set d (some (.ne32768 .w16))) fun et' => msAffStepOps rMax kMax rest d' et' asl
            else forceNat (Nat.add d 1) fun d' => msAffStepOps rMax kMax rest d' et asl
          else none
        | none => none
      | _ => none
    | .store w a v =>
      match msAffEnvGet d et a with
      | .ptr 0 pa =>
        let lo := pa.minVal kMax; let hi := Nat.add (pa.maxVal rMax kMax) w.bytes
        if Nat.ble hi 25792 then
          forceList (affDropOverlap lo hi asl) fun asl1 =>
          match w with
          | .w64 =>
            if pa.isConst then
              match msAffEnvGet d et v with
              | .ptr b pv => msAffStepOps rMax kMax rest d et ((pa.c, .ptr b pv) :: asl1)
              | .u64 uv => msAffStepOps rMax kMax rest d et ((pa.c, .u64 uv) :: asl1)
              | _ => msAffStepOps rMax kMax rest d et asl1
            else msAffStepOps rMax kMax rest d et asl1
          | _ => msAffStepOps rMax kMax rest d et asl1
        else none
      | _ => none
    | .call sym cc argVars =>
      match msAffStepCall rMax kMax sym cc (argVars.map (msAffEnvGet d et)) asl with
      | some (none, asl') => forceList asl' fun aslF => msAffStepOps rMax kMax rest d et aslF
      | some (some .any, asl') => forceNat (Nat.add d 1) fun d' => forceList asl' fun aslF => msAffStepOps rMax kMax rest d' et aslF
      | some (some av, asl') => forceNat (Nat.add d 1) fun d' => MlKemV5RejKeccak.forceTrie (et.set d (some av)) fun et' => forceList asl' fun aslF => msAffStepOps rMax kMax rest d' et' aslF
      | none => none
    | .assert c => match msAffEnvGet d et c with | .val (.bool true) => msAffStepOps rMax kMax rest d et asl | _ => none
    | _ => none

private theorem initMSBufs_tail_roOk : MsRoOk initMSBufs.tail := by
  intro eb hmem; simp only [initMSBufs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem msAffStepOps_sound {r k rMax kMax : Nat} (hr : r ≤ rMax) (hk : k ≤ kMax) :
    ∀ {ops : List Op} {d d' : Nat} {et et' : NatTrie AffVal} {senv : List ExtVal} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)},
    MsSlOk sl → MsAffEnvRefines r k rMax kMax d et senv → MsAffSlotsRefines r k rMax kMax asl sl →
    msAffStepOps rMax kMax ops d et asl = some (d', et', asl') →
    ∃ senv' sl', msStepOps ops senv (msEb0 sl :: initMSBufs.tail) = some (senv', msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ MsAffEnvRefines r k rMax kMax d' et' senv' ∧ MsAffSlotsRefines r k rMax kMax asl' sl'
  | [], _, _, _, _, senv, _, _, sl, hSl, hEnv, hAsl, h => by cases h; exact ⟨senv, sl, rfl, hSl, hEnv, hAsl⟩
  | op :: rest, d, d', et, et', senv, asl, asl', sl, hSl, hEnv, hAsl, h => by
    have hPrune : ∀ l, MsSlOk l → pruneW64Slots (msEb0 l) = msEb0 l := fun l hl => by
      have hF : l.filter (fun s => memWBeq s.2.1 .w64) = l := List.filter_eq_self.mpr fun s hs => by rw [hl s hs]; rfl
      simp [pruneW64Slots, hF]
    have hCont : ∀ {d1 et1 senv1 asl1 sl1}, msStepOp op senv (msEb0 sl :: initMSBufs.tail) = some (senv1, msEb0 sl1 :: initMSBufs.tail) →
        MsSlOk sl1 → MsAffEnvRefines r k rMax kMax d1 et1 senv1 → MsAffSlotsRefines r k rMax kMax asl1 sl1 →
        msAffStepOps rMax kMax rest d1 et1 asl1 = some (d', et', asl') →
        ∃ senv' sl', msStepOps (op :: rest) senv (msEb0 sl :: initMSBufs.tail) = some (senv', msEb0 sl' :: initMSBufs.tail) ∧
          MsSlOk sl' ∧ MsAffEnvRefines r k rMax kMax d' et' senv' ∧ MsAffSlotsRefines r k rMax kMax asl' sl' := fun hs1 hS1 hE1 hA1 hR => by
      obtain ⟨se2, sl2, hs2, hS2, hE2, hA2⟩ := msAffStepOps_sound hr hk hS1 hE1 hA1 hR
      exact ⟨se2, sl2, by simp only [msStepOps, hs1, MlKemV5SymEngine.strictExtHead_eq, hs2], hS2, hE2, hA2⟩
    unfold msAffStepOps at h; cases op with
    | pure p args =>
      dsimp only at h
      obtain ⟨ev, hs1, hRef⟩ := msAffStepPure_sound (p := p) (args := args) (ebufs := msEb0 sl :: initMSBufs.tail) hr hk hEnv
      generalize hav : msAffStepPure rMax kMax d et p args = av at h hRef
      cases av with | any => rw [forceNat_eq] at h; exact hCont hs1 hSl (msAffEnvRefines_pushAny1 hEnv ev) hAsl h | _ => simp only [forceNat_eq, forceTrie_eq] at h; exact hCont hs1 hSl (msAffEnvRefines_set hEnv hRef) hAsl h
    | isaRaw id _ =>
      dsimp only at h; rw [msRawRetCountFast_eq, msRawRetCount] at h
      cases ht : arm64RawTable id with | none => rw [ht] at h; cases h | some p =>
      rcases p with ⟨_, _, retTys⟩; rw [ht] at h; simp only [forceNat_eq] at h
      exact hCont (by simp [msStepOp, ht]) hSl (msAffEnvRefines_pushAny hEnv retTys.length) hAsl h
    | load w a =>
      have hga := hEnv.2.2 a; dsimp only at h
      cases hma : msAffEnvGet d et a with
      | ptr buf pa =>
        rw [hma] at h hga; rcases hga with ⟨hwa, hea⟩
        cases buf with
        | zero =>
          dsimp only at h; split at h; swap; cases h; rename_i hbnd
          have hbnd' : pa.eval r k + w.bytes ≤ 25792 := Nat.le_trans (Nat.add_le_add_right (Aff.eval_le_maxVal hr hk) _) (by simpa only [Nat.add_eq] using Nat.ble_eq.mp hbnd)
          have hlkNone : ∀ w' : MemW, w' ≠ .w64 → lookupSlot (pa.eval r k) w' sl = none := fun w' hne => by
            by_contra h0; cases h1 : lookupSlot (pa.eval r k) w' sl with | none => exact h0 h1 | some _ => exact hne (hSl _ (lookupSlot_mem h1))
          cases w with
          | w64 =>
            dsimp only at h; split at h
            · rename_i hpc; have hEv := Aff.isConst_eval (r := r) (k := k) hpc
              cases hlkA : affSlotLookup pa.c asl with
              | none => rw [hlkA] at h; rw [forceNat_eq] at h; cases hlkS : lookupSlot (pa.eval r k) .w64 sl with
                | none => exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hbnd', hlkS]) hSl (msAffEnvRefines_pushAny1 hEnv .any) hAsl h
                | some ev => exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hbnd', hlkS]) hSl (msAffEnvRefines_pushAny1 hEnv ev) hAsl h
              | some av =>
                obtain ⟨ev, hSlEv, hRefEv⟩ := hAsl pa.c av hlkA; rw [← hEv] at hSlEv
                have hs1 : msStepOp (.load .w64 a) senv (msEb0 sl :: initMSBufs.tail) = some (ev :: senv, msEb0 sl :: initMSBufs.tail) := by
                  simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hbnd', hSlEv]
                rw [hlkA] at h; cases av with | any => rw [forceNat_eq] at h; exact hCont hs1 hSl (msAffEnvRefines_pushAny1 hEnv ev) hAsl h | _ => simp only [forceNat_eq, forceTrie_eq] at h; exact hCont hs1 hSl (msAffEnvRefines_set hEnv hRefEv) hAsl h
            · rw [forceNat_eq] at h; cases hlkS : lookupSlot (pa.eval r k) .w64 sl with
              | none => exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hbnd', hlkS]) hSl (msAffEnvRefines_pushAny1 hEnv .any) hAsl h
              | some ev => exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hbnd', hlkS]) hSl (msAffEnvRefines_pushAny1 hEnv ev) hAsl h
          | w8 | w16 | w32 =>
            rw [forceNat_eq] at h
            exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hlkNone]; simp [MemW.bytes] at hbnd' ⊢; omega) hSl (msAffEnvRefines_pushAny1 hEnv .any) hAsl h
          | w128 => rw [forceNat_eq] at h; have hb16 : pa.eval r k + 16 ≤ 25792 := hbnd'; exact hCont (by simp [msStepOp, stepExtOp, hea, MlKemV5SymEngine.extBufLoad, hb16, hlkNone]) hSl (msAffEnvRefines_pushAny1 hEnv .any) hAsl h
        | succ j =>
          dsimp only at h; rw [show initMSRoLensTree.get? j = (initMSBufs.tail[j]?).map ExtBuf.len from by simp [initMSRoLensTree, get?_idxTreeOfList, initMSRoLens, List.getElem?_map]] at h
          cases hj : initMSBufs.tail[j]? with | none => rw [hj] at h; cases h | some eb =>
          rw [hj] at h; simp only [Option.map_some] at h; split at h; swap; cases h; rename_i hbnd
          have hbnd' : pa.eval r k + w.bytes ≤ eb.len := Nat.le_trans (Nat.add_le_add_right (Aff.eval_le_maxVal hr hk) _) (by simpa only [Nat.add_eq] using Nat.ble_eq.mp hbnd)
          have hRoEb := initMSBufs_tail_roOk eb (List.mem_of_getElem? hj)
          have hAnyLoad : ∃ ev, msStepOp (.load w a) senv (msEb0 sl :: initMSBufs.tail) = some (ev :: senv, msEb0 sl :: initMSBufs.tail) := by
            have hLd : ∃ ev, MlKemV5SymEngine.extBufLoad true eb w (pa.eval r k) = some ev := by
              unfold MlKemV5SymEngine.extBufLoad; simp only [Nat.ble_eq.mpr hbnd', ↓reduceIte, hRoEb.2.2.2, lookupSlot, hRoEb.2.1]
              cases eb.constBytes <;> cases eb.readConst <;> cases w <;> simp [allDisjoint, hRoEb.2.2.1]
            rcases hLd with ⟨ev, hLd⟩; cases w <;> simp [msStepOp, stepExtOp, hea, hj, hLd]
          split at h
          · rename_i hev; simp only [Bool.and_eq_true, Nat.beq_eq] at hev
            rcases hev with ⟨⟨⟨⟨rfl, hw16⟩, hc2⟩, hdr2⟩, hdk2⟩
            have hweq : w = .w16 := by cases w <;> simp [memWBeq] at hw16 ⊢
            subst hweq
            have hEvEven : pa.eval r k % 2 = 0 := by
              rcases pa with ⟨c0, dr0, dk0, dkNeg0⟩
              have hc0 : c0 % 2 = 0 := by rw [← nat_land1_eq]; exact hc2
              have hdr0 : (dr0 * r) % 2 = 0 := by rw [Nat.mul_mod, show dr0 % 2 = 0 by rw [← nat_land1_eq]; exact hdr2]; simp
              have hdk0 : (dk0 * k) % 2 = 0 := by rw [Nat.mul_mod, show dk0 % 2 = 0 by rw [← nat_land1_eq]; exact hdk2]; simp
              cases dkNeg0 <;> simp_all only [Aff.eval, Aff.wf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.mul_eq]
              · omega
              · have hle : dk0 * k ≤ c0 := Nat.le_trans (Nat.mul_le_mul_left dk0 hk) hwa; omega
            have heb3 : eb = { base := 0#64, len := 256, dq := .discarded, constBytes := some zetasAtom.bytes, readConst := true } := by
              simp only [initMSBufs, List.tail_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj; exact hj.symm
            subst heb3; have hb2 : pa.eval r k + 2 ≤ 256 := hbnd'
            obtain ⟨v16, hvDec, hvNe⟩ := zetasAtom_decodeW16_ne_32768 hEvEven hb2
            have hs1 : msStepOp (.load .w16 a) senv (msEb0 sl :: initMSBufs.tail) = some (.val (.int .w16 v16) :: senv, msEb0 sl :: initMSBufs.tail) := by
              simp [msStepOp, stepExtOp, hea, hj, MlKemV5SymEngine.extBufLoad, hb2, lookupSlot, allDisjoint, hvDec]
            simp only [forceNat_eq, forceTrie_eq] at h
            exact hCont hs1 hSl (msAffEnvRefines_set (av := .ne32768 .w16) hEnv ⟨v16, rfl, v16.isLt, hvNe⟩) hAsl h
          · rw [forceNat_eq] at h; obtain ⟨ev, hs1⟩ := hAnyLoad; exact hCont hs1 hSl (msAffEnvRefines_pushAny1 hEnv ev) hAsl h
      | _ => rw [hma] at h; cases h
    | store w a v =>
      have hga := hEnv.2.2 a; dsimp only at h
      cases hma : msAffEnvGet d et a with
      | ptr buf pa =>
        rw [hma] at h hga; cases buf with | succ _ => cases h | zero =>
        rcases hga with ⟨hwa, hea⟩; simp only [] at h; split at h; swap; cases h; rename_i hbnd
        have hbnd' : pa.eval r k + w.bytes ≤ 25792 := Nat.le_trans (Nat.add_le_add_right (Aff.eval_le_maxVal hr hk) _) (by simpa only [Nat.add_eq] using Nat.ble_eq.mp hbnd)
        have hStEq : MlKemV5SymEngine.extBufStore (msEb0 sl) w (pa.eval r k) (extEnvGet senv v) =
            some (msEb0 (if MlKemV5SymEngine.extValMatchesWidth w (extEnvGet senv v) then (pa.eval r k, w, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) w.bytes sl else dropOverlapSlots (pa.eval r k) w.bytes sl)) := by
          simp [MlKemV5SymEngine.extBufStore, show isDfracFull (msEb0 sl).dq = true from rfl, hbnd']
        have hDropOk : MsSlOk (dropOverlapSlots (pa.eval r k) w.bytes sl) := fun s hs => hSl s (dropOverlapSlots_mem hs)
        have hAsl1 : MsAffSlotsRefines r k rMax kMax (affDropOverlap (pa.minVal kMax) (Nat.add (pa.maxVal rMax kMax) w.bytes) asl) (dropOverlapSlots (pa.eval r k) w.bytes sl) :=
          msAffSlotsRefines_dropOverlap (Aff.minVal_le_eval (r := r) (a := pa) hk) (by simp only [Nat.add_eq]; exact Nat.add_le_add_right (Aff.eval_le_maxVal (a := pa) hr hk) w.bytes) hAsl
        have hStoreNon64 : w ≠ .w64 → msStepOp (.store w a v) senv (msEb0 sl :: initMSBufs.tail) = some (senv, msEb0 (dropOverlapSlots (pa.eval r k) w.bytes sl) :: initMSBufs.tail) := fun hne => by
          simp only [msStepOp, stepExtOp, hea, hStEq, List.getElem?_cons_zero, Option.bind_some, Option.map_some, List.set_cons_zero]
          have hPrDrop : pruneW64Slots (msEb0 (dropOverlapSlots (pa.eval r k) w.bytes sl)) = msEb0 (dropOverlapSlots (pa.eval r k) w.bytes sl) := hPrune _ hDropOk
          split
          · have hmF : memWBeq w .w64 = false := by cases w <;> simp_all [memWBeq]
            have hF : ((pa.eval r k, w, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) w.bytes sl).filter (fun s => memWBeq s.2.1 .w64) = dropOverlapSlots (pa.eval r k) w.bytes sl := by
              simp only [List.filter_cons, hmF, Bool.false_eq_true, ↓reduceIte]
              exact List.filter_eq_self.mpr fun s hs => by rw [hDropOk s hs]; rfl
            simp [pruneW64Slots, hF]
          · simp [hPrDrop]
        cases w with
        | w64 =>
          have hSl1 : MsSlOk (if MlKemV5SymEngine.extValMatchesWidth .w64 (extEnvGet senv v) then (pa.eval r k, .w64, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) 8 sl else dropOverlapSlots (pa.eval r k) 8 sl) := by
            split; · intro s hs; rcases List.mem_cons.mp hs with rfl | hs'; rfl; exact hDropOk s hs'
            · exact hDropOk
          have hs1 : msStepOp (.store .w64 a v) senv (msEb0 sl :: initMSBufs.tail) =
              some (senv, msEb0 (if MlKemV5SymEngine.extValMatchesWidth .w64 (extEnvGet senv v) then (pa.eval r k, .w64, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) 8 sl else dropOverlapSlots (pa.eval r k) 8 sl) :: initMSBufs.tail) := by
            simp [msStepOp, stepExtOp, hea, hStEq, hPrune _ hSl1]
          have hDropRef : MsAffSlotsRefines r k rMax kMax (affDropOverlap (pa.minVal kMax) (Nat.add (pa.maxVal rMax kMax) 8) asl)
              (if MlKemV5SymEngine.extValMatchesWidth .w64 (extEnvGet senv v) then (pa.eval r k, .w64, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) 8 sl else dropOverlapSlots (pa.eval r k) 8 sl) := by
            split
            · intro o av hlk; obtain ⟨hd, _, _, _⟩ := affSlotLookup_dropOverlap hlk
              have hne : pa.eval r k ≠ o := by have := Aff.minVal_le_eval (r := r) (a := pa) hk; have := Aff.eval_le_maxVal (a := pa) hr hk; simp only [Nat.add_eq] at hd; omega
              have ⟨ev, hEv, hR⟩ := hAsl1 o av hlk
              exact ⟨ev, by simp [lookupSlot, Bool.eq_false_iff.mpr fun h0 => hne (Nat.beq_eq.mp h0), hEv], hR⟩
            · exact hAsl1
          simp only [forceList_eq] at h; split at h
          · rename_i hpc; have hEv := Aff.isConst_eval (r := r) (k := k) hpc
            have hgv := hEnv.2.2 v
            have hConsRef : ∀ {av : AffVal}, av.Refines r k rMax kMax (extEnvGet senv v) → MlKemV5SymEngine.extValMatchesWidth .w64 (extEnvGet senv v) = true →
                MsAffSlotsRefines r k rMax kMax ((pa.c, av) :: affDropOverlap (pa.minVal kMax) (Nat.add (pa.maxVal rMax kMax) 8) asl)
                  (if MlKemV5SymEngine.extValMatchesWidth .w64 (extEnvGet senv v) then (pa.eval r k, .w64, extEnvGet senv v) :: dropOverlapSlots (pa.eval r k) 8 sl else dropOverlapSlots (pa.eval r k) 8 sl) := fun hRv hmw => by
              simp only [hmw, ↓reduceIte, hEv]; intro o av' hlk; simp only [affSlotLookup] at hlk; split at hlk
              · rename_i heq; cases hlk; rw [Nat.beq_eq.mp heq]; exact ⟨extEnvGet senv v, by simp [lookupSlot], hRv⟩
              · rename_i hne; obtain ⟨ev, hEv', hR'⟩ := hAsl1 o av' hlk; rw [hEv] at hEv'
                have hne' : pa.c ≠ o := fun h0 => hne (Nat.beq_eq.mpr h0)
                exact ⟨ev, by simp [lookupSlot, Bool.eq_false_iff.mpr fun h0 => hne' (Nat.beq_eq.mp h0), hEv'], hR'⟩
            cases hmv : msAffEnvGet d et v with
            | ptr bv pv => rw [hmv] at h hgv; exact hCont hs1 hSl1 hEnv (hConsRef hgv (by rw [hgv.2]; rfl)) h
            | u64 uv => rw [hmv] at h hgv; exact hCont hs1 hSl1 hEnv (hConsRef hgv (by rw [hgv.2.2]; rfl)) h
            | _ => rw [hmv] at h; exact hCont hs1 hSl1 hEnv hDropRef h
          · exact hCont hs1 hSl1 hEnv hDropRef h
        | w8 | w16 | w32 | w128 =>
          simp only [forceList_eq] at h
          exact hCont (hStoreNon64 (by simp)) hDropOk hEnv hAsl1 h
      | _ => rw [hma] at h; cases h
    | call sym cc argVars =>
      dsimp only at h
      have hArgsRef : List.Forall₂ (AffVal.Refines r k rMax kMax) (argVars.map (msAffEnvGet d et)) (argVars.map (extEnvGet senv)) := by
        clear hCont hPrune h; induction argVars with | nil => exact .nil | cons x xs ih => exact .cons (hEnv.2.2 x) ih
      cases hc : msAffStepCall rMax kMax sym cc (argVars.map (msAffEnvGet d et)) asl with
      | none => rw [hc] at h; cases h
      | some p =>
        rcases p with ⟨ret?, asl1⟩; rw [hc] at h
        obtain ⟨rets, sl1, hsCall, hSl1, hAsl1, hRet⟩ := msAffStepCall_sound hr hk hSl hArgsRef hAsl hc
        cases ret? with
        | none => dsimp only at hRet; rw [hRet, List.nil_append] at hsCall; simp only [forceList_eq] at h; exact hCont (by simpa [msStepOp] using hsCall) hSl1 hEnv hAsl1 h
        | some av =>
          rcases hRet with ⟨ev, rfl, hRefEv⟩
          cases av with
          | any => simp only [forceNat_eq, forceList_eq] at h; exact hCont (by simpa [msStepOp] using hsCall) hSl1 (msAffEnvRefines_pushAny1 hEnv ev) hAsl1 h
          | _ => simp only [forceNat_eq, forceTrie_eq, forceList_eq] at h; exact hCont (by simpa [msStepOp] using hsCall) hSl1 (msAffEnvRefines_set hEnv hRefEv) hAsl1 h
    | assert c =>
      have hgc := hEnv.2.2 c; dsimp only at h
      cases hmc : msAffEnvGet d et c with
      | val cv => cases cv with
        | bool b => cases b with
          | false => rw [hmc] at h; cases h
          | true => rw [hmc] at h hgc; simp only [AffVal.Refines] at hgc; exact hCont (by simp [msStepOp, stepExtOp, hgc]) hSl hEnv hAsl h
        | _ => rw [hmc] at h; cases h
      | _ => rw [hmc] at h; cases h
    | _ => cases h

private inductive AffBlockOut where
  | br (tgt : BlockId) (args : List AffVal) (asl : AffSlots)
  | condK (tBlk : BlockId) (tArgs : List AffVal) (fBlk : BlockId) (fArgs : List AffVal) (asl : AffSlots)
  | condR (tBlk : BlockId) (tArgs : List AffVal) (fBlk : BlockId) (fArgs : List AffVal) (asl : AffSlots)

private def msAffStepBlockBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (rMax kMax : Nat) (bid : BlockId) (aArgs : List AffVal) (asl : AffSlots) : Option AffBlockOut :=
  match bt.get? bid with
  | none => none
  | some blk =>
    let (d0, et0) := msAffEnvOfArgs aArgs
    MlKemV5RejKeccak.forceTrie et0 fun et0F =>
    match msAffStepOps rMax kMax blk.ops d0 et0F asl with
    | none => none
    | some (d', et', asl') =>
      match blk.term with
      | .br tgt targs => some (.br tgt (targs.map (msAffEnvGet d' et')) asl')
      | .condBr cVar tBlk targs fBlk fargs =>
        match msAffEnvGet d' et' cVar with
        | .val (.bool true) => some (.br tBlk (targs.map (msAffEnvGet d' et')) asl')
        | .val (.bool false) => some (.br fBlk (fargs.map (msAffEnvGet d' et')) asl')
        | .boolK true => some (.condK tBlk (targs.map (msAffEnvGet d' et')) fBlk (fargs.map (msAffEnvGet d' et')) asl')
        | .boolR true => some (.condR tBlk (targs.map (msAffEnvGet d' et')) fBlk (fargs.map (msAffEnvGet d' et')) asl')
        | _ => none
      | _ => none

private def msAffStepBlock (rMax kMax : Nat) (bid : BlockId) (aArgs : List AffVal) (asl : AffSlots) : Option AffBlockOut :=
  msAffStepBlockBt dec768BlocksTree rMax kMax bid aArgs asl

private theorem msAffStepBlock_sound {r k rMax kMax : Nat} {bid : BlockId} {aArgs : List AffVal} {sArgs : List ExtVal}
    {asl : AffSlots} {sl : List (Nat × MemW × ExtVal)} {out : AffBlockOut}
    (hr : r ≤ rMax) (hk : k ≤ kMax) (hSl : MsSlOk sl)
    (hArgs : List.Forall₂ (AffVal.Refines r k rMax kMax) aArgs sArgs) (hAsl : MsAffSlotsRefines r k rMax kMax asl sl)
    (h : msAffStepBlock rMax kMax bid aArgs asl = some out) :
    match out with
    | .br tgt a' asl' =>
      ∃ s' sl', msStepBlock mlkemV5Decaps768_l1 bid sArgs (msEb0 sl :: initMSBufs.tail) = some (tgt, s', msEb0 sl' :: initMSBufs.tail) ∧
        MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines r k rMax kMax) a' s' ∧ MsAffSlotsRefines r k rMax kMax asl' sl'
    | .condK tB tA fB fA asl' =>
      ∃ s' sl', msStepBlock mlkemV5Decaps768_l1 bid sArgs (msEb0 sl :: initMSBufs.tail) = some (if k ≠ kMax then tB else fB, s', msEb0 sl' :: initMSBufs.tail) ∧
        MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines r k rMax kMax) (if k ≠ kMax then tA else fA) s' ∧ MsAffSlotsRefines r k rMax kMax asl' sl'
    | .condR tB tA fB fA asl' =>
      ∃ s' sl', msStepBlock mlkemV5Decaps768_l1 bid sArgs (msEb0 sl :: initMSBufs.tail) = some (if r ≠ rMax then tB else fB, s', msEb0 sl' :: initMSBufs.tail) ∧
        MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines r k rMax kMax) (if r ≠ rMax then tA else fA) s' ∧ MsAffSlotsRefines r k rMax kMax asl' sl' := by
  unfold msAffStepBlock msAffStepBlockBt at h; rw [dec768BlocksTree_get?] at h
  cases hblk : mlkemV5Decaps768_l1.blocks[bid]? with | none => rw [hblk] at h; cases h | some blk =>
  rw [hblk] at h; simp only [forceTrie_eq] at h
  cases hops : msAffStepOps rMax kMax blk.ops (msAffEnvOfArgs aArgs).1 (msAffEnvOfArgs aArgs).2 asl with | none => rw [hops] at h; cases h | some p =>
  rcases p with ⟨d', et', asl1⟩; rw [hops] at h
  obtain ⟨senv', sl1, hsops, hSl1, hEnv', hAsl1⟩ := msAffStepOps_sound hr hk hSl (msAffEnvRefines_ofArgs hArgs) hAsl hops
  have hMap : ∀ vs : List VarId, List.Forall₂ (AffVal.Refines r k rMax kMax) (vs.map (msAffEnvGet d' et')) (vs.map (extEnvGet senv')) := fun vs => by
    induction vs with | nil => exact .nil | cons v vs' ih => exact .cons (hEnv'.2.2 v) ih
  cases ht : blk.term with
  | br tgt targs =>
    rw [ht] at h; cases h
    exact ⟨targs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, MlKemV5SymEngine.strictExtValList_eq], hSl1, hMap targs, hAsl1⟩
  | condBr cVar tBlk targs fBlk fargs =>
    rw [ht] at h; dsimp only at h; have hgc := hEnv'.2.2 cVar
    cases hmc : msAffEnvGet d' et' cVar with
    | val cv => cases cv with
      | bool b => cases b with
        | true => rw [hmc] at h hgc; simp only [AffVal.Refines] at hgc; cases h; exact ⟨targs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, MlKemV5SymEngine.strictExtValList_eq], hSl1, hMap targs, hAsl1⟩
        | false => rw [hmc] at h hgc; simp only [AffVal.Refines] at hgc; cases h; exact ⟨fargs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, MlKemV5SymEngine.strictExtValList_eq], hSl1, hMap fargs, hAsl1⟩
      | _ => rw [hmc] at h; cases h
    | boolK neg => cases neg with
      | false => rw [hmc] at h; cases h
      | true =>
        rw [hmc] at h hgc; cases h; simp only [AffVal.Refines, ↓reduceIte] at hgc
        by_cases hkn : k ≠ kMax
        · rw [decide_eq_true hkn] at hgc
          exact ⟨targs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, hkn, MlKemV5SymEngine.strictExtValList_eq], hSl1, by simp only [eq_true hkn, ↓reduceIte]; exact hMap targs, hAsl1⟩
        · rw [decide_eq_false hkn] at hgc
          exact ⟨fargs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, hkn, MlKemV5SymEngine.strictExtValList_eq], hSl1, by simp only [eq_false hkn, ↓reduceIte]; exact hMap fargs, hAsl1⟩
    | boolR neg => cases neg with
      | false => rw [hmc] at h; cases h
      | true =>
        rw [hmc] at h hgc; cases h; simp only [AffVal.Refines, ↓reduceIte] at hgc
        by_cases hrn : r ≠ rMax
        · rw [decide_eq_true hrn] at hgc
          exact ⟨targs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, hrn, MlKemV5SymEngine.strictExtValList_eq], hSl1, by simp only [eq_true hrn, ↓reduceIte]; exact hMap targs, hAsl1⟩
        · rw [decide_eq_false hrn] at hgc
          exact ⟨fargs.map (extEnvGet senv'), sl1, by simp [msStepBlock, hblk, hsops, ht, hgc, hrn, MlKemV5SymEngine.strictExtValList_eq], hSl1, by simp only [eq_false hrn, ↓reduceIte]; exact hMap fargs, hAsl1⟩
    | _ => rw [hmc] at h; cases h
  | _ => rw [ht] at h; cases h

private theorem msRunN_trans {fn : V4Fn} {n1 n2 : Nat} {b0 b1 b2 : BlockId} {a0 a1 a2 : List ExtVal} {e0 e1 e2 : List ExtBuf}
    (h1 : msRunN fn n1 b0 a0 e0 = some (b1, a1, e1)) (h2 : msRunN fn n2 b1 a1 e1 = some (b2, a2, e2)) :
    msRunN fn (n1 + n2) b0 a0 e0 = some (b2, a2, e2) := by
  induction n1 generalizing b0 a0 e0 with
  | zero => simp only [msRunN, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl, rfl⟩; simpa using h2
  | succ m ih =>
    simp only [msRunN] at h1; cases hs : msStepBlock fn b0 a0 e0 with | none => rw [hs] at h1; cases h1 | some p =>
    rcases p with ⟨bm, am, em⟩; rw [hs] at h1; rw [Nat.succ_add]; simp only [msRunN, hs]; exact ih h1

private def attachStride (kMax : Nat) (args : List AffVal) (idx dk : Nat) (dkNeg : Bool) : Option (List AffVal) :=
  match args[idx]? with
  | some (.u64 a) => let a' : Aff := { a with dk := dk, dkNeg := dkNeg }; if Nat.beq a.dk 0 && !a.dkNeg && a'.wf kMax then some (args.set idx (.u64 a')) else none
  | some (.ptr b a) => let a' : Aff := { a with dk := dk, dkNeg := dkNeg }; if Nat.beq a.dk 0 && !a.dkNeg && a'.wf kMax then some (args.set idx (.ptr b a')) else none
  | _ => none

private def attachStrides (kMax : Nat) : List AffVal → List (Nat × Nat × Bool) → Option (List AffVal)
  | args, [] => some args
  | args, (idx, dk, neg) :: rest => (attachStride kMax args idx dk neg).bind (attachStrides kMax · rest)

private theorem attachStrides_subst0 {r rMax kMax : Nat} {aArgs kArgs : List AffVal} {sArgs : List ExtVal}
    {strides : List (Nat × Nat × Bool)} (hNoK : aArgs.all AffVal.noK = true) (hWf : kArgs.all (AffVal.wf rMax kMax) = true)
    (hAt : attachStrides kMax aArgs strides = some kArgs) (hRef : List.Forall₂ (AffVal.Refines r 0 rMax 0) aArgs sArgs) :
    List.Forall₂ (AffVal.Refines r 0 rMax kMax) kArgs sArgs := by
  have hAll : ∀ {st : List (Nat × Nat × Bool)} {avs bvs : List AffVal}, attachStrides kMax avs st = some bvs →
      bvs.length = avs.length ∧ ∀ (i : Nat) (a0 a1 : AffVal), avs[i]? = some a0 → bvs[i]? = some a1 →
        (a0 = a1 ∨ ∃ b0 b1 : Aff, (a0 = .u64 b0 ∧ a1 = .u64 b1 ∨ ∃ buf, a0 = .ptr buf b0 ∧ a1 = .ptr buf b1) ∧ b0.c = b1.c ∧ b0.dr = b1.dr ∧ b0.dk = 0 ∧ b0.dkNeg = false) := by
    intro st; induction st with
    | nil => intro avs bvs h; cases h; exact ⟨rfl, fun _ _ _ h0 h1 => by rw [h0] at h1; cases h1; exact Or.inl rfl⟩
    | cons hd tl ih =>
      rcases hd with ⟨idx, dk, neg⟩; intro avs bvs h; simp only [attachStrides, Option.bind_eq_some_iff] at h; rcases h with ⟨mid, h1, h2⟩
      obtain ⟨hl2, hall2⟩ := ih h2
      have h1P : mid.length = avs.length ∧ ∀ (i : Nat) (a0 am : AffVal), avs[i]? = some a0 → mid[i]? = some am →
          a0 = am ∨ ∃ b0 b1 : Aff, (a0 = .u64 b0 ∧ am = .u64 b1 ∨ ∃ buf, a0 = .ptr buf b0 ∧ am = .ptr buf b1) ∧ b0.c = b1.c ∧ b0.dr = b1.dr ∧ b0.dk = 0 ∧ b0.dkNeg = false := by
        unfold attachStride at h1; cases hget : avs[idx]? with | none => rw [hget] at h1; cases h1 | some v =>
        rw [hget] at h1; cases v with
        | u64 a =>
          dsimp only at h1; split at h1; swap; cases h1; rename_i hc; cases h1
          simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
          refine ⟨List.length_set, fun i a0 am hi0 him => ?_⟩
          by_cases hi : i = idx
          · subst hi; rw [hget] at hi0; cases hi0; have hlt : i < avs.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
            rw [List.getElem?_set_self hlt] at him; cases him; exact Or.inr ⟨a, _, Or.inl ⟨rfl, rfl⟩, rfl, rfl, hc.1.1, hc.1.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hi), hi0] at him; cases him; exact Or.inl rfl
        | ptr buf a =>
          dsimp only at h1; split at h1; swap; cases h1; rename_i hc; cases h1
          simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
          refine ⟨List.length_set, fun i a0 am hi0 him => ?_⟩
          by_cases hi : i = idx
          · subst hi; rw [hget] at hi0; cases hi0; have hlt : i < avs.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
            rw [List.getElem?_set_self hlt] at him; cases him; exact Or.inr ⟨a, _, Or.inr ⟨buf, rfl, rfl⟩, rfl, rfl, hc.1.1, hc.1.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hi), hi0] at him; cases him; exact Or.inl rfl
        | _ => cases h1
      refine ⟨hl2.trans h1P.1, fun i a0 a1 hi0 hi1 => ?_⟩
      have hlt : i < mid.length := by rw [← hl2]; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi1; cases hi1
      obtain ⟨am, ham⟩ : ∃ am, mid[i]? = some am := ⟨mid[i], List.getElem?_eq_getElem hlt⟩
      rcases h1P.2 i a0 am hi0 ham with rfl | ⟨b0, bm, hsh1, hc1, hdr1, hdk1, hneg1⟩
      · exact hall2 i a0 a1 ham hi1
      · rcases hall2 i am a1 ham hi1 with rfl | ⟨bm', b1, hsh2, hc2, hdr2, hdk2, hneg2⟩
        · exact Or.inr ⟨b0, bm, hsh1, hc1, hdr1, hdk1, hneg1⟩
        · rcases hsh1 with ⟨rfl, rfl⟩ | ⟨buf, rfl, rfl⟩ <;> rcases hsh2 with ⟨hEq, rfl⟩ | ⟨buf', hEq, rfl⟩ <;> cases hEq
          · exact Or.inr ⟨b0, b1, Or.inl ⟨rfl, rfl⟩, hc1.trans hc2, hdr1.trans hdr2, hdk1, hneg1⟩
          · exact Or.inr ⟨b0, b1, Or.inr ⟨buf, rfl, rfl⟩, hc1.trans hc2, hdr1.trans hdr2, hdk1, hneg1⟩
  obtain ⟨hLen, hRel⟩ := hAll hAt
  have hMk : ∀ (l1 l2 : List AffVal) (l3 : List ExtVal),
      l1.length = l2.length → l2.all AffVal.noK = true → l1.all (AffVal.wf rMax kMax) = true →
      (∀ (i : Nat) (a0 a1 : AffVal), l2[i]? = some a0 → l1[i]? = some a1 →
        a0 = a1 ∨ ∃ b0 b1 : Aff, (a0 = .u64 b0 ∧ a1 = .u64 b1 ∨ ∃ buf, a0 = .ptr buf b0 ∧ a1 = .ptr buf b1) ∧ b0.c = b1.c ∧ b0.dr = b1.dr ∧ b0.dk = 0 ∧ b0.dkNeg = false) →
      List.Forall₂ (AffVal.Refines r 0 rMax 0) l2 l3 → List.Forall₂ (AffVal.Refines r 0 rMax kMax) l1 l3 := by
    intro l1; induction l1 with
    | nil => intro l2 l3 hl _ _ _ hr; cases l2 <;> simp at hl; cases hr; exact .nil
    | cons x1 xs1 ih =>
      intro l2 l3 hl hnk hwf hrel hr
      cases l2 with | nil => simp at hl | cons x2 xs2 =>
      cases hr with | cons hr0 hrt =>
      simp only [List.all_cons, Bool.and_eq_true] at hnk hwf
      refine .cons ?_ (ih xs2 _ (by simpa using hl) hnk.2 hwf.2 (fun i a0 a1 h0 h1 => hrel (i + 1) a0 a1 h0 h1) hrt)
      rcases hrel 0 x2 x1 rfl rfl with rfl | ⟨b0, b1, hsh, hc, hdr, _, hneg⟩
      · exact AffVal.noK_refines_anyK hnk.1 hr0
      · rcases hsh with ⟨rfl, rfl⟩ | ⟨buf, rfl, rfl⟩
        · simp only [AffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hwf
          exact ⟨hwf.1.1, hwf.1.2, by rw [hr0.2.2]; unfold Aff.eval; simp [hneg, hc, hdr]⟩
        · simp only [AffVal.wf] at hwf
          exact ⟨hwf.1, by rw [hr0.2]; unfold Aff.eval; simp [hneg, hc, hdr]⟩
  exact hMk kArgs aArgs sArgs hLen hNoK hWf hRel hRef

private def msAffRunBlocksBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (rMax kMax : Nat) : Nat → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots)
  | 0, bid, aArgs, asl => some (bid, aArgs, asl)
  | n + 1, bid, aArgs, asl =>
    match msAffStepBlockBt bt rMax kMax bid aArgs asl with
    | some (.br tgt a' asl') => msAffRunBlocksBt bt rMax kMax n tgt a' asl'
    | _ => none

private def msAffRunBlocks (rMax kMax : Nat) : Nat → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots) :=
  msAffRunBlocksBt dec768BlocksTree rMax kMax

private theorem msAffRunBlocks_sound {r k rMax kMax : Nat} (hr : r ≤ rMax) (hk : k ≤ kMax) :
    ∀ {n : Nat} {bid tgt : BlockId} {aArgs a' : List AffVal} {sArgs : List ExtVal} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)},
    MsSlOk sl → List.Forall₂ (AffVal.Refines r k rMax kMax) aArgs sArgs → MsAffSlotsRefines r k rMax kMax asl sl →
    msAffRunBlocks rMax kMax n bid aArgs asl = some (tgt, a', asl') →
    ∃ s' sl', msRunN mlkemV5Decaps768_l1 n bid sArgs (msEb0 sl :: initMSBufs.tail) = some (tgt, s', msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines r k rMax kMax) a' s' ∧ MsAffSlotsRefines r k rMax kMax asl' sl'
  | 0, _, _, _, _, sArgs, _, _, sl, hSl, hArgs, hAsl, h => by cases h; exact ⟨sArgs, sl, rfl, hSl, hArgs, hAsl⟩
  | n + 1, bid, tgt, aArgs, a', sArgs, asl, asl', sl, hSl, hArgs, hAsl, h => by
    unfold msAffRunBlocks msAffRunBlocksBt at h; cases h1 : msAffStepBlock rMax kMax bid aArgs asl with | none => unfold msAffStepBlock at h1; rw [h1] at h; cases h | some out =>
    unfold msAffStepBlock at h1; rw [h1] at h; cases out with
    | br b1 a1 asl1 =>
      obtain ⟨s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffStepBlock_sound hr hk hSl hArgs hAsl h1
      obtain ⟨s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffRunBlocks_sound hr hk hSl1 hA1 hAsl1 h
      exact ⟨s2, sl2, by simp [msRunN, hs1, hs2], hSl2, hA2, hAsl2⟩
    | _ => cases h

private inductive AffPlan where
  | blocks (n : Nat)
  | innerLoop (kMax : Nat) (strides : List (Nat × Nat × Bool)) (bodyLen : Nat)

private def msAffRunPlanBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (rMax : Nat) : List AffPlan → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots)
  | [], bid, aArgs, asl => some (bid, aArgs, asl)
  | .blocks n :: rest, bid, aArgs, asl =>
    match msAffRunBlocksBt bt rMax 0 n bid aArgs asl with
    | some (b', a', asl') => msAffRunPlanBt bt rMax rest b' a' asl'
    | none => none
  | .innerLoop kMax strides bodyLen :: rest, bid, aArgs, asl =>
    if aArgs.all AffVal.noK && asl.all (fun p => p.2.noK) then
      match attachStrides kMax aArgs strides with
      | none => none
      | some kArgs =>
        if kArgs.all (AffVal.wf rMax kMax) then
          match msAffRunBlocksBt bt rMax kMax (Nat.sub bodyLen 1) bid kArgs asl with
          | none => none
          | some (bTail, aTail, aslTail) =>
            match msAffStepBlockBt bt rMax kMax bTail aTail aslTail with
            | some (.condK tB tA fB fA aslEnd) =>
              if Nat.beq tB bid && listEqBy AffVal.sub tA (kArgs.map AffVal.shiftK) && affSlotsSub aslEnd asl then
                msAffRunPlanBt bt rMax rest fB (fA.map (AffVal.substK kMax)) asl
              else none
            | _ => none
        else none
    else none

private def msAffRunPlan (rMax : Nat) : List AffPlan → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots) :=
  msAffRunPlanBt dec768BlocksTree rMax

private theorem forall₂_sub_shiftK {r k rMax kMax : Nat} {tA kArgs : List AffVal} {sArgs : List ExtVal}
    (hk : k < kMax) (hWf : kArgs.all (AffVal.wf rMax kMax) = true)
    (hSub : listEqBy AffVal.sub tA (kArgs.map AffVal.shiftK) = true) (hRef : List.Forall₂ (AffVal.Refines r k rMax kMax) tA sArgs) :
    List.Forall₂ (AffVal.Refines r (k + 1) rMax kMax) kArgs sArgs := by
  induction hRef generalizing kArgs with
  | nil => cases kArgs <;> simp [listEqBy] at hSub; exact .nil
  | cons ha _ ih =>
    cases kArgs with | nil => simp [listEqBy] at hSub | cons kb kbs =>
    simp only [List.map_cons, listEqBy, Bool.and_eq_true, List.all_cons] at hSub hWf
    exact .cons (AffVal.sub_shiftK_refines hk hWf.1 hSub.1 ha) (ih hWf.2 hSub.2)

private theorem forall₂_substK {r rMax kMax : Nat} {fA : List AffVal} {sArgs : List ExtVal}
    (hRef : List.Forall₂ (AffVal.Refines r kMax rMax kMax) fA sArgs) :
    List.Forall₂ (AffVal.Refines r 0 rMax 0) (fA.map (AffVal.substK kMax)) sArgs := by
  induction hRef with | nil => exact .nil | cons ha _ ih => exact .cons (AffVal.substK_refines ha) ih

private theorem msAffSlotsRefines_noK_any {r k rMax kMax : Nat} {asl : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hNoK : asl.all (fun p => p.2.noK) = true) (hRef : MsAffSlotsRefines r 0 rMax 0 asl sl) :
    MsAffSlotsRefines r k rMax kMax asl sl := fun o av hlk => by
  obtain ⟨ev, hEv, hR⟩ := hRef o av hlk
  exact ⟨ev, hEv, AffVal.noK_refines_anyK (List.all_eq_true.mp hNoK (o, av) (affSlotLookup_mem hlk)) hR⟩

private theorem msAffSlotsRefines_noK_back {r k rMax kMax : Nat} {asl : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hNoK : asl.all (fun p => p.2.noK) = true) (hRef : MsAffSlotsRefines r k rMax kMax asl sl) :
    MsAffSlotsRefines r 0 rMax 0 asl sl := fun o av hlk => by
  obtain ⟨ev, hEv, hR⟩ := hRef o av hlk
  have hnk := List.all_eq_true.mp hNoK (o, av) (affSlotLookup_mem hlk)
  refine ⟨ev, hEv, ?_⟩
  cases av with
  | any | val _ => exact hR
  | u64 aa =>
    simp only [AffVal.noK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hnk; rcases hnk with ⟨hdk, hneg⟩
    rcases hR with ⟨_, hmax, heq⟩; refine ⟨by simp [Aff.wf, hneg], ?_, ?_⟩
    · unfold Aff.maxVal at hmax ⊢; simp [hneg, hdk] at hmax ⊢; exact hmax
    · unfold Aff.eval at heq ⊢; simp [hneg, hdk] at heq ⊢; exact heq
  | ptr _ aa | ptrPage _ aa | ptrPageOff _ aa =>
    simp only [AffVal.noK, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hnk; rcases hnk with ⟨hdk, hneg⟩
    rcases hR with ⟨_, heq⟩; refine ⟨by simp [Aff.wf, hneg], ?_⟩; unfold Aff.eval at heq ⊢; simp [hneg, hdk] at heq ⊢; exact heq
  | _ => cases hnk

private theorem msAffRunPlan_sound {r rMax : Nat} (hr : r ≤ rMax) :
    ∀ {plan : List AffPlan} {bid tgt : BlockId} {aArgs a' : List AffVal} {sArgs : List ExtVal} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)},
    MsSlOk sl → List.Forall₂ (AffVal.Refines r 0 rMax 0) aArgs sArgs → MsAffSlotsRefines r 0 rMax 0 asl sl →
    msAffRunPlan rMax plan bid aArgs asl = some (tgt, a', asl') →
    ∃ n s' sl', msRunN mlkemV5Decaps768_l1 n bid sArgs (msEb0 sl :: initMSBufs.tail) = some (tgt, s', msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines r 0 rMax 0) a' s' ∧ MsAffSlotsRefines r 0 rMax 0 asl' sl'
  | [], _, _, _, _, sArgs, _, _, sl, hSl, hArgs, hAsl, h => by cases h; exact ⟨0, sArgs, sl, rfl, hSl, hArgs, hAsl⟩
  | .blocks n :: rest, bid, tgt, aArgs, a', sArgs, asl, asl', sl, hSl, hArgs, hAsl, h => by
    unfold msAffRunPlan msAffRunPlanBt at h; cases h1 : msAffRunBlocksBt dec768BlocksTree rMax 0 n bid aArgs asl with | none => rw [h1] at h; cases h | some p =>
    rcases p with ⟨b1, a1, asl1⟩; rw [h1] at h
    obtain ⟨s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunBlocks_sound hr le_rfl hSl hArgs hAsl h1
    obtain ⟨n2, s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffRunPlan_sound hr hSl1 hA1 hAsl1 h
    exact ⟨n + n2, s2, sl2, msRunN_trans hs1 hs2, hSl2, hA2, hAsl2⟩
  | .innerLoop kMax strides bodyLen :: rest, bid, tgt, aArgs, a', sArgs, asl, asl', sl, hSl, hArgs, hAsl, h => by
    unfold msAffRunPlan msAffRunPlanBt at h; split at h; swap; cases h; rename_i hNoK; simp only [Bool.and_eq_true] at hNoK
    cases hAt : attachStrides kMax aArgs strides with | none => rw [hAt] at h; cases h | some kArgs =>
    rw [hAt] at h; dsimp only at h; split at h; swap; cases h; rename_i hWf
    cases hBody : msAffRunBlocksBt dec768BlocksTree rMax kMax (Nat.sub bodyLen 1) bid kArgs asl with | none => rw [hBody] at h; cases h | some pB =>
    rcases pB with ⟨bTail, aTail, aslTail⟩; rw [hBody] at h; dsimp only at h
    cases hEnd : msAffStepBlockBt dec768BlocksTree rMax kMax bTail aTail aslTail with | none => rw [hEnd] at h; cases h | some out =>
    rw [hEnd] at h; cases out with | br _ _ _ | condR _ _ _ _ _ => cases h | condK tB tA fB fA aslEnd =>
    dsimp only at h; split at h; swap; cases h; rename_i hChk; simp only [Bool.and_eq_true, Nat.beq_eq] at hChk
    rcases hChk with ⟨⟨rfl, hSubT⟩, hSubSl⟩
    have hLoop : ∀ (rem : Nat) (k : Nat), k + rem = kMax →
        ∀ {sK : List ExtVal} {slK : List (Nat × MemW × ExtVal)},
        MsSlOk slK → List.Forall₂ (AffVal.Refines r k rMax kMax) kArgs sK → MsAffSlotsRefines r k rMax kMax asl slK →
        ∃ n1 sE slE, msRunN mlkemV5Decaps768_l1 n1 tB sK (msEb0 slK :: initMSBufs.tail) = some (fB, sE, msEb0 slE :: initMSBufs.tail) ∧
          MsSlOk slE ∧ List.Forall₂ (AffVal.Refines r 0 rMax 0) (fA.map (AffVal.substK kMax)) sE ∧ MsAffSlotsRefines r 0 rMax 0 asl slE := by
      intro rem; induction rem with
      | zero =>
        intro k hk sK slK hSlK hAK hAslK; have hkeq : k = kMax := by omega
        subst hkeq
        obtain ⟨s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunBlocks_sound hr le_rfl hSlK hAK hAslK hBody
        obtain ⟨s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffStepBlock_sound hr le_rfl hSl1 hA1 hAsl1 hEnd
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hs2 hA2
        exact ⟨Nat.sub bodyLen 1 + 1, s2, sl2, msRunN_trans hs1 (by simp [msRunN, hs2]), hSl2, forall₂_substK hA2, msAffSlotsRefines_noK_back hNoK.2 (msAffSlotsRefines_sub hSubSl hAsl2)⟩
      | succ rem' ih =>
        intro k hk sK slK hSlK hAK hAslK
        have hkLt : k < kMax := by omega
        have hkne : k ≠ kMax := by omega
        obtain ⟨s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunBlocks_sound hr (Nat.le_of_lt hkLt) hSlK hAK hAslK hBody
        obtain ⟨s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffStepBlock_sound hr (Nat.le_of_lt hkLt) hSl1 hA1 hAsl1 hEnd
        simp only [eq_true hkne, ↓reduceIte] at hs2 hA2
        have hAslNext : MsAffSlotsRefines r (k + 1) rMax kMax asl sl2 :=
          msAffSlotsRefines_noK_any hNoK.2 (msAffSlotsRefines_noK_back hNoK.2 (msAffSlotsRefines_sub hSubSl hAsl2))
        obtain ⟨nR, sE, slE, hsR, hSlE, hAE, hAslE⟩ := ih (k + 1) (by omega) hSl2 (forall₂_sub_shiftK hkLt hWf hSubT hA2) hAslNext
        exact ⟨Nat.sub bodyLen 1 + 1 + nR, sE, slE, msRunN_trans (msRunN_trans hs1 (by simp [msRunN, hs2])) hsR, hSlE, hAE, hAslE⟩
    obtain ⟨n1, sE, slE, hs1, hSlE, hAE, hAslE⟩ := hLoop kMax 0 (Nat.zero_add kMax) hSl (attachStrides_subst0 hNoK.1 hWf hAt hArgs) (msAffSlotsRefines_noK_any hNoK.2 hAsl)
    obtain ⟨n2, s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffRunPlan_sound hr hSlE hAE hAslE h
    exact ⟨n1 + n2, s2, sl2, msRunN_trans hs1 hs2, hSl2, hA2, hAsl2⟩

private inductive TopPlan where
  | straight (p : AffPlan)
  | outerLoop (rMax : Nat) (hdr : BlockId) (rArgs : List AffVal) (body : List AffPlan)

private def msAffRunTopBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : List TopPlan → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots)
  | [], bid, aArgs, asl => some (bid, aArgs, asl)
  | .straight p :: rest, bid, aArgs, asl =>
    match msAffRunPlanBt bt 0 [p] bid aArgs asl with
    | some (b', a', asl') => msAffRunTopBt bt rest b' a' asl'
    | none => none
  | .outerLoop rMax hdr rArgs body :: rest, bid, aArgs, asl =>
    if Nat.beq bid hdr && listEqBy AffVal.sub aArgs (rArgs.map (AffVal.substR 0)) && rArgs.all (AffVal.wf rMax 0) && asl.all (fun p => p.2.noRK) then
      match msAffRunPlanBt bt rMax body hdr rArgs asl with
      | none => none
      | some (bTail, aTail, aslTail) =>
        match msAffStepBlockBt bt rMax 0 bTail aTail aslTail with
        | some (.condR tB tA fB fA aslEnd) =>
          if Nat.beq tB hdr && listEqBy AffVal.sub tA (rArgs.map AffVal.shiftR) && affSlotsSub aslEnd asl then
            msAffRunTopBt bt rest fB (fA.map (AffVal.substR rMax)) asl
          else none
        | _ => none
    else none

private def msAffRunTop : List TopPlan → BlockId → List AffVal → AffSlots → Option (BlockId × List AffVal × AffSlots) :=
  msAffRunTopBt dec768BlocksTree

private theorem forall₂_sub_substR0 {rMax : Nat} {aArgs rArgs : List AffVal} {sArgs : List ExtVal}
    (hWf : rArgs.all (AffVal.wf rMax 0) = true) (hSub : listEqBy AffVal.sub aArgs (rArgs.map (AffVal.substR 0)) = true)
    (hRef : List.Forall₂ (AffVal.Refines 0 0 0 0) aArgs sArgs) : List.Forall₂ (AffVal.Refines 0 0 rMax 0) rArgs sArgs := by
  induction hRef generalizing rArgs with
  | nil => cases rArgs <;> simp [listEqBy] at hSub; exact .nil
  | cons ha _ ih =>
    cases rArgs with | nil => simp [listEqBy] at hSub | cons rb rbs =>
    simp only [List.map_cons, listEqBy, Bool.and_eq_true, List.all_cons] at hSub hWf
    refine .cons ?_ (ih hWf.2 hSub.2)
    have hr0 := AffVal.sub_refines hSub.1 ha
    cases rb with
    | any | val _ => exact hr0
    | u64 ab => simp only [AffVal.wf, Bool.and_eq_true, Nat.blt_eq] at hWf; exact ⟨hWf.1.1, hWf.1.2, by rw [hr0.2.2, Aff.eval_substR]⟩
    | ptr _ ab | ptrPage _ ab | ptrPageOff _ ab => simp only [AffVal.wf] at hWf; exact ⟨hWf.1, by rw [hr0.2, Aff.eval_substR]⟩
    | _ => cases hWf.1

private theorem forall₂_sub_shiftR {r rMax : Nat} {tA rArgs : List AffVal} {sArgs : List ExtVal}
    (hWf : rArgs.all (AffVal.wf rMax 0) = true) (hSub : listEqBy AffVal.sub tA (rArgs.map AffVal.shiftR) = true)
    (hRef : List.Forall₂ (AffVal.Refines r 0 rMax 0) tA sArgs) : List.Forall₂ (AffVal.Refines (r + 1) 0 rMax 0) rArgs sArgs := by
  induction hRef generalizing rArgs with
  | nil => cases rArgs <;> simp [listEqBy] at hSub; exact .nil
  | cons ha _ ih =>
    cases rArgs with | nil => simp [listEqBy] at hSub | cons rb rbs =>
    simp only [List.map_cons, listEqBy, Bool.and_eq_true, List.all_cons] at hSub hWf
    exact .cons (AffVal.sub_shiftR_refines hWf.1 hSub.1 ha) (ih hWf.2 hSub.2)

private theorem forall₂_substR {rMax : Nat} {fA : List AffVal} {sArgs : List ExtVal}
    (hRef : List.Forall₂ (AffVal.Refines rMax 0 rMax 0) fA sArgs) :
    List.Forall₂ (AffVal.Refines 0 0 0 0) (fA.map (AffVal.substR rMax)) sArgs := by
  induction hRef with | nil => exact .nil | cons ha _ ih => exact .cons (AffVal.substR_refines ha) ih

private theorem msAffSlotsRefines_noRK_any {r k rMax kMax r' k' rMax' kMax' : Nat} {asl : AffSlots} {sl : List (Nat × MemW × ExtVal)}
    (hNoRK : asl.all (fun p => p.2.noRK) = true) (hRef : MsAffSlotsRefines r k rMax kMax asl sl) :
    MsAffSlotsRefines r' k' rMax' kMax' asl sl := fun o av hlk => by
  obtain ⟨ev, hEv, hR⟩ := hRef o av hlk
  exact ⟨ev, hEv, AffVal.noRK_refines_any (List.all_eq_true.mp hNoRK (o, av) (affSlotLookup_mem hlk)) hR⟩

private theorem msAffRunTop_sound :
    ∀ {plan : List TopPlan} {bid tgt : BlockId} {aArgs a' : List AffVal} {sArgs : List ExtVal} {asl asl' : AffSlots} {sl : List (Nat × MemW × ExtVal)},
    MsSlOk sl → List.Forall₂ (AffVal.Refines 0 0 0 0) aArgs sArgs → MsAffSlotsRefines 0 0 0 0 asl sl →
    msAffRunTop plan bid aArgs asl = some (tgt, a', asl') →
    ∃ n s' sl', msRunN mlkemV5Decaps768_l1 n bid sArgs (msEb0 sl :: initMSBufs.tail) = some (tgt, s', msEb0 sl' :: initMSBufs.tail) ∧
      MsSlOk sl' ∧ List.Forall₂ (AffVal.Refines 0 0 0 0) a' s' ∧ MsAffSlotsRefines 0 0 0 0 asl' sl'
  | [], _, _, _, _, sArgs, _, _, sl, hSl, hArgs, hAsl, h => by cases h; exact ⟨0, sArgs, sl, rfl, hSl, hArgs, hAsl⟩
  | .straight p :: rest, bid, tgt, aArgs, a', sArgs, asl, asl', sl, hSl, hArgs, hAsl, h => by
    unfold msAffRunTop msAffRunTopBt at h; cases h1 : msAffRunPlanBt dec768BlocksTree 0 [p] bid aArgs asl with | none => rw [h1] at h; cases h | some q =>
    rcases q with ⟨b1, a1, asl1⟩; rw [h1] at h
    obtain ⟨n1, s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunPlan_sound le_rfl hSl hArgs hAsl h1
    obtain ⟨n2, s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffRunTop_sound hSl1 hA1 hAsl1 h
    exact ⟨n1 + n2, s2, sl2, msRunN_trans hs1 hs2, hSl2, hA2, hAsl2⟩
  | .outerLoop rMax hdr rArgs body :: rest, bid, tgt, aArgs, a', sArgs, asl, asl', sl, hSl, hArgs, hAsl, h => by
    unfold msAffRunTop msAffRunTopBt at h; split at h; swap; cases h; rename_i hPre
    simp only [Bool.and_eq_true, Nat.beq_eq] at hPre; rcases hPre with ⟨⟨⟨rfl, hSub0⟩, hWf⟩, hNoRK⟩
    cases hBody : msAffRunPlanBt dec768BlocksTree rMax body bid rArgs asl with | none => rw [hBody] at h; cases h | some pB =>
    rcases pB with ⟨bTail, aTail, aslTail⟩; rw [hBody] at h; dsimp only at h
    cases hEnd : msAffStepBlockBt dec768BlocksTree rMax 0 bTail aTail aslTail with | none => rw [hEnd] at h; cases h | some out =>
    rw [hEnd] at h; cases out with | br _ _ _ | condK _ _ _ _ _ => cases h | condR tB tA fB fA aslEnd =>
    dsimp only at h; split at h; swap; cases h; rename_i hChk; simp only [Bool.and_eq_true, Nat.beq_eq] at hChk
    rcases hChk with ⟨⟨rfl, hSubT⟩, hSubSl⟩
    have hLoop : ∀ (rem : Nat) (r : Nat), r + rem = rMax →
        ∀ {sR : List ExtVal} {slR : List (Nat × MemW × ExtVal)},
        MsSlOk slR → List.Forall₂ (AffVal.Refines r 0 rMax 0) rArgs sR → MsAffSlotsRefines r 0 rMax 0 asl slR →
        ∃ n1 sE slE, msRunN mlkemV5Decaps768_l1 n1 tB sR (msEb0 slR :: initMSBufs.tail) = some (fB, sE, msEb0 slE :: initMSBufs.tail) ∧
          MsSlOk slE ∧ List.Forall₂ (AffVal.Refines 0 0 0 0) (fA.map (AffVal.substR rMax)) sE ∧ MsAffSlotsRefines 0 0 0 0 asl slE := by
      intro rem; induction rem with
      | zero =>
        intro r hr sR slR hSlR hAR hAslR
        have hreq : r = rMax := by omega
        subst hreq
        obtain ⟨n1, s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunPlan_sound le_rfl hSlR hAR hAslR hBody
        obtain ⟨s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffStepBlock_sound le_rfl le_rfl hSl1 hA1 hAsl1 hEnd
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hs2 hA2
        exact ⟨n1 + 1, s2, sl2, msRunN_trans hs1 (by simp [msRunN, hs2]), hSl2, forall₂_substR hA2, msAffSlotsRefines_noRK_any hNoRK (msAffSlotsRefines_sub hSubSl hAsl2)⟩
      | succ rem' ih =>
        intro r hr sR slR hSlR hAR hAslR
        have hrLe : r ≤ rMax := by omega
        have hrne : r ≠ rMax := by omega
        obtain ⟨n1, s1, sl1, hs1, hSl1, hA1, hAsl1⟩ := msAffRunPlan_sound hrLe hSlR hAR hAslR hBody
        obtain ⟨s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffStepBlock_sound hrLe le_rfl hSl1 hA1 hAsl1 hEnd
        simp only [eq_true hrne, ↓reduceIte] at hs2 hA2
        obtain ⟨nR, sE, slE, hsR, hSlE, hAE, hAslE⟩ := ih (r + 1) (by omega) hSl2 (forall₂_sub_shiftR hWf hSubT hA2) (msAffSlotsRefines_noRK_any hNoRK (msAffSlotsRefines_sub hSubSl hAsl2))
        exact ⟨n1 + 1 + nR, sE, slE, msRunN_trans (msRunN_trans hs1 (by simp [msRunN, hs2])) hsR, hSlE, hAE, hAslE⟩
    obtain ⟨n1, sE, slE, hs1, hSlE, hAE, hAslE⟩ := hLoop rMax 0 (Nat.zero_add rMax) hSl (forall₂_sub_substR0 hWf hSub0 hArgs) (msAffSlotsRefines_noRK_any hNoRK hAsl)
    obtain ⟨n2, s2, sl2, hs2, hSl2, hA2, hAsl2⟩ := msAffRunTop_sound hSlE hAE hAslE h
    exact ⟨n1 + n2, s2, sl2, msRunN_trans hs1 hs2, hSl2, hA2, hAsl2⟩

private def affSlotsOfExt : List (Nat × MemW × ExtVal) → AffSlots
  | [] => [] | (o, _, ev) :: rest => (o, AffVal.ofExt ev) :: affSlotsOfExt rest

private def msAffCheckTopBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (plan : List TopPlan) (b0 : BlockId) (a0 : List ExtVal) (sl0 : List (Nat × MemW × ExtVal))
    (b1 : BlockId) (a1 : List ExtVal) (sl1 : List (Nat × MemW × ExtVal)) : Bool :=
  match msAffRunTopBt bt plan b0 (a0.map AffVal.ofExt) (affSlotsOfExt sl0) with
  | some (b', a', asl') =>
    Nat.beq b' b1 && listEqBy AffVal.sub a' (a1.map AffVal.ofExt) &&
    sl1.all fun (o, w, ev) => memWBeq w .w64 && match affSlotLookup o asl' with | some av => AffVal.sub av (AffVal.ofExt ev) | none => false
  | none => false

private def msAffCheckTop (plan : List TopPlan) (b0 : BlockId) (a0 : List ExtVal) (sl0 : List (Nat × MemW × ExtVal))
    (b1 : BlockId) (a1 : List ExtVal) (sl1 : List (Nat × MemW × ExtVal)) : Bool :=
  msAffCheckTopBt dec768BlocksTree plan b0 a0 sl0 b1 a1 sl1

private theorem msAffCheckTop_sound {plan : List TopPlan} {b0 b1 : BlockId} {a0 a1 : List ExtVal} {sl0 sl1 : List (Nat × MemW × ExtVal)}
    (hSl0 : sl0.all (fun s => memWBeq s.2.1 .w64) = true)
    (hSl0Nodup : (sl0.map Prod.fst).Nodup)
    (h : msAffCheckTop plan b0 a0 sl0 b1 a1 sl1 = true) :
    ∃ n, msCheckStep mlkemV5Decaps768_l1 n b0 a0 (msBufsWithSlots sl0) b1 a1 (msBufsWithSlots sl1) = true := by
  have hSlOk0 : MsSlOk sl0 := fun s hs => by have h1 := List.all_eq_true.mp hSl0 s hs; cases hw : s.2.1 <;> simp [hw, memWBeq] at h1 ⊢
  have hArgs0 : List.Forall₂ (AffVal.Refines 0 0 0 0) (a0.map AffVal.ofExt) a0 := by
    clear h; induction a0 with | nil => exact .nil | cons x xs ih => exact .cons (AffVal.ofExt_refines x) ih
  have hSlots0 : MsAffSlotsRefines 0 0 0 0 (affSlotsOfExt sl0) sl0 := by
    clear h; induction sl0 with
    | nil => intro _ _ hlk; cases hlk
    | cons hd tl ih =>
      rcases hd with ⟨o0, w0, ev0⟩
      have hw0 : w0 = .w64 := hSlOk0 (o0, w0, ev0) List.mem_cons_self
      subst hw0; simp only [List.map_cons, List.nodup_cons] at hSl0Nodup
      simp only [List.all_cons, Bool.and_eq_true] at hSl0
      intro o av hlk; simp only [affSlotsOfExt, affSlotLookup] at hlk; split at hlk
      · rename_i heq; cases hlk; rw [Nat.beq_eq.mp heq]; exact ⟨ev0, by simp [lookupSlot], AffVal.ofExt_refines ev0⟩
      · rename_i hne
        obtain ⟨ev, hEv, hR⟩ := ih hSl0.2 hSl0Nodup.2 (fun s hs => hSlOk0 s (List.mem_cons_of_mem _ hs)) o av hlk
        exact ⟨ev, by simp [lookupSlot, hne, hEv], hR⟩
  unfold msAffCheckTop msAffCheckTopBt at h
  cases hrun : msAffRunTopBt dec768BlocksTree plan b0 (a0.map AffVal.ofExt) (affSlotsOfExt sl0) with | none => rw [hrun] at h; cases h | some p =>
  rcases p with ⟨b', a', asl'⟩; rw [hrun] at h; simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨rfl, hSubA⟩, hSubSl⟩
  obtain ⟨n, s', sl', hsRun, _, hA', hAsl'⟩ := msAffRunTop_sound hSlOk0 hArgs0 hSlots0 hrun
  have hExtA : listEqBy extValSub s' a1 = true := by
    clear hrun hSl0 hSl0Nodup hSlOk0 hArgs0 hSlots0 hsRun hAsl' hSubSl
    induction hA' generalizing a1 with
    | nil => cases a1 <;> simp [listEqBy] at hSubA ⊢
    | cons ha _ ih =>
      cases a1 with | nil => simp [listEqBy] at hSubA | cons t ts =>
      simp only [List.map_cons, listEqBy, Bool.and_eq_true] at hSubA ⊢
      exact ⟨AffVal.refines_extValSub hSubA.1 ha, ih hSubA.2⟩
  have hExtSl : slotsSub sl' sl1 = true := by
    unfold slotsSub; rw [List.all_eq_true]; intro s hs; rcases s with ⟨o, w, ev⟩
    have h1 := List.all_eq_true.mp hSubSl (o, w, ev) hs; simp only [Bool.and_eq_true] at h1
    have hw : w = .w64 := by cases w <;> simp [memWBeq] at h1 ⊢
    subst hw; cases hlk : affSlotLookup o asl' with
    | none => rw [hlk] at h1; cases h1.2
    | some av => rw [hlk] at h1; obtain ⟨ev', hEv', hR'⟩ := hAsl' o av hlk; dsimp only; rw [hEv']; exact AffVal.refines_extValSub h1.2 hR'
  have hTailRefl : listEqBy msBufSub initMSBufs.tail initMSBufs.tail = true := by
    have hgo : ∀ l : List ExtBuf, MsRoOk l → listEqBy msBufSub l l = true := fun l => by
      induction l with | nil => intro _; rfl | cons x xs ih =>
        intro hl; have hx := hl x List.mem_cons_self; have hob : optBytesEq x.constBytes x.constBytes = true := by cases x.constBytes <;> simp [optBytesEq]
        simp [listEqBy, msBufSub, msDqEq, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hob, slotsSub, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    exact hgo initMSBufs.tail initMSBufs_tail_roOk
  have hB0 : msBufSub (msEb0 sl') (msEb0 sl1) = true := by
    unfold msBufSub msDqEq optBytesEq; simp only [Nat.beq_refl, show isDfracFull .full = true from rfl, hExtSl]; rfl
  refine ⟨n, ?_⟩; unfold msCheckStep msBufsWithSlots; rw [hsRun]
  simp only [beq_self_eq_true, hExtA, listEqBy, hB0, hTailRefl, Bool.and_self]

private def argsB9Aff : List AffVal :=
  [ .u64 { c := 0, dr := 1, dk := 0 }, .u64 (Aff.const 62209), .ptr 4 (Aff.const 0),
    .ptr 0 { c := 12000, dr := 512, dk := 0 }, .ptr 0 (Aff.const 21096), .ptr 0 (Aff.const 20832), .ptr 0 (Aff.const 25856),
    .u64 (Aff.const 20159), .ptr 0 { c := 3482, dr := 320, dk := 0 }, .ptr 0 (Aff.const 5808),
    .any, .any, .any, .any, .val (.v128 81050410270963436549994084041727#128), .any ]

private def argsB36Aff : List AffVal :=
  [ .u64 { c := 0, dr := 1, dk := 0 }, .ptr 0 { c := 22528, dr := 512, dk := 0 }, .ptr 4 (Aff.const 0),
    .ptr 0 (Aff.const 21096), .ptr 0 (Aff.const 20832), .ptr 0 (Aff.const 25856), .val (.v128 0#128), .any,
    .ptr 4 (Aff.const 134), .any, .any, .any, .any, .ptr 0 { c := 5808, dr := 512, dk := 0 },
    .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any, .any,
    .u64 (Aff.const 62209), .u64 (Aff.const 3329), .ptr 0 (Aff.const 11984) ]

private def planB9ToB32 : List TopPlan := [
  .outerLoop 2 9 argsB9Aff [
    .blocks 1,
    .innerLoop 15 [(1, 20, false), (8, 32, false)] 2,
    .blocks 14,
    .innerLoop 15 [(0, 4, false), (1, 32, false)] 1,
    .blocks 1,
    .innerLoop 15 [(0, 8, false), (1, 32, false)] 1,
    .blocks 2 ] ]

private def planB32ToB44 : List TopPlan := [
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 32, false), (6, 8, false)] 1),
  .straight (.blocks 2),
  .outerLoop 2 36 argsB36Aff [
    .blocks 1,
    .innerLoop 15 [(31, 32, false), (32, 8, false)] 5,
    .blocks 1 ] ]

private def planB44ToB85 : List TopPlan := [
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 32, false), (1, 8, true)] 1),
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 32, false), (1, 4, true)] 1),
  .straight (.blocks 25),
  .straight (.innerLoop 15 [(0, 32, false)] 1),
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 1, false), (1, 32, false)] 1),
  .straight (.blocks 4),
  .straight (.innerLoop 15 [(0, 32, false), (1, 24, false)] 1),
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 32, false), (8, 24, false)] 1),
  .straight (.blocks 1),
  .straight (.innerLoop 15 [(0, 32, false), (1, 24, false)] 1) ]

private theorem of_forceDec768 {P : ProofLib.Arm64.V4.IdxTree V4Block → Bool}
    (h : forceIdxTree dec768BlocksTree P = true) : P dec768BlocksTree = true := by
  rw [forceIdxTree_eq] at h; exact h

private theorem ms_b9_to_b32 :
    msAffCheckTop planB9ToB32 9 (argsB9 0 12000 3482) slotsB9 32 argsB32 slotsB9 = true :=
  of_forceDec768 (P := fun bt => msAffCheckTopBt bt planB9ToB32 9 (argsB9 0 12000 3482) slotsB9 32 argsB32 slotsB9) (by decide +kernel)
private theorem ms_b32_to_b44 :
    msAffCheckTop planB32ToB44 32 argsB32 slotsB9 44 argsB32 slotsB9 = true :=
  of_forceDec768 (P := fun bt => msAffCheckTopBt bt planB32ToB44 32 argsB32 slotsB9 44 argsB32 slotsB9) (by decide +kernel)
private theorem ms_b44_to_b85 :
    msAffCheckTop planB44ToB85 44 argsB32 slotsB9 85 argsB32 slotsB85 = true :=
  of_forceDec768 (P := fun bt => msAffCheckTopBt bt planB44ToB85 44 argsB32 slotsB9 85 argsB32 slotsB85) (by decide +kernel)

/-! ## Section 3: SampleNTT Symbolic Engine & Coinductive Refill Loop (`b85..b223`) -/

private def JumpClosed (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (jump : BlockId → List Val → SepProp) : Prop :=
  ∀ blkId args,
    wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit jump blkId args ⊢
      jump blkId args

/-! ### Section 3.2: Compact 64-bit / 128-bit Symbolic Engine for SampleNTT Glue -/

private inductive S64 where
  | const (v : BitVec 64)
  | lane (st ln : Nat)
  | laneAdd1 (st ln : Nat)
  deriving BEq, DecidableEq, Repr

private abbrev s64Lane (st ln : Nat) : S64 := .lane st ln

private def evalS64 (stFn : Nat → KeccakState) (_rcVal : BitVec 64) : S64 → BitVec 64
  | .const v => v
  | .lane st ln => (stFn st).getD ln 0#64
  | .laneAdd1 st ln => (stFn st).getD ln 0#64 + 1#64

private theorem evalS64_s64Lane {stFn : Nat → KeccakState} {rcVal : BitVec 64}
    {st k : Nat} (_hk : k < 25) :
    evalS64 stFn rcVal (s64Lane st k) = (stFn st).getD k 0#64 := rfl

private theorem array_ofFn_getD {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

/-! ### Section 3.3: 128-bit SIMD Raw-Op Lemmas (on `hi ++ lo`) -/

private theorem bv128_getLsbD_append (hi lo : BitVec 64) (i : Nat) :
    (hi ++ lo).getLsbD i = if i < 64 then lo.getLsbD i else if i < 128 then hi.getLsbD (i - 64) else false := by
  by_cases h128 : i < 128
  · rw [BitVec.getLsbD_append]; by_cases h64 : i < 64 <;> simp [h64, h128]
  · simp [BitVec.getLsbD_of_ge _ i (by omega : 128 ≤ i), show ¬ (i < 64) by omega, h128]

private theorem bv128_truncate64_append (hi lo : BitVec 64) : (hi ++ lo).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64; simp [hi64, bv128_getLsbD_append]

private theorem bv128_zeroExtend_eq_append (lo : BitVec 64) : lo.zeroExtend 128 = 0#64 ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi128; rw [bv128_getLsbD_append]
  by_cases h64 : i < 64
  · simp [BitVec.zeroExtend, h64, hi128]
  · simp [BitVec.zeroExtend, h64, hi128, BitVec.getLsbD_of_ge lo i (by omega)]

private theorem bv128_or_append (aHi aLo bHi bLo : BitVec 64) :
    (aHi ++ aLo) ||| (bHi ++ bLo) = (aHi ||| bHi) ++ (aLo ||| bLo) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi128; simp [bv128_getLsbD_append]; split <;> simp [hi128]

private theorem bv128_mask64_eq : ((1#128 <<< 64) - 1#128) = 0xffffffffffffffff#128 := by decide
private theorem bv128_mask64_append : (0xffffffffffffffff#128 : BitVec 128) = 0#64 ++ BitVec.allOnes 64 := by decide

private theorem bv128_and_mask64 (v : BitVec 128) : v &&& 0xffffffffffffffff#128 = (v.truncate 64).zeroExtend 128 := by
  rw [bv128_mask64_append]; apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [BitVec.getLsbD_and, bv128_getLsbD_append]
  by_cases h64 : i < 64
  · simp [BitVec.truncate, BitVec.zeroExtend, h64, hi128]; intro _; change (BitVec.allOnes 64)[i] = true; exact BitVec.getElem_allOnes i h64
  · simp [BitVec.truncate, BitVec.zeroExtend, h64, hi128]

private theorem bv64_truncate_zeroExtend (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64; simp [BitVec.truncate, BitVec.zeroExtend, hi64]

private theorem bv128_pair_or_shift64 (lo hi : BitVec 128) :
    (0#128 ||| (lo &&& 0xffffffffffffffff#128) <<< 0) ||| (hi &&& 0xffffffffffffffff#128) <<< 64 = hi.truncate 64 ++ lo.truncate 64 := by
  rw [bv128_and_mask64, bv128_and_mask64]; apply BitVec.eq_of_getLsbD_eq; intro i hi128; rw [bv128_getLsbD_append]
  by_cases h64 : i < 64 <;> simp [BitVec.zeroExtend, h64, hi128]

private theorem bv128_ushiftRight_64_and_mask (hi lo : BitVec 64) :
    ((hi ++ lo) >>> 64) &&& 0xffffffffffffffff#128 = hi.zeroExtend 128 := by
  rw [bv128_and_mask64]; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bv128_getLsbD_append]
  simp [hi64, show ¬ (64 + i < 64) by omega, show 64 + i < 128 by omega]

private theorem getSimdLane_64_0 (hi lo : BitVec 64) : AsmCore.getSimdLane (hi ++ lo) 64 0 = lo.zeroExtend 128 := by
  simp only [AsmCore.getSimdLane, Nat.zero_mul, BitVec.ushiftRight_zero, bv128_mask64_eq, bv128_and_mask64, bv128_truncate64_append]

private theorem getSimdLane_64_1 (hi lo : BitVec 64) : AsmCore.getSimdLane (hi ++ lo) 64 1 = hi.zeroExtend 128 := by
  simp only [AsmCore.getSimdLane, Nat.one_mul, bv128_mask64_eq, bv128_ushiftRight_64_and_mask]

private theorem mapSimdLanes_2d (hi lo : BitVec 64) (f : BitVec 128 → BitVec 128) (g : BitVec 64 → BitVec 64)
    (hfg : ∀ x : BitVec 64, (f (x.zeroExtend 128)).truncate 64 = g x) :
    AsmCore.mapSimdLanes true 64 (hi ++ lo) f = g hi ++ g lo := by
  rw [AtomSep.mapSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, bv128_ushiftRight_64_and_mask]
  rw [bv128_and_mask64 (hi ++ lo), bv128_truncate64_append, bv128_pair_or_shift64, hfg lo, hfg hi]

private theorem bv128_eq_of_lane64 {u : BitVec 128} {hi lo : BitVec 64}
    (h0 : AtomSep.Pure.lane64 u 0 = lo) (h1 : AtomSep.Pure.lane64 u 1 = hi) : u = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi128; rw [bv128_getLsbD_append]
  by_cases h64 : i < 64
  · rw [show u.getLsbD i = (AtomSep.Pure.lane64 u 0).getLsbD i by simp [AtomSep.Pure.lane64, h64], h0]; simp [h64]
  · rw [show u.getLsbD i = (AtomSep.Pure.lane64 u 1).getLsbD (i - 64) by
      simp [AtomSep.Pure.lane64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega], h1]; simp [h64, hi128]

private theorem dualLane_eq_append (s0 s1 : KeccakState) (k : Nat) :
    dualLane s0 s1 k = (s1.getD k 0#64) ++ (s0.getD k 0#64) :=
  bv128_eq_of_lane64
    (LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.lane64_dualLane s0 s1 k ⟨0, by decide⟩)
    (LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.lane64_dualLane s0 s1 k ⟨1, by decide⟩)

private theorem simd_eval_0x111 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x111 [.v128 (hi ++ lo)] = some [.int .w64 lo] := by
  have h := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval (cfg := default) (r := 0x111) (by decide) (by decide) [.v128 (hi ++ lo)] [.int .w64 lo]).mp
  rw [ProofLib.Arm64.V4.arm64RawRel_fmovXFromD] at h; exact h ⟨hi ++ lo, rfl, by rw [bv128_truncate64_append]⟩

private theorem simd_eval_0x107 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x107 [.v128 (hi ++ lo)] = some [.int .w64 lo] := by
  have h := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval (cfg := default) (r := 0x107) (by decide) (by decide) [.v128 (hi ++ lo)] [.int .w64 lo]).mp
  have hid : (0x107 : ProofLib.V4.RawId) = (ProofLib.Arm64.V4.SimdRawKey.v128ToScalar .w64).toRawId := rfl
  rw [hid, ProofLib.Arm64.V4.arm64RawRel_v128ToScalar] at h; exact h ⟨hi ++ lo, rfl, by rw [bv128_truncate64_append]⟩

private theorem simd_eval_0x137 (x : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x137 [.int .w64 x] = some [.v128 (x ++ x)] := by
  have h := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval (cfg := default) (r := 0x137) (by decide) (by decide) [.int .w64 x] [.v128 (x ++ x)]).mp
  rw [ProofLib.Arm64.V4.arm64RawRel_of_ge_0x100 _ (by decide)] at h
  have hrep := ProofLib.Arm64.V4.arm64RawSimdRel_simdReplicate true 3#2 x
  have heq : ProofLib.Arm64.V4.simdReplicateVal true 3#2 (x.zeroExtend 128) = x ++ x :=
    mapSimdLanes_2d 0#64 0#64 (fun _ => x.zeroExtend 128) (fun _ => x) fun _ => bv64_truncate_zeroExtend x
  rw [heq] at hrep; exact h hrep

private theorem simd_eval_0x343 (aHi aLo bHi bLo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x343 [.v128 (aHi ++ aLo), .v128 (bHi ++ bLo)] =
      some [.v128 ((aHi ||| bHi) ++ (aLo ||| bLo))] := by
  have hk : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x343 = some (.threeSame true false 2#2 3#5) := by decide
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, hk]; change some [Val.v128 ((aHi ++ aLo) ||| (bHi ++ bLo))] = _; rw [bv128_or_append]

private theorem simd_eval_0x83b (aHi aLo bHi bLo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x83b [.v128 (aHi ++ aLo), .v128 (bHi ++ bLo)] = some [.v128 (bLo ++ aLo)] := by
  have h := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval (cfg := default) (r := 0x83b) (by decide) (by decide) [.v128 (aHi ++ aLo), .v128 (bHi ++ bLo)] [.v128 (bLo ++ aLo)]).mp
  have hid : (0x83b : ProofLib.V4.RawId) = (ProofLib.Arm64.V4.SimdRawKey.permute true 3#2 3#3).toRawId := by decide
  rw [hid, ProofLib.Arm64.V4.arm64RawRel_permute] at h
  refine h ⟨by decide, aHi ++ aLo, bHi ++ bLo, rfl, ?_⟩
  rw [AtomSep.evalSimdPermuteVal_zip1_2d]
  have hL0 : ∀ x y : BitVec 64, AtomSep.Pure.lane64 (x ++ y) 0 = y := fun x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64; simp [AtomSep.Pure.lane64, hi64, bv128_getLsbD_append]
  exact congrArg (fun v => [Val.v128 v]) (bv128_eq_of_lane64 (by simp [AtomSep.Pure.lane64_zip1, hL0]) (by simp [AtomSep.Pure.lane64_zip1, hL0])).symm

private theorem simd_eval_0x83f (aHi aLo bHi bLo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x83f [.v128 (aHi ++ aLo), .v128 (bHi ++ bLo)] = some [.v128 (bHi ++ aHi)] := by
  have h := (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval (cfg := default) (r := 0x83f) (by decide) (by decide) [.v128 (aHi ++ aLo), .v128 (bHi ++ bLo)] [.v128 (bHi ++ aHi)]).mp
  have hid : (0x83f : ProofLib.V4.RawId) = (ProofLib.Arm64.V4.SimdRawKey.permute true 3#2 7#3).toRawId := by decide
  rw [hid, ProofLib.Arm64.V4.arm64RawRel_permute] at h
  refine h ⟨by decide, aHi ++ aLo, bHi ++ bLo, rfl, ?_⟩
  rw [AtomSep.evalSimdPermuteVal_zip2_2d]
  exact congrArg (fun v => [Val.v128 v]) (bv128_eq_of_lane64 (by simp [AtomSep.Pure.lane64_zip2]) (by simp [AtomSep.Pure.lane64_zip2])).symm

private theorem simd_eval_0x8b8 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x8b8 [.v128 (hi ++ lo)] = some [.v128 (0#64 ++ hi)] := by
  have hk : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x8b8 = some (.dupScalar 0x18#5) := by decide
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, hk]
  change some [Val.v128 (AsmCore.getSimdLane (hi ++ lo) 64 1)] = _; rw [getSimdLane_64_1, bv128_zeroExtend_eq_append]

private theorem simd_eval_0x1480 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x1480 [.v128 (hi ++ lo)] = some [.v128 (lo ++ lo)] := by
  have hk : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x1480 = some (.insDup true false 0x08#5 0x0#4) := by decide
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, hk]
  change some [Val.v128 (AsmCore.mapSimdLanes true 64 (0#64 ++ 0#64) (fun _ => AsmCore.getSimdLane (hi ++ lo) 64 0))] = _
  rw [getSimdLane_64_0]; congr 3; exact mapSimdLanes_2d 0#64 0#64 _ (fun _ => lo) fun _ => bv64_truncate_zeroExtend lo

private theorem simd_eval_0x1580 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x1580 [.v128 (hi ++ lo)] = some [.v128 (hi ++ hi)] := by
  have hk : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x1580 = some (.insDup true false 0x18#5 0x0#4) := by decide
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, hk]
  change some [Val.v128 (AsmCore.mapSimdLanes true 64 (0#64 ++ 0#64) (fun _ => AsmCore.getSimdLane (hi ++ lo) 64 1))] = _
  rw [getSimdLane_64_1]; congr 3; exact mapSimdLanes_2d 0#64 0#64 _ (fun _ => hi) fun _ => bv64_truncate_zeroExtend hi

private theorem simd_eval_0x1587 (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x1587 [.v128 (hi ++ lo)] = some [.int .w64 hi] := by
  have hk : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x1587 = some (.insDup true false 0x18#5 0x7#4) := by decide
  simp only [ProofLib.Arm64.V4.arm64RawSimdEval, hk]
  change some [Val.int .w64 ((AsmCore.getSimdLane (hi ++ lo) 64 1).truncate 64)] = _; rw [getSimdLane_64_1, bv64_truncate_zeroExtend]

private theorem simd_eval_0x5ef (hi lo : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 0x5ef [.v128 (hi ++ lo)] =
      some [.v128 ((hi ^^^ 0x8000000000000000#64) ++ (lo ^^^ 0x8000000000000000#64))] := by
  have hKey : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 0x5ef = some (.twoRegMisc true true 3#2 15#5) := by decide
  have hEval : ProofLib.Arm64.V4.evalSimdTwoRegMiscVal true true 3#2 15#5 0#128 (hi ++ lo) =
      some (AsmCore.mapSimdLanes true 64 (hi ++ lo) fun a => a ^^^ 1#128 <<< 63) := by
    simp [ProofLib.Arm64.V4.evalSimdTwoRegMiscVal, AsmCore.evalSimdTwoRegMiscExt, Except.toOption]
  rw [ProofLib.Arm64.V4.arm64RawSimdEval, hKey]
  simp only [show ProofLib.Arm64.V4.simdTwoRegMiscValid true true 3#2 15#5 = true by decide,
    show ProofLib.Arm64.V4.simdTwoRegMiscReadsRd true 15#5 = false by decide,
    Bool.false_eq_true, ↓reduceIte, hEval, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
  congr 1; refine mapSimdLanes_2d hi lo (fun a => a ^^^ 1#128 <<< 63) (fun x => x ^^^ 0x8000000000000000#64) fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    have hbit : ∀ m : Fin 64, ((1#128 <<< 63 : BitVec 128).getLsbD m.1 = (0x8000000000000000#64 : BitVec 64).getLsbD m.1) := by decide
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi64, decide_true, Bool.true_and, show i < 128 by omega, hbit ⟨i, hi64⟩]

private def readW64 (bs : List (BitVec 8)) (off : Nat) : BitVec 64 := (Val.decodeLE .w64 ((bs.drop off).take 8)).asInt .w64
private theorem decodeLE_w64_slice (bs : List (BitVec 8)) (off : Nat) : Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (readW64 bs off) := by simp [readW64, Val.decodeLE, Val.asInt]
private theorem encodeLE_w64_length (x : BitVec 64) : (Val.encodeLE .w64 (.int .w64 x)).length = 8 := by simpa using Val.encodeLE_length .w64 (.int .w64 x)

private theorem decodeLE_w128_slice (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    Val.decodeLE .w128 ((bs.drop off).take 16) = .v128 (readW64 bs (off + 8) ++ readW64 bs off) := by
  have heq : Val.encodeLE .w128 (.v128 (readW64 bs (off + 8) ++ readW64 bs off)) = (bs.drop off).take 16 := by
    rw [ProofLib.V4.L2.encodeLE_w128_append, ← decodeLE_w64_slice, ← decodeLE_w64_slice,
      Val.encodeLE_decodeLE .w64 (by simp; omega), Val.encodeLE_decodeLE .w64 (by simp; omega),
      show (16 : Nat) = 8 + 8 by decide, List.take_add, List.drop_drop]
  have hd := Val.decodeLE_encodeLE (w := .w128) (v := .v128 (readW64 bs (off + 8) ++ readW64 bs off)) rfl
  rwa [heq] at hd

private theorem bv128_extract64_append (hi lo : BitVec 64) : (hi ++ lo).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_extractLsb', bv128_getLsbD_append]
  simp [hi64, show ¬ (64 + i < 64) by omega, show 64 + i < 128 by omega]

private theorem bv128_recombine_lanes (x : BitVec 128) : x.extractLsb' 64 64 ++ x.truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [bv128_getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, BitVec.truncate]
  · simp [h64, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem readW64_writeSlice_eq (bs : List (BitVec 8)) (off : Nat) (x : BitVec 64) (h : off + 8 ≤ bs.length) :
    readW64 (writeSlice bs off (Val.encodeLE .w64 (.int .w64 x))) off = x := by
  have hlen := encodeLE_w64_length x
  have hslice := writeSlice_slice_eq (bs := bs) (patch := Val.encodeLE .w64 (.int .w64 x)) (off := off) (by rw [hlen]; exact h)
  rw [hlen] at hslice
  rw [readW64, hslice, Val.decodeLE_encodeLE .w64 rfl]; rfl

private theorem readW64_writeSlice_disjoint (bs rep : List (BitVec 8)) (off p : Nat)
    (hoff : off + rep.length ≤ bs.length) (hdisj : off + rep.length ≤ p ∨ p + 8 ≤ off) :
    readW64 (writeSlice bs off rep) p = readW64 bs p := by simp only [readW64, writeSlice_slice_disjoint hoff hdisj]

private theorem writeSlice_w128_eq_two_w64 (bs : List (BitVec 8)) (off : Nat) (hi lo : BitVec 64) (h : off + 16 ≤ bs.length) :
    writeSlice bs off (Val.encodeLE .w128 (.v128 (hi ++ lo))) =
      writeSlice (writeSlice bs off (Val.encodeLE .w64 (.int .w64 lo))) (off + 8) (Val.encodeLE .w64 (.int .w64 hi)) := by
  rw [ProofLib.V4.L2.encodeLE_w128_append]
  have hlo := encodeLE_w64_length lo; have hhi := encodeLE_w64_length hi
  simp only [writeSlice, updateBytes, List.length_append, hlo, hhi]
  have ht1 : (bs.take off).length = off := by simp; omega
  have ht2 : (bs.take off ++ Val.encodeLE .w64 (.int .w64 lo) ++ bs.drop (off + 8)).take (off + 8) =
      bs.take off ++ Val.encodeLE .w64 (.int .w64 lo) := by
    rw [List.take_append_of_le_length (by simp [ht1, hlo]), List.take_of_length_le (by simp [ht1, hlo])]
  have hd2 : (bs.take off ++ Val.encodeLE .w64 (.int .w64 lo) ++ bs.drop (off + 8)).drop (off + 8 + 8) = bs.drop (off + 16) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [ht1, hlo]), List.nil_append, List.length_append, ht1, hlo,
      show off + 8 + 8 - (off + 8) = 8 by omega, List.drop_drop, show off + 8 + 8 = off + 16 by omega]
  rw [ht2, hd2]; simp only [List.append_assoc, show 8 + 8 = 16 by decide]

private inductive S64Val where
  | any
  | ptr (buf : Nat) (off : Nat)
  | s64 (e : S64)
  deriving BEq, DecidableEq, Repr

private inductive SVal where
  | any
  | val (v : Val)
  | ptr (buf : Nat) (off : Nat)
  | ptrPage (buf : Nat) (off : Nat)
  | ptrPageOff (buf : Nat) (off : Nat)
  | w64 (e : S64)
  | v128 (hi lo : S64Val)
  deriving BEq, DecidableEq, Repr

private def s64Beq : S64 → S64 → Bool
  | .const a, .const b => Nat.beq a.toNat b.toNat | .lane s1 k1, .lane s2 k2 => Nat.beq s1 s2 && Nat.beq k1 k2
  | .laneAdd1 s1 k1, .laneAdd1 s2 k2 => Nat.beq s1 s2 && Nat.beq k1 k2 | _, _ => false
private theorem s64Beq_sound {a b : S64} (h : s64Beq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [s64Beq, Bool.and_eq_true, Nat.beq_eq] at h ⊢ <;>
    first | (cases h; done) | exact congrArg S64.const (BitVec.eq_of_toNat_eq h) | exact congrArg₂ S64.lane h.1 h.2 | exact congrArg₂ S64.laneAdd1 h.1 h.2
private def s64ValBeq : S64Val → S64Val → Bool
  | .any, .any => true | .ptr b1 o1, .ptr b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2 | .s64 a, .s64 b => s64Beq a b | _, _ => false
private theorem s64ValBeq_sound {a b : S64Val} (h : s64ValBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [s64ValBeq, Bool.and_eq_true, Nat.beq_eq] at h ⊢ <;> first | (cases h; done) | exact congrArg₂ S64Val.ptr h.1 h.2 | exact congrArg S64Val.s64 (s64Beq_sound h)
private def sValBeq : SVal → SVal → Bool
  | .any, .any => true | .val a, .val b => valEq a b | .ptr b1 o1, .ptr b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2
  | .ptrPage b1 o1, .ptrPage b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2 | .ptrPageOff b1 o1, .ptrPageOff b2 o2 => Nat.beq b1 b2 && Nat.beq o1 o2
  | .w64 a, .w64 b => s64Beq a b | .v128 h1 l1, .v128 h2 l2 => s64ValBeq h1 h2 && s64ValBeq l1 l2 | _, _ => false
private theorem sValBeq_sound {a b : SVal} (h : sValBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [sValBeq, Bool.and_eq_true, Nat.beq_eq] at h ⊢ <;>
    first | (cases h; done) | exact congrArg SVal.val (valEq_sound h) | exact congrArg₂ SVal.ptr h.1 h.2 | exact congrArg₂ SVal.ptrPage h.1 h.2
          | exact congrArg₂ SVal.ptrPageOff h.1 h.2 | exact congrArg SVal.w64 (s64Beq_sound h) | exact congrArg₂ SVal.v128 (s64ValBeq_sound h.1) (s64ValBeq_sound h.2)

private abbrev SSlots := List (Nat × S64Val)
private def sSlotsGet : SSlots → Nat → S64Val | [], _ => .any | (k, v) :: rest, off => if Nat.beq k off then v else sSlotsGet rest off
private def sSlotsDropRange (slots : SSlots) (lo hi : Nat) : SSlots := slots.filter fun (k, _) => Nat.ble (Nat.add k 8) lo || Nat.ble hi k
private def sSlotsSet64 (slots : SSlots) (off : Nat) (v : S64Val) : SSlots :=
  let rest := sSlotsDropRange slots off (Nat.add off 8); match v with | .any => rest | _ => (off, v) :: rest

private theorem sSlotsGet_dropRange_eq (slots : SSlots) (lo hi p : Nat) :
    sSlotsGet (sSlotsDropRange slots lo hi) p = if p + 8 ≤ lo ∨ hi ≤ p then sSlotsGet slots p else .any := by
  induction slots with | nil => simp [sSlotsDropRange, sSlotsGet] | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; simp only [sSlotsDropRange] at ih ⊢; rw [List.filter_cons]
    by_cases hkeep : k + 8 ≤ lo ∨ hi ≤ k
    · have hkB : (Nat.ble (Nat.add k 8) lo || Nat.ble hi k) = true := by simp only [Bool.or_eq_true, Nat.ble_eq]; exact hkeep
      simp only [hkB, ↓reduceIte, sSlotsGet]; by_cases hkp : k = p
      · subst hkp; simp [hkeep]
      · simpa [Bool.eq_false_iff.mpr fun h0 => hkp (Nat.beq_eq.mp h0)] using ih
    · have hkB : (Nat.ble (Nat.add k 8) lo || Nat.ble hi k) = false := Bool.eq_false_iff.mpr fun h0 => hkeep (by simpa [Bool.or_eq_true, Nat.ble_eq] using h0)
      simp only [hkB, Bool.false_eq_true, ↓reduceIte, ih]; by_cases hkp : k = p
      · subst hkp; simp [hkeep]
      · simp [sSlotsGet, Bool.eq_false_iff.mpr fun h0 => hkp (Nat.beq_eq.mp h0)]

private theorem sSlotsGet_dropRange {slots : SSlots} {lo hi p : Nat} (h : sSlotsGet (sSlotsDropRange slots lo hi) p ≠ .any) :
    (p + 8 ≤ lo ∨ hi ≤ p) ∧ sSlotsGet (sSlotsDropRange slots lo hi) p = sSlotsGet slots p := by
  rw [sSlotsGet_dropRange_eq] at h ⊢; by_cases hp : p + 8 ≤ lo ∨ hi ≤ p
  · exact ⟨hp, by simp only [hp, ↓reduceIte]⟩
  · simp only [hp, ↓reduceIte] at h; exact absurd rfl h

private theorem sSlotsGet_set64_ne {slots : SSlots} {off p : Nat} {v : S64Val}
    (hne : p ≠ off) (h : sSlotsGet (sSlotsSet64 slots off v) p ≠ .any) :
    (p + 8 ≤ off ∨ off + 8 ≤ p) ∧ sSlotsGet (sSlotsSet64 slots off v) p = sSlotsGet slots p := by
  unfold sSlotsSet64 at h ⊢
  have hnb : Nat.beq off p = false := by rw [Bool.eq_false_iff]; intro h0; exact hne (Nat.beq_eq.mp h0).symm
  cases v with
  | any => exact sSlotsGet_dropRange h
  | ptr _ _ | s64 _ => simp only [sSlotsGet, hnb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact sSlotsGet_dropRange h

private theorem sSlotsGet_set64_eq {slots : SSlots} {off : Nat} {v : S64Val} :
    sSlotsGet (sSlotsSet64 slots off v) off = v := by
  unfold sSlotsSet64
  cases v with
  | any => by_contra hne; have ⟨hd, _⟩ := sSlotsGet_dropRange hne; simp only [Nat.add_eq] at hd; omega
  | ptr _ _ | s64 _ => simp [sSlotsGet]

private def sValToS64Val : SVal → S64Val
  | .ptr b o => .ptr b o
  | .w64 e => .s64 e
  | .val (.int .w64 x) => .s64 (.const x)
  | _ => .any

private def s64ValToSVal : S64Val → SVal
  | .any => .any
  | .ptr b o => .ptr b o
  | .s64 e => .w64 e

private def sValToConcrete? : SVal → Option Val
  | .val cv => some cv
  | .w64 (.const x) => some (.int .w64 x)
  | .v128 (.s64 (.const hi)) (.s64 (.const lo)) => some (.v128 (hi ++ lo))
  | _ => none

private def valToSVal : Val → SVal
  | .int .w64 x => .w64 (.const x)
  | .v128 v => .v128 (.s64 (.const (v.extractLsb' 64 64))) (.s64 (.const (v.truncate 64)))
  | cv => .val cv

private def sValToConcreteList? : List SVal → Option (List Val)
  | [] => some []
  | x :: xs =>
    match sValToConcrete? x, sValToConcreteList? xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

private def sEvalPureFallback (op : CorePureOp) (ins : List SVal) : SVal :=
  match sValToConcreteList? ins with
  | some cIns =>
    match op with
    | .allocaAddr _ _ | .symAddr _ _ | .tlsBase => .any
    | _ => valToSVal (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 op cIns)
  | none => .any

private def sEvalPure (op : CorePureOp) (ins : List SVal) : SVal :=
  match op with
  | .const .w64 v => match ins with | [] => .w64 (.const v) | _ => sEvalPureFallback op ins
  | .const w v => match ins with | [] => .val (.int w v) | _ => sEvalPureFallback op ins
  | .const128 v =>
    match ins with
    | [] => .v128 (.s64 (.const (v.extractLsb' 64 64))) (.s64 (.const (v.truncate 64)))
    | _ => sEvalPureFallback op ins
  | .constBool b => match ins with | [] => .val (.bool b) | _ => sEvalPureFallback op ins
  | .allocaAddr 0 off => match ins with | [] => if 0 ≤ off then .ptr 0 off.toNat else .any | _ => .any
  | .symAddr s 0 =>
    match ins with
    | [] =>
      match s with
      | 20 => .ptr 2 0 | 21 => .ptr 3 0 | 22 => .ptr 4 0 | 23 => .ptr 5 0 | _ => .any
    | _ => .any
  | .bin .add .w64 =>
    match ins with
    | [.ptr b off, .w64 (.const k)] => if Nat.blt k.toNat 0x8000000000000000 then .ptr b (Nat.add off k.toNat) else .any
    | [.w64 (.const k), .ptr b off] => if Nat.blt k.toNat 0x8000000000000000 then .ptr b (Nat.add off k.toNat) else .any
    | [.ptrPage b off, .ptrPageOff b' off'] => if Nat.beq b b' && Nat.beq off off' then .ptr b off else .any
    | [.ptrPageOff b' off', .ptrPage b off] => if Nat.beq b b' && Nat.beq off off' then .ptr b off else .any
    | [.w64 (.lane st ln), .w64 (.const k)] => if Nat.beq k.toNat 1 then .w64 (.laneAdd1 st ln) else sEvalPureFallback op ins
    | _ => sEvalPureFallback op ins
  | .bin .and .w64 =>
    match ins with
    | [.ptr b off, .w64 (.const 0xfffffffffffff000#64)] => .ptrPage b off
    | [.w64 (.const 0xfffffffffffff000#64), .ptr b off] => .ptrPage b off
    | [.ptr b off, .w64 (.const 0xfff#64)] => .ptrPageOff b off
    | [.w64 (.const 0xfff#64), .ptr b off] => .ptrPageOff b off
    | _ => sEvalPureFallback op ins
  | .bin .or .w64 =>
    match ins with
    | [.w64 (.const 0#64), x] =>
      match x with | .ptr _ _ | .w64 _ => x | _ => sEvalPureFallback op ins
    | [x, .w64 (.const 0#64)] =>
      match x with | .ptr _ _ | .w64 _ => x | _ => sEvalPureFallback op ins
    | [.ptr 0 o, .w64 (.const k)] =>
      if Nat.beq (Nat.mod o 16) 0 && Nat.blt k.toNat 16 then .ptr 0 (Nat.add o k.toNat) else sEvalPureFallback op ins
    | [.w64 (.const k), .ptr 0 o] =>
      if Nat.beq (Nat.mod o 16) 0 && Nat.blt k.toNat 16 then .ptr 0 (Nat.add o k.toNat) else sEvalPureFallback op ins
    | _ => sEvalPureFallback op ins
  | .insertLane128 loBit width =>
    if Nat.beq loBit 64 && Nat.beq width 64 then match ins with | [.v128 _ lo, .v128 _ blo] => .v128 blo lo | _ => sEvalPureFallback op ins
    else if Nat.beq loBit 0 && Nat.beq width 64 then match ins with | [.v128 hi _, .v128 _ blo] => .v128 hi blo | _ => sEvalPureFallback op ins
    else sEvalPureFallback op ins
  | _ => sEvalPureFallback op ins

private def sEvalRawFallback (id : ProofLib.V4.RawId) (ins : List SVal) : Option SVal :=
  match sValToConcreteList? ins with
  | some cIns =>
    if Nat.ble 0x100 id && !Nat.beq id 0x118 then
      match ProofLib.Arm64.V4.arm64RawSimdEval id cIns with
      | some [v] => some (valToSVal v)
      | _ => none
    else none
  | none => none

private def sEvalRaw (id : ProofLib.V4.RawId) (ins : List SVal) : Option SVal :=
  match id, ins with
  | 0x111, [.v128 _ lo] => some (s64ValToSVal lo)
  | 0x107, [.v128 _ lo] => some (s64ValToSVal lo)
  | 0x137, [.w64 e] => some (.v128 (.s64 e) (.s64 e))
  | 0x137, [.ptr b o] => some (.v128 (.ptr b o) (.ptr b o))
  | 0x137, [.val (.int .w64 x)] => some (.v128 (.s64 (.const x)) (.s64 (.const x)))
  | 0x343, [.v128 aHi aLo, .v128 bHi bLo] =>
    if s64ValBeq aHi bHi && s64ValBeq aLo bLo then some (.v128 aHi aLo) else none
  | 0x5ef, [.v128 (.s64 (.const hi)) (.s64 (.const lo))] =>
    some (.v128 (.s64 (.const (hi ^^^ 0x8000000000000000#64))) (.s64 (.const (lo ^^^ 0x8000000000000000#64))))
  | 0x83b, [.v128 _ aLo, .v128 _ bLo] => some (.v128 bLo aLo)
  | 0x83f, [.v128 aHi _, .v128 bHi _] => some (.v128 bHi aHi)
  | 0x8b8, [.v128 hi _] => some (.v128 (.s64 (.const 0#64)) hi)
  | 0x1480, [.v128 _ lo] => some (.v128 lo lo)
  | 0x1580, [.v128 hi _] => some (.v128 hi hi)
  | 0x1587, [.v128 hi _] => some (s64ValToSVal hi)
  | _, _ => sEvalRawFallback id ins

private def sLoadOp (w : MemW) (addr : SVal) (slots : SSlots) : Option SVal :=
  match w, addr with
  | .w64, .ptr 0 off => if Nat.ble (Nat.add off 8) 25792 then some (s64ValToSVal (sSlotsGet slots off)) else none
  | .w128, .ptr 0 off => if Nat.ble (Nat.add off 16) 25792 then some (.v128 (sSlotsGet slots (Nat.add off 8)) (sSlotsGet slots off)) else none
  | .w128, .ptr 1 2304 => some (.v128 (.s64 (s64Lane 0 1)) (.s64 (s64Lane 0 0)))
  | .w128, .ptr 1 2320 => some (.v128 (.s64 (s64Lane 0 3)) (.s64 (s64Lane 0 2)))
  | .w128, .ptr 3 0 =>
    some (.v128 (.s64 (.const (readW64 libcrux_ml_kem_cst16_off430Atom.bytes 8)))
                (.s64 (.const (readW64 libcrux_ml_kem_cst16_off430Atom.bytes 0))))
  | .w128, .ptr 4 0 =>
    some (.v128 (.s64 (.const (readW64 libcrux_ml_kem_cst16_off450Atom.bytes 8)))
                (.s64 (.const (readW64 libcrux_ml_kem_cst16_off450Atom.bytes 0))))
  | .w128, .ptr 5 0 =>
    some (.v128 (.s64 (.const (readW64 libcrux_ml_kem_cst16_off440Atom.bytes 8)))
                (.s64 (.const (readW64 libcrux_ml_kem_cst16_off440Atom.bytes 0))))
  | _, _ => none

private def sStoreOp (w : MemW) (addr val : SVal) (slots : SSlots) : Option SSlots :=
  match w, addr with
  | .w64, .ptr 0 off => if Nat.ble (Nat.add off 8) 25792 then some (sSlotsSet64 slots off (sValToS64Val val)) else none
  | .w128, .ptr 0 off =>
    if Nat.ble (Nat.add off 16) 25792 then
      match val with
      | .v128 hi lo => some (sSlotsSet64 (sSlotsSet64 slots off lo) (Nat.add off 8) hi)
      | .val (.v128 v) =>
        some (sSlotsSet64 (sSlotsSet64 slots off (.s64 (.const (v.truncate 64))))
                          (Nat.add off 8) (.s64 (.const (v.extractLsb' 64 64))))
      | .any => some (sSlotsSet64 (sSlotsSet64 slots off .any) (Nat.add off 8) .any)
      | _ => none
    else none
  | _, _ => none

private def sStepOp (op : Op) (env : List SVal) (slots : SSlots) : Option (List SVal × SSlots) :=
  match op with
  | .pure p args =>
    some (sEvalPure p (args.map fun i => env.getD i .any) :: env, slots)
  | .load w addrVar =>
    match sLoadOp w (env.getD addrVar .any) slots with
    | some v => some (v :: env, slots)
    | none => none
  | .store w addrVar valVar =>
    match sStoreOp w (env.getD addrVar .any) (env.getD valVar .any) slots with
    | some slots' => some (env, slots')
    | none => none
  | .isaRaw id args =>
    match sEvalRaw id (args.map fun i => env.getD i .any) with
    | some out => some (out :: env, slots)
    | none => none
  | .call 0 1 [dstV, srcV, lenV] =>
    match env.getD dstV .any, env.getD srcV .any, env.getD lenV .any with
    | .ptr 0 dOff, .ptr 0 sOff, .w64 (.const l) =>
      let n := l.toNat
      if Nat.ble (Nat.add dOff n) 25792 && Nat.ble (Nat.add sOff n) 25792 &&
         (Nat.ble (Nat.add dOff n) sOff || Nat.ble (Nat.add sOff n) dOff) then
        some (.ptr 0 dOff :: env, sSlotsDropRange slots dOff (Nat.add dOff n))
      else none
    | _, _, _ => none
  | .call 1 1 [dstV, byteV, lenV] =>
    match env.getD dstV .any, env.getD byteV .any, env.getD lenV .any with
    | .ptr 0 dOff, .w64 _, .w64 (.const l) =>
      let n := l.toNat
      if Nat.ble (Nat.add dOff n) 25792 then some (.ptr 0 dOff :: env, sSlotsDropRange slots dOff (Nat.add dOff n)) else none
    | _, _, _ => none
  | _ => none

private def sStepOps (ops : List Op) (env : List SVal) (slots : SSlots) : Option (List SVal × SSlots) :=
  match ops with
  | [] => some (env, slots)
  | op :: rest =>
    match sStepOp op env slots with
    | some (env', slots') => sStepOps rest env' slots'
    | none => none

private inductive SBlockOut where
  | jump (tgt : BlockId) (args : List SVal) (slots : SSlots)
  deriving BEq, DecidableEq, Repr

private def sGather (env : List SVal) (vars : List Nat) : List SVal :=
  vars.map fun i => env.getD i .any

private def sStepBlock (blkId : BlockId) (args : List SVal) (slots : SSlots) : Option SBlockOut :=
  match mlkemV5Decaps768_l1.blocks[blkId]? with
  | none => none
  | some blk =>
    match sStepOps blk.ops args.reverse slots with
    | none => none
    | some (env', slots') =>
      match blk.term with
      | .br tgt tArgs => some (.jump tgt (sGather env' tArgs) slots')
      | .condBr c tBlk tArgs fBlk fArgs =>
        match env'.getD c .any with
        | .val (.bool true) => some (.jump tBlk (sGather env' tArgs) slots')
        | .val (.bool false) => some (.jump fBlk (sGather env' fArgs) slots')
        | _ => none
      | _ => none

private def sRunN : Nat → BlockId → List SVal → SSlots → Option SBlockOut
  | 0, blkId, args, slots => some (.jump blkId args slots)
  | n + 1, blkId, args, slots =>
    match sStepBlock blkId args slots with
    | some (.jump tgt args' slots') => sRunN n tgt args' slots'
    | none => none

private def strictS64Val {β : Type} (v : S64Val) (k : S64Val → β) : β :=
  match v with | .any => k .any | .ptr b o => k (.ptr b o) | .s64 (.const x) => k (.s64 (.const x)) | .s64 (.lane s l) => k (.s64 (.lane s l)) | .s64 (.laneAdd1 s l) => k (.s64 (.laneAdd1 s l))
private theorem strictS64Val_eq {β : Type} (v : S64Val) (k : S64Val → β) : strictS64Val v k = k v := by cases v with | s64 e => cases e <;> rfl | _ => rfl
private def strictSVal {β : Type} (v : SVal) (k : SVal → β) : β :=
  match v with
  | .any => k .any | .val x => k (.val x) | .ptr b o => k (.ptr b o) | .ptrPage b o => k (.ptrPage b o) | .ptrPageOff b o => k (.ptrPageOff b o)
  | .w64 (.const x) => k (.w64 (.const x)) | .w64 (.lane s l) => k (.w64 (.lane s l)) | .w64 (.laneAdd1 s l) => k (.w64 (.laneAdd1 s l)) | .v128 hi lo => strictS64Val hi fun hi' => strictS64Val lo fun lo' => k (.v128 hi' lo')
private theorem strictSVal_eq {β : Type} (v : SVal) (k : SVal → β) : strictSVal v k = k v := by cases v with | w64 e => cases e <;> rfl | v128 _ _ => simp only [strictSVal, strictS64Val_eq] | _ => rfl
private def s64Opt : S64Val → Option S64Val | .any => none | v => some v
private def sTrieGet (t : NatTrie S64Val) (off : Nat) : S64Val := if Nat.beq (Nat.land off 7) 0 then (t.get? (Nat.shiftRight off 3)).getD .any else .any
private def sTrieDropRange (t : NatTrie S64Val) (lo hi : Nat) : NatTrie S64Val := t.filterKey fun q => Nat.ble (Nat.add (Nat.shiftLeft q 3) 8) lo || Nat.ble hi (Nat.shiftLeft q 3)
private def sTrieSet64? (t : NatTrie S64Val) (off : Nat) (v : S64Val) : Option (NatTrie S64Val) :=
  if Nat.beq (Nat.land off 7) 0 then strictS64Val v fun v' =>
    MlKemV5RejKeccak.forceTrie (t.set (Nat.shiftRight off 3) (s64Opt v')) fun t' => some t'
  else none
private def sTrieOfSlotsAux? : SSlots → NatTrie S64Val → Option (NatTrie S64Val)
  | [], acc => some acc
  | (k, v) :: rest, acc =>
    if Nat.beq (Nat.land k 7) 0 then
      MlKemV5RejKeccak.forceTrie (acc.set (Nat.shiftRight k 3) (s64Opt v)) fun acc' =>
        sTrieOfSlotsAux? rest acc'
    else none
private def sTrieOfSlots? (sl : SSlots) : Option (NatTrie S64Val) := sTrieOfSlotsAux? sl.reverse .empty
private def STrieEquiv (t : NatTrie S64Val) (sl : SSlots) : Prop := ∀ off, sTrieGet t off = sSlotsGet sl off
private theorem st_congr {α : Type} (f : (Nat → S64Val) → α) {t : NatTrie S64Val} {sl : SSlots} (h : STrieEquiv t sl) : f (sTrieGet t) = f (sSlotsGet sl) := congrArg f (funext h)

private theorem sTrieGet_set (t : NatTrie S64Val) {off : Nat} (hm : off % 8 = 0) (v : S64Val) (p : Nat) :
    sTrieGet (t.set (Nat.shiftRight off 3) (s64Opt v)) p = if p = off then v else sTrieGet t p := by
  unfold sTrieGet; by_cases hp : p = off
  · subst hp; have hb : Nat.beq (Nat.land p 7) 0 = true := Nat.beq_eq.mpr (by rw [nat_land7_eq]; exact hm); simp only [hb, ↓reduceIte, NatTrie.get?_set]; cases v <;> rfl
  · by_cases hpm : p % 8 = 0
    · have hdn : Nat.shiftRight p 3 ≠ Nat.shiftRight off 3 := fun hd => hp (by rw [nat_shr3_eq, nat_shr3_eq] at hd; omega)
      have hb : Nat.beq (Nat.land p 7) 0 = true := Nat.beq_eq.mpr (by rw [nat_land7_eq]; exact hpm); simp only [hb, ↓reduceIte, NatTrie.get?_set, hdn, hp]
    · have hb : Nat.beq (Nat.land p 7) 0 = false := Bool.eq_false_iff.mpr fun h0 => hpm (by rw [← nat_land7_eq]; exact Nat.beq_eq.mp h0); simp only [hb, Bool.false_eq_true, ↓reduceIte, hp]

private theorem sTrieEquiv_dropRange {t : NatTrie S64Val} {sl : SSlots} (h : STrieEquiv t sl) (lo hi : Nat) :
    STrieEquiv (sTrieDropRange t lo hi) (sSlotsDropRange sl lo hi) := by
  intro off; rw [sSlotsGet_dropRange_eq]; unfold sTrieGet sTrieDropRange; have hoff := h off; unfold sTrieGet at hoff
  by_cases hm : off % 8 = 0
  · have hb : Nat.beq (Nat.land off 7) 0 = true := Nat.beq_eq.mpr (by rw [nat_land7_eq]; exact hm); simp only [hb, ↓reduceIte] at hoff; simp only [hb, ↓reduceIte, NatTrie.get?_filterKey]
    by_cases hd : off + 8 ≤ lo ∨ hi ≤ off
    · have hp : (Nat.ble (Nat.add (Nat.shiftLeft (Nat.shiftRight off 3) 3) 8) lo || Nat.ble hi (Nat.shiftLeft (Nat.shiftRight off 3) 3)) = true := by
        simp only [Bool.or_eq_true, Nat.ble_eq, nat_shl3_eq, nat_shr3_eq]; change 8 * (off / 8) + 8 ≤ lo ∨ hi ≤ 8 * (off / 8); omega
      simp only [hp, hd, ↓reduceIte, hoff]
    · have hp : (Nat.ble (Nat.add (Nat.shiftLeft (Nat.shiftRight off 3) 3) 8) lo || Nat.ble hi (Nat.shiftLeft (Nat.shiftRight off 3) 3)) = false :=
        Bool.eq_false_iff.mpr fun hp => by simp only [Bool.or_eq_true, Nat.ble_eq, nat_shl3_eq, nat_shr3_eq] at hp; change 8 * (off / 8) + 8 ≤ lo ∨ hi ≤ 8 * (off / 8) at hp; omega
      simp only [hp, hd, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
  · have hb : Nat.beq (Nat.land off 7) 0 = false := Bool.eq_false_iff.mpr fun h0 => hm (by rw [← nat_land7_eq]; exact Nat.beq_eq.mp h0); simp only [hb, Bool.false_eq_true, ↓reduceIte] at hoff ⊢; split <;> [exact hoff; rfl]

private theorem sTrieEquiv_set64 {t t' : NatTrie S64Val} {sl : SSlots} {off : Nat} {v : S64Val}
    (h : STrieEquiv t sl) (hSet : sTrieSet64? t off v = some t') : STrieEquiv t' (sSlotsSet64 sl off v) := by
  unfold sTrieSet64? at hSet; split at hSet; swap; cases hSet
  rename_i hmod; have hm : off % 8 = 0 := by rw [← nat_land7_eq]; exact Nat.beq_eq.mp hmod
  rw [strictS64Val_eq, forceTrie_eq] at hSet; cases hSet
  intro p; rw [sTrieGet_set t hm]; by_cases hp : p = off
  · subst hp; simp only [↓reduceIte, sSlotsGet_set64_eq]
  · simp only [hp, ↓reduceIte, h p]
    have hR : sSlotsGet (sSlotsSet64 sl off v) p = if p + 8 ≤ off ∨ off + 8 ≤ p then sSlotsGet sl p else .any := by
      unfold sSlotsSet64; cases v with
      | any => exact sSlotsGet_dropRange_eq sl off (off + 8) p
      | _ => simp only [sSlotsGet, Bool.eq_false_iff.mpr fun h0 => hp (Nat.beq_eq.mp h0).symm, Bool.false_eq_true, ↓reduceIte]; exact sSlotsGet_dropRange_eq sl off (off + 8) p
    rw [hR]; by_cases hpm : p % 8 = 0
    · simp only [show p + 8 ≤ off ∨ off + 8 ≤ p by omega, ↓reduceIte]
    · have h0 := h p; unfold sTrieGet at h0; have hb : Nat.beq (Nat.land p 7) 0 = false := Bool.eq_false_iff.mpr fun h1 => hpm (by rw [← nat_land7_eq]; exact Nat.beq_eq.mp h1); simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0; rw [← h0]; split <;> rfl

private theorem sTrieEquiv_ofSlotsAux? :
    ∀ {xs sl0 : SSlots} {acc t : NatTrie S64Val}, STrieEquiv acc sl0 → sTrieOfSlotsAux? xs acc = some t → STrieEquiv t (xs.reverse ++ sl0)
  | [], _, _, _, hAcc, h => by cases h; exact hAcc
  | (k, v) :: rest, sl0, acc, t, hAcc, h => by
    unfold sTrieOfSlotsAux? at h; split at h; swap; cases h
    rename_i hmod; rw [forceTrie_eq] at h
    have hm : k % 8 = 0 := by rw [← nat_land7_eq]; exact Nat.beq_eq.mp hmod
    have hAcc1 : STrieEquiv (acc.set (Nat.shiftRight k 3) (s64Opt v)) ((k, v) :: sl0) := by
      intro p; rw [sTrieGet_set acc hm v p, hAcc p]; by_cases hp : p = k
      · subst hp; simp [sSlotsGet]
      · simp only [sSlotsGet, hp, Bool.eq_false_iff.mpr fun h0 => hp (Nat.beq_eq.mp h0).symm, ↓reduceIte, Bool.false_eq_true]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using sTrieEquiv_ofSlotsAux? hAcc1 h

private theorem sTrieEquiv_ofSlots? {sl : SSlots} {t : NatTrie S64Val} (h : sTrieOfSlots? sl = some t) : STrieEquiv t sl := by
  have hEmpty : STrieEquiv (.empty : NatTrie S64Val) [] := fun _ => by unfold sTrieGet sSlotsGet; split <;> rfl
  unfold sTrieOfSlots? at h
  simpa only [List.reverse_reverse, List.append_nil] using sTrieEquiv_ofSlotsAux? hEmpty h
private def sLoadOpFast (w : MemW) (addr : SVal) (t : NatTrie S64Val) : Option SVal := match w, addr with
  | .w64, .ptr 0 off => if Nat.ble (Nat.add off 8) 25792 then some (s64ValToSVal (sTrieGet t off)) else none
  | .w128, .ptr 0 off => if Nat.ble (Nat.add off 16) 25792 then some (.v128 (sTrieGet t (Nat.add off 8)) (sTrieGet t off)) else none | _, _ => sLoadOp w addr []
private theorem sLoadOpFast_eq {t : NatTrie S64Val} {sl : SSlots} (h : STrieEquiv t sl) (w : MemW) (addr : SVal) : sLoadOpFast w addr t = sLoadOp w addr sl := by
  cases w <;> cases addr <;> try rfl
  all_goals rename_i b off; match b with
    | 0 => simp only [sLoadOpFast, sLoadOp, funext h]
    | 1 => by_cases h1 : off = 2304; { subst h1; rfl }; by_cases h2 : off = 2320; { subst h2; rfl }; simp [sLoadOpFast, sLoadOp, h1, h2]
    | 3 | 4 | 5 => cases off <;> rfl | 2 | _ + 6 => rfl
private def sStoreOpFast (w : MemW) (addr val : SVal) (t : NatTrie S64Val) : Option (NatTrie S64Val) := match w, addr with
  | .w64, .ptr 0 off => if Nat.ble (Nat.add off 8) 25792 then sTrieSet64? t off (sValToS64Val val) else none
  | .w128, .ptr 0 off => if Nat.ble (Nat.add off 16) 25792 then match val with
      | .v128 hi lo => (sTrieSet64? t off lo).bind fun t1 => sTrieSet64? t1 (Nat.add off 8) hi
      | .val (.v128 v) => (sTrieSet64? t off (.s64 (.const (v.truncate 64)))).bind fun t1 => sTrieSet64? t1 (Nat.add off 8) (.s64 (.const (v.extractLsb' 64 64)))
      | .any => (sTrieSet64? t off .any).bind fun t1 => sTrieSet64? t1 (Nat.add off 8) .any | _ => none else none
  | _, _ => none
private theorem sStoreOpFast_sound {t t' : NatTrie S64Val} {sl : SSlots} {w : MemW} {addr val : SVal}
    (h : STrieEquiv t sl) (hSt : sStoreOpFast w addr val t = some t') : ∃ sl', sStoreOp w addr val sl = some sl' ∧ STrieEquiv t' sl' := by
  cases w <;> cases addr <;> simp only [sStoreOpFast, sStoreOp] at hSt ⊢ <;> try cases hSt
  · rename_i b _; cases b with | succ _ => cases hSt | zero => simp only at hSt ⊢; split at hSt; swap; cases hSt; rename_i hb; simp only [hb, ↓reduceIte]; exact ⟨_, rfl, sTrieEquiv_set64 h hSt⟩
  · rename_i b _; cases b with | succ _ => cases hSt | zero =>
    simp only at hSt ⊢; split at hSt; swap; cases hSt; rename_i hb; simp only [hb, ↓reduceIte]
    cases val with
    | v128 _ _ | any => simp only [Option.bind_eq_some_iff] at hSt; rcases hSt with ⟨_, h1, h2⟩; exact ⟨_, rfl, sTrieEquiv_set64 (sTrieEquiv_set64 h h1) h2⟩
    | val cv => cases cv with | v128 _ => simp only [Option.bind_eq_some_iff] at hSt; rcases hSt with ⟨_, h1, h2⟩; exact ⟨_, rfl, sTrieEquiv_set64 (sTrieEquiv_set64 h h1) h2⟩ | _ => cases hSt
    | _ => cases hSt
private def sStepOpsFast : List Op → FastEnv SVal → NatTrie S64Val → Option (FastEnv SVal × NatTrie S64Val)
  | [], env, t => some (env, t)
  | op :: rest, env, t => match op with
    | .pure p args => strictSVal (sEvalPure p (args.map fun i => env.getD i .any)) fun v => fastEnvPushK env v fun env' => sStepOpsFast rest env' t
    | .load w a => match sLoadOpFast w (env.getD a .any) t with | some v => strictSVal v fun v' => fastEnvPushK env v' fun env' => sStepOpsFast rest env' t | none => none
    | .store w a v => match sStoreOpFast w (env.getD a .any) (env.getD v .any) t with | some t' => sStepOpsFast rest env t' | none => none
    | .isaRaw id args => match sEvalRaw id (args.map fun i => env.getD i .any) with | some out => strictSVal out fun out' => fastEnvPushK env out' fun env' => sStepOpsFast rest env' t | none => none
    | .call 0 1 [dstV, srcV, lenV] => match env.getD dstV .any, env.getD srcV .any, env.getD lenV .any with
      | .ptr 0 dOff, .ptr 0 sOff, .w64 (.const l) => let n := l.toNat
        if Nat.ble (Nat.add dOff n) 25792 && Nat.ble (Nat.add sOff n) 25792 && (Nat.ble (Nat.add dOff n) sOff || Nat.ble (Nat.add sOff n) dOff) then
          fastEnvPushK env (.ptr 0 dOff) fun env' => MlKemV5RejKeccak.forceTrie (sTrieDropRange t dOff (Nat.add dOff n)) fun t' => sStepOpsFast rest env' t' else none | _, _, _ => none
    | .call 1 1 [dstV, byteV, lenV] => match env.getD dstV .any, env.getD byteV .any, env.getD lenV .any with
      | .ptr 0 dOff, .w64 _, .w64 (.const l) => let n := l.toNat
        if Nat.ble (Nat.add dOff n) 25792 then fastEnvPushK env (.ptr 0 dOff) fun env' => MlKemV5RejKeccak.forceTrie (sTrieDropRange t dOff (Nat.add dOff n)) fun t' => sStepOpsFast rest env' t' else none | _, _, _ => none
    | _ => none
private theorem sStepOpsFast_sound : ∀ {ops : List Op} {fenv fenv' : FastEnv SVal} {senv : List SVal} {t t' : NatTrie S64Val} {sl : SSlots},
    FastEnv.Equiv fenv senv → STrieEquiv t sl → sStepOpsFast ops fenv t = some (fenv', t') → ∃ senv' sl', sStepOps ops senv sl = some (senv', sl') ∧ FastEnv.Equiv fenv' senv' ∧ STrieEquiv t' sl'
  | [], _, _, senv, _, _, sl, hEnv, hT, h => by cases h; exact ⟨senv, sl, rfl, hEnv, hT⟩
  | op :: rest, fenv, fenv', senv, t, t', sl, hEnv, hT, h => by
    have hget : ∀ i, fenv.getD i .any = senv.getD i .any := fun i => FastEnv.equiv_getD hEnv i .any
    have hmap : ∀ vs : List VarId, (vs.map fun i => fenv.getD i .any) = (vs.map fun i => senv.getD i .any) := fun vs => List.map_congr_left fun i _ => hget i
    have hC : ∀ {f1 t1 s1 sl1}, sStepOp op senv sl = some (s1, sl1) → FastEnv.Equiv f1 s1 → STrieEquiv t1 sl1 → sStepOpsFast rest f1 t1 = some (fenv', t') →
        ∃ senv' sl', sStepOps (op :: rest) senv sl = some (senv', sl') ∧ FastEnv.Equiv fenv' senv' ∧ STrieEquiv t' sl' := fun hs1 hE1 hT1 hR => by
      obtain ⟨s2, sl2, hs2, hE2, hT2⟩ := sStepOpsFast_sound hE1 hT1 hR; exact ⟨s2, sl2, by simp [sStepOps, hs1, hs2], hE2, hT2⟩
    unfold sStepOpsFast at h; cases op with
    | pure p args => simp only [strictSVal_eq, fastEnvPushK_eq, hmap] at h; exact hC rfl (FastEnv.equiv_push hEnv _) hT h
    | load w a => simp only [hget, sLoadOpFast_eq hT] at h; cases hld : sLoadOp w (senv.getD a .any) sl with | none => rw [hld] at h; cases h | some v => rw [hld] at h; simp only [strictSVal_eq, fastEnvPushK_eq] at h; exact hC (by simp only [sStepOp, hld]) (FastEnv.equiv_push hEnv v) hT h
    | store w a v => simp only [hget] at h; cases hst : sStoreOpFast w (senv.getD a .any) (senv.getD v .any) t with | none => rw [hst] at h; cases h | some t1 => rw [hst] at h; obtain ⟨sl1, hsl1, hT1⟩ := sStoreOpFast_sound hT hst; exact hC (by simp only [sStepOp, hsl1]) hEnv hT1 h
    | isaRaw id args => simp only [hmap] at h; cases he : sEvalRaw id (args.map fun i => senv.getD i .any) with | none => rw [he] at h; cases h | some out => rw [he] at h; simp only [strictSVal_eq, fastEnvPushK_eq] at h; exact hC (by simp only [sStepOp, he]) (FastEnv.equiv_push hEnv out) hT h
    | call sym cc args => match sym, cc, args with
      | 0, 1, [dstV, srcV, lenV] =>
        simp only [hget] at h; generalize hdv : senv.getD dstV .any = dv, hsv : senv.getD srcV .any = sv, hlv : senv.getD lenV .any = lv at h
        split at h; swap; cases h; rename_i dOff sOff l; split at h; swap; cases h; rename_i hc
        simp only [fastEnvPushK_eq, forceTrie_eq] at h
        exact hC (by simp only [sStepOp, hdv, hsv, hlv, hc, ↓reduceIte]) (FastEnv.equiv_push hEnv _) (sTrieEquiv_dropRange hT dOff (Nat.add dOff l.toNat)) h
      | 1, 1, [dstV, byteV, lenV] =>
        simp only [hget] at h; generalize hdv : senv.getD dstV .any = dv, hbv : senv.getD byteV .any = bv, hlv : senv.getD lenV .any = lv at h
        split at h; swap; cases h; rename_i dOff _ l; split at h; swap; cases h; rename_i hc
        simp only [fastEnvPushK_eq, forceTrie_eq] at h
        exact hC (by simp only [sStepOp, hdv, hbv, hlv, hc, ↓reduceIte]) (FastEnv.equiv_push hEnv _) (sTrieEquiv_dropRange hT dOff (Nat.add dOff l.toNat)) h
      | 0, 0, _ | 0, _ + 2, _ | 0, 1, [] | 0, 1, [_] | 0, 1, [_, _] | 0, 1, _ :: _ :: _ :: _ :: _
      | 1, 0, _ | 1, _ + 2, _ | 1, 1, [] | 1, 1, [_] | 1, 1, [_, _] | 1, 1, _ :: _ :: _ :: _ :: _ | _ + 2, _, _ => cases h
    | _ => cases h
private def sStepBlockFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (blkId : BlockId) (args : List SVal) (t : NatTrie S64Val) : Option (BlockId × List SVal × NatTrie S64Val) :=
  match bt.get? blkId with
  | none => none
  | some blk => fastEnvOfArgsK args fun env0 => match sStepOpsFast blk.ops env0 t with
    | none => none
    | some (env', t') => match blk.term with
      | .br tgt tArgs => some (tgt, tArgs.map fun i => env'.getD i .any, t')
      | .condBr c tBlk tArgs fBlk fArgs => match env'.getD c .any with
        | .val (.bool true) => some (tBlk, tArgs.map fun i => env'.getD i .any, t')
        | .val (.bool false) => some (fBlk, fArgs.map fun i => env'.getD i .any, t') | _ => none
      | _ => none
private def sStepBlockFast (blkId : BlockId) (args : List SVal) (t : NatTrie S64Val) : Option (BlockId × List SVal × NatTrie S64Val) :=
  sStepBlockFastBt dec768BlocksTree blkId args t
private theorem sStepBlockFast_sound {blkId tgt : BlockId} {args a' : List SVal} {t t' : NatTrie S64Val} {sl : SSlots}
    (hT : STrieEquiv t sl) (hStep : sStepBlockFast blkId args t = some (tgt, a', t')) : ∃ sl', sStepBlock blkId args sl = some (.jump tgt a' sl') ∧ STrieEquiv t' sl' := by
  unfold sStepBlockFast sStepBlockFastBt at hStep; rw [dec768BlocksTree_get?] at hStep
  cases hblk : mlkemV5Decaps768_l1.blocks[blkId]? with | none => rw [hblk] at hStep; cases hStep | some blk =>
  rw [hblk] at hStep; simp only [fastEnvOfArgsK_eq] at hStep; cases hops : sStepOpsFast blk.ops (FastEnv.ofArgs args) t with | none => rw [hops] at hStep; cases hStep | some p =>
  rcases p with ⟨fenv', t1⟩; rw [hops] at hStep; obtain ⟨senv', sl', hsops, hEnv', hT'⟩ := sStepOpsFast_sound (FastEnv.equiv_ofArgs args) hT hops
  have hget : ∀ i, fenv'.getD i .any = senv'.getD i .any := fun i => FastEnv.equiv_getD hEnv' i .any
  have hgat : ∀ vs, (vs.map fun i => fenv'.getD i .any) = sGather senv' vs := fun vs => List.map_congr_left fun i _ => hget i
  simp only [sStepBlock, hblk, hsops]; cases hterm : blk.term with
  | br _ _ => rw [hterm] at hStep; cases hStep; exact ⟨sl', by rw [hgat], hT'⟩
  | condBr c _ _ _ _ =>
    rw [hterm] at hStep; dsimp only at hStep ⊢; rw [hget c] at hStep; generalize senv'.getD c .any = cv at hStep ⊢
    cases cv with | val v => (cases v with | bool b => (cases b <;> (cases hStep; exact ⟨sl', by rw [hgat], hT'⟩)) | _ => cases hStep) | _ => cases hStep
  | _ => rw [hterm] at hStep; cases hStep
private def sRunNFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Nat → BlockId → List SVal → NatTrie S64Val → Option (BlockId × List SVal × NatTrie S64Val)
  | 0, blkId, args, t => some (blkId, args, t) | n + 1, blkId, args, t => match sStepBlockFastBt bt blkId args t with | some (tgt, a', t') => sRunNFastBt bt n tgt a' t' | none => none
private def sRunNFast : Nat → BlockId → List SVal → NatTrie S64Val → Option (BlockId × List SVal × NatTrie S64Val) :=
  sRunNFastBt dec768BlocksTree
private theorem sRunNFast_sound : ∀ {n : Nat} {blkId tgt : BlockId} {args a' : List SVal} {t t' : NatTrie S64Val} {sl : SSlots},
    STrieEquiv t sl → sRunNFast n blkId args t = some (tgt, a', t') → ∃ sl', sRunN n blkId args sl = some (.jump tgt a' sl') ∧ STrieEquiv t' sl'
  | 0, _, _, _, _, _, _, sl, hT, h => by simp only [sRunNFast, sRunNFastBt, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨sl, rfl, hT⟩
  | n + 1, blkId, _, args, _, t, _, _, hT, h => by
    unfold sRunNFast sRunNFastBt at h; cases h1 : sStepBlockFastBt dec768BlocksTree blkId args t with | none => rw [h1] at h; cases h | some p =>
    rcases p with ⟨b1, a1, t1⟩; rw [h1] at h; obtain ⟨sl1, hs1, hT1⟩ := sStepBlockFast_sound hT h1; obtain ⟨sl', hs', hT'⟩ := sRunNFast_sound hT1 h; exact ⟨sl', by simp [sRunN, hs1, hs'], hT'⟩
private def sStepSlotsFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (blkId : BlockId) (args : List SVal) (sl : SSlots) : Option (BlockId × List SVal × NatTrie S64Val) := (sTrieOfSlots? sl).bind (sStepBlockFastBt bt blkId args)
private def sStepSlotsFast (blkId : BlockId) (args : List SVal) (sl : SSlots) : Option (BlockId × List SVal × NatTrie S64Val) := sStepSlotsFastBt dec768BlocksTree blkId args sl
private theorem sStepSlotsFast_sound {blkId tgt : BlockId} {args a' : List SVal} {sl : SSlots} {t' : NatTrie S64Val} (h : sStepSlotsFast blkId args sl = some (tgt, a', t')) :
    ∃ sl', sStepBlock blkId args sl = some (.jump tgt a' sl') ∧ STrieEquiv t' sl' := by simp only [sStepSlotsFast, sStepSlotsFastBt, Option.bind_eq_some_iff] at h; rcases h with ⟨_, ht, hs⟩; exact sStepBlockFast_sound (sTrieEquiv_ofSlots? ht) hs
private def sRunSlotsFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (n : Nat) (blkId : BlockId) (args : List SVal) (sl : SSlots) : Option (BlockId × List SVal × NatTrie S64Val) := (sTrieOfSlots? sl).bind (sRunNFastBt bt n blkId args)
private def sRunSlotsFast (n : Nat) (blkId : BlockId) (args : List SVal) (sl : SSlots) : Option (BlockId × List SVal × NatTrie S64Val) := sRunSlotsFastBt dec768BlocksTree n blkId args sl
private theorem sRunSlotsFast_sound {n : Nat} {blkId tgt : BlockId} {args a' : List SVal} {sl : SSlots} {t' : NatTrie S64Val} (h : sRunSlotsFast n blkId args sl = some (tgt, a', t')) :
    ∃ sl', sRunN n blkId args sl = some (.jump tgt a' sl') ∧ STrieEquiv t' sl' := by simp only [sRunSlotsFast, sRunSlotsFastBt, Option.bind_eq_some_iff] at h; rcases h with ⟨_, ht, hs⟩; exact sRunNFast_sound (sTrieEquiv_ofSlots? ht) hs

/-! #### Section 3.4b: Soundness of `sStepBlock` / `sRunN` -/

private structure SampleCtx (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (sBases : Nat → BitVec 64) (dkBs : List (BitVec 8)) : Prop where
  ab0 : ab 0 = sBases 0
  ab0_align : (sBases 0).toNat % 16 = 0
  sym20 : envCtx.symAddr 20 = sBases 2
  sym21 : envCtx.symAddr 21 = sBases 3
  sym22 : envCtx.symAddr 22 = sBases 4
  sym23 : envCtx.symAddr 23 = sBases 5
  stk_nw : (sBases 0).toNat + 25792 ≤ 2 ^ 64
  dk_len : dkBs.length = 2400
  dk_nw : (sBases 1).toNat + 2400 ≤ 2 ^ 64
  rc_nw : (sBases 2).toNat + 192 ≤ 2 ^ 64
  c430_nw : (sBases 3).toNat + 16 ≤ 2 ^ 64
  c450_nw : (sBases 4).toNat + 16 ≤ 2 ^ 64
  c440_nw : (sBases 5).toNat + 16 ≤ 2 ^ 64
  calls : MSCallsOk envCtx

private def SampleRoSep (sBases : Nat → BitVec 64) (dqDk : Dfrac) (dkBs : List (BitVec 8)) : SepProp :=
  ptsTo (sBases 1) dqDk dkBs ∗
  ptsTo (sBases 2) .discarded keccakRcAtom.bytes ∗
  ptsTo (sBases 3) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
  ptsTo (sBases 4) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗
  ptsTo (sBases 5) .discarded libcrux_ml_kem_cst16_off440Atom.bytes

private def S64ValMatch (sBases : Nat → BitVec 64) (stFn : Nat → KeccakState) (rcVal : BitVec 64) :
    S64Val → BitVec 64 → Prop
  | .any, _ => True
  | .ptr b off, x => x = sBases b + BitVec.ofNat 64 off
  | .s64 e, x => x = evalS64 stFn rcVal e

private def SValMatch (sBases : Nat → BitVec 64) (stFn : Nat → KeccakState) (_round : Nat) :
    SVal → Val → Prop
  | .any, _ => True
  | .val cv, v => v = cv
  | .ptr b off, v => v = .int .w64 (sBases b + BitVec.ofNat 64 off)
  | .ptrPage b off, v => v = .int .w64 ((sBases b + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64)
  | .ptrPageOff b off, v => v = .int .w64 ((sBases b + BitVec.ofNat 64 off) &&& 0xfff#64)
  | .w64 e, v => v = .int .w64 (evalS64 stFn 0#64 e)
  | .v128 hi lo, v =>
    ∃ xh xl : BitVec 64, v = .v128 (xh ++ xl) ∧
      S64ValMatch sBases stFn 0#64 hi xh ∧
      S64ValMatch sBases stFn 0#64 lo xl

private def SEnvMatch (sBases : Nat → BitVec 64) (stFn : Nat → KeccakState) (round : Nat)
    (senv : List SVal) (env : List Val) : Prop :=
  List.Forall₂ (SValMatch sBases stFn round) senv env

private def SSlotsMatch (sBases : Nat → BitVec 64) (stFn : Nat → KeccakState) (_round : Nat)
    (stkBs : List (BitVec 8)) (slots : SSlots) : Prop :=
  stkBs.length = 25792 ∧
  ∀ off, sSlotsGet slots off ≠ .any →
    S64ValMatch sBases stFn 0#64 (sSlotsGet slots off) (readW64 stkBs off)

private def RhoInSt0 (dkBs : List (BitVec 8)) (stFn : Nat → KeccakState) : Prop :=
  (stFn 0).getD 0 0#64 = readW64 dkBs 2304 ∧
  (stFn 0).getD 1 0#64 = readW64 dkBs 2312 ∧
  (stFn 0).getD 2 0#64 = readW64 dkBs 2320 ∧
  (stFn 0).getD 3 0#64 = readW64 dkBs 2328

private theorem sEnvMatch_getD {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {senv : List SVal} {env : List Val} (h : SEnvMatch sBases stFn round senv env) (i : Nat) :
    SValMatch sBases stFn round (senv.getD i .any) (env.getD i (.int .w64 0#64)) := by
  induction h generalizing i with
  | nil => simp [List.getD, SValMatch]
  | cons hx _ ih => cases i with | zero => simpa [List.getD] using hx | succ i' => simpa [List.getD] using ih i'

private theorem sEnvMatch_gather {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {senv : List SVal} {env : List Val} (h : SEnvMatch sBases stFn round senv env) (vars : List Nat) :
    SEnvMatch sBases stFn round (sGather senv vars) (vars.map fun i => env.getD i (.int .w64 0#64)) := by
  induction vars with | nil => exact .nil | cons v rest ih => exact .cons (sEnvMatch_getD h v) ih

private theorem sValToS64Val_sound {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {sv : SVal} {v : Val} (h : SValMatch sBases stFn round sv v) :
    S64ValMatch sBases stFn 0#64 (sValToS64Val sv) (v.asInt .w64) := by
  cases sv with
  | any | v128 _ _ | ptrPage _ _ | ptrPageOff _ _ => trivial
  | ptr b o | w64 e => simp only [SValMatch] at h; subst h; simp [sValToS64Val, S64ValMatch, Val.asInt]
  | val cv =>
    simp only [SValMatch] at h; subst h
    cases v with
    | int w x => cases w <;> simp [sValToS64Val, S64ValMatch, Val.asInt, evalS64]
    | _ => trivial

private theorem s64ValToSVal_sound {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {sv : S64Val} {x : BitVec 64} (h : S64ValMatch sBases stFn 0#64 sv x) :
    SValMatch sBases stFn round (s64ValToSVal sv) (.int .w64 x) := by
  cases sv with
  | any => trivial
  | ptr b o | s64 e => simp only [S64ValMatch] at h; subst h; rfl

private theorem valToSVal_sound {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    (v : Val) : SValMatch sBases stFn round (valToSVal v) v := by
  cases v with
  | int w x => cases w <;> simp [valToSVal, SValMatch, evalS64]
  | v128 x => exact ⟨x.extractLsb' 64 64, x.truncate 64, by rw [bv128_recombine_lanes], rfl, rfl⟩
  | bool b => rfl

private theorem sValToConcrete?_sound {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {sv : SVal} {v cv : Val} (hm : SValMatch sBases stFn round sv v) (hc : sValToConcrete? sv = some cv) :
    v = cv := by
  cases sv with
  | val c => simp only [sValToConcrete?, Option.some.injEq] at hc; subst hc; exact hm
  | w64 e =>
    cases e with
    | const x => simp only [sValToConcrete?, Option.some.injEq] at hc; subst hc; simpa [SValMatch, evalS64] using hm
    | lane _ _ | laneAdd1 _ _ => simp [sValToConcrete?] at hc
  | v128 hi lo =>
    cases hi with
    | s64 eh =>
      cases eh with
      | const xh =>
        cases lo with
        | s64 el =>
          cases el with
          | const xl =>
            simp only [sValToConcrete?, Option.some.injEq] at hc; subst hc
            rcases hm with ⟨xh', xl', hv, hhi, hlo⟩
            simp only [S64ValMatch, evalS64] at hhi hlo; subst hhi; subst hlo; exact hv
          | lane _ _ | laneAdd1 _ _ => simp [sValToConcrete?] at hc
        | _ => simp [sValToConcrete?] at hc
      | lane _ _ | laneAdd1 _ _ => simp [sValToConcrete?] at hc
    | _ => simp [sValToConcrete?] at hc
  | _ => simp [sValToConcrete?] at hc

private theorem sValToConcreteList?_sound {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {svs : List SVal} {vs cvs : List Val}
    (hm : SEnvMatch sBases stFn round svs vs) (hc : sValToConcreteList? svs = some cvs) :
    vs = cvs := by
  induction hm generalizing cvs with
  | nil => simp only [sValToConcreteList?, Option.some.injEq] at hc; exact hc
  | cons hx _ ih =>
    simp only [sValToConcreteList?] at hc
    cases h1 : sValToConcrete? _ <;> rw [h1] at hc
    · cases hc
    · cases h2 : sValToConcreteList? _ <;> rw [h2] at hc
      · cases hc
      · simp only [Option.some.injEq] at hc; subst hc; rw [sValToConcrete?_sound hx h1, ih h2]

private theorem evalCorePureOp_indep (sa1 sa2 : SymId → BitVec 64) (ab1 ab2 : AllocaId → BitVec 64)
    (tls1 tls2 : BitVec 64) (op : CorePureOp) (args : List Val)
    (h1 : ∀ s a, op ≠ .allocaAddr s a) (h2 : ∀ s a, op ≠ .symAddr s a) (h3 : op ≠ .tlsBase) :
    evalCorePureOp sa1 ab1 tls1 op args = evalCorePureOp sa2 ab2 tls2 op args := by
  cases op with
  | allocaAddr s a => exact absurd rfl (h1 s a)
  | symAddr s a => exact absurd rfl (h2 s a)
  | tlsBase => exact absurd rfl h3
  | _ => rfl

private theorem sEvalPureFallback_sound {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {op : CorePureOp} {sins : List SVal} {ins : List Val}
    (hm : SEnvMatch sBases stFn round sins ins) :
    SValMatch sBases stFn round (sEvalPureFallback op sins)
      (evalCorePureOp envCtx.symAddr ab tls op ins) := by
  unfold sEvalPureFallback
  cases hc : sValToConcreteList? sins with
  | none => trivial
  | some cIns =>
    dsimp only; have hins := sValToConcreteList?_sound hm hc; subst hins
    cases op with
    | allocaAddr _ _ | symAddr _ _ | tlsBase => trivial
    | _ =>
      dsimp only
      rw [evalCorePureOp_indep (fun _ => 0#64) envCtx.symAddr (fun _ => 0#64) ab 0#64 tls _ _
        (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro h; cases h)]
      exact valToSVal_sound _

private theorem bv64_page_reassemble_s (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  bv_solve

private theorem bv128_insertLane64_hi (xh xl yh yl : BitVec 64) :
    ProofLib.V4.bvInsertBits 64 64 (xh ++ xl) (yh ++ yl) = yl ++ xl := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ProofLib.V4.bvInsertBits_getLsbD 64 64 _ _ hi, bv128_getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, show ¬ (64 ≤ i) by omega]
  · simp [h64, show 64 ≤ i by omega, show i < 128 by omega, show i - 64 < 64 by omega]

private theorem bv128_insertLane64_lo (xh xl yh yl : BitVec 64) :
    ProofLib.V4.bvInsertBits 0 64 (xh ++ xl) (yh ++ yl) = xh ++ yl := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ProofLib.V4.bvInsertBits_getLsbD 0 64 _ _ hi, bv128_getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64]

private theorem sEvalPure_sound {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {sBases : Nat → BitVec 64} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} (hCtx : SampleCtx envCtx ab sBases dkBs)
    {op : CorePureOp} {sins : List SVal} {ins : List Val}
    (hm : SEnvMatch sBases stFn round sins ins) :
    SValMatch sBases stFn round (sEvalPure op sins) (evalCorePureOp envCtx.symAddr ab tls op ins) := by
  have hfb := sEvalPureFallback_sound (envCtx := envCtx) (ab := ab) (tls := tls) (op := op) hm
  have hBin : ∀ (bop : ProofLib.V4.BinOp) (a b : BitVec 64),
      evalCorePureOp envCtx.symAddr ab tls (.bin bop .w64) [.int .w64 a, .int .w64 b] = .int .w64 (ProofLib.V4.evalBinOp bop .w64 a b) := by
    intro bop a b; simp [evalCorePureOp, ProofLib.V4.argAt, Val.asInt]
  cases op with
  | const w v => cases w <;> cases sins with | nil => cases hm; simp [sEvalPure, evalCorePureOp, SValMatch, evalS64] | cons _ _ => exact hfb
  | const128 v => cases sins with
    | nil =>
      cases hm; simp only [sEvalPure, evalCorePureOp, SValMatch]
      exact ⟨v.extractLsb' 64 64, v.truncate 64, by rw [bv128_recombine_lanes], rfl, rfl⟩
    | cons _ _ => exact hfb
  | constBool b => cases sins with | nil => cases hm; simp [sEvalPure, evalCorePureOp, SValMatch] | cons _ _ => exact hfb
  | allocaAddr slot off =>
    cases slot with
    | zero => cases sins with
      | nil =>
        cases hm; simp only [sEvalPure]; split
        · rename_i hoff; simp only [evalCorePureOp, hCtx.ab0, SValMatch]; congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.ofInt]; omega
        · trivial
      | cons _ _ => simp [sEvalPure, SValMatch]
    | succ _ => simp only [sEvalPure]; exact hfb
  | symAddr s addend =>
    cases addend with
    | ofNat n => cases n with
      | zero =>
        change SValMatch sBases stFn round (sEvalPure (.symAddr s 0) sins) (evalCorePureOp envCtx.symAddr ab tls (.symAddr s 0) ins)
        cases sins with
        | nil => cases hm; simp only [sEvalPure]; split <;> simp [evalCorePureOp, hCtx.sym20, hCtx.sym21, hCtx.sym22, hCtx.sym23, SValMatch]
        | cons _ _ => simp [sEvalPure, SValMatch]
      | succ _ => simp only [sEvalPure]; exact hfb
    | negSucc _ => simp only [sEvalPure]; exact hfb
  | bin bop w =>
    cases w with
    | w8 | w16 | w32 => simp only [sEvalPure]; exact hfb
    | w64 =>
      cases bop with
      | add =>
        simp only [sEvalPure]; split
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'
          split; swap; trivial
          rw [hBin]; simp only [ProofLib.V4.evalBinOp, SValMatch, Nat.add_eq]; congr 1; rw [← bv64_add_ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'
          split; swap; trivial
          rw [hBin]; simp only [ProofLib.V4.evalBinOp, SValMatch, Nat.add_eq]; congr 1; rw [BitVec.add_comm, ← bv64_add_ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch] at h1 h2'; subst h1 h2'
          split; swap; trivial
          rename_i heq; simp only [Bool.and_eq_true, Nat.beq_eq] at heq; rcases heq with ⟨rfl, rfl⟩
          rw [hBin]; exact congrArg (Val.int .w64) (bv64_page_reassemble_s _)
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch] at h1 h2'; subst h1 h2'
          split; swap; trivial
          rename_i heq; simp only [Bool.and_eq_true, Nat.beq_eq] at heq; rcases heq with ⟨rfl, rfl⟩
          rw [hBin]; exact congrArg (Val.int .w64) (by rw [ProofLib.V4.evalBinOp, BitVec.add_comm]; exact bv64_page_reassemble_s _)
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'
          split; swap; exact hfb
          rename_i hk1; rw [hBin]; simp only [ProofLib.V4.evalBinOp, SValMatch, evalS64]
          congr 2; exact BitVec.eq_of_toNat_eq (by simpa using Nat.beq_eq.mp hk1)
        · exact hfb
      | and =>
        simp only [sEvalPure]; split
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'; rw [hBin]; rfl
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'; rw [hBin]; simp [ProofLib.V4.evalBinOp, SValMatch, BitVec.and_comm]
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'; rw [hBin]; rfl
        · rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'; rw [hBin]; simp [ProofLib.V4.evalBinOp, SValMatch, BitVec.and_comm]
        · exact hfb
      | or =>
        simp only [sEvalPure]; split
        · rename_i x; rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1; subst h1
          cases x with | ptr _ _ | w64 _ => simp only [SValMatch] at h2' ⊢; subst h2'; rw [hBin]; simp [ProofLib.V4.evalBinOp] | _ => exact hfb
        · rename_i x _; rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h2'; subst h2'
          cases x with | ptr _ _ | w64 _ => simp only [SValMatch] at h1 ⊢; subst h1; rw [hBin]; simp [ProofLib.V4.evalBinOp] | _ => exact hfb
        · split; swap; exact hfb
          rename_i hcond; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
          rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'
          rw [hBin]; simp only [ProofLib.V4.evalBinOp, SValMatch, Nat.add_eq, bv64_align16_or hCtx.ab0_align hcond.1 hcond.2]
        · split; swap; exact hfb
          rename_i hcond; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
          rcases hm with _ | ⟨h1, _ | ⟨h2', _ | _⟩⟩; simp only [SValMatch, evalS64] at h1 h2'; subst h1 h2'
          rw [hBin]; simp only [ProofLib.V4.evalBinOp, SValMatch, Nat.add_eq, BitVec.or_comm, bv64_align16_or hCtx.ab0_align hcond.1 hcond.2]
        · exact hfb
      | _ => simp only [sEvalPure]; exact hfb
  | insertLane128 loBit width =>
    simp only [sEvalPure]
    split
    · rename_i h1; simp only [Bool.and_eq_true, Nat.beq_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
      split; swap; exact hfb
      rcases hm with _ | ⟨⟨ah, al, rfl, _, hal⟩, _ | ⟨⟨bh, bl, rfl, _, hbl⟩, _ | _⟩⟩
      exact ⟨bl, al, by simp [evalCorePureOp, ProofLib.V4.argAt, bv128_insertLane64_hi], hbl, hal⟩
    · split
      · rename_i _ h2; simp only [Bool.and_eq_true, Nat.beq_eq] at h2; rcases h2 with ⟨rfl, rfl⟩
        split; swap; exact hfb
        rcases hm with _ | ⟨⟨ah, al, rfl, hah, _⟩, _ | ⟨⟨bh, bl, rfl, _, hbl⟩, _ | _⟩⟩
        exact ⟨ah, bl, by simp [evalCorePureOp, ProofLib.V4.argAt, bv128_insertLane64_lo], hah, hbl⟩
      · exact hfb
  | _ => simp only [sEvalPure]; exact hfb

private theorem sEvalRawFallback_sound (cfg : Arm64CallCfg)
    {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {id : ProofLib.V4.RawId} {sins : List SVal} {ins : List Val} {sout : SVal}
    (hm : SEnvMatch sBases stFn round sins ins) (he : sEvalRawFallback id sins = some sout) :
    ∃ vout : Val, arm64RawRel cfg id ins [vout] ∧ (∀ outs, arm64RawRel cfg id ins outs → outs = [vout]) ∧
      SValMatch sBases stFn round sout vout := by
  unfold sEvalRawFallback at he
  cases hc : sValToConcreteList? sins with | none => rw [hc] at he; cases he | some cIns =>
  rw [hc] at he; dsimp only at he; have hins := sValToConcreteList?_sound hm hc; subst hins
  split at he; swap; cases he
  rename_i hcond; simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hcond
  have hne118 : id ≠ 0x118 := fun heq => by rw [heq] at hcond; cases hcond.2
  cases hsim : ProofLib.Arm64.V4.arm64RawSimdEval id ins with | none => rw [hsim] at he; cases he | some outs =>
  rw [hsim] at he; rcases outs with _ | ⟨v, _ | _⟩ <;> cases he
  exact ⟨v, (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg hcond.1 hne118 ins [v]).mpr hsim,
    fun outs ho => ProofLib.Arm64.V4.arm64RawRel_simd_eq_of_eval cfg hcond.1 ho hsim, valToSVal_sound v⟩

private theorem sEvalRaw_sound (cfg : Arm64CallCfg)
    {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {id : ProofLib.V4.RawId} {sins : List SVal} {ins : List Val} {sout : SVal}
    (hm : SEnvMatch sBases stFn round sins ins) (he : sEvalRaw id sins = some sout) :
    ∃ vout : Val, arm64RawRel cfg id ins [vout] ∧ (∀ outs, arm64RawRel cfg id ins outs → outs = [vout]) ∧
      SValMatch sBases stFn round sout vout := by
  have hDet : ∀ (vout : Val), 0x100 ≤ id → id ≠ 0x118 → ProofLib.Arm64.V4.arm64RawSimdEval id ins = some [vout] →
      SValMatch sBases stFn round sout vout →
      ∃ v : Val, arm64RawRel cfg id ins [v] ∧ (∀ outs, arm64RawRel cfg id ins outs → outs = [v]) ∧ SValMatch sBases stFn round sout v :=
    fun vout hlo hne hsim hmatch => ⟨vout, (ProofLib.Arm64.V4.arm64RawRel_simd_iff_eval cfg hlo hne ins [vout]).mpr hsim,
      fun outs ho => ProofLib.Arm64.V4.arm64RawRel_simd_eq_of_eval cfg hlo ho hsim, hmatch⟩
  unfold sEvalRaw at he; split at he
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨xh, xl, rfl, _, hlo⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x111 xh xl) (s64ValToSVal_sound hlo)
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨xh, xl, rfl, _, hlo⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x107 xh xl) (s64ValToSVal_sound hlo)
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨h1, _ | _⟩; simp only [SValMatch] at h1; subst h1; exact hDet _ (by decide) (by decide) (simd_eval_0x137 _) ⟨_, _, rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨h1, _ | _⟩; simp only [SValMatch] at h1; subst h1; exact hDet _ (by decide) (by decide) (simd_eval_0x137 _) ⟨_, _, rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨h1, _ | _⟩; simp only [SValMatch] at h1; subst h1; exact hDet _ (by decide) (by decide) (simd_eval_0x137 _) ⟨_, _, rfl, rfl, rfl⟩
  · rename_i aHi aLo _ _; split at he; swap; cases he
    rename_i hcond; simp only [Bool.and_eq_true] at hcond
    have hhiEq := s64ValBeq_sound hcond.1; have hloEq := s64ValBeq_sound hcond.2; subst hhiEq hloEq
    simp only [Option.some.injEq] at he; subst he
    rcases hm with _ | ⟨⟨ah, al, rfl, hah, hal⟩, _ | ⟨⟨bh, bl, rfl, hbh, hbl⟩, _ | _⟩⟩
    have hOr : ∀ (sv : S64Val) (x y : BitVec 64), S64ValMatch sBases stFn 0#64 sv x → S64ValMatch sBases stFn 0#64 sv y → S64ValMatch sBases stFn 0#64 sv (x ||| y) := fun sv x y hx hy => by
      cases sv with | any => trivial | ptr _ _ | s64 _ => simp only [S64ValMatch] at hx hy ⊢; rw [hx, hy, BitVec.or_self]
    exact hDet _ (by decide) (by decide) (simd_eval_0x343 ah al bh bl) ⟨_, _, rfl, hOr aHi ah bh hah hbh, hOr aLo al bl hal hbl⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, hah, hal⟩, _ | _⟩; simp only [S64ValMatch, evalS64] at hah hal; subst hah hal; exact hDet _ (by decide) (by decide) (simd_eval_0x5ef ah al) ⟨_, _, rfl, rfl, rfl⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, _, hal⟩, _ | ⟨⟨bh, bl, rfl, _, hbl⟩, _ | _⟩⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x83b ah al bh bl) ⟨bl, al, rfl, hbl, hal⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, hah, _⟩, _ | ⟨⟨bh, bl, rfl, hbh, _⟩, _ | _⟩⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x83f ah al bh bl) ⟨bh, ah, rfl, hbh, hah⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, hah, _⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x8b8 ah al) ⟨0#64, ah, rfl, rfl, hah⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, _, hal⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x1480 ah al) ⟨al, al, rfl, hal, hal⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, hah, _⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x1580 ah al) ⟨ah, ah, rfl, hah, hah⟩
  · simp only [Option.some.injEq] at he; subst he; rcases hm with _ | ⟨⟨ah, al, rfl, hah, _⟩, _ | _⟩; exact hDet _ (by decide) (by decide) (simd_eval_0x1587 ah al) (s64ValToSVal_sound hah)
  · exact sEvalRawFallback_sound cfg hm he

private theorem sampleRoSep_focus2 (sBases : Nat → BitVec 64) (dqDk : Dfrac) (dkBs : List (BitVec 8)) :
    ∃ R, SampleRoSep sBases dqDk dkBs = (ptsTo (sBases 2) .discarded keccakRcAtom.bytes ∗ R) :=
  ⟨_, by simp only [SampleRoSep]; sep_perm⟩

private theorem wpOps_sLoadOp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hRho : RhoInSt0 dkBs stFn)
    {w : MemW} {addrVar : VarId} {rest : List Op} {sAddr sv : SVal} {env : List Val}
    {slots : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : sLoadOp w sAddr slots = some sv)
    (hA : SValMatch sBases stFn round sAddr (envGet env addrVar))
    (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ v, SValMatch sBases stFn round sv v →
      (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  have hstkLen : stkBs.length = 25792 := hSlots.1
  have hSlotM : ∀ o, S64ValMatch sBases stFn 0#64 (sSlotsGet slots o) (readW64 stkBs o) := fun o => by
    by_cases hne : sSlotsGet slots o = .any
    · rw [hne]; trivial
    · exact hSlots.2 o hne
  have hLoadRo128 : ∀ (base : BitVec 64) (bs : List (BitVec 8)) (R : SepProp),
      bs.length = 16 → envGet env addrVar = .int .w64 base →
      (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) = (ptsTo base .discarded bs ∗ R) →
      sv = .v128 (.s64 (.const (readW64 bs 8))) (.s64 (.const (readW64 bs 0))) →
      (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w128 addrVar :: rest) env k := by
    intro base bs R hblen haddr hPre hsv; subst hsv
    rw [hPre]; apply wpOps_cons_load_erased (addr := base) (hAddr := by rw [haddr]) (hLen := hblen)
    have hdec := decodeLE_w128_slice bs 0 (by omega)
    simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16)] at hdec
    rw [hdec, AtomSep.sepConj_comm, ← hPre]; exact hCont _ ⟨_, _, rfl, rfl, rfl⟩
  have hStkLoad : ∀ (w' : MemW) (off : Nat), off + w'.bytes ≤ 25792 →
      envGet env addrVar = .int .w64 (sBases 0 + BitVec.ofNat 64 off) →
      SValMatch sBases stFn round sv (Val.decodeLE w' ((stkBs.drop off).take w'.bytes)) →
      (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w' addrVar :: rest) env k := by
    intro w' off hbnd haddr hvm
    have hsp := ptsTo_split3 (base := sBases 0) (dq := .full) (bs := stkBs) (off := off) (len := w'.bytes) (by omega) (by have := hCtx.stk_nw; omega)
    have hPre : (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) =
        (ptsTo (sBases 0 + BitVec.ofNat 64 off) .full ((stkBs.drop off).take w'.bytes) ∗
         (ptsTo (sBases 0) .full (stkBs.take off) ∗ ptsTo (sBases 0 + BitVec.ofNat 64 (off + w'.bytes)) .full (stkBs.drop (off + w'.bytes)) ∗ SampleRoSep sBases dqDk dkBs ∗ F)) := by
      rw [hsp]; sep_perm
    rw [hPre]; apply wpOps_cons_load_erased (addr := sBases 0 + BitVec.ofNat 64 off) (hAddr := by rw [haddr]) (hLen := by simp; omega)
    rw [AtomSep.sepConj_comm, ← hPre]; exact hCont _ hvm
  cases w with
  | w8 | w16 | w32 => simp only [sLoadOp] at hStep; cases hStep
  | w64 =>
    cases sAddr <;> simp only [sLoadOp] at hStep; all_goals try cases hStep
    rename_i b off; cases b with | succ _ => cases hStep | zero =>
    simp only [] at hStep; split at hStep; swap; cases hStep
    rename_i hbnd; simp only [Nat.ble_eq, Nat.add_eq] at hbnd; simp only [Option.some.injEq] at hStep; subst hStep
    exact hStkLoad .w64 off hbnd hA (by rw [decodeLE_w64_slice]; exact s64ValToSVal_sound (hSlotM off))
  | w128 =>
    cases sAddr <;> simp only [sLoadOp] at hStep; all_goals try cases hStep
    rename_i b off
    match b with
    | 0 =>
      simp only [] at hStep; split at hStep; swap; cases hStep
      rename_i hbnd; simp only [Nat.ble_eq, Nat.add_eq] at hbnd; simp only [Option.some.injEq] at hStep; subst hStep
      exact hStkLoad .w128 off hbnd hA (by rw [decodeLE_w128_slice stkBs off (by omega)]; exact ⟨_, _, rfl, hSlotM (off + 8), hSlotM off⟩)
    | 1 =>
      have hdkStep : ∀ (off0 k0 k1 : Nat), off = off0 → off0 + 16 ≤ 2400 →
          (stFn 0).getD k0 0#64 = readW64 dkBs off0 → (stFn 0).getD k1 0#64 = readW64 dkBs (off0 + 8) →
          sv = .v128 (.s64 (s64Lane 0 k1)) (.s64 (s64Lane 0 k0)) →
          (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
            wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w128 addrVar :: rest) env k := by
        intro off0 k0 k1 hoff hbnd hk0 hk1 hsv; subst off hsv; simp only [SValMatch] at hA
        have hsp := ptsTo_split3 (base := sBases 1) (dq := dqDk) (bs := dkBs) (off := off0) (len := 16) (by have := hCtx.dk_len; omega) (by have := hCtx.dk_nw; have := hCtx.dk_len; omega)
        have hPre : (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) =
            (ptsTo (sBases 1 + BitVec.ofNat 64 off0) dqDk ((dkBs.drop off0).take 16) ∗
             (ptsTo (sBases 0) .full stkBs ∗ ptsTo (sBases 1) dqDk (dkBs.take off0) ∗ ptsTo (sBases 1 + BitVec.ofNat 64 (off0 + 16)) dqDk (dkBs.drop (off0 + 16)) ∗
              ptsTo (sBases 2) .discarded keccakRcAtom.bytes ∗ ptsTo (sBases 3) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
              ptsTo (sBases 4) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗ ptsTo (sBases 5) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗ F)) := by
          simp only [SampleRoSep]; rw [hsp]; sep_perm
        rw [hPre]; apply wpOps_cons_load_erased (addr := sBases 1 + BitVec.ofNat 64 off0) (hAddr := by rw [hA]) (hLen := by simp [hCtx.dk_len]; omega)
        rw [decodeLE_w128_slice dkBs off0 (by have := hCtx.dk_len; omega), AtomSep.sepConj_comm, ← hPre]
        exact hCont _ ⟨_, _, rfl, by simp [S64ValMatch, evalS64, hk1], by simp [S64ValMatch, evalS64, hk0]⟩
      by_cases h2304 : off = 2304
      · subst h2304; simp only [Option.some.injEq] at hStep; exact hdkStep 2304 0 1 rfl (by omega) hRho.1 hRho.2.1 hStep.symm
      · by_cases h2320 : off = 2320
        · subst h2320; simp only [Option.some.injEq] at hStep; exact hdkStep 2320 2 3 rfl (by omega) hRho.2.2.1 hRho.2.2.2 hStep.symm
        · simp [h2304, h2320] at hStep
    | 3 => cases off with | succ _ => cases hStep | zero =>
      simp only [Option.some.injEq] at hStep; subst hStep; simp only [SValMatch, BitVec.add_zero] at hA
      exact hLoadRo128 (sBases 3) libcrux_ml_kem_cst16_off430Atom.bytes _ rfl hA (by simp only [SampleRoSep]; sep_perm) rfl
    | 4 => cases off with | succ _ => cases hStep | zero =>
      simp only [Option.some.injEq] at hStep; subst hStep; simp only [SValMatch, BitVec.add_zero] at hA
      exact hLoadRo128 (sBases 4) libcrux_ml_kem_cst16_off450Atom.bytes _ rfl hA (by simp only [SampleRoSep]; sep_perm) rfl
    | 5 => cases off with | succ _ => cases hStep | zero =>
      simp only [Option.some.injEq] at hStep; subst hStep; simp only [SValMatch, BitVec.add_zero] at hA
      exact hLoadRo128 (sBases 5) libcrux_ml_kem_cst16_off440Atom.bytes _ rfl hA (by simp only [SampleRoSep]; sep_perm) rfl
    | 2 | _ + 6 => cases hStep

private theorem wpOps_sStoreOp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} {F : SepProp} (hCtx : SampleCtx envCtx ab sBases dkBs)
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {sAddr sVal : SVal} {env : List Val}
    {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : sStoreOp w sAddr sVal slots = some slots')
    (hA : SValMatch sBases stFn round sAddr (envGet env addrVar))
    (hV : SValMatch sBases stFn round sVal (envGet env valVar))
    (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ stkBs', SSlotsMatch sBases stFn round stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hstkLen : stkBs.length = 25792 := hSlots.1
  have hSlotsUpd64 : ∀ (bs : List (BitVec 8)) (sl : SSlots) (off : Nat) (sv : S64Val) (x : BitVec 64),
      off + 8 ≤ 25792 → SSlotsMatch sBases stFn round bs sl → S64ValMatch sBases stFn 0#64 sv x →
      SSlotsMatch sBases stFn round (writeSlice bs off (Val.encodeLE .w64 (.int .w64 x))) (sSlotsSet64 sl off sv) := by
    intro bs sl off sv x hbnd hsl hsv
    refine ⟨by rw [writeSlice_length (by rw [encodeLE_w64_length, hsl.1]; exact hbnd), hsl.1], fun p hp => ?_⟩
    by_cases hpo : p = off
    · subst hpo; rw [sSlotsGet_set64_eq, readW64_writeSlice_eq bs p x (by rw [hsl.1]; exact hbnd)]; exact hsv
    · obtain ⟨hdisj, hget⟩ := sSlotsGet_set64_ne hpo hp; rw [hget] at hp ⊢
      rw [readW64_writeSlice_disjoint bs _ off p (by rw [encodeLE_w64_length, hsl.1]; exact hbnd) (by rw [encodeLE_w64_length]; omega)]
      exact hsl.2 p hp
  have hStkStore : ∀ (w' : MemW) (off : Nat) (patch : List (BitVec 8)),
      off + w'.bytes ≤ 25792 → envGet env addrVar = .int .w64 (sBases 0 + BitVec.ofNat 64 off) →
      Val.encodeLE w' (envGet env valVar) = patch → patch.length = w'.bytes →
      SSlotsMatch sBases stFn round (writeSlice stkBs off patch) slots' →
      (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w' addrVar valVar :: rest) env k := by
    intro w' off patch hbnd haddr hEnc hplen hSl'
    have hsp := ptsTo_split3 (base := sBases 0) (dq := .full) (bs := stkBs) (off := off) (len := w'.bytes) (by omega) (by have := hCtx.stk_nw; omega)
    let R := ptsTo (sBases 0) .full (stkBs.take off) ∗ ptsTo (sBases 0 + BitVec.ofNat 64 (off + w'.bytes)) .full (stkBs.drop (off + w'.bytes)) ∗ SampleRoSep sBases dqDk dkBs ∗ F
    have hPre : (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) = (ptsTo (sBases 0 + BitVec.ofNat 64 off) .full ((stkBs.drop off).take w'.bytes) ∗ R) := by
      dsimp only [R]; rw [hsp]; sep_perm
    rw [hPre]; apply wpOps_cons_store_full_erased (addr := sBases 0 + BitVec.ofNat 64 off) (hAddr := by simp only [envGet, haddr]) (hLen := by simp; omega)
    rw [hEnc]
    have hre := ptsTo_reassemble3 (base := sBases 0) (dq := .full) (bs := stkBs) (patch := patch) (off := off) (by rw [hplen]; omega) (by have := hCtx.stk_nw; omega)
    rw [hplen] at hre
    rw [show (R ∗ ptsTo (sBases 0 + BitVec.ofNat 64 off) .full patch) = (ptsTo (sBases 0) .full (writeSlice stkBs off patch) ∗ SampleRoSep sBases dqDk dkBs ∗ F) by
      dsimp only [R]; rw [← hre]; sep_perm]
    exact hCont _ hSl'
  cases w with
  | w8 | w16 | w32 => simp only [sStoreOp] at hStep; cases hStep
  | w64 =>
    cases sAddr <;> simp only [sStoreOp] at hStep; all_goals try cases hStep
    rename_i b off; cases b with | succ _ => cases hStep | zero =>
    simp only [] at hStep; split at hStep; swap; cases hStep
    rename_i hbnd; simp only [Nat.ble_eq, Nat.add_eq] at hbnd; simp only [Option.some.injEq] at hStep; subst hStep
    have hEncEq : Val.encodeLE .w64 (envGet env valVar) = Val.encodeLE .w64 (.int .w64 ((envGet env valVar).asInt .w64)) := by
      cases envGet env valVar with | int w' _ => cases w' <;> rfl | _ => rfl
    exact hStkStore .w64 off _ hbnd hA hEncEq (encodeLE_w64_length _)
      (hSlotsUpd64 stkBs slots off _ _ hbnd hSlots (sValToS64Val_sound hV))
  | w128 =>
    cases sAddr <;> simp only [sStoreOp] at hStep; all_goals try cases hStep
    rename_i b off; cases b with | succ _ => cases hStep | zero =>
    simp only [] at hStep; split at hStep; swap; cases hStep
    rename_i hbnd; simp only [Nat.ble_eq, Nat.add_eq] at hbnd
    have hStore128 : ∀ (hi lo : S64Val) (xh xl : BitVec 64),
        Val.encodeLE .w128 (envGet env valVar) = Val.encodeLE .w128 (.v128 (xh ++ xl)) →
        S64ValMatch sBases stFn 0#64 hi xh → S64ValMatch sBases stFn 0#64 lo xl →
        slots' = sSlotsSet64 (sSlotsSet64 slots off lo) (off + 8) hi →
        (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
          wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
      intro hi lo xh xl hEnc hhi hlo hslots'; subst hslots'
      exact hStkStore .w128 off _ hbnd hA hEnc (by simpa using Val.encodeLE_length .w128 (.v128 (xh ++ xl)))
        (by rw [writeSlice_w128_eq_two_w64 stkBs off xh xl (by omega)]
            exact hSlotsUpd64 _ _ (off + 8) hi xh (by omega) (hSlotsUpd64 stkBs slots off lo xl (by omega) hSlots hlo) hhi)
    cases sVal with
    | any =>
      simp only [Option.some.injEq] at hStep; subst hStep
      cases hvv : envGet env valVar with
      | v128 x => exact hStore128 .any .any (x.extractLsb' 64 64) (x.truncate 64) (by rw [hvv, bv128_recombine_lanes]) trivial trivial rfl
      | int _ _ | bool _ => exact hStore128 .any .any 0#64 0#64 (by rw [hvv]; rfl) trivial trivial rfl
    | val cv => cases cv with
      | v128 v =>
        simp only [Option.some.injEq] at hStep; subst hStep; simp only [SValMatch] at hV
        exact hStore128 (.s64 (.const (v.extractLsb' 64 64))) (.s64 (.const (v.truncate 64)))
          (v.extractLsb' 64 64) (v.truncate 64) (by simp only [envGet, hV, bv128_recombine_lanes]) rfl rfl rfl
      | _ => cases hStep
    | v128 hi lo =>
      simp only [Option.some.injEq] at hStep; subst hStep; rcases hV with ⟨xh, xl, hvv, hhi, hlo⟩
      exact hStore128 hi lo xh xl (by simp only [envGet, hvv]) hhi hlo rfl
    | _ => cases hStep

private theorem wpOps_sStepOp_call {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} {F : SepProp} (hCtx : SampleCtx envCtx ab sBases dkBs)
    {sym : SymId} {cc : CallConvId} {args : List VarId} {rest : List Op}
    {senv senv' : List SVal} {env : List Val} {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : sStepOp (.call sym cc args) senv slots = some (senv', slots'))
    (hEnv : SEnvMatch sBases stFn round senv env) (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ env' stkBs', SEnvMatch sBases stFn round senv' env' → SSlotsMatch sBases stFn round stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc args :: rest) env k := by
  have hstkLen : stkBs.length = 25792 := hSlots.1
  have hEnvGet : ∀ v, SValMatch sBases stFn round (senv.getD v .any) (envGet env v) := sEnvMatch_getD hEnv
  have hFalse : ∀ {P Q : SepProp}, (P ∗ ⌜False⌝) ⊢ Q := fun {P Q} => by rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
  have hDropSlots : ∀ (dOff n : Nat) (patch : List (BitVec 8)), patch.length = n → dOff + n ≤ 25792 →
      SSlotsMatch sBases stFn round (writeSlice stkBs dOff patch) (sSlotsDropRange slots dOff (dOff + n)) := fun dOff n patch hplen hbnd =>
    ⟨by rw [writeSlice_length (by omega), hstkLen], fun p hp => by
      obtain ⟨hpd, hget⟩ := sSlotsGet_dropRange hp; rw [hget] at hp ⊢
      rw [readW64_writeSlice_disjoint stkBs patch dOff p (by omega) (by omega)]; exact hSlots.2 p hp⟩
  have hCallCases : (sym = 0 ∧ cc = 1 ∧ ∃ dstV srcV lenV, args = [dstV, srcV, lenV]) ∨
      (sym = 1 ∧ cc = 1 ∧ ∃ dstV byteV lenV, args = [dstV, byteV, lenV]) := by
    match sym, cc, args with
    | 0, 1, [a, b, c] => exact Or.inl ⟨rfl, rfl, a, b, c, rfl⟩
    | 1, 1, [a, b, c] => exact Or.inr ⟨rfl, rfl, a, b, c, rfl⟩
    | 0, 0, _ | 0, _ + 2, _ | 0, 1, [] | 0, 1, [_] | 0, 1, [_, _] | 0, 1, _ :: _ :: _ :: _ :: _
    | 1, 0, _ | 1, _ + 2, _ | 1, 1, [] | 1, 1, [_] | 1, 1, [_, _] | 1, 1, _ :: _ :: _ :: _ :: _ | _ + 2, _, _ => simp [sStepOp] at hStep
  rcases hCallCases with ⟨rfl, rfl, dstV, srcV, lenV, rfl⟩ | ⟨rfl, rfl, dstV, byteV, lenV, rfl⟩
  · unfold sStepOp at hStep; have hD := hEnvGet dstV; have hS := hEnvGet srcV; have hL := hEnvGet lenV
    cases hd : senv.getD dstV .any <;> rw [hd] at hD <;> simp only [hd] at hStep <;> try cases hStep
    rename_i bd dOff; cases bd; swap; cases hStep
    cases hs : senv.getD srcV .any <;> rw [hs] at hS <;> simp only [hs] at hStep <;> try cases hStep
    rename_i bs sOff; cases bs; swap; cases hStep
    cases hl : senv.getD lenV .any <;> rw [hl] at hL <;> simp only [hl] at hStep <;> try cases hStep
    rename_i le; cases le with | const l => _ | _ => cases hStep
    simp only [] at hStep; split at hStep; swap; cases hStep
    rename_i hcond; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.add_eq] at hcond; rcases hcond with ⟨⟨hdBnd, hsBnd⟩, hdisj⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; simp only [SValMatch, evalS64] at hD hS hL
    let n := l.toNat; let dstOld := (stkBs.drop dOff).take n; let srcCur := (stkBs.drop sOff).take n
    obtain ⟨R, hSp, hReas⟩ := ptsTo_split_two_disjoint (base := sBases 0) (dq := .full) (bs := stkBs) (o1 := dOff) (l1 := n) (o2 := sOff) (l2 := n) (by omega) (by omega) hdisj (by have := hCtx.stk_nw; omega)
    have hArgsEq : envGetList env [dstV, srcV, lenV] = [.int .w64 (sBases 0 + BitVec.ofNat 64 dOff), .int .w64 (sBases 0 + BitVec.ofNat 64 sOff), .int .w64 l] := by
      simp only [envGetList, List.map_cons, List.map_nil, hD, hS, hL]
    refine AtomSep.Entails.trans ?_ (wpOps_cons_call_erased (P := R ∗ SampleRoSep sBases dqDk dkBs ∗ F) (hCall := hCtx.calls.call_memcpy .full dstOld srcCur) ?_)
    · rw [hArgsEq]; simp only [msMemcpyV4Spec]
      exact entails_pure_frame ⟨by simp [dstOld]; omega, by simp [srcCur]; omega, bv64_add_noWrap hCtx.stk_nw hdBnd, bv64_add_noWrap hCtx.stk_nw hsBnd⟩ (by rw [hSp]; sep_perm)
    · intro retVals; rw [hArgsEq]
      rcases retVals with _ | ⟨rv, _ | _⟩
      · simp only [msMemcpyV4Spec]; exact hFalse
      · cases rv with
        | int wr r0 =>
          cases wr <;> try (simp only [msMemcpyV4Spec]; exact hFalse)
          simp only [msMemcpyV4Spec]
          rw [show ((R ∗ SampleRoSep sBases dqDk dkBs ∗ F) ∗ ⌜r0 = sBases 0 + BitVec.ofNat 64 dOff⌝ ∗
                ptsTo (sBases 0 + BitVec.ofNat 64 dOff) .full srcCur ∗ ptsTo (sBases 0 + BitVec.ofNat 64 sOff) .full srcCur) =
              (⌜r0 = sBases 0 + BitVec.ofNat 64 dOff⌝ ∗ (ptsTo (sBases 0 + BitVec.ofNat 64 dOff) .full srcCur ∗ ptsTo (sBases 0 + BitVec.ofNat 64 sOff) .full srcCur ∗ R) ∗
                SampleRoSep sBases dqDk dkBs ∗ F) by sep_perm]
          refine AtomSep.pure_sepConj_elim_left fun hrv => ?_; subst hrv
          have hsrcLen : srcCur.length = n := by simp [srcCur]; omega
          rw [hReas srcCur hsrcLen]; exact hCont _ _ (.cons rfl hEnv) (hDropSlots dOff n srcCur hsrcLen hdBnd)
        | _ => simp only [msMemcpyV4Spec]; exact hFalse
      · simp only [msMemcpyV4Spec]; exact hFalse
  · unfold sStepOp at hStep; have hD := hEnvGet dstV; have hB := hEnvGet byteV; have hL := hEnvGet lenV
    cases hd : senv.getD dstV .any <;> rw [hd] at hD <;> simp only [hd] at hStep <;> try cases hStep
    rename_i bd dOff; cases bd; swap; cases hStep
    cases hb : senv.getD byteV .any <;> rw [hb] at hB <;> simp only [hb] at hStep <;> try cases hStep
    rename_i be
    cases hl : senv.getD lenV .any <;> rw [hl] at hL <;> simp only [hl] at hStep <;> try cases hStep
    rename_i le; cases le with | const l => _ | _ => cases hStep
    simp only [] at hStep; split at hStep; swap; cases hStep
    rename_i hdBnd; simp only [Nat.ble_eq, Nat.add_eq] at hdBnd; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; simp only [SValMatch, evalS64] at hD hB hL
    let n := l.toNat; let bv := evalS64 stFn 0#64 be; let dstOld := (stkBs.drop dOff).take n; let fillBs := List.replicate n (bv.truncate 8)
    have hsp := ptsTo_split3 (base := sBases 0) (dq := .full) (bs := stkBs) (off := dOff) (len := n) (by omega) (by have := hCtx.stk_nw; omega)
    have hArgsEq : envGetList env [dstV, byteV, lenV] = [.int .w64 (sBases 0 + BitVec.ofNat 64 dOff), .int .w64 bv, .int .w64 l] := by
      simp only [envGetList, List.map_cons, List.map_nil, hD, hB, hL, bv, evalS64]
    let R := ptsTo (sBases 0) .full (stkBs.take dOff) ∗ ptsTo (sBases 0 + BitVec.ofNat 64 (dOff + n)) .full (stkBs.drop (dOff + n))
    refine AtomSep.Entails.trans ?_ (wpOps_cons_call_erased (P := R ∗ SampleRoSep sBases dqDk dkBs ∗ F) (hCall := hCtx.calls.call_memset dstOld) ?_)
    · rw [hArgsEq]; simp only [msMemsetV4Spec]
      exact entails_pure_frame ⟨by simp [dstOld]; omega, bv64_add_noWrap hCtx.stk_nw hdBnd⟩ (by rw [hsp]; dsimp only [R]; sep_perm)
    · intro retVals; rw [hArgsEq]
      rcases retVals with _ | ⟨rv, _ | _⟩
      · simp only [msMemsetV4Spec]; exact hFalse
      · cases rv with
        | int wr r0 =>
          cases wr <;> try (simp only [msMemsetV4Spec]; exact hFalse)
          simp only [msMemsetV4Spec]
          rw [show ((R ∗ SampleRoSep sBases dqDk dkBs ∗ F) ∗ ⌜r0 = sBases 0 + BitVec.ofNat 64 dOff⌝ ∗ ptsTo (sBases 0 + BitVec.ofNat 64 dOff) .full fillBs) =
              (⌜r0 = sBases 0 + BitVec.ofNat 64 dOff⌝ ∗ (ptsTo (sBases 0 + BitVec.ofNat 64 dOff) .full fillBs ∗ R) ∗ SampleRoSep sBases dqDk dkBs ∗ F) by sep_perm]
          refine AtomSep.pure_sepConj_elim_left fun hrv => ?_; subst hrv
          have hre := ptsTo_reassemble3 (base := sBases 0) (dq := .full) (bs := stkBs) (patch := fillBs) (off := dOff) (by simp [fillBs]; omega) (by have := hCtx.stk_nw; omega)
          rw [show ((ptsTo (sBases 0 + BitVec.ofNat 64 dOff) .full fillBs ∗ R) ∗ SampleRoSep sBases dqDk dkBs ∗ F) =
              (ptsTo (sBases 0) .full (writeSlice stkBs dOff fillBs) ∗ SampleRoSep sBases dqDk dkBs ∗ F) by dsimp only [R]; simpa [fillBs] using congrArg (· ∗ SampleRoSep sBases dqDk dkBs ∗ F) hre]
          exact hCont _ _ (.cons rfl hEnv) (hDropSlots dOff n fillBs List.length_replicate hdBnd)
        | _ => simp only [msMemsetV4Spec]; exact hFalse
      · simp only [msMemsetV4Spec]; exact hFalse

private theorem wpOps_of_sStepOp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} {F : SepProp} (hCtx : SampleCtx envCtx ab sBases dkBs) (hRho : RhoInSt0 dkBs stFn)
    {op : Op} {rest : List Op} {senv senv' : List SVal} {env : List Val} {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : sStepOp op senv slots = some (senv', slots')) (hEnv : SEnvMatch sBases stFn round senv env) (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ env' stkBs', SEnvMatch sBases stFn round senv' env' → SSlotsMatch sBases stFn round stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (op :: rest) env k := by
  cases op with
  | pure p args =>
    simp only [sStepOp, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact wpOps_cons_pure_erased (hCont _ stkBs (.cons (sEvalPure_sound (tls := cfg.tlsBase) hCtx (sEnvMatch_gather hEnv args)) hEnv) hSlots)
  | load w addrVar =>
    simp only [sStepOp] at hStep; cases hs : sLoadOp w (senv.getD addrVar .any) slots with | none => rw [hs] at hStep; cases hStep | some sv =>
    rw [hs] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact wpOps_sLoadOp hCtx hRho hs (sEnvMatch_getD hEnv addrVar) hSlots fun v hvm => hCont (v :: env) stkBs (.cons hvm hEnv) hSlots
  | store w addrVar valVar =>
    simp only [sStepOp] at hStep; cases hs : sStoreOp w (senv.getD addrVar .any) (senv.getD valVar .any) slots with | none => rw [hs] at hStep; cases hStep | some sl1 =>
    rw [hs] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact wpOps_sStoreOp hCtx hs (sEnvMatch_getD hEnv addrVar) (sEnvMatch_getD hEnv valVar) hSlots fun stkBs' hSl' => hCont env stkBs' hEnv hSl'
  | isaRaw id args =>
    simp only [sStepOp] at hStep; cases he : sEvalRaw id (args.map fun i => senv.getD i .any) with | none => rw [he] at hStep; cases hStep | some sout =>
    rw [he] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    obtain ⟨vout, hRel, hUniq, hMatch⟩ := sEvalRaw_sound cfg (sEnvMatch_gather hEnv args) he
    have hLen := ProofLib.Arm64.V4.arm64RawRel_len cfg id (envGetList env args) [vout] hRel
    cases htab : arm64RawTable id with | none => simp [ProofLib.V4.rawRetTys, htab] at hLen | some triple =>
    rcases triple with ⟨eff, timing, retTys⟩
    exact wpOps_cons_isaRaw_erased htab fun outs hOuts _ => by rw [hUniq outs hOuts]; exact hCont (vout :: env) stkBs (.cons hMatch hEnv) hSlots
  | call sym cc args => exact wpOps_sStepOp_call hCtx hStep hEnv hSlots hCont
  | _ => simp [sStepOp] at hStep

private theorem wpOps_of_sStepOps {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)}
    {stFn : Nat → KeccakState} {round : Nat} {F : SepProp} (hCtx : SampleCtx envCtx ab sBases dkBs) (hRho : RhoInSt0 dkBs stFn)
    (ops : List Op) {senv senv' : List SVal} {env : List Val} {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : sStepOps ops senv slots = some (senv', slots')) (hEnv : SEnvMatch sBases stFn round senv env) (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ env' stkBs', SEnvMatch sBases stFn round senv' env' → SSlotsMatch sBases stFn round stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ k env') :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing senv env slots stkBs with
  | nil => simp only [sStepOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont env stkBs hEnv hSlots
  | cons op rest ih =>
    simp only [sStepOps] at hStep; cases h1 : sStepOp op senv slots with | none => rw [h1] at hStep; cases hStep | some p =>
    rcases p with ⟨senv1, slots1⟩; rw [h1] at hStep
    exact wpOps_of_sStepOp hCtx hRho h1 hEnv hSlots (fun env1 stkBs1 hEnv1 hSl1 => ih hStep hEnv1 hSl1)

private theorem wpBlockStep_of_sStepBlock {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {stFn : Nat → KeccakState} {round : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hRho : RhoInSt0 dkBs stFn)
    {blkId : BlockId} {sargs : List SVal} {args : List Val} {slots : SSlots} {stkBs : List (BitVec 8)} {tgt : BlockId} {tArgs : List SVal} {sl' : SSlots}
    (hStep : sStepBlock blkId sargs slots = some (.jump tgt tArgs sl'))
    (hArgs : SEnvMatch sBases stFn round sargs args) (hSlots : SSlotsMatch sBases stFn round stkBs slots)
    (hCont : ∀ vs stkBs', SEnvMatch sBases stFn round tArgs vs → SSlotsMatch sBases stFn round stkBs' sl' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump tgt vs) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit jump blkId args := by
  unfold sStepBlock at hStep; cases hblk : mlkemV5Decaps768_l1.blocks[blkId]? with | none => rw [hblk] at hStep; cases hStep | some blk =>
  rw [hblk] at hStep; dsimp only at hStep; cases hops : sStepOps blk.ops sargs.reverse slots with | none => rw [hops] at hStep; cases hStep | some p =>
  rcases p with ⟨senv', slots'⟩; rw [hops] at hStep; dsimp only at hStep
  unfold wpBlockStep; rw [hblk]; dsimp only
  rw [show arm64V4Arch.emitLeak .erased (ProofLib.V4.LeakEvent.blockEntry blkId) = emp from rfl]; change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  refine wpOps_of_sStepOps hCtx hRho blk.ops hops (List.forall₂_reverse_iff.mpr hArgs) hSlots (fun env' stkBs' hEnv' hSl' => ?_)
  cases ht : blk.term <;> rw [ht] at hStep <;> dsimp only at hStep
  · simp only [Option.some.injEq, SBlockOut.jump.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩
    exact wpTerm_br_erased (hCont _ stkBs' (sEnvMatch_gather hEnv' _) hSl')
  · rename_i c tBlk tArgs' fBlk fArgs'; have hC := sEnvMatch_getD hEnv' c
    cases hc : senv'.getD c .any <;> rw [hc] at hStep hC <;> try cases hStep
    rename_i cv; cases cv <;> try cases hStep
    rename_i b; cases b with
    | true => simp only [Option.some.injEq, SBlockOut.jump.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩; simp only [SValMatch] at hC; exact wpTerm_condBr_true_erased (hCond := by simp only [envGet, hC]) (hCont _ stkBs' (sEnvMatch_gather hEnv' tArgs') hSl')
    | false => simp only [Option.some.injEq, SBlockOut.jump.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩; simp only [SValMatch] at hC; exact wpTerm_condBr_false_erased (hCond := by simp only [envGet, hC]) (hCont _ stkBs' (sEnvMatch_gather hEnv' fArgs') hSl')
  all_goals cases hStep

private theorem jump_of_sRunN {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {stFn : Nat → KeccakState} {round : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hRho : RhoInSt0 dkBs stFn) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (n : Nat) {blkId : BlockId} {sargs : List SVal} {args : List Val} {slots : SSlots} {stkBs : List (BitVec 8)} {tgt : BlockId} {tArgs : List SVal} {sl' : SSlots}
    (hCont : ∀ vs stkBs', SEnvMatch sBases stFn round tArgs vs → SSlotsMatch sBases stFn round stkBs' sl' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump tgt vs)
    (hRun : sRunN n blkId sargs slots = some (.jump tgt tArgs sl'))
    (hArgs : SEnvMatch sBases stFn round sargs args) (hSlots : SSlotsMatch sBases stFn round stkBs slots) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump blkId args := by
  induction n generalizing blkId sargs args slots stkBs with
  | zero => simp only [sRunN, Option.some.injEq, SBlockOut.jump.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stkBs hArgs hSlots
  | succ n' ih =>
    simp only [sRunN] at hRun; cases h1 : sStepBlock blkId sargs slots with | none => simp only [h1] at hRun; cases hRun | some o1 =>
    cases o1 with | jump _ _ _ => simp only [h1] at hRun; exact (wpBlockStep_of_sStepBlock hCtx hRho h1 hArgs hSlots (fun vs1 stkBs1 hA1 hS1 => ih hRun hA1 hS1)).trans (hClosed blkId args)

private def sSlotsSub (slBig slSmall : SSlots) : Bool :=
  slSmall.all fun p =>
    match p.2 with
    | .any => true
    | v => decide (sSlotsGet slBig p.1 = v)

private theorem sSlotsMatch_of_sub {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState}
    {round : Nat} {stkBs : List (BitVec 8)} {slBig slSmall : SSlots}
    (hsub : sSlotsSub slBig slSmall = true)
    (hm : SSlotsMatch sBases stFn round stkBs slBig) :
    SSlotsMatch sBases stFn round stkBs slSmall := by
  refine ⟨hm.1, fun off hoff => ?_⟩
  have hmem : ∀ (l : SSlots), sSlotsSub slBig l = true → sSlotsGet l off ≠ .any →
      sSlotsGet slBig off = sSlotsGet l off := by
    intro l
    induction l with
    | nil => intro _ hne; exact absurd rfl hne
    | cons p rest ih =>
      intro hs hne; simp only [sSlotsSub, List.all_cons, Bool.and_eq_true] at hs
      simp only [sSlotsGet] at hne ⊢
      split at hne
      · rename_i heq; simp only [heq, ↓reduceIte]; have hpo := Nat.beq_eq.mp heq; subst hpo
        have hp1 := hs.1
        cases hv : p.2 with
        | any => exact absurd hv hne
        | ptr _ _ | s64 _ => rw [hv] at hp1; exact of_decide_eq_true hp1
      · rename_i hne'; simp only [hne']; exact ih hs.2 hne
  have heq := hmem slSmall hsub hoff
  rw [← heq]; exact hm.2 off (by rw [heq]; exact hoff)

/-! #### Pure Keccak Absorb & Shake128 Word Bridges -/

private def shake128InitSt (rho : List (BitVec 8)) (b32 b33 : BitVec 8) : KeccakState :=
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < 4 then readW64 rho (8 * idx)
    else if idx = 4 then
      0x1f0000#64 ||| (b33.zeroExtend 64 <<< 8) ||| b32.zeroExtend 64
    else if idx = 20 then 0x8000000000000000#64
    else 0#64

private theorem unpackLane64_readW64 (bs : List (BitVec 8)) (off : Nat) (hbnd : off + 8 ≤ bs.length) :
    CryptoGames.SHA3.unpackLane64 (readW64 bs off) = (bs.drop off).take 8 := by
  rw [← KeccakNeonDefs.leBytes64_eq_unpackLane64, ← ProofLib.V4.Tactics.val_encodeLE_w64,
    ← decodeLE_w64_slice]
  exact Val.encodeLE_decodeLE .w64 (by simp; omega)

private theorem packLane64_eq_readW64 (bs : List (BitVec 8)) (off : Nat) (hbnd : off + 8 ≤ bs.length) :
    CryptoGames.SHA3.packLane64 bs off = readW64 bs off := by
  rw [← KeccakNeonDefs.word64OfBytesLE_eq_packLane64]
  have he := AtomSep.Pure.leBytes64_word64OfBytesLE hbnd
  rw [← ProofLib.V4.Tactics.val_encodeLE_w64] at he
  have hd := Val.decodeLE_encodeLE (w := .w64) (v := .int .w64 (word64OfBytesLE bs off)) rfl
  rw [he, decodeLE_w64_slice] at hd
  exact (congrArg (fun x => x.asInt .w64) hd).symm

private theorem keccakAbsorb_eq_f1600_initSt (rho : List (BitVec 8)) (hrho : rho.length = 32) (b32 b33 : BitVec 8) :
    CryptoGames.SHA3.keccakAbsorb 21 0x1f#8 (rho ++ [b32, b33]) = keccakF1600 (shake128InitSt rho b32 b33) := by
  have hlen : (rho ++ [b32, b33]).length = 34 := by simp [hrho]
  simp only [CryptoGames.SHA3.keccakAbsorb, CryptoGames.SHA3.keccakPadBlocks, hlen, show 8 * 21 = 168 by decide,
    show (168 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, show 34 / 168 = 0 by decide,
    show 34 % 168 = 34 by decide, show 0 * 168 = 0 by decide, List.range_zero, List.map_nil, List.nil_append,
    List.drop_zero, List.foldl_cons, List.foldl_nil, CryptoGames.SHA3.keccakAbsorbBlock]
  apply congrArg keccakF1600
  let blk := (List.range 168).map fun j =>
    if j == 167 then (if j < 34 then (rho ++ [b32, b33]).getD j 0#8 else if j == 34 then 0x1f#8 else 0#8) ^^^ 0x80#8
    else if j < 34 then (rho ++ [b32, b33]).getD j 0#8 else if j == 34 then 0x1f#8 else 0#8
  have hblkGet : ∀ j < 168, blk.getD j 0#8 =
      if j == 167 then (if j < 34 then (rho ++ [b32, b33]).getD j 0#8 else if j == 34 then 0x1f#8 else 0#8) ^^^ 0x80#8
      else if j < 34 then (rho ++ [b32, b33]).getD j 0#8 else if j == 34 then 0x1f#8 else 0#8 := fun j hj => by
    simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hzeroB : ∀ j, 35 ≤ j → j < 167 → blk.getD j 0#8 = 0#8 := fun j h1 h2 => by
    rw [hblkGet j (by omega)]; simp [show ¬ (j < 34) by omega, show (j == 34) = false by simp; omega, show (j == 167) = false by simp; omega]
  apply Array.ext
  · simp [shake128InitSt]
  · intro i _ hi2
    have hi : i < 25 := by simpa [shake128InitSt] using hi2
    simp only [Array.getElem_ofFn, shake128InitSt]
    rw [show CryptoGames.SHA3.keccakZeroState.getD i 0#64 = 0#64 by simp [CryptoGames.SHA3.keccakZeroState, Array.getD, hi], BitVec.zero_xor]
    by_cases h21 : i < 21
    · simp only [h21, ↓reduceIte]
      by_cases h4 : i < 4
      · simp only [h4, ↓reduceIte, ← packLane64_eq_readW64 rho (8 * i) (by omega), CryptoGames.SHA3.packLane64]
        have hget : ∀ k < 8, blk.getD (8 * i + k) 0#8 = rho.getD (8 * i + k) 0#8 := fun k hk => by
          rw [hblkGet (8 * i + k) (by omega)]
          simp only [show (8 * i + k == 167) = false by simp; omega, Bool.false_eq_true, ↓reduceIte, show 8 * i + k < 34 by omega,
            List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 8 * i + k < rho.length)]
        have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
        rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
      · by_cases heq4 : i = 4
        · subst heq4; simp only [show ¬ (4 < 4) by omega, ↓reduceIte, CryptoGames.SHA3.packLane64]
          have h32 : blk.getD 32 0#8 = b32 := by rw [hblkGet 32 (by omega)]; simp [hrho]
          have h33 : blk.getD 33 0#8 = b33 := by rw [hblkGet 33 (by omega)]; simp [hrho]
          have h34 : blk.getD 34 0#8 = 0x1f#8 := by rw [hblkGet 34 (by omega)]; simp
          rw [show 8 * 4 = 32 by decide, h32, h33, h34, hzeroB 35 (by omega) (by omega), hzeroB 36 (by omega) (by omega),
            hzeroB 37 (by omega) (by omega), hzeroB 38 (by omega) (by omega), hzeroB 39 (by omega) (by omega)]
          bv_solve
        · by_cases heq20 : i = 20
          · subst heq20; simp only [show ¬ (20 < 4) by omega, show ¬ (20 = 4) by omega, ↓reduceIte, CryptoGames.SHA3.packLane64]
            have h167 : blk.getD 167 0#8 = 0x80#8 := by rw [hblkGet 167 (by omega)]; simp
            rw [show 8 * 20 = 160 by decide, h167, hzeroB 160 (by omega) (by omega), hzeroB 161 (by omega) (by omega),
              hzeroB 162 (by omega) (by omega), hzeroB 163 (by omega) (by omega), hzeroB 164 (by omega) (by omega),
              hzeroB 165 (by omega) (by omega), hzeroB 166 (by omega) (by omega)]; decide
          · simp only [h4, heq4, heq20, ↓reduceIte, CryptoGames.SHA3.packLane64]
            have h0 := hzeroB (8 * i) (by omega) (by omega)
            rw [h0, hzeroB (8 * i + 1) (by omega) (by omega), hzeroB (8 * i + 2) (by omega) (by omega),
              hzeroB (8 * i + 3) (by omega) (by omega), hzeroB (8 * i + 4) (by omega) (by omega),
              hzeroB (8 * i + 5) (by omega) (by omega), hzeroB (8 * i + 6) (by omega) (by omega),
              hzeroB (8 * i + 7) (by omega) (by omega)]; decide
    · simp only [h21, show ¬ (i < 4) by omega, show ¬ (i = 4) by omega, show ¬ (i = 20) by omega, ↓reduceIte]

private theorem slice168_eq_extractRate (bs : List (BitVec 8)) (base : Nat) (st : KeccakState)
    (hbnd : base + 168 ≤ bs.length)
    (hlanes : ∀ k < 21, readW64 bs (base + 8 * k) = st.getD k 0#64) :
    (bs.drop base).take 168 = CryptoGames.SHA3.keccakExtractRate 21 st := by
  have hgen : ∀ n, n ≤ 21 →
      (bs.drop base).take (8 * n) =
        ((List.range n).map fun idx => CryptoGames.SHA3.unpackLane64 (st.getD idx 0#64)).flatten := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n' ih =>
      intro hle
      rw [show 8 * (n' + 1) = 8 * n' + 8 by omega,
          List.take_add, List.drop_drop,
          ih (by omega), List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ← hlanes n' (by omega),
          unpackLane64_readW64 bs (base + 8 * n') (by omega)]
  exact hgen 21 (le_refl 21)

private theorem keccakPermuteN_succ_right (n : Nat) (s : KeccakState) :
    CryptoGames.SHA3.keccakPermuteN (n + 1) s = keccakF1600 (CryptoGames.SHA3.keccakPermuteN n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n' ih =>
    simp only [CryptoGames.SHA3.keccakPermuteN]
    exact ih (keccakF1600 s)

private theorem slice168_eq_shake128BlockAt (bs : List (BitVec 8)) (base : Nat)
    (seed : List (BitVec 8)) (blkIdx : Nat) (hbnd : base + 168 ≤ bs.length)
    (hlanes : ∀ k < 21, readW64 bs (base + 8 * k) =
      (keccakPermuteN blkIdx (keccakAbsorb 21 0x1f#8 seed)).getD k 0#64) :
    (bs.drop base).take 168 = CryptoGames.SHA3.shake128BlockAt seed blkIdx :=
  slice168_eq_extractRate bs base _ hbnd hlanes

private theorem slice504_eq_shake128FirstBlocks3 (bs : List (BitVec 8)) (base : Nat)
    (seed : List (BitVec 8))
    (h0 : (bs.drop base).take 168 = CryptoGames.SHA3.shake128BlockAt seed 0)
    (h1 : (bs.drop (base + 168)).take 168 = CryptoGames.SHA3.shake128BlockAt seed 1)
    (h2 : (bs.drop (base + 336)).take 168 = CryptoGames.SHA3.shake128BlockAt seed 2) :
    (bs.drop base).take 504 = shake128FirstBlocks seed 3 := by
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.shake128FirstBlocks_three,
    ← h0, ← h1, ← h2]
  rw [show (504 : Nat) = (168 + 168) + 168 by decide, List.take_add, List.take_add,
    List.drop_drop, List.drop_drop]

/-! ### Section 3.5: Concrete Keccak-24 (`MlKemV5RejKeccak`) + Glue Transitions -/

private def s64ValCompat (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool))
    (actual target : S64Val) : Bool :=
  match target with
  | .any => true
  | .ptr b o => s64ValBeq actual (.ptr b o)
  | .s64 (.const c) => s64ValBeq actual (.s64 (.const c))
  | .s64 (.laneAdd1 _ _) => false
  | .s64 (.lane st ln) =>
    match actual with
    | .s64 (.lane st' ln') =>
      if Nat.beq ln' ln && stEq st' st then true
      else match initRow? with
      | some (_, only3) =>
        (if only3 then Nat.beq st 3 else (Nat.beq st 1 || Nat.beq st 2)) && Nat.beq st' 0 && Nat.beq ln' ln && Nat.blt ln 4
      | none => false
    | .s64 (.const c) =>
      match initRow? with
      | some (r, only3) =>
        if (if only3 then Nat.beq st 3 else (Nat.beq st 1 || Nat.beq st 2)) then
          let col := Nat.sub st 1
          if Nat.beq ln 4 then Nat.beq c.toNat (0x1f0000#64 ||| (BitVec.ofNat 64 col <<< 8) ||| BitVec.ofNat 64 r).toNat
          else if Nat.beq ln 20 then Nat.beq c.toNat (0x8000000000000000#64).toNat
          else Nat.ble 5 ln && Nat.blt ln 25 && Nat.beq c.toNat 0
        else Nat.beq st 14 && Nat.beq ln 0 && Nat.beq c.toNat (BitVec.ofNat 64 r).toNat
      | none => false
    | _ => false

private def sValCompat (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (actual target : SVal) : Bool :=
  match target with
  | .any => true
  | .v128 th tl => match actual with | .v128 ah al => s64ValCompat stEq initRow? ah th && s64ValCompat stEq initRow? al tl | _ => false
  | .w64 te => match actual with | .w64 ae => s64ValCompat stEq initRow? (.s64 ae) (.s64 te) | _ => false
  | .val cv => sValBeq actual (.val cv) | .ptr b o => sValBeq actual (.ptr b o)
  | .ptrPage b o => sValBeq actual (.ptrPage b o) | .ptrPageOff b o => sValBeq actual (.ptrPageOff b o)

private def sEnvCompat (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (actual target : List SVal) : Bool :=
  Nat.beq actual.length target.length && (actual.zip target).all fun p => sValCompat stEq initRow? p.1 p.2

private def sSlotsCompatWith (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (get : Nat → S64Val) (slTarget : SSlots) : Bool :=
  slTarget.all fun p => s64ValCompat stEq initRow? (get p.1) p.2

private def sSlotsCompat (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (slActual slTarget : SSlots) : Bool :=
  sSlotsCompatWith stEq initRow? (sSlotsGet slActual) slTarget

private def InitRowOk (dkBs : List (BitVec 8)) (stFn1 stFn2 : Nat → KeccakState) (initRow? : Option (Nat × Bool)) : Prop :=
  ∀ r only3, initRow? = some (r, only3) → r < 256 ∧
    (∀ k < 4, (stFn1 0).getD k 0#64 = readW64 ((dkBs.drop 2304).take 32) (8 * k)) ∧
    (∀ col < 3, (only3 = false ∧ col < 2 ∨ only3 = true ∧ col = 2) →
      stFn2 (col + 1) = shake128InitSt ((dkBs.drop 2304).take 32) (BitVec.ofNat 8 r) (BitVec.ofNat 8 col)) ∧
    (stFn2 14).getD 0 0#64 = BitVec.ofNat 64 r

private theorem shake128InitSt_getD (rho : List (BitVec 8)) (b32 b33 : BitVec 8) (i : Nat) (hi : i < 25) :
    (shake128InitSt rho b32 b33).getD i 0#64 =
      if i < 4 then readW64 rho (8 * i)
      else if i = 4 then 0x1f0000#64 ||| (b33.zeroExtend 64 <<< 8) ||| b32.zeroExtend 64
      else if i = 20 then 0x8000000000000000#64 else 0#64 := by simp [shake128InitSt, Array.getD, hi]

private theorem s64ValMatch_of_compat {sBases : Nat → BitVec 64} {stFn1 stFn2 : Nat → KeccakState} {rcVal : BitVec 64}
    {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {dkBs : List (BitVec 8)}
    (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b) (hInit : InitRowOk dkBs stFn1 stFn2 initRow?)
    {actual target : S64Val} {x : BitVec 64} (hc : s64ValCompat stEq initRow? actual target = true)
    (hm : S64ValMatch sBases stFn1 rcVal actual x) : S64ValMatch sBases stFn2 rcVal target x := by
  have hColOf : ∀ {st : Nat} {only3 : Bool}, (if only3 then Nat.beq st 3 else (Nat.beq st 1 || Nat.beq st 2)) = true →
      st - 1 < 3 ∧ st - 1 + 1 = st ∧ (only3 = false ∧ st - 1 < 2 ∨ only3 = true ∧ st - 1 = 2) := fun {st only3} hst => by
    cases only3 <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Nat.beq_eq] at hst
    · exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩
  cases target with
  | any => trivial
  | ptr b o => simp only [s64ValCompat] at hc; rw [s64ValBeq_sound hc] at hm; exact hm
  | s64 te => cases te with
    | const c => simp only [s64ValCompat] at hc; rw [s64ValBeq_sound hc] at hm; exact hm
    | laneAdd1 _ _ => cases hc
    | lane st ln =>
      simp only [s64ValCompat] at hc; cases actual with | any | ptr _ _ => simp at hc | s64 ae => cases ae with
      | laneAdd1 _ _ => cases hc
      | lane st' ln' =>
        dsimp only at hc; split at hc
        · rename_i h1; simp only [Bool.and_eq_true, Nat.beq_eq] at h1; rcases h1 with ⟨rfl, hse⟩
          simp only [S64ValMatch, evalS64] at hm ⊢; rw [← hStEq st' st hse]; exact hm
        · cases hInitR : initRow? with | none => rw [hInitR] at hc; cases hc | some p =>
          rcases p with ⟨r, only3⟩; rw [hInitR] at hc; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
          rcases hc with ⟨⟨⟨hst, rfl⟩, rfl⟩, hln4⟩; obtain ⟨_, hRho, hInitSt, _⟩ := hInit r only3 hInitR
          have hcol := hColOf hst; simp only [S64ValMatch, evalS64] at hm ⊢
          rw [← hcol.2.1, hInitSt (st - 1) hcol.1 hcol.2.2, shake128InitSt_getD _ _ _ ln' (by omega)]; simp only [hln4, ↓reduceIte]; rw [← hRho ln' hln4]; exact hm
      | const c =>
        dsimp only at hc; cases hInitR : initRow? with | none => rw [hInitR] at hc; cases hc | some p =>
        rcases p with ⟨r, only3⟩; rw [hInitR] at hc; dsimp only at hc; obtain ⟨hr256, _, hInitSt, hR14⟩ := hInit r only3 hInitR
        by_cases hst : (if only3 then Nat.beq st 3 else (Nat.beq st 1 || Nat.beq st 2)) = true
        · simp only [hst, ↓reduceIte] at hc; have hcol := hColOf hst
          have hzeroExt : ∀ n < 256, (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := fun n hn => by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hn]
          simp only [S64ValMatch, evalS64] at hm ⊢; rw [hm, ← hcol.2.1, hInitSt (st - 1) hcol.1 hcol.2.2]
          split at hc
          · rename_i h4; simp only [Nat.beq_eq] at hc h4; subst h4; rw [BitVec.eq_of_toNat_eq hc, shake128InitSt_getD _ _ _ 4 (by omega), hzeroExt (st - 1) (by omega), hzeroExt r hr256]; simp
          · split at hc
            · rename_i h20; simp only [Nat.beq_eq] at hc h20; subst h20; rw [BitVec.eq_of_toNat_eq hc, shake128InitSt_getD _ _ _ 20 (by omega)]; simp
            · rename_i hne4 hne20; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hc
              have hne4' : ln ≠ 4 := fun h => hne4 (Nat.beq_eq.mpr h)
              have hne20' : ln ≠ 20 := fun h => hne20 (Nat.beq_eq.mpr h)
              rcases hc with ⟨⟨hge5, hlt25⟩, hc0⟩; rw [BitVec.eq_of_toNat_eq (by simpa using hc0 : c.toNat = (0#64).toNat), shake128InitSt_getD _ _ _ ln hlt25]; simp [show ¬ (ln < 4) by omega, hne4', hne20']
        · simp only [Bool.not_eq_true] at hst; rw [hst] at hc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hc
          rcases hc with ⟨⟨rfl, rfl⟩, hcEq⟩; simp only [S64ValMatch, evalS64] at hm ⊢; rw [hm, BitVec.eq_of_toNat_eq hcEq, hR14]

private theorem sValMatch_of_compat {sBases : Nat → BitVec 64} {stFn1 stFn2 : Nat → KeccakState} {round : Nat}
    {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {dkBs : List (BitVec 8)}
    (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b) (hInit : InitRowOk dkBs stFn1 stFn2 initRow?)
    {actual target : SVal} {v : Val} (hc : sValCompat stEq initRow? actual target = true)
    (hm : SValMatch sBases stFn1 round actual v) : SValMatch sBases stFn2 round target v := by
  cases target with
  | any => trivial
  | val _ | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => simp only [sValCompat] at hc; rw [sValBeq_sound hc] at hm; exact hm
  | w64 te => cases actual with
    | w64 ae => simp only [sValCompat] at hc; simp only [SValMatch] at hm ⊢; rw [hm]; exact congrArg (Val.int .w64) (s64ValMatch_of_compat hStEq hInit hc (show S64ValMatch sBases stFn1 0#64 (.s64 ae) _ from rfl))
    | _ => simp [sValCompat] at hc
  | v128 th tl => cases actual with
    | v128 ah al => simp only [sValCompat, Bool.and_eq_true] at hc; rcases hm with ⟨xh, xl, hv, hmh, hml⟩; exact ⟨xh, xl, hv, s64ValMatch_of_compat hStEq hInit hc.1 hmh, s64ValMatch_of_compat hStEq hInit hc.2 hml⟩
    | _ => simp [sValCompat] at hc

private theorem sEnvMatch_of_compat {sBases : Nat → BitVec 64} {stFn1 stFn2 : Nat → KeccakState} {round : Nat}
    {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {dkBs : List (BitVec 8)}
    (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b) (hInit : InitRowOk dkBs stFn1 stFn2 initRow?)
    {actual target : List SVal} {env : List Val} (hc : sEnvCompat stEq initRow? actual target = true)
    (hm : SEnvMatch sBases stFn1 round actual env) : SEnvMatch sBases stFn2 round target env := by
  induction hm generalizing target with
  | nil => cases target with | nil => exact .nil | cons _ _ => simp [sEnvCompat] at hc
  | cons h1 _ ih => cases target with | nil => simp [sEnvCompat] at hc | cons th tt =>
    simp only [sEnvCompat, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Nat.beq_eq, Nat.add_right_cancel_iff] at hc
    exact .cons (sValMatch_of_compat hStEq hInit hc.2.1 h1) (ih (by simp only [sEnvCompat, hc.1, Nat.beq_refl, hc.2.2, Bool.and_self]))

private theorem sSlotsMatch_of_compat {sBases : Nat → BitVec 64} {stFn1 stFn2 : Nat → KeccakState} {round : Nat}
    {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {dkBs : List (BitVec 8)}
    (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b) (hInit : InitRowOk dkBs stFn1 stFn2 initRow?)
    {stkBs : List (BitVec 8)} {slActual slTarget : SSlots} (hc : sSlotsCompat stEq initRow? slActual slTarget = true)
    (hm : SSlotsMatch sBases stFn1 round stkBs slActual) : SSlotsMatch sBases stFn2 round stkBs slTarget := by
  refine ⟨hm.1, fun off hoff => ?_⟩
  have hmem : ∀ l : SSlots, sSlotsCompat stEq initRow? slActual l = true → sSlotsGet l off ≠ .any →
      s64ValCompat stEq initRow? (sSlotsGet slActual off) (sSlotsGet l off) = true := by
    intro l; induction l with | nil => intro _ hne; exact absurd rfl hne | cons p rest ih =>
      intro hs hne; simp only [sSlotsCompat, sSlotsCompatWith, List.all_cons, Bool.and_eq_true] at hs; simp only [sSlotsGet] at hne ⊢
      split at hne; · rename_i heq; simp only [heq, ↓reduceIte]; have hpo := Nat.beq_eq.mp heq; subst hpo; exact hs.1
      · rename_i hne'; simp only [hne']; exact ih hs.2 hne
  have hco := hmem slTarget hc hoff
  have hactNe : sSlotsGet slActual off ≠ .any := by
    intro heq; rw [heq] at hco; cases hget : sSlotsGet slTarget off with
    | any => exact hoff hget | ptr _ _ => rw [hget] at hco; simp [s64ValCompat, s64ValBeq] at hco | s64 e => rw [hget] at hco; cases e <;> simp [s64ValCompat, s64ValBeq] at hco
  exact s64ValMatch_of_compat hStEq hInit hco (hm.2 off hactNe)

private theorem sEnvMatch_replaceAt {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat}
    {senv : List SVal} {env : List Val} (idx : Nat) (svOld svNew : SVal) (hOld : senv.getD idx .any = svOld)
    (hEq : ∀ v, SValMatch sBases stFn round svOld v → SValMatch sBases stFn round svNew v)
    (hm : SEnvMatch sBases stFn round senv env) : SEnvMatch sBases stFn round (senv.set idx svNew) env := by
  induction hm generalizing idx with
  | nil => exact .nil
  | cons h1 _ ih => cases idx with
    | zero => simp only [List.getD_cons_zero] at hOld; subst hOld; exact .cons (hEq _ h1) ‹_›
    | succ idx' => simp only [List.getD_cons_succ] at hOld; exact .cons h1 (ih idx' hOld)

private def sSlotsSubWith (get : Nat → S64Val) (slSmall : SSlots) : Bool :=
  slSmall.all fun p => match p.2 with | .any => true | v => s64ValBeq (get p.1) v
private def sSlotsSubFast (slBig slSmall : SSlots) : Bool := sSlotsSubWith (sSlotsGet slBig) slSmall
private theorem sSlotsSubFast_sound {slBig slSmall : SSlots} (h : sSlotsSubFast slBig slSmall = true) : sSlotsSub slBig slSmall = true := by
  simp only [sSlotsSubFast, sSlotsSubWith, sSlotsSub, List.all_eq_true] at h ⊢; intro p hp; have hp' := h p hp
  cases hv : p.2 with | any => rfl | ptr _ _ | s64 _ => rw [hv] at hp'; exact decide_eq_true (s64ValBeq_sound hp')

/-! #### Shared `MlKemV5RejKeccak.checkKeccak24Flat` Bridge for Loops `K1..K8` -/

private def s64Inactive (s0 s1 : Nat) : S64 → Bool | .const _ => true | .lane st _ | .laneAdd1 st _ => !Nat.beq st s0 && !Nat.beq st s1
private def s64ValInactive (s0 s1 : Nat) : S64Val → Bool | .any | .ptr _ _ => true | .s64 e => s64Inactive s0 s1 e
private def sValInactive (s0 s1 : Nat) : SVal → Bool | .w64 e => s64Inactive s0 s1 e | .v128 h l => s64ValInactive s0 s1 h && s64ValInactive s0 s1 l | _ => true

private def findSValIdx (aIn : List SVal) (sv : SVal) : Nat :=
  let rec go (i : Nat) : List SVal → Nat | [] => 0 | x :: xs => if sValBeq x sv then i else go (i + 1) xs
  go 0 aIn

private def sValToKParam (s0 s1 rcIdx idx : Nat) : SVal → KeccakNeonPermute.KParamDesc
  | .v128 (.s64 (.lane stHi kHi)) (.s64 (.lane stLo kLo)) => if Nat.beq stLo s0 && Nat.beq stHi s1 && Nat.beq kLo kHi && Nat.blt kLo 25 then .lane kLo else .pass idx
  | .ptr 2 0 => .rcBase | .ptr 0 off => .abOff (BitVec.ofNat 64 off)
  | sv => if Nat.beq idx rcIdx && sValBeq sv (.w64 (.const 0#64)) then .rcOff else .pass idx

private def mapKParams (s0 s1 rcIdx : Nat) : Nat → List SVal → List KeccakNeonPermute.KParamDesc
  | _, [] => [] | idx, sv :: rest => sValToKParam s0 s1 rcIdx idx sv :: mapKParams s0 s1 rcIdx (idx + 1) rest

private def sValToKExit (s0 s1 : Nat) (aIn : List SVal) : SVal → KeccakNeonPermute.KExitDesc
  | .v128 (.s64 (.lane stHi kHi)) (.s64 (.lane stLo kLo)) =>
    if Nat.beq stLo s0 && Nat.beq stHi s1 && Nat.beq kLo kHi && Nat.blt kLo 25 then .lane kLo else .pass (findSValIdx aIn (.v128 (.s64 (.lane stHi kHi)) (.s64 (.lane stLo kLo))))
  | .ptr 2 0 => .rcBase | .ptr 0 off => .abOff (BitVec.ofNat 64 off) | sv => .pass (findSValIdx aIn sv)

private def collectActiveSpillsWith (s0 s1 : Nat) (get : Nat → S64Val) (sl : SSlots) : List (Nat × Nat) :=
  (sl.filterMap fun (off, sv) =>
    if Nat.beq (Nat.land off 15) 0 then match sv with
      | .s64 (.lane stLo k) => if Nat.beq stLo s0 && Nat.blt k 25 then match get (Nat.add off 8) with
          | .s64 (.lane stHi k') => if Nat.beq stHi s1 && Nat.beq k' k then some (off, k) else none | _ => none else none
      | _ => none
    else none).eraseDups

private def collectActiveSpills (s0 s1 : Nat) (sl : SSlots) : List (Nat × Nat) :=
  collectActiveSpillsWith s0 s1 (sSlotsGet sl) sl

private def collectLoopStoreOffsBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (hdr : BlockId) (aIn : List SVal) : List Nat :=
  let rec stepOps : List Op → List (Option Nat) → List Nat → List (Option Nat) × List Nat
    | [], env, acc => (env, acc)
    | .pure (.allocaAddr 0 off) [] :: rest, env, acc => stepOps rest ((if 0 ≤ off then some off.toNat else none) :: env) acc
    | .store .w128 addrVar _ :: rest, env, acc => stepOps rest env (match env.getD addrVar none with | some o => o :: acc | none => acc)
    | .store _ _ _ :: rest, env, acc => stepOps rest env acc
    | _ :: rest, env, acc => stepOps rest (none :: env) acc
  let rec go : Nat → BlockId → List (Option Nat) → List Nat → List Nat
    | 0, _, _, acc => acc.eraseDups
    | fuel + 1, bid, env, acc => match bt.get? bid with
      | none => acc.eraseDups
      | some blk => let (env', acc') := stepOps blk.ops env acc; match blk.term with
        | .br tgt args => go fuel tgt (args.map fun i => env'.getD i none).reverse acc' | _ => acc'.eraseDups
  go 8 hdr (aIn.map fun | .ptr 0 off => some off | _ => none).reverse []

private def collectLoopStoreOffs (hdr : BlockId) (aIn : List SVal) : List Nat :=
  collectLoopStoreOffsBt dec768BlocksTree hdr aIn

private def mkKeccakCfgWithBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (s0 s1 rcIdx : Nat) (hdr : BlockId) (aIn eOut : List SVal) (getIn getOut : Nat → S64Val) (slIn slOut : SSlots) : MlKemV5RejKeccak.KeccakLoopCfg :=
  MlKemV5RejKeccak.KeccakLoopCfg.ofSpills (mapKParams s0 s1 rcIdx 0 aIn) (collectActiveSpillsWith s0 s1 getIn slIn)
    (collectActiveSpillsWith s0 s1 getOut slOut) (collectLoopStoreOffsBt bt hdr aIn) (eOut.map (sValToKExit s0 s1 aIn))

private def mkKeccakCfgWith (s0 s1 rcIdx : Nat) (hdr : BlockId) (aIn eOut : List SVal) (getIn getOut : Nat → S64Val) (slIn slOut : SSlots) : MlKemV5RejKeccak.KeccakLoopCfg :=
  mkKeccakCfgWithBt dec768BlocksTree s0 s1 rcIdx hdr aIn eOut getIn getOut slIn slOut

private def mkKeccakCfg (s0 s1 rcIdx : Nat) (hdr : BlockId) (aIn eOut : List SVal) (slIn slOut : SSlots) : MlKemV5RejKeccak.KeccakLoopCfg :=
  mkKeccakCfgWith s0 s1 rcIdx hdr aIn eOut (sSlotsGet slIn) (sSlotsGet slOut) slIn slOut

private def sValExitOk (s0 s1 : Nat) (aIn : List SVal) (sv : SVal) : Bool :=
  let passOk := fun () => let idx := findSValIdx aIn sv; Nat.blt idx aIn.length && sValBeq (aIn.getD idx .any) sv && sValInactive s0 s1 sv
  match sv with
  | .v128 (.s64 (.lane stHi kHi)) (.s64 (.lane stLo kLo)) => if Nat.beq stLo s0 && Nat.beq stHi s1 && Nat.beq kLo kHi && Nat.blt kLo 25 then true else passOk ()
  | .ptr 2 0 | .ptr 0 _ => true | _ => passOk ()

private def checkInSlotsMatchWith (s0 s1 : Nat) (kcfg : MlKemV5RejKeccak.KeccakLoopCfg) (getIn : Nat → S64Val) : Bool :=
  kcfg.inSlots.all fun p => match p.2 with
    | none => true
    | some k => Nat.ble (Nat.add p.1.toNat 16) 25792 && s64ValBeq (getIn p.1.toNat) (.s64 (.lane s0 k)) && s64ValBeq (getIn (Nat.add p.1.toNat 8)) (.s64 (.lane s1 k))

private def checkInSlotsMatch (s0 s1 : Nat) (kcfg : MlKemV5RejKeccak.KeccakLoopCfg) (slIn : SSlots) : Bool :=
  checkInSlotsMatchWith s0 s1 kcfg (sSlotsGet slIn)

private def checkOutSlotItemWith (s0 s1 : Nat) (kcfg : MlKemV5RejKeccak.KeccakLoopCfg) (getIn : Nat → S64Val) (off : Nat) (sv : S64Val) : Bool :=
  match sv with
  | .any => true
  | .ptr _ _ | .s64 _ =>
    (kcfg.outSlots.any fun p => match p.2 with
      | none => false
      | some k => Nat.ble (Nat.add p.1.toNat 16) 25792 && ((Nat.beq p.1.toNat off && s64ValBeq sv (.s64 (.lane s0 k))) || (Nat.beq (Nat.add p.1.toNat 8) off && s64ValBeq sv (.s64 (.lane s1 k))))) ||
    (kcfg.slots.all (fun s => Nat.ble (Nat.add off 8) s.1 || Nat.ble (Nat.add s.1 16) off) && s64ValBeq (getIn off) sv && s64ValInactive s0 s1 sv && Nat.ble (Nat.add off 8) 25792)

private def checkOutSlotItem (s0 s1 : Nat) (kcfg : MlKemV5RejKeccak.KeccakLoopCfg) (slIn : SSlots) (off : Nat) (sv : S64Val) : Bool :=
  checkOutSlotItemWith s0 s1 kcfg (sSlotsGet slIn) off sv

private def checkKeccak24FlatBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (bid exitBid : BlockId) (stkLen : Nat)
    (cfg : MlKemV5RejKeccak.KeccakLoopCfg) (fuel : Nat := 8) : Bool :=
  cfg.flatValid stkLen &&
  MlKemV5RejKeccak.simKeccak24ChainFast bt bid exitBid cfg fuel bid
    (MlKemV5RejKeccak.ChunkEnv.ofArgs (cfg.params.map (fun p => .base p.initKVal)))
    (KeccakNeonPermute.initSymSlots 0 cfg.inSlots)

private def forceKCfg {β : Type} (c : MlKemV5RejKeccak.KeccakLoopCfg) (k : MlKemV5RejKeccak.KeccakLoopCfg → β) : β :=
  forceList c.params fun ps => forceList c.slots fun sls => forceList c.exitArgs fun ex =>
    k { params := ps, slots := sls, exitArgs := ex }
private theorem forceKCfg_eq {β : Type} (c : MlKemV5RejKeccak.KeccakLoopCfg) (k : MlKemV5RejKeccak.KeccakLoopCfg → β) :
    forceKCfg c k = k c := by
  cases c; simp only [forceKCfg, forceList_eq]

private def buildOutSlotMap (s0 s1 : Nat) : List (BitVec 64 × Option Nat) → NatTrie S64Val → NatTrie S64Val
  | [], acc => acc
  | (_, none) :: rest, acc => buildOutSlotMap s0 s1 rest acc
  | (bv, some k) :: rest, acc =>
    let off := bv.toNat
    if Nat.ble (Nat.add off 16) 25792 && Nat.beq (Nat.land off 7) 0 then
      let q := Nat.shiftRight off 3
      MlKemV5RejKeccak.forceTrie ((acc.set q (some (.s64 (.lane s0 k)))).set (Nat.add q 1) (some (.s64 (.lane s1 k)))) fun acc' =>
        buildOutSlotMap s0 s1 rest acc'
    else buildOutSlotMap s0 s1 rest acc

private theorem buildOutSlotMap_sound {s0 s1 : Nat} :
    ∀ {outs : List (BitVec 64 × Option Nat)} {acc : NatTrie S64Val} {off : Nat} {sv : S64Val},
    off % 8 = 0 → (buildOutSlotMap s0 s1 outs acc).get? (Nat.shiftRight off 3) = some sv →
    acc.get? (Nat.shiftRight off 3) = some sv ∨
    outs.any (fun p => match p.2 with
      | none => false
      | some k => Nat.ble (Nat.add p.1.toNat 16) 25792 && ((Nat.beq p.1.toNat off && s64ValBeq sv (.s64 (.lane s0 k))) || (Nat.beq (Nat.add p.1.toNat 8) off && s64ValBeq sv (.s64 (.lane s1 k))))) = true
  | [], _, _, _, _, h => Or.inl h
  | (_, none) :: rest, acc, off, sv, hm, h => by
    rcases buildOutSlotMap_sound (outs := rest) hm h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simp [h2])
  | (bv, some k) :: rest, acc, off, sv, hm, h => by
    unfold buildOutSlotMap at h; dsimp only at h; split at h
    · rename_i hcond; rw [forceTrie_eq] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_land7_eq] at hcond
      rcases buildOutSlotMap_sound (outs := rest) hm h with h1 | h2
      · rw [NatTrie.get?_set] at h1
        by_cases hq1 : Nat.shiftRight off 3 = Nat.add (Nat.shiftRight bv.toNat 3) 1
        · simp only [hq1, ↓reduceIte, Option.some.injEq] at h1; subst h1
          have hoff : Nat.add bv.toNat 8 = off := by rw [nat_shr3_eq, nat_shr3_eq] at hq1; change off / 8 = bv.toNat / 8 + 1 at hq1; change bv.toNat + 8 = off; omega
          exact Or.inr (by simp [List.any_cons, Nat.ble_eq.mpr hcond.1, Nat.beq_eq.mpr hoff, s64ValBeq, s64Beq])
        · simp only [hq1, ↓reduceIte, NatTrie.get?_set] at h1
          by_cases hq0 : Nat.shiftRight off 3 = Nat.shiftRight bv.toNat 3
          · simp only [hq0, ↓reduceIte, Option.some.injEq] at h1; subst h1
            have hoff : bv.toNat = off := by rw [nat_shr3_eq, nat_shr3_eq] at hq0; omega
            exact Or.inr (by simp [List.any_cons, Nat.ble_eq.mpr hcond.1, Nat.beq_eq.mpr hoff, s64ValBeq, s64Beq])
          · simp only [hq0, ↓reduceIte] at h1; exact Or.inl h1
      · exact Or.inr (by simp [h2])
    · rcases buildOutSlotMap_sound (outs := rest) hm h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp [h2])

private def buildSlotHit : List (Nat × Option Nat × Option Nat) → NatTrie Unit → NatTrie Unit
  | [], acc => acc
  | (off, _, _) :: rest, acc =>
    let q := Nat.shiftRight off 3
    MlKemV5RejKeccak.forceTrie ((acc.set q (some ())).set (Nat.add q 1) (some ())) fun acc' =>
      buildSlotHit rest acc'

private theorem buildSlotHit_none_sound :
    ∀ {sls : List (Nat × Option Nat × Option Nat)} {acc : NatTrie Unit} {off : Nat},
    off % 8 = 0 → sls.all (fun s => Nat.beq (Nat.land s.1 7) 0) = true →
    (buildSlotHit sls acc).get? (Nat.shiftRight off 3) = none →
    acc.get? (Nat.shiftRight off 3) = none ∧
    sls.all (fun s => Nat.ble (Nat.add off 8) s.1 || Nat.ble (Nat.add s.1 16) off) = true
  | [], _, _, _, _, h => ⟨h, rfl⟩
  | (sOff, a, b) :: rest, acc, off, hm, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hSOff : sOff % 8 = 0 := by rw [← nat_land7_eq]; exact Nat.beq_eq.mp hall.1
    unfold buildSlotHit at h; dsimp only at h; rw [forceTrie_eq] at h
    obtain ⟨h1, hrest⟩ := buildSlotHit_none_sound (sls := rest) hm hall.2 h
    rw [NatTrie.get?_set] at h1
    have hnq1 : Nat.shiftRight off 3 ≠ Nat.add (Nat.shiftRight sOff 3) 1 := fun heq => by rw [heq] at h1; simp at h1
    simp only [hnq1, ↓reduceIte, NatTrie.get?_set] at h1
    have hnq0 : Nat.shiftRight off 3 ≠ Nat.shiftRight sOff 3 := fun heq => by rw [heq] at h1; simp at h1
    simp only [hnq0, ↓reduceIte] at h1
    rw [nat_shr3_eq, nat_shr3_eq] at hnq0 hnq1
    have hdisj : off + 8 ≤ sOff ∨ sOff + 16 ≤ off := by change off / 8 ≠ sOff / 8 + 1 at hnq1; omega
    refine ⟨h1, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
    exact ⟨hdisj, hrest⟩

private def checkOutSlotItemFast (s0 s1 : Nat) (outMap : NatTrie S64Val) (slotHit : NatTrie Unit) (getIn : Nat → S64Val) (off : Nat) (sv : S64Val) : Bool :=
  match sv with
  | .any => true
  | .ptr _ _ | .s64 _ =>
    if Nat.beq (Nat.land off 7) 0 then
      let q := Nat.shiftRight off 3
      (match outMap.get? q with | some expected => s64ValBeq sv expected | none => false) ||
      ((match slotHit.get? q with | none => true | some _ => false) && s64ValBeq (getIn off) sv && s64ValInactive s0 s1 sv && Nat.ble (Nat.add off 8) 25792)
    else false

private def checkOutSlotsFast (s0 s1 : Nat) (kcfg : MlKemV5RejKeccak.KeccakLoopCfg) (getIn : Nat → S64Val) (slOut : SSlots) : Bool :=
  kcfg.slots.all (fun s => Nat.beq (Nat.land s.1 7) 0) &&
  MlKemV5RejKeccak.forceTrie (buildOutSlotMap s0 s1 kcfg.outSlots .empty) fun outMap =>
  MlKemV5RejKeccak.forceTrie (buildSlotHit kcfg.slots .empty) fun slotHit =>
    slOut.all (fun p => checkOutSlotItemFast s0 s1 outMap slotHit getIn p.1 p.2)

private theorem checkOutSlotsFast_sound {s0 s1 : Nat} {kcfg : MlKemV5RejKeccak.KeccakLoopCfg} {getIn : Nat → S64Val} {slOut : SSlots}
    (h : checkOutSlotsFast s0 s1 kcfg getIn slOut = true) :
    slOut.all (fun p => checkOutSlotItemWith s0 s1 kcfg getIn p.1 p.2) = true := by
  unfold checkOutSlotsFast at h; simp only [forceTrie_eq, Bool.and_eq_true] at h
  rcases h with ⟨hAlign, hAll⟩
  rw [List.all_eq_true] at hAll ⊢; intro p hp
  have h1 := hAll p hp; rcases p with ⟨off, sv⟩; dsimp only [checkOutSlotItemFast, checkOutSlotItemWith] at h1 ⊢
  cases sv with
  | any => rfl
  | ptr _ _ | s64 _ =>
    by_cases hmod : Nat.beq (Nat.land off 7) 0 = true
    · simp only [hmod, ↓reduceIte] at h1
      have hm : off % 8 = 0 := by rw [← nat_land7_eq]; exact Nat.beq_eq.mp hmod
      simp only [Bool.or_eq_true] at h1 ⊢
      rcases h1 with hOut | hKeep
      · left
        cases hget : (buildOutSlotMap s0 s1 kcfg.outSlots .empty).get? (Nat.shiftRight off 3) with
        | none => rw [hget] at hOut; cases hOut
        | some expected =>
          rw [hget] at hOut; have heq := s64ValBeq_sound hOut; subst heq
          rcases buildOutSlotMap_sound hm hget with hEmpty | hAny
          · cases hEmpty
          · exact hAny
      · right
        simp only [Bool.and_eq_true] at hKeep ⊢
        rcases hKeep with ⟨⟨⟨hHit, hEq⟩, hInact⟩, hBnd⟩
        cases hget : (buildSlotHit kcfg.slots .empty).get? (Nat.shiftRight off 3) with
        | some _ => rw [hget] at hHit; cases hHit
        | none => exact ⟨⟨⟨(buildSlotHit_none_sound hm hAlign hget).2, hEq⟩, hInact⟩, hBnd⟩
    · simp only [hmod] at h1; cases h1

private def checkKeccakLoopWith (s0 s1 rcIdx : Nat) (hdr exitBlk : BlockId) (aIn eOut : List SVal) (getIn getOut : Nat → S64Val) (slIn slOut : SSlots) : Bool :=
  let kcfg := mkKeccakCfgWith s0 s1 rcIdx hdr aIn eOut getIn getOut slIn slOut
  MlKemV5RejKeccak.checkKeccak24Flat mlkemV5Decaps768_l1 hdr exitBlk 25792 kcfg &&
  eOut.all (sValExitOk s0 s1 aIn) && checkInSlotsMatchWith s0 s1 kcfg getIn && slOut.all (fun p => checkOutSlotItemWith s0 s1 kcfg getIn p.1 p.2)

private def checkKeccakLoop (s0 s1 rcIdx : Nat) (hdr exitBlk : BlockId) (aIn eOut : List SVal) (slIn slOut : SSlots) : Bool :=
  checkKeccakLoopWith s0 s1 rcIdx hdr exitBlk aIn eOut (sSlotsGet slIn) (sSlotsGet slOut) slIn slOut

private def checkKeccakLoopFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (s0 s1 rcIdx : Nat) (hdr exitBlk : BlockId) (aIn eOut : List SVal) (slIn slOut : SSlots) : Bool :=
  match sTrieOfSlots? slIn, sTrieOfSlots? slOut with
  | some tIn, some tOut =>
    forceKCfg (mkKeccakCfgWithBt bt s0 s1 rcIdx hdr aIn eOut (sTrieGet tIn) (sTrieGet tOut) slIn slOut) fun kcfg =>
      checkKeccak24FlatBt bt hdr exitBlk 25792 kcfg &&
      eOut.all (sValExitOk s0 s1 aIn) &&
      checkInSlotsMatchWith s0 s1 kcfg (sTrieGet tIn) &&
      checkOutSlotsFast s0 s1 kcfg (sTrieGet tIn) slOut
  | _, _ => false

private theorem checkKeccakLoopFastBt_sound {s0 s1 rcIdx : Nat} {hdr exitBlk : BlockId} {aIn eOut : List SVal} {slIn slOut : SSlots}
    (h : checkKeccakLoopFastBt dec768BlocksTree s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut = true) :
    checkKeccakLoop s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut = true := by
  unfold checkKeccakLoopFastBt at h
  cases h1 : sTrieOfSlots? slIn with | none => simp [h1] at h | some tIn =>
  cases h2 : sTrieOfSlots? slOut with | none => simp [h1, h2] at h | some tOut =>
  simp only [h1, h2, forceKCfg_eq, Bool.and_eq_true] at h
  have hf1 : sTrieGet tIn = sSlotsGet slIn := funext (sTrieEquiv_ofSlots? h1)
  have hf2 : sTrieGet tOut = sSlotsGet slOut := funext (sTrieEquiv_ofSlots? h2)
  have hOut := checkOutSlotsFast_sound h.2
  rw [checkKeccakLoop, checkKeccakLoopWith, ← hf1, ← hf2]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩, hOut⟩

private def checkKeccakLoopFast (s0 s1 rcIdx : Nat) (hdr exitBlk : BlockId) (aIn eOut : List SVal) (slIn slOut : SSlots) : Bool :=
  checkKeccakLoopFastBt dec768BlocksTree s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut

private theorem checkKeccakLoopFast_sound {s0 s1 rcIdx : Nat} {hdr exitBlk : BlockId} {aIn eOut : List SVal} {slIn slOut : SSlots}
    (h : checkKeccakLoopFast s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut = true) :
    checkKeccakLoop s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut = true :=
  checkKeccakLoopFastBt_sound h

private theorem evalLoopParams_of_sEnvMatch {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {s0 s1 rcIdx : Nat} {passVals : List Val} :
    ∀ {idx : Nat} {aIn : List SVal} {args : List Val}, SEnvMatch sBases stFn 0 aIn args →
      (∀ j < aIn.length, passVals.getD (idx + j) (.int .w64 0#64) = args.getD j (.int .w64 0#64)) →
      KeccakNeonPermute.evalLoopParams (sBases 0) (stFn s0) (stFn s1) (sBases 2) 0#64 passVals (mapKParams s0 s1 rcIdx idx aIn) = args := by
  intro idx aIn args hArgs; induction hArgs generalizing idx with
  | nil => intro _; rfl
  | @cons sv v rest vs h1 _ ih =>
    intro hPass
    have hTail := ih (idx := idx + 1) (fun j hj => by have h := hPass (j + 1) (by simp; omega); rw [show idx + (j + 1) = idx + 1 + j by omega] at h; simpa using h)
    have hHeadPass : passVals.getD idx (.int .w64 0#64) = v := by simpa using hPass 0 (by simp)
    simp only [mapKParams, sValToKParam]; split
    · rename_i stHi kHi stLo kLo
      by_cases hc : (Nat.beq stLo s0 && Nat.beq stHi s1 && Nat.beq kLo kHi && Nat.blt kLo 25) = true
      · simp only [hc, ↓reduceIte, KeccakNeonPermute.evalLoopParams, hTail, List.cons.injEq, and_true]
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩
        rcases h1 with ⟨xh, xl, rfl, hhi, hlo⟩; simp only [S64ValMatch, evalS64] at hhi hlo; subst hhi hlo; rw [dualLane_eq_append]
      · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte, KeccakNeonPermute.evalLoopParams, hTail, hHeadPass]
    · simp only [KeccakNeonPermute.evalLoopParams, hTail, SValMatch, BitVec.add_zero] at h1 ⊢; rw [h1]
    · simp only [KeccakNeonPermute.evalLoopParams, hTail, SValMatch] at h1 ⊢; rw [h1]
    · by_cases hrc : (Nat.beq idx rcIdx && sValBeq sv (.w64 (.const 0#64))) = true
      · simp only [hrc, ↓reduceIte, KeccakNeonPermute.evalLoopParams, hTail]; simp only [Bool.and_eq_true] at hrc
        have heq := sValBeq_sound hrc.2; subst heq; simp only [SValMatch, evalS64] at h1; rw [h1]
      · simp only [Bool.not_eq_true] at hrc; simp only [hrc, Bool.false_eq_true, ↓reduceIte, KeccakNeonPermute.evalLoopParams, hTail, hHeadPass]

private theorem s64ValMatch_inactive {sBases : Nat → BitVec 64} {stFn0 : Nat → KeccakState} {s0 s1 : Nat} {sv : S64Val} {x : BitVec 64}
    (hin : s64ValInactive s0 s1 sv = true) (hm : S64ValMatch sBases stFn0 0#64 sv x) :
    S64ValMatch sBases (fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st) 0#64 sv x := by
  cases sv with
  | any => trivial
  | ptr _ _ => exact hm
  | s64 e =>
    cases e with
    | const _ => exact hm
    | lane st ln | laneAdd1 st ln =>
      simp only [s64ValInactive, s64Inactive, Bool.and_eq_true, Bool.not_eq_true'] at hin
      have h0 : (st == s0) = false := hin.1; have h1 : (st == s1) = false := hin.2
      simp only [S64ValMatch, evalS64, h0, h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm

private theorem sValMatch_inactive {sBases : Nat → BitVec 64} {stFn0 : Nat → KeccakState} {s0 s1 : Nat} {sv : SVal} {v : Val}
    (hin : sValInactive s0 s1 sv = true) (hm : SValMatch sBases stFn0 0 sv v) :
    SValMatch sBases (fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st) 0 sv v := by
  cases sv with
  | any | val _ | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => exact hm
  | w64 e =>
    have h := s64ValMatch_inactive (s0 := s0) (s1 := s1) (sv := .s64 e) hin (show S64ValMatch sBases stFn0 0#64 (.s64 e) (evalS64 stFn0 0#64 e) from rfl)
    simp only [SValMatch] at hm ⊢; rw [hm]; exact congrArg (Val.int .w64) h
  | v128 hi lo => simp only [sValInactive, Bool.and_eq_true] at hin; rcases hm with ⟨xh, xl, hv, hhi, hlo⟩; exact ⟨xh, xl, hv, s64ValMatch_inactive hin.1 hhi, s64ValMatch_inactive hin.2 hlo⟩

private theorem sEnvMatch_evalLoopExitArgs {sBases : Nat → BitVec 64} {stFn0 : Nat → KeccakState} {s0 s1 : Nat} {aIn eOut : List SVal} {args0 : List Val}
    (hArgs0 : SEnvMatch sBases stFn0 0 aIn args0) (hExitOk : eOut.all (sValExitOk s0 s1 aIn) = true) :
    SEnvMatch sBases (fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st) 0 eOut
      (KeccakNeonPermute.evalLoopExitArgs (sBases 0) (keccakF1600 (stFn0 s0)) (keccakF1600 (stFn0 s1)) (sBases 2) args0 (eOut.map (sValToKExit s0 s1 aIn))) := by
  let stFn' : Nat → KeccakState := fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st
  have hPassMatch : ∀ sv, let idx := findSValIdx aIn sv
      (Nat.blt idx aIn.length && sValBeq (aIn.getD idx .any) sv && sValInactive s0 s1 sv) = true →
      SValMatch sBases stFn' 0 sv (args0.getD idx (.int .w64 0#64)) := fun sv hcond => by
    simp only [Bool.and_eq_true, Nat.blt_eq] at hcond; have hM := sEnvMatch_getD hArgs0 (findSValIdx aIn sv); rw [sValBeq_sound hcond.1.2] at hM; exact sValMatch_inactive hcond.2 hM
  have hCons : ∀ (d : KeccakNeonPermute.KExitDesc) (ds : List KeccakNeonPermute.KExitDesc),
      KeccakNeonPermute.evalLoopExitArgs (sBases 0) (keccakF1600 (stFn0 s0)) (keccakF1600 (stFn0 s1)) (sBases 2) args0 (d :: ds) =
      (match d with
        | .lane k => .v128 (dualLane (keccakF1600 (stFn0 s0)) (keccakF1600 (stFn0 s1)) k)
        | .rcBase => .int .w64 (sBases 2)
        | .abOff off => .int .w64 (sBases 0 + off)
        | .pass i => args0.getD i (.int .w64 0#64)) ::
      KeccakNeonPermute.evalLoopExitArgs (sBases 0) (keccakF1600 (stFn0 s0)) (keccakF1600 (stFn0 s1)) (sBases 2) args0 ds :=
    fun d ds => by cases d <;> rfl
  induction eOut with
  | nil => exact .nil
  | cons sv rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hExitOk
    simp only [List.map_cons]; rw [hCons]
    refine .cons ?_ (ih hExitOk.2)
    have h1 := hExitOk.1; simp only [sValToKExit, sValExitOk] at h1 ⊢
    cases sv with
    | v128 hi lo =>
      cases hi with
      | any | ptr _ _ => exact hPassMatch _ h1
      | s64 ehi => cases ehi with
        | const _ | laneAdd1 _ _ => exact hPassMatch _ h1
        | lane stHi kHi => cases lo with
          | any | ptr _ _ => exact hPassMatch _ h1
          | s64 elo => cases elo with
            | const _ | laneAdd1 _ _ => exact hPassMatch _ h1
            | lane stLo kLo =>
              by_cases hc : (Nat.beq stLo s0 && Nat.beq stHi s1 && Nat.beq kLo kHi && Nat.blt kLo 25) = true
              · simp only [hc, ↓reduceIte]
                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc; rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩
                exact ⟨_, _, congrArg Val.v128 (dualLane_eq_append _ _ _), by simp [S64ValMatch, evalS64], by simp [S64ValMatch, evalS64]⟩
              · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact hPassMatch _ h1
    | ptr b off =>
      rcases b with _ | _ | _ | b'
      · simp [SValMatch]
      · exact hPassMatch _ h1
      · cases off with | zero => simp [SValMatch] | succ _ => exact hPassMatch _ h1
      · exact hPassMatch _ h1
    | any | val _ | ptrPage _ _ | ptrPageOff _ _ | w64 _ => exact hPassMatch _ h1

private theorem leBytes128_eq_slice_of_reads (bs : List (BitVec 8)) (o : Nat) (hbnd : o + 16 ≤ bs.length) (s0 s1 : KeccakState) (k : Nat)
    (hlo : readW64 bs o = s0.getD k 0#64) (hhi : readW64 bs (o + 8) = s1.getD k 0#64) :
    (bs.drop o).take 16 = AsmCore.leBytes128 (dualLane s0 s1 k) := by
  have hEnc := Val.encodeLE_decodeLE .w128 (bs := (bs.drop o).take 16) (by simp; omega)
  rw [decodeLE_w128_slice bs o hbnd, hlo, hhi, ← dualLane_eq_append] at hEnc
  have hEncL := Val.encodeLE_decodeLE .w128 (bs := AsmCore.leBytes128 (dualLane s0 s1 k)) (AtomSep.length_leBytes128 _)
  rw [ProofLib.Core.V5.val_decodeLE_leBytes128] at hEncL; rw [← hEnc, hEncL]

private theorem reads_of_slice_eq_leBytes128 (bs : List (BitVec 8)) (o : Nat) (hbnd : o + 16 ≤ bs.length) (s0 s1 : KeccakState) (k : Nat)
    (hsl : (bs.drop o).take 16 = AsmCore.leBytes128 (dualLane s0 s1 k)) : readW64 bs o = s0.getD k 0#64 ∧ readW64 bs (o + 8) = s1.getD k 0#64 := by
  have hd := decodeLE_w128_slice bs o hbnd; rw [hsl, ProofLib.Core.V5.val_decodeLE_leBytes128, dualLane_eq_append] at hd
  injection hd with hv
  exact ⟨by simpa [bv128_truncate64_append] using congrArg (fun v => v.truncate 64) hv.symm,
         by simpa [bv128_extract64_append] using congrArg (fun v => v.extractLsb' 64 64) hv.symm⟩

private theorem readW64_eq_of_getElem?_eq (bs1 bs2 : List (BitVec 8)) (off : Nat) (h : ∀ j < 8, bs1[off + j]? = bs2[off + j]?) :
    readW64 bs1 off = readW64 bs2 off := by
  suffices hs : (bs1.drop off).take 8 = (bs2.drop off).take 8 by simp [readW64, hs]
  apply List.ext_getElem?; intro j; by_cases hj : j < 8
  · simpa [List.getElem?_take, List.getElem?_drop, hj] using h j hj
  · simp [hj]

private theorem keccakLoop24Flat_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (s0 s1 rcIdx : Nat) (hdr exitBlk : BlockId) (aIn eOut : List SVal) (slIn slOut : SSlots)
    (hChk : checkKeccakLoop s0 s1 rcIdx hdr exitBlk aIn eOut slIn slOut = true)
    {stFn0 : Nat → KeccakState} {args0 : List Val} {stkBs0 : List (BitVec 8)}
    (hArgs0 : SEnvMatch sBases stFn0 0 aIn args0) (hSlots0 : SSlotsMatch sBases stFn0 0 stkBs0 slIn)
    (hCont : ∀ argsE stkBsE,
      SEnvMatch sBases (fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st) 0 eOut argsE →
      SSlotsMatch sBases (fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st) 0 stkBsE slOut →
      (ptsTo (sBases 0) .full stkBsE ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump exitBlk argsE) :
    (ptsTo (sBases 0) .full stkBs0 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump hdr args0 := by
  let kcfg := mkKeccakCfg s0 s1 rcIdx hdr aIn eOut slIn slOut
  let stFn' : Nat → KeccakState := fun st => if st == s0 || st == s1 then keccakF1600 (stFn0 st) else stFn0 st
  unfold checkKeccakLoop checkKeccakLoopWith at hChk; simp only [Bool.and_eq_true] at hChk; rcases hChk with ⟨⟨⟨hFlat, hExitOk⟩, hInOk⟩, hOutOk⟩
  have hArgsEq : KeccakNeonPermute.evalLoopParams (ab 0) (stFn0 s0) (stFn0 s1) (sBases 2) 0#64 args0 kcfg.params = args0 := by
    rw [hCtx.ab0]; exact evalLoopParams_of_sEnvMatch hArgs0 (fun j _ => by simp)
  have hInSlots : ∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k → (stkBs0.drop p.1.toNat).take 16 = AsmCore.leBytes128 (dualLane (stFn0 s0) (stFn0 s1) k) := by
    intro p hp k hpk; have hpOk := List.all_eq_true.mp hInOk p hp; rw [hpk] at hpOk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpOk; rcases hpOk with ⟨⟨hbnd, hlo⟩, hhi⟩
    have hloEq := s64ValBeq_sound hlo; have hhiEq := s64ValBeq_sound hhi
    have hMlo := hSlots0.2 p.1.toNat (by rw [hloEq]; intro h; cases h); have hMhi := hSlots0.2 (p.1.toNat + 8) (by rw [hhiEq]; intro h; cases h)
    rw [hloEq] at hMlo; rw [hhiEq] at hMhi; exact leBytes128_eq_slice_of_reads stkBs0 p.1.toNat (by rw [hSlots0.1]; exact hbnd) (stFn0 s0) (stFn0 s1) k hMlo hMhi
  obtain ⟨Rro, hFoc⟩ := sampleRoSep_focus2 sBases dqDk dkBs
  have hPreEq : (ptsTo (sBases 0) .full stkBs0 ∗ SampleRoSep sBases dqDk dkBs ∗ F) = (ptsTo (ab 0) .full stkBs0 ∗ ptsTo (sBases 2) .discarded keccakRcAtom.bytes ∗ (Rro ∗ F)) := by rw [hCtx.ab0, hFoc]; sep_perm
  rw [hPreEq, ← hArgsEq]
  refine MlKemV5RejKeccak.jump_keccak24_flat_of_check hClosed kcfg hFlat (by decide) hSlots0.1 hInSlots (fun stkBsE hLenE hOutSlots hPres => ?_)
  rw [show (ptsTo (ab 0) .full stkBsE ∗ ptsTo (sBases 2) .discarded keccakRcAtom.bytes ∗ (Rro ∗ F)) = (ptsTo (sBases 0) .full stkBsE ∗ SampleRoSep sBases dqDk dkBs ∗ F) by rw [hCtx.ab0, hFoc]; sep_perm]
  refine hCont _ stkBsE (by rw [hCtx.ab0]; exact sEnvMatch_evalLoopExitArgs hArgs0 hExitOk) ⟨hLenE, fun off hoff => ?_⟩
  have hMem : ∀ l : SSlots, l.all (fun p => checkOutSlotItemWith s0 s1 kcfg (sSlotsGet slIn) p.1 p.2) = true → sSlotsGet l off ≠ .any → checkOutSlotItemWith s0 s1 kcfg (sSlotsGet slIn) off (sSlotsGet l off) = true := by
    intro l; induction l with | nil => intro _ h; exact absurd rfl h | cons p rest ih =>
      intro hl hne; simp only [List.all_cons, Bool.and_eq_true] at hl; simp only [sSlotsGet] at hne ⊢
      split at hne; · rename_i heq; simp only [heq, ↓reduceIte]; have hpo := Nat.beq_eq.mp heq; subst hpo; exact hl.1
      · rename_i hne'; simp only [hne']; exact ih hl.2 hne
  have hItem := hMem slOut hOutOk hoff
  generalize hs : sSlotsGet slOut off = sv at hoff hItem ⊢
  cases sv with
  | any => exact absurd rfl hoff
  | ptr _ _ | s64 _ =>
    dsimp only [checkOutSlotItemWith] at hItem; rw [Bool.or_eq_true] at hItem; rcases hItem with hCovered | hFrame
    · obtain ⟨p, hpMem, hpOk⟩ := List.any_eq_true.mp hCovered
      cases hpk : p.2 with | none => rw [hpk] at hpOk; cases hpOk | some k =>
      rw [hpk] at hpOk; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq] at hpOk
      have hReads := reads_of_slice_eq_leBytes128 stkBsE p.1.toNat (by omega) _ _ k (hOutSlots p hpMem k hpk)
      rcases hpOk.2 with ⟨rfl, hsv⟩ | ⟨rfl, hsv⟩ <;> (rw [s64ValBeq_sound hsv]; simp [S64ValMatch, evalS64, hReads.1, hReads.2])
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hFrame; rcases hFrame with ⟨⟨⟨hDisj, hInEq⟩, hInact⟩, _⟩
      have hReadEq : readW64 stkBsE off = readW64 stkBs0 off := readW64_eq_of_getElem?_eq stkBsE stkBs0 off fun j hj =>
        hPres (off + j) fun o ho => by
          obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp ho
          have hd := List.all_eq_true.mp hDisj s hsMem; simp only [Bool.or_eq_true, Nat.ble_eq] at hd; omega
      rw [hReadEq]; have heq := s64ValBeq_sound hInEq; have hM0 := hSlots0.2 off (by rw [heq]; exact hoff); rw [heq] at hM0; exact s64ValMatch_inactive hInact hM0

private def checkGlueRes (nextBlk : BlockId) (rIdx? : Option (Nat × Nat)) (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (outArgs : List SVal) (outSlots : SSlots) : Option (BlockId × List SVal × NatTrie S64Val) → Bool
  | some (nb, aN, tN) =>
    let a2 := match rIdx? with | some (i, _) => aN.set i (.w64 (s64Lane 14 0)) | none => aN
    Nat.beq nb nextBlk && (match rIdx? with | some (i, r) => sValBeq (aN.getD i .any) (.w64 (.const (BitVec.ofNat 64 r))) | none => true) &&
    sEnvCompat stEq initRow? a2 outArgs && sSlotsCompatWith stEq initRow? (sTrieGet tN) outSlots | none => false
private def checkGlueFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (n : Nat) (blk nextBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) (rIdx? : Option (Nat × Nat))
    (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (outArgs : List SVal) (outSlots : SSlots) : Bool :=
  checkGlueRes nextBlk rIdx? stEq initRow? outArgs outSlots (sRunSlotsFastBt bt n blk inArgs inSlots)
private def checkGlueFast (n : Nat) (blk nextBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) (rIdx? : Option (Nat × Nat))
    (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (outArgs : List SVal) (outSlots : SSlots) : Bool :=
  checkGlueFastBt dec768BlocksTree n blk nextBlk inArgs inSlots rIdx? stEq initRow? outArgs outSlots
private theorem checkGlueRes_sound {nextBlk : BlockId} {rIdx? : Option (Nat × Nat)} {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {outArgs : List SVal} {outSlots : SSlots}
    {res : Option (BlockId × List SVal × NatTrie S64Val)} (h : checkGlueRes nextBlk rIdx? stEq initRow? outArgs outSlots res = true) :
    ∃ aN tN, res = some (nextBlk, aN, tN) ∧ (rIdx?.elim true fun p => sValBeq (aN.getD p.1 .any) (.w64 (.const (BitVec.ofNat 64 p.2)))) = true ∧
      sEnvCompat stEq initRow? (rIdx?.elim aN fun p => aN.set p.1 (.w64 (s64Lane 14 0))) outArgs = true ∧ sSlotsCompatWith stEq initRow? (sTrieGet tN) outSlots = true := by
  cases res with | none => cases h | some p => rcases p with ⟨_, aN, tN⟩; cases rIdx? <;> (simp only [checkGlueRes, Option.elim, Bool.and_eq_true, Nat.beq_eq] at h ⊢; rcases h with ⟨⟨⟨rfl, hR⟩, hE⟩, hS⟩; exact ⟨aN, tN, rfl, hR, hE, hS⟩)

private theorem glueFast_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (n : Nat) (blk nextBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots)
    (rIdx? : Option (Nat × Nat)) (stEq : Nat → Nat → Bool) (initRow? : Option (Nat × Bool)) (outArgs : List SVal) (outSlots : SSlots)
    (hChk : checkGlueFast n blk nextBlk inArgs inSlots rIdx? stEq initRow? outArgs outSlots = true)
    {stFn1 stFn2 : Nat → KeccakState} {args0 : List Val} {stkBs0 : List (BitVec 8)}
    (hRho1 : RhoInSt0 dkBs stFn1) (hR14 : ∀ i r, rIdx? = some (i, r) → (stFn1 14).getD 0 0#64 = BitVec.ofNat 64 r)
    (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b) (hInit : InitRowOk dkBs stFn1 stFn2 initRow?)
    (hArgs0 : SEnvMatch sBases stFn1 0 inArgs args0) (hSlots0 : SSlotsMatch sBases stFn1 0 stkBs0 inSlots)
    (hCont : ∀ argsN stkBsN, SEnvMatch sBases stFn2 0 outArgs argsN → SSlotsMatch sBases stFn2 0 stkBsN outSlots →
      (ptsTo (sBases 0) .full stkBsN ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump nextBlk argsN) :
    (ptsTo (sBases 0) .full stkBs0 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump blk args0 := by
  obtain ⟨aN, tN, hRunF, hR, hEnvC, hSlCT⟩ := checkGlueRes_sound hChk
  obtain ⟨slN, hRun, hEqT⟩ := sRunSlotsFast_sound hRunF
  have hSlC : sSlotsCompat stEq initRow? slN outSlots = true := Eq.trans (st_congr (fun g => sSlotsCompatWith stEq initRow? g outSlots) hEqT).symm hSlCT
  refine jump_of_sRunN (round := 0) hCtx hRho1 hClosed n (fun argsN stkBsN hAN hSN => ?_) hRun hArgs0 hSlots0
  have hA2 : SEnvMatch sBases stFn1 0 (rIdx?.elim aN fun p => aN.set p.1 (.w64 (s64Lane 14 0))) argsN := by
    cases hri : rIdx? with | none => simpa [Option.elim] using hAN | some p =>
      rcases p with ⟨i, r⟩; rw [hri] at hR
      simpa [Option.elim] using sEnvMatch_replaceAt i (.w64 (.const (BitVec.ofNat 64 r))) (.w64 (s64Lane 14 0)) (sValBeq_sound hR)
        (fun v hv => by simp only [SValMatch, evalS64] at hv ⊢; rw [hv, hR14 i r hri]) hAN
  exact hCont argsN stkBsN (sEnvMatch_of_compat hStEq hInit hEnvC hA2) (sSlotsMatch_of_compat hStEq hInit hSlC hSN)

private theorem gluePlain_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (n : Nat) (blk nextBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) (stEq : Nat → Nat → Bool) (outArgs : List SVal) (outSlots : SSlots)
    (hChk : checkGlueFast n blk nextBlk inArgs inSlots none stEq none outArgs outSlots = true)
    {stFn1 stFn2 : Nat → KeccakState} {args0 : List Val} {stkBs0 : List (BitVec 8)}
    (hRho1 : RhoInSt0 dkBs stFn1) (hStEq : ∀ a b, stEq a b = true → stFn1 a = stFn2 b)
    (hArgs0 : SEnvMatch sBases stFn1 0 inArgs args0) (hSlots0 : SSlotsMatch sBases stFn1 0 stkBs0 inSlots)
    (hCont : ∀ argsN stkBsN, SEnvMatch sBases stFn2 0 outArgs argsN → SSlotsMatch sBases stFn2 0 stkBsN outSlots →
      (ptsTo (sBases 0) .full stkBsN ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump nextBlk argsN) :
    (ptsTo (sBases 0) .full stkBs0 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump blk args0 :=
  glueFast_ok hCtx hClosed n blk nextBlk inArgs inSlots none stEq none outArgs outSlots hChk hRho1
    (fun _ _ h => by cases h) hStEq (fun _ _ h => by cases h) hArgs0 hSlots0 hCont

/-! #### Compact Precomputed Symbolic States (`sl89Lit`, `K1..K8`, `b126`, `b169`, `b183`) -/

private abbrev sL (s k : Nat) : S64Val := .s64 (s64Lane s k)
private abbrev sC (v : BitVec 64) : S64Val := .s64 (.const v)
private abbrev sPtr (b o : Nat) : S64Val := .ptr b o
private abbrev vC (v : BitVec 64) : SVal := .w64 (.const v)
private abbrev vL (s k : Nat) : SVal := .w64 (s64Lane s k)
private abbrev vP (sLo sHi k : Nat) : SVal := .v128 (.s64 (s64Lane sHi k)) (.s64 (s64Lane sLo k))
private abbrev vPtr (b o : Nat) : SVal := .ptr b o


private def sl85Init : SSlots :=
  [(240, .ptr 0 13520), (2080, .ptr 1 0), (248, .ptr 0 22792)]

private def a85Init : List SVal :=
  [.any, .ptr 0 21096, .ptr 0 20832, .ptr 0 25856]

private def a89Of (r : Nat) : List SVal :=
  [.w64 (.const (BitVec.ofNat 64 r)), .w64 (.const 544#64), .any, .ptr 0 20843,
   .ptr 0 21096, .ptr 0 20832, .ptr 0 25856, .w64 (.const 256#64),
   .ptr 0 19296, .ptr 0 5808, .ptr 2 0]

private def a86Of (r : Nat) : List SVal :=
  [.w64 (.const (BitVec.ofNat 64 (r + 1))), .w64 (.const 544#64), .any, .ptr 0 20843,
   .ptr 0 21096, .ptr 0 20832, .ptr 0 25856, .w64 (.const (BitVec.ofNat 64 r)),
   .w64 (.const 256#64), .ptr 0 19296, .ptr 0 5808, .ptr 2 0]

private def slWithCtrs (sl : SSlots) : SSlots :=
  sSlotsSet64 (sSlotsSet64 (sSlotsSet64 sl
    19296 (.s64 (s64Lane 13 0))) 19304 (.s64 (s64Lane 13 1))) 19312 (.s64 (s64Lane 13 2))

private def vPs (sLo sHi : Nat) : List Nat → List SVal
  | [] => []
  | k :: rest => vP sLo sHi k :: vPs sLo sHi rest
private def slP (sLo sHi : Nat) : List (Nat × Nat) → SSlots
  | [] => []
  | (o, k) :: rest => (o + 8, sL sHi k) :: (o, sL sLo k) :: slP sLo sHi rest
private def slS (s : Nat) : List (Nat × Nat) → SSlots
  | [] => []
  | (o, k) :: rest => (o + 8, sL s (k + 1)) :: (o, sL s k) :: slS s rest
private def slZ26 : SSlots :=
  [(23840, sC 0#64), (23832, sC 0#64)] ++ (List.range 24).map fun i => (24032 - 8 * i, sC 0#64)
private def slC0 : SSlots := [(19304, sC 0#64), (19296, sC 0#64), (19312, sC 0#64)]
private def slC13 : SSlots := [(19312, sL 13 2), (19304, sL 13 1), (19296, sL 13 0)]
private def sl89Lit : SSlots :=
  [(200, sC 0#64), (192, sC 0x1f0200#64), (216, sC 0#64), (208, sC 0x1f0100#64),
   (504, sC 0xffffffffffffffff#64), (496, sC 0xffffffffff0000ff#64)] ++
  slP 0 0 [(528,2), (512,3), (560,0), (544,1)] ++
  [(184, sPtr 0 23832), (232, sPtr 0 22539), (240, sPtr 0 13520), (248, sPtr 0 22792)]
private def slSh1 : SSlots := 
  slP 1 2 [(2304,23), (2016,22), (2208,18), (1296,16), (1264,10)] ++ slP 7 8 [(608,0)]
  ++ slP 1 2 [(1952,1), (2144,2)] ++ slP 7 8 [(720,2)] ++ slP 1 2 [(2032,7)] ++ slP 7 8 [(1648,9), (1664,14),
  (752,18), (736,12), (704,11), (688,16), (784,13), (768,8), (672,6), (656,15), (640,5), (624,10)]
  ++ [(1640, sL 8 19)]
private def slSh2 : SSlots := 
  slS 9 [(832,14), (816,10), (864,6), (848,12), (896,4)] ++ slS 6 [(880,18)] ++ slP 3 3 [(2080,19)]
  ++ slS 6 [(928,16)] ++ slS 9 [(912,2)] ++ slP 3 3 [(1600,10)] ++ slS 9 [(976,0)] ++ slP 3 3 [(1680,16)]
  ++ slS 6 [(960,12), (944,14)]
  ++ slP 3 3 [(1744,13), (1696,11), (2352,3), (2256,24), (1856,17), (2192,14), (1584,15), (1424,21), (1440,22)]
  ++ slP 9 9 [(272,0)] ++ slP 3 3 [(2128,2), (2064,4), (1888,6), (2272,9)]
  ++ slP 9 9 [(368,6), (352,16), (464,13), (448,18), (432,7), (416,2), (400,12), (384,11)] ++ slP 3 3 [(2176,8)]
private def slSh3 : SSlots := 
  slP 7 8 [(752,18), (736,12), (704,11), (688,16), (784,13), (768,8), (672,6), (656,15), (640,5), (624,10),
  (480,20)] ++ slP 6 6 [(800,20)] ++ slP 4 5 [(1184,2), (1168,6), (1072,17), (1088,12), (1120,1), (1104,13),
  (1152,11), (1136,5), (1056,16), (1040,10), (1024,20)] ++ [(1016, sL 5 15)]
private def slSh4 : SSlots := 
  slP 6 6 [(1744,14), (2352,4)] ++ slP 4 5 [(1184,2), (1168,6), (1072,17), (1840,19), (1216,3), (1088,12),
  (1120,1), (1776,14), (1760,8), (1104,13), (1200,18), (1152,11), (1136,5), (1056,16), (1040,10), (1024,20),
  (1008,15), (992,0), (1984,9), (1824,7), (2336,4)]
private def slSh5 : SSlots := 
  slP 4 5 [(1184,2), (1168,6), (1072,17), (1840,19), (1216,3), (1088,12), (1120,1), (1408,21), (1776,14),
  (1760,8), (1104,13), (1200,18), (1152,11), (1136,5), (1056,16), (1040,10), (1024,20), (1008,15), (992,0),
  (1984,9), (1824,7), (2336,4)]
private def slSh6 : SSlots := 
  slP 1 2 [(1408,21), (2224,19), (1344,12), (1280,5), (1248,0), (2320,24), (2368,4), (2112,9), (2240,14),
  (2096,8), (1360,13), (1392,6), (1328,11), (1312,17)] ++ [(1384, sL 2 15)]
private def slSh7 : SSlots := 
  slP 7 8 [(1808,3), (1792,7)] ++ slP 6 6 [(1728,8), (1712,13), (1696,19), (976,9), (960,3)]
  ++ slP 7 8 [(2000,4)] ++ slP 6 6 [(1680,18), (944,7), (928,6), (912,12), (896,11), (880,17), (864,16),
  (848,10), (832,15), (816,0), (800,20)]
private def slSh8 : SSlots := 
  slP 3 3 [(1680,18), (944,7), (928,6), (912,12), (896,11), (880,17), (864,16), (848,10), (832,15), (816,0),
  (800,20), (1440,22), (1744,14), (2352,4)]
private def slSh9 : SSlots := slP 9 9 [(464,13), (448,18), (432,7), (416,2), (400,12), (384,11)] ++ slP 3 3 [(2176,8), (2160,5)]
private def slSh10 : SSlots := 
  slP 9 9 [(336,1), (320,5), (304,15), (288,10), (256,20)] ++ slP 7 8 [(608,0)] ++ slP 1 2 [(2144,2)]
  ++ slP 7 8 [(720,2)]
private def a90L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vP 1 2 0, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 1 2 [18, 13, 10, 22] ++ [vPtr 0 5808, vPtr 2 0]
  ++ vPs 1 2 [17, 19, 3, 14, 23, 24, 12, 6, 11, 16, 1, 2, 5, 21, 20, 15, 8]
private def e94L : List SVal := a90L.tail
private def sl90L : SSlots := slP 1 2 [(1984,9), (1824,7), (2336,4)] ++ [(2296, sC 0x0#64), (2288, sL 14 0)] ++ slC0 ++ sl89Lit
private def a95L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 3 3 [9, 8, 12, 16, 15] ++ [vPtr 0 5808, vP 3 3 6, vPtr 2 0]
  ++ vPs 3 3 [19, 0, 3, 7, 10, 23, 5, 1, 11, 21, 2, 18, 24, 20, 17, 13, 22, 14]
private def e99L : List SVal := (((a95L.eraseIdx 28).eraseIdx 25).eraseIdx 24).tail
private def sl95L : SSlots := 
  slP 3 3 [(2352,4)] ++ slP 1 2 [(2016,22), (1184,2), (1168,6), (1072,17), (2320,24), (1840,19), (1216,3),
  (1088,12), (1120,1), (2304,23), (1408,21), (1776,14), (1760,8), (1104,13), (1200,18), (1152,11), (1136,5),
  (1056,16), (1040,10), (1024,20), (1008,15), (992,0), (1984,9), (1824,7), (2336,4)] ++ slC0 ++ sl89Lit
private def sl99L : SSlots := sl95L ++ slP 3 3 [(1552,5), (1584,2), (1568,1)]
private def a100L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vP 1 2 6, vP 1 2 1, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 1 2 [9, 10, 11, 14, 22, 24] ++ [vPtr 0 5808, vP 1 2 2, vPtr 2 0]
  ++ vPs 1 2 [19, 8, 18, 23, 5, 21, 13, 17, 0, 16, 12, 15, 20]
private def e104L : List SVal := a100L.tail
private def sl100L : SSlots := 
  slZ26 ++ slP 3 3 [(2288,23), (1424,21)] ++ slP 1 2 [(1808,3), (1792,7)]
  ++ slP 3 3 [(2256,24), (1728,8), (1712,13), (1696,19), (976,9), (960,3)] ++ slP 1 2 [(2000,4)] ++ slSh8
  ++ slP 4 5 [(2016,22)] ++ slSh5 ++ slC0 ++ sl89Lit ++ slP 3 3 [(1552,5), (1584,2), (1568,1)]
private def sl104L : SSlots := sl100L ++ slP 1 2 [(1536,1)]
private def a105L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 1 2 [11, 15, 22, 24] ++ [vPtr 0 5808, vPtr 2 0]
  ++ vPs 1 2 [19, 6, 8, 23, 4, 5, 9, 21, 14, 18, 20, 17, 3, 0, 16, 12, 13, 10]
private def e109L : List SVal := (a105L.eraseIdx 28).tail
private def sl105L : SSlots := 
  slP 7 8 [(608,0)] ++ slP 1 2 [(1952,1), (2144,2)] ++ slP 7 8 [(720,2)] ++ slP 1 2 [(2032,7)] ++ slP 7 8 [
  (1648,9), (1664,14), (752,18), (736,12), (704,11), (688,16), (784,13), (768,8), (672,6), (656,15), (640,5),
  (624,10), (1632,19), (480,20), (1616,17)] ++ slZ26 ++ slP 3 3 [(2288,23), (1424,21)]
  ++ slP 7 8 [(1808,3), (1792,7)] ++ slP 3 3 [(2256,24), (1728,8), (1712,13), (1696,19), (976,9), (960,3)]
  ++ slP 7 8 [(2000,4)] ++ slSh8 ++ slSh5 ++ slC0 ++ sl89Lit ++ slP 3 3 [(1552,5), (1584,2), (1568,1)]
  ++ slP 7 8 [(1536,1)]
private def sl109L : SSlots := sl105L ++ slP 1 2 [(2048,3)]
private def a110L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 3 3 [15, 7, 14, 24, 16, 13] ++ [vPtr 0 5808, vP 3 3 19, vPtr 2 0]
  ++ vPs 3 3 [0, 22, 8, 18, 6, 20, 5, 1, 11, 2, 21, 17, 10, 12, 23, 9]
private def e114L : List SVal := a110L.tail
private def sl110L : SSlots := 
  slP 3 3 [(1600,3)] ++ slSh6 ++ [(1376, sL 1 15)] ++ slP 1 2 [(1232,20)] ++ slP 3 3 [(2080,4)] ++ slSh1
  ++ [(1632, sL 7 19)] ++ slP 7 8 [(480,20), (1616,17)] ++ slZ26 ++ slP 6 6 [(1424,21)] ++ slSh7
  ++ slP 6 6 [(1440,22)] ++ slSh4 ++ slC0 ++ sl89Lit ++ slP 6 6 [(1552,5), (1584,2), (1568,1)]
  ++ slP 7 8 [(1536,1)] ++ slP 1 2 [(2048,3)]
private def a115L : List SVal :=
  [vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 3 3 [0, 12, 24, 10] ++ [vPtr 0 5808, vPtr 2 0]
  ++ vPs 3 3 [15, 22, 13, 16, 18, 3, 11, 21, 14, 20, 19, 23, 17]
private def e119L : List SVal := a115L.tail
private def sl115L : SSlots := 
  slP 9 9 [(272,0)] ++ slP 3 3 [(1872,1), (2128,2), (2064,4), (1888,6), (1920,7), (2272,9)]
  ++ slP 9 9 [(1504,9), (368,6), (352,16), (1456,17), (1488,19), (1520,14)] ++ slSh9
  ++ slP 9 9 [(1472,8), (336,1), (320,5), (304,15), (288,10), (256,20), (1600,3)] ++ slSh6 ++ [(1376, sL 1 15)]
  ++ slP 1 2 [(1232,20)] ++ slP 9 9 [(2080,4)] ++ slSh1 ++ [(1632, sL 7 19)] ++ slP 7 8 [(480,20), (1616,17)]
  ++ slZ26 ++ slSh7 ++ slSh4 ++ slC0 ++ sl89Lit ++ slP 6 6 [(1552,5), (1584,2), (1568,1)] ++ slP 7 8 [(1536,1)]
  ++ slP 1 2 [(2048,3)]
private def a126Sym : List SVal :=
  [vL 14 1, vC 0x0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vP 3 3 1, vP 3 3 7, vPtr 0 22539, vL 14 0, vC 0x100#64, vPtr 0 19296, vP 3 3 12]
  ++ vPs 1 2 [14, 8, 3, 12] ++ [vPtr 0 5808, vP 3 3 5, vPtr 2 0, vP 3 3 18, vP 3 3 0]
  ++ vPs 1 2 [10, 9, 11, 4, 18, 19, 0] ++ [vP 3 3 20] ++ vPs 1 2 [13, 7, 5, 1]
private def sl126Inv : SSlots := 
  slS 9 [(1504,18), (1520,16), (832,14), (816,10), (864,6), (848,12), (1472,8), (896,4)] ++ slS 6 [(880,18)]
  ++ slP 3 3 [(2080,19)] ++ slS 6 [(928,16)] ++ slS 9 [(912,2)] ++ slP 3 3 [(1600,10)] ++ slS 9 [(976,0)]
  ++ slP 3 3 [(1680,16)] ++ slS 6 [(960,12), (944,14)] ++ slP 3 3 [(1744,13), (1712,12), (1696,11), (1568,0),
  (2352,3), (1552,20), (2256,24), (1856,17), (2192,14), (2288,23), (1584,15), (1424,21), (1728,18), (1440,22)]
  ++ slP 9 9 [(272,0)] ++ slP 3 3 [(1872,1), (2128,2), (2064,4), (1888,6), (1920,7), (2272,9)]
  ++ slP 9 9 [(368,6), (352,16), (1456,17), (1488,19)] ++ slSh9
  ++ slP 9 9 [(336,1), (320,5), (304,15), (288,10), (256,20)] ++ slSh6 ++ [(1376, sL 1 15)]
  ++ slP 1 2 [(1232,20)] ++ slSh1 ++ [(1632, sL 7 19)]
  ++ slP 7 8 [(480,20), (1616,17), (1808,3), (1792,7), (2000,4)] ++ slP 6 6 [(800,20)] ++ slP 4 5 [(1184,2),
  (1168,6), (1072,17), (1840,19), (1216,3), (1088,12), (1120,1), (1776,14), (1760,8), (1104,13), (1200,18),
  (1152,11), (1136,5), (1056,16), (1040,10), (1024,20), (1008,15), (992,0), (1984,9), (1824,7), (2336,4)]
  ++ sl89Lit ++ slP 7 8 [(1536,1)] ++ slP 1 2 [(2048,3)]
private def a169Sym : List SVal :=
  [vL 14 1, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vP 1 2 24, vP 3 3 1, vP 3 3 7, vL 14 0, vC 0x100#64, vPtr 0 19296, vP 3 3 12]
  ++ vPs 1 2 [14, 8, 3, 22, 12] ++ [vPtr 0 5808, vP 3 3 5, vPtr 2 0, vP 3 3 18, vP 1 2 21, vP 3 3 0]
  ++ vPs 1 2 [10, 9, 11, 23, 4, 18, 19] ++ [vP 3 3 23, vP 1 2 0, vP 3 3 20] ++ vPs 1 2 [13, 7, 5, 1]
private def sl169Inv : SSlots := 
  slSh2 ++ slP 3 3 [(2160,5)] ++ slP 9 9 [(336,1), (320,5), (304,15), (288,10), (256,20)] ++ slSh6
  ++ [(1376, sL 1 15)] ++ slP 1 2 [(1232,20), (2304,23), (2016,22), (2208,18), (1296,16), (1264,10)]
  ++ slP 7 8 [(608,0)] ++ slP 1 2 [(1952,1), (2144,2)] ++ slP 7 8 [(720,2)] ++ slP 1 2 [(2032,7)] ++ slSh3
  ++ [(1008, sL 4 15)] ++ slP 4 5 [(992,0)] ++ sl89Lit ++ slP 1 2 [(2048,3)]
private def a170L : List SVal :=
  [vL 14 1, vC 0#64, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 1 2 [10, 17, 8, 20, 16, 24] ++ [vPtr 0 5808, vPtr 2 0]
  ++ vPs 1 2 [19, 21, 9, 15, 11, 3, 23, 14, 12, 18, 22, 0, 6, 13, 7, 5, 1]
private def e174L : List SVal := a170L.eraseIdx 1
private def sl170L : SSlots := 
  slP 3 3 [(1920,7), (1872,1), (2160,5), (1552,20), (2288,23), (1728,18), (1712,12), (1568,0)]
  ++ slP 1 2 [(2368,4)] ++ slC13 ++ slSh2 ++ slSh10 ++ slSh3 ++ [(1008, sL 4 15)] ++ slP 4 5 [(992,0)]
  ++ sl89Lit
private def a176L : List SVal :=
  [vL 14 1, vL 2 20, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 1 20, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 3 3 [12, 8, 10, 14, 24] ++ [vPtr 0 5808, vC 0#64, vPtr 2 0]
  ++ vPs 3 3 [19, 6, 4, 1, 20, 21, 13, 11, 18, 7, 23, 0, 15, 17, 16, 22, 9]
private def e180L : List SVal := a176L.eraseIdx 18
private def sl176Pre : SSlots := 
  slS 2 [(1648,18)] ++ slS 1 [(1200,18)] ++ slS 2 [(1664,16)] ++ slS 1 [(1216,16)] ++ slS 2 [(1760,14)]
  ++ slS 1 [(1456,14)] ++ slS 2 [(1776,12)] ++ slS 1 [(1472,12)] ++ slS 2 [(1792,10)] ++ slS 1 [(1488,10)]
  ++ slS 2 [(1808,8)] ++ slS 1 [(1504,8)] ++ slS 2 [(1824,6)] ++ slP 1 2 [(2224,19)] ++ slS 1 [(1520,6)]
  ++ slP 1 2 [(1328,11), (2112,9), (2320,24)] ++ slS 2 [(1840,4)] ++ slP 1 2 [(1232,20), (2208,18), (1296,16)]
  ++ slS 1 [(1536,4)] ++ slP 1 2 [(1312,17), (1376,15), (2240,14)] ++ slS 2 [(1984,2)]
  ++ slP 1 2 [(1344,12), (1360,13), (1264,10)] ++ slS 1 [(1616,2)] ++ slP 1 2 [(2096,8), (1392,6), (2032,7)]
  ++ slS 2 [(2000,0)] ++ slP 1 2 [(1280,5), (1248,0), (1952,1)] ++ slS 1 [(1632,0)]
  ++ slP 1 2 [(2304,23), (2016,22), (1408,21), (2048,3)] ++ slP 3 3 [(2160,5)] ++ slP 1 2 [(2368,4)]
private def sl176Post : SSlots := 
  slS 9 [(832,14), (816,10), (864,6), (848,12), (896,4)] ++ slS 6 [(880,18), (928,16)]
  ++ slS 9 [(912,2), (976,0)] ++ slS 6 [(960,12), (944,14)] ++ slP 3 3 [(2352,3)] ++ slP 9 9 [(272,0)]
  ++ slP 3 3 [(2128,2)] ++ slP 9 9 [(368,6), (352,16), (464,13), (448,18), (432,7), (416,2), (400,12), (384,11)]
  ++ slSh10 ++ slSh3 ++ [(1008, sL 4 15)] ++ slP 4 5 [(992,0)] ++ sl89Lit
private def sl176L : SSlots := sl176Pre ++ slC13 ++ sl176Post
private def a183Sym : List SVal :=
  [vL 14 1, vPtr 0 20843, vC 0x220#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vP 3 3 9, vP 3 3 1, vL 14 0, vC 0x100#64, vPtr 0 19296]
  ++ vPs 3 3 [12, 6, 14, 24] ++ [vPtr 0 5808, vC 0x0#64, vP 3 3 5, vPtr 2 0]
  ++ vPs 3 3 [4, 20, 21, 13, 11, 18, 7, 23, 0, 17, 16, 22, 8]
private def sl183Inv : SSlots := slP 3 3 [(2080,19), (1584,15), (1600,10)] ++ sl176Pre ++ sl176Post

/-! #### Fast Per-Loop & Per-Glue `decide +kernel` Certificates -/

private def eqId : Nat → Nat → Bool := Nat.beq
private def eq12_45 : Nat → Nat → Bool := fun a b => Nat.beq a b || (Nat.beq a 1 && Nat.beq b 4) || (Nat.beq a 2 && Nat.beq b 5)
private def eq12_78 : Nat → Nat → Bool := fun a b => Nat.beq a b || (Nat.beq a 1 && Nat.beq b 7) || (Nat.beq a 2 && Nat.beq b 8)
private def eq3_6 : Nat → Nat → Bool := fun a b => Nat.beq a b || (Nat.beq a 3 && Nat.beq b 6)
private def eq3_9 : Nat → Nat → Bool := fun a b => Nat.beq a b || (Nat.beq a 3 && Nat.beq b 9)

private def initOutCheckWith (get : Nat → S64Val) : Bool :=
  let stFor (col blk : Nat) : Nat :=
    match col, blk with
    | 0, 0 => 4 | 0, 1 => 7 | 0, 2 => 1
    | 1, 0 => 5 | 1, 1 => 8 | 1, 2 => 2
    | 2, 0 => 6 | 2, 1 => 9 | 2, 2 => 3
    | _, _ => 99
  ([0, 1, 2].all fun col =>
    [0, 1, 2].all fun blk =>
      (List.range 21).all fun ln =>
        s64ValBeq (get (22528 + col * 504 + blk * 168 + 8 * ln))
          (.s64 (s64Lane (stFor col blk) ln))) &&
  s64ValBeq (get 19296) (.s64 (.const 0#64)) &&
  s64ValBeq (get 19304) (.s64 (.const 0#64)) &&
  s64ValBeq (get 19312) (.s64 (.const 0#64))

private def initOutCheck (sl : SSlots) : Bool := initOutCheckWith (sSlotsGet sl)

private def refillOutCheckWith (get : Nat → S64Val) : Bool :=
  ([0, 1, 2].all fun col =>
    (List.range 21).all fun ln =>
      s64ValBeq (get (20832 + col * 168 + 8 * ln)) (.s64 (s64Lane (col + 1) ln))) &&
  s64ValBeq (get 19296) (.s64 (s64Lane 13 0)) &&
  s64ValBeq (get 19304) (.s64 (s64Lane 13 1)) &&
  s64ValBeq (get 19312) (.s64 (s64Lane 13 2))

private def refillOutCheck (sl : SSlots) : Bool := refillOutCheckWith (sSlotsGet sl)

private def checkB119Res : Option (BlockId × List SVal × NatTrie S64Val) → Bool
  | some (tgt, aN, tN) => Nat.beq tgt 126 && sValBeq (aN.getD 0 .any) (.w64 (.laneAdd1 14 0)) &&
      listEqBy sValBeq (aN.set 0 (.w64 (s64Lane 14 1))) a126Sym && sSlotsSubWith (sTrieGet tN) sl126Inv && initOutCheckWith (sTrieGet tN)
  | none => false
private def checkB119FastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Bool := checkB119Res (sRunSlotsFastBt bt 6 119 e119L sl115L)
private def checkB119Fast : Bool := checkB119Res (sRunSlotsFast 6 119 e119L sl115L)
private theorem checkB119Res_sound {res : Option (BlockId × List SVal × NatTrie S64Val)} (h : checkB119Res res = true) :
    ∃ aN tN, res = some (126, aN, tN) ∧ sValBeq (aN.getD 0 .any) (.w64 (.laneAdd1 14 0)) = true ∧
      listEqBy sValBeq (aN.set 0 (.w64 (s64Lane 14 1))) a126Sym = true ∧
      sSlotsSubWith (sTrieGet tN) sl126Inv = true ∧ initOutCheckWith (sTrieGet tN) = true := by
  cases res with | none => cases h | some p => rcases p with ⟨_, aN, tN⟩; simp only [checkB119Res, Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨⟨⟨⟨rfl, h0⟩, hAN⟩, hSl⟩, hOut⟩; exact ⟨aN, tN, rfl, h0, hAN, hSl, hOut⟩
private def checkB169Res : Option (BlockId × List SVal × NatTrie S64Val) → Bool
  | some (tgt, aN, tN) => Nat.beq tgt 170 && listEqBy sValBeq aN a170L && sSlotsSubWith (sTrieGet tN) sl170L | none => false
private def checkB169FastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Bool := checkB169Res (sStepSlotsFastBt bt 169 a169Sym (slWithCtrs sl169Inv))
private def checkB169Fast : Bool := checkB169Res (sStepSlotsFast 169 a169Sym (slWithCtrs sl169Inv))
private theorem checkB169Res_sound {res : Option (BlockId × List SVal × NatTrie S64Val)} (h : checkB169Res res = true) :
    ∃ aN tN, res = some (170, aN, tN) ∧ listEqBy sValBeq aN a170L = true ∧ sSlotsSubWith (sTrieGet tN) sl170L = true := by
  cases res with | none => cases h | some p => rcases p with ⟨_, aN, tN⟩; simp only [checkB169Res, Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨⟨rfl, hA⟩, hS⟩; exact ⟨aN, tN, rfl, hA, hS⟩
private def checkB180Res : Option (BlockId × List SVal × NatTrie S64Val) → Bool
  | some (tgt, aN, tN) => Nat.beq tgt 183 && listEqBy sValBeq aN a183Sym && sSlotsSubWith (sTrieGet tN) sl183Inv && refillOutCheckWith (sTrieGet tN) | none => false
private def checkB180FastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Bool := checkB180Res (sRunSlotsFastBt bt 2 180 e180L sl176L)
private def checkB180Fast : Bool := checkB180Res (sRunSlotsFast 2 180 e180L sl176L)
private theorem checkB180Res_sound {res : Option (BlockId × List SVal × NatTrie S64Val)} (h : checkB180Res res = true) :
    ∃ aN tN, res = some (183, aN, tN) ∧ listEqBy sValBeq aN a183Sym = true ∧ sSlotsSubWith (sTrieGet tN) sl183Inv = true ∧ refillOutCheckWith (sTrieGet tN) = true := by
  cases res with | none => cases h | some p => rcases p with ⟨_, aN, tN⟩; simp only [checkB180Res, Bool.and_eq_true, Nat.beq_eq] at h; rcases h with ⟨⟨⟨rfl, hA⟩, hS⟩, hR⟩; exact ⟨aN, tN, rfl, hA, hS, hR⟩

private theorem cert_b85 :
    checkGlueFast 1 85 89 a85Init sl85Init none eqId none (a89Of 0) sl89Lit = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 85 89 a85Init sl85Init none eqId none (a89Of 0) sl89Lit) (by decide +kernel)
private theorem cert_b89_0 :
    checkGlueFast 1 89 90 (a89Of 0) sl89Lit (some (8, 0)) eqId (some (0, false)) a90L sl90L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 89 90 (a89Of 0) sl89Lit (some (8, 0)) eqId (some (0, false)) a90L sl90L) (by decide +kernel)
private theorem cert_b89_1 :
    checkGlueFast 1 89 90 (a89Of 1) sl89Lit (some (8, 1)) eqId (some (1, false)) a90L sl90L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 89 90 (a89Of 1) sl89Lit (some (8, 1)) eqId (some (1, false)) a90L sl90L) (by decide +kernel)
private theorem cert_b89_2 :
    checkGlueFast 1 89 90 (a89Of 2) sl89Lit (some (8, 2)) eqId (some (2, false)) a90L sl90L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 89 90 (a89Of 2) sl89Lit (some (8, 2)) eqId (some (2, false)) a90L sl90L) (by decide +kernel)
private theorem cert_k1 : checkKeccakLoop 1 2 0 90 94 a90L e94L sl90L sl90L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 1 2 0 90 94 a90L e94L sl90L sl90L) (by decide +kernel))
private theorem cert_b94_0 :
    checkGlueFast 1 94 95 (e94L.set 7 (.w64 (.const 0#64))) (sSlotsSet64 sl90L 2288 (sC 0#64)) (some (7, 0)) eqId (some (0, true)) a95L sl95L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 94 95 (e94L.set 7 (.w64 (.const 0#64))) (sSlotsSet64 sl90L 2288 (sC 0#64)) (some (7, 0)) eqId (some (0, true)) a95L sl95L) (by decide +kernel)
private theorem cert_b94_1 :
    checkGlueFast 1 94 95 (e94L.set 7 (.w64 (.const 1#64))) (sSlotsSet64 sl90L 2288 (sC 1#64)) (some (7, 1)) eqId (some (1, true)) a95L sl95L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 94 95 (e94L.set 7 (.w64 (.const 1#64))) (sSlotsSet64 sl90L 2288 (sC 1#64)) (some (7, 1)) eqId (some (1, true)) a95L sl95L) (by decide +kernel)
private theorem cert_b94_2 :
    checkGlueFast 1 94 95 (e94L.set 7 (.w64 (.const 2#64))) (sSlotsSet64 sl90L 2288 (sC 2#64)) (some (7, 2)) eqId (some (2, true)) a95L sl95L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 94 95 (e94L.set 7 (.w64 (.const 2#64))) (sSlotsSet64 sl90L 2288 (sC 2#64)) (some (7, 2)) eqId (some (2, true)) a95L sl95L) (by decide +kernel)
private theorem cert_k2 : checkKeccakLoop 3 3 0 95 99 a95L e99L sl95L sl99L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 3 3 0 95 99 a95L e99L sl95L sl99L) (by decide +kernel))
private theorem cert_b99 :
    checkGlueFast 1 99 100 e99L sl99L none eq12_45 none a100L sl100L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 99 100 e99L sl99L none eq12_45 none a100L sl100L) (by decide +kernel)
private theorem cert_k3 : checkKeccakLoop 1 2 0 100 104 a100L e104L sl100L sl104L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 1 2 0 100 104 a100L e104L sl100L sl104L) (by decide +kernel))
private theorem cert_b104 :
    checkGlueFast 1 104 105 e104L sl104L none eq12_78 none a105L sl105L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 104 105 e104L sl104L none eq12_78 none a105L sl105L) (by decide +kernel)
private theorem cert_k4 : checkKeccakLoop 1 2 0 105 109 a105L e109L sl105L sl109L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 1 2 0 105 109 a105L e109L sl105L sl109L) (by decide +kernel))
private theorem cert_b109 :
    checkGlueFast 1 109 110 e109L sl109L none eq3_6 none a110L sl110L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 109 110 e109L sl109L none eq3_6 none a110L sl110L) (by decide +kernel)
private theorem cert_k5 : checkKeccakLoop 3 3 0 110 114 a110L e114L sl110L sl110L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 3 3 0 110 114 a110L e114L sl110L sl110L) (by decide +kernel))
private theorem cert_b114 :
    checkGlueFast 1 114 115 e114L sl110L none eq3_9 none a115L sl115L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 1 114 115 e114L sl110L none eq3_9 none a115L sl115L) (by decide +kernel)
private theorem cert_k6 : checkKeccakLoop 3 3 0 115 119 a115L e119L sl115L sl115L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 3 3 0 115 119 a115L e119L sl115L sl115L) (by decide +kernel))
private theorem cert_b119 : checkB119Fast = true :=
  of_forceDec768 (P := fun bt => checkB119FastBt bt) (by decide +kernel)
private theorem cert_b169 : checkB169Fast = true :=
  of_forceDec768 (P := fun bt => checkB169FastBt bt) (by decide +kernel)
private theorem cert_k7 : checkKeccakLoop 1 2 1 170 174 a170L e174L sl170L sl170L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 1 2 1 170 174 a170L e174L sl170L sl170L) (by decide +kernel))
private theorem cert_b174 :
    checkGlueFast 2 174 176 e174L sl170L none eqId none a176L sl176L = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 2 174 176 e174L sl170L none eqId none a176L sl176L) (by decide +kernel)
private theorem cert_k8 : checkKeccakLoop 3 3 18 176 180 a176L e180L sl176L sl176L = true :=
  checkKeccakLoopFast_sound (of_forceDec768 (P := fun bt => checkKeccakLoopFastBt bt 3 3 18 176 180 a176L e180L sl176L sl176L) (by decide +kernel))
private theorem cert_b180 : checkB180Fast = true :=
  of_forceDec768 (P := fun bt => checkB180FastBt bt) (by decide +kernel)
private theorem cert_b86_0 :
    checkGlueFast 3 86 89 (a86Of 0) sl89Lit none eqId none (a89Of 1) sl89Lit = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 3 86 89 (a86Of 0) sl89Lit none eqId none (a89Of 1) sl89Lit) (by decide +kernel)
private theorem cert_b86_1 :
    checkGlueFast 3 86 89 (a86Of 1) sl89Lit none eqId none (a89Of 2) sl89Lit = true :=
  of_forceDec768 (P := fun bt => checkGlueFastBt bt 3 86 89 (a86Of 1) sl89Lit none eqId none (a89Of 2) sl89Lit) (by decide +kernel)

/-! ## Section 4: Composed Keccak + Rejection Sampling + Coinductive Divergence (`b85..b223`) -/

private def rhoStOf (rho : List (BitVec 8)) : KeccakState := Array.ofFn fun i : Fin 25 => if i.1 < 4 then readW64 rho (8 * i.1) else 0#64

private theorem rhoInSt0_of_rhoSt (stFn : Nat → KeccakState) {dkBs : List (BitVec 8)} (_hdk : dkBs.length = 2400)
    (h0 : stFn 0 = rhoStOf ((dkBs.drop 2304).take 32)) : RhoInSt0 dkBs stFn := by
  have hrd : ∀ k < 4, (stFn 0).getD k 0#64 = readW64 dkBs (2304 + 8 * k) := fun k hk => by
    rw [h0, rhoStOf, array_ofFn_getD _ _ (by omega)]; simp only [hk, ↓reduceIte]
    have h1 := decodeLE_w64_slice ((dkBs.drop 2304).take 32) (8 * k); have h2 := decodeLE_w64_slice dkBs (2304 + 8 * k)
    rw [List.drop_take, List.drop_drop, List.take_take, show min 8 (32 - 8 * k) = 8 by omega, h2] at h1
    simp only [Val.int.injEq, true_and, heq_eq_eq] at h1; exact h1.symm
  exact ⟨hrd 0 (by omega), hrd 1 (by omega), hrd 2 (by omega), hrd 3 (by omega)⟩

private def rowMetaSt (r : Nat) : KeccakState := Array.ofFn fun i : Fin 25 => if i.1 = 0 then BitVec.ofNat 64 r else if i.1 = 1 then BitVec.ofNat 64 (r + 1) else 0#64
private def ctrStOf (c0 c1 c2 : Nat) : KeccakState := Array.ofFn fun i : Fin 25 => if i.1 = 0 then BitVec.ofNat 64 c0 else if i.1 = 1 then BitVec.ofNat 64 c1 else if i.1 = 2 then BitVec.ofNat 64 c2 else 0#64
private def sAbsRow (rho : List (BitVec 8)) (r col : Nat) : KeccakState := keccakAbsorb 21 0x1f#8 (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col])

private def rowStFn (rho : List (BitVec 8)) (r extra c0 c1 c2 : Nat) : Nat → KeccakState
  | 0 => rhoStOf rho
  | 1 => keccakPermuteN (extra + 2) (sAbsRow rho r 0) | 2 => keccakPermuteN (extra + 2) (sAbsRow rho r 1) | 3 => keccakPermuteN (extra + 2) (sAbsRow rho r 2)
  | 4 => keccakPermuteN 0 (sAbsRow rho r 0) | 5 => keccakPermuteN 0 (sAbsRow rho r 1) | 6 => keccakPermuteN 0 (sAbsRow rho r 2)
  | 7 => keccakPermuteN 1 (sAbsRow rho r 0) | 8 => keccakPermuteN 1 (sAbsRow rho r 1) | 9 => keccakPermuteN 1 (sAbsRow rho r 2)
  | 13 => ctrStOf c0 c1 c2 | 14 => rowMetaSt r | _ => keccakZeroState

private theorem readW64_of_sSlotsEq {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {stkBs : List (BitVec 8)} {sl : SSlots} {off : Nat} {sv : S64Val}
    (hm : SSlotsMatch sBases stFn 0 stkBs sl) (heq : s64ValBeq (sSlotsGet sl off) sv = true) (hne : sv ≠ .any) : S64ValMatch sBases stFn 0#64 sv (readW64 stkBs off) := by
  have h := s64ValBeq_sound heq; have hm' := hm.2 off (by rw [h]; exact hne); rwa [h] at hm'

private theorem sSlotsMatch_replace2288_r {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {stkBs : List (BitVec 8)} {r : Nat}
    (h14 : (stFn 14).getD 0 0#64 = BitVec.ofNat 64 r) (hm : SSlotsMatch sBases stFn 0 stkBs sl90L) :
    SSlotsMatch sBases stFn 0 stkBs (sSlotsSet64 sl90L 2288 (sC (BitVec.ofNat 64 r))) := by
  refine ⟨hm.1, fun p hp => ?_⟩
  by_cases hpo : p = 2288
  · subst hpo; rw [sSlotsGet_set64_eq]
    simpa [S64ValMatch, evalS64, evalS64_s64Lane (by omega : 0 < 25), h14] using readW64_of_sSlotsEq hm (off := 2288) (sv := sL 14 0) (by decide +kernel) (by intro h; cases h)
  · have ⟨_, hget⟩ := sSlotsGet_set64_ne hpo hp; rw [hget] at hp ⊢; exact hm.2 p hp

private def st89Of (rho : List (BitVec 8)) (r : Nat) : Nat → KeccakState | 0 => rhoStOf rho | 14 => rowMetaSt r | _ => keccakZeroState

private def mkInitSt (rho : List (BitVec 8)) (r : Nat) (s1 s2 s3 : KeccakState) : Nat → KeccakState
  | 0 => rhoStOf rho | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => keccakPermuteN 0 (sAbsRow rho r 0) | 5 => keccakPermuteN 0 (sAbsRow rho r 1) | 6 => keccakPermuteN 0 (sAbsRow rho r 2)
  | 7 => keccakPermuteN 1 (sAbsRow rho r 0) | 8 => keccakPermuteN 1 (sAbsRow rho r 1) | 9 => keccakPermuteN 1 (sAbsRow rho r 2)
  | 14 => rowMetaSt r | _ => keccakZeroState

private theorem cert_sl89_compat :
    sSlotsCompat (fun a b => a == 0 && b == 0) none sl89Lit sl89Lit = true := by decide +kernel

private theorem b85_to_b89_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    {args85 : List Val} {stkBs85 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) 0) 0 a85Init args85)
    (hSlots : SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) 0) 0 stkBs85 sl85Init)
    (hCont : ∀ args89 stkBs89, SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) 0) 0 (a89Of 0) args89 →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) 0) 0 stkBs89 sl89Lit →
      (ptsTo (sBases 0) .full stkBs89 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 89 args89) :
    (ptsTo (sBases 0) .full stkBs85 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 85 args85 :=
  gluePlain_ok hCtx hClosed 1 85 89 a85Init sl85Init eqId (a89Of 0) sl89Lit cert_b85
    (rhoInSt0_of_rhoSt (st89Of ((dkBs.drop 2304).take 32) 0) hCtx.dk_len rfl) (fun _ _ h => by simp only [eqId, Nat.beq_eq] at h; rw [h]) hArgs hSlots hCont

private theorem b86_to_b89_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (r : Nat) (hr : r < 2) {args86 : List Val} {stkBs86 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a86Of r) args86)
    (hSlots : SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs86 sl89Lit)
    (hCont : ∀ args89 stkBs89, SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) (r + 1)) 0 (a89Of (r + 1)) args89 →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) (r + 1)) 0 stkBs89 sl89Lit →
      (ptsTo (sBases 0) .full stkBs89 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 89 args89) :
    (ptsTo (sBases 0) .full stkBs86 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 86 args86 := by
  have hcert : checkGlueFast 3 86 89 (a86Of r) sl89Lit none eqId none (a89Of (r + 1)) sl89Lit = true := by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact cert_b86_0
    · exact cert_b86_1
  refine gluePlain_ok hCtx hClosed 3 86 89 (a86Of r) sl89Lit eqId (a89Of (r + 1)) sl89Lit hcert
    (rhoInSt0_of_rhoSt (st89Of ((dkBs.drop 2304).take 32) r) hCtx.dk_len rfl) (fun _ _ h => by simp only [eqId, Nat.beq_eq] at h; rw [h]) hArgs hSlots (fun a89 s89 ha89 hs89 => ?_)
  have hCompatA : sEnvCompat (fun a b => a == 0 && b == 0) none (a89Of (r + 1)) (a89Of (r + 1)) = true := by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · decide
    · decide
  have hEq0 : ∀ a b, (a == 0 && b == 0) = true → st89Of ((dkBs.drop 2304).take 32) r a = st89Of ((dkBs.drop 2304).take 32) (r + 1) b := fun _ _ h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  exact hCont a89 s89 (sEnvMatch_of_compat (dkBs := dkBs) hEq0 (fun _ _ h => by cases h) hCompatA ha89)
    (sSlotsMatch_of_compat (dkBs := dkBs) (initRow? := none) hEq0 (fun _ _ h => by cases h) cert_sl89_compat hs89)

private theorem ite_true_eq {α : Type _} {b : Bool} {x y z : α} (hb : b = true) (h : x = z) : (if b = true then x else y) = z := by rw [hb]; simpa using h

private theorem b89_to_b126_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (r : Nat) (hr : r < 3) {args89 : List Val} {stkBs89 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a89Of r) args89)
    (hSlots : SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs89 sl89Lit)
    (hCont : ∀ args126 stkBs126, let rho := (dkBs.drop 2304).take 32
      SEnvMatch sBases (rowStFn rho r 0 0 0 0) 0 a126Sym args126 → SSlotsMatch sBases (rowStFn rho r 0 0 0 0) 0 stkBs126 sl126Inv →
      (∀ col < 3, (stkBs126.drop (22528 + 504 * col)).take 504 = shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) 3) →
      readW64 stkBs126 19296 = 0#64 → readW64 stkBs126 19304 = 0#64 → readW64 stkBs126 19312 = 0#64 →
      (ptsTo (sBases 0) .full stkBs126 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 126 args126) :
    (ptsTo (sBases 0) .full stkBs89 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 89 args89 := by
  let rho := (dkBs.drop 2304).take 32
  have hrhoLen : rho.length = 32 := by simp [rho, hCtx.dk_len]
  have hRhoK : ∀ k < 4, (rhoStOf rho).getD k 0#64 = readW64 rho (8 * k) := fun k hk => by simp [rhoStOf, array_ofFn_getD _ _ (by omega : k < 25), hk]
  have hMeta0 : (rowMetaSt r).getD 0 0#64 = BitVec.ofNat 64 r := by simp [rowMetaSt, array_ofFn_getD _ _ (by omega : 0 < 25)]
  have hMeta1 : (rowMetaSt r).getD 1 0#64 = BitVec.ofNat 64 (r + 1) := by simp [rowMetaSt, array_ofFn_getD _ _ (by omega : 1 < 25)]
  let initS (col : Nat) := shake128InitSt rho (BitVec.ofNat 8 r) (BitVec.ofNat 8 col)
  let pS (k col : Nat) := keccakPermuteN k (sAbsRow rho r col)
  have hAbsEq : ∀ col, keccakF1600 (initS col) = sAbsRow rho r col := fun col => (keccakAbsorb_eq_f1600_initSt rho hrhoLen (BitVec.ofNat 8 r) (BitVec.ofNat 8 col)).symm
  let st90 := mkInitSt rho r (initS 0) (initS 1) (initS 2); let st95 := mkInitSt rho r (pS 0 0) (pS 0 1) (initS 2)
  let st100 := mkInitSt rho r (pS 0 0) (pS 0 1) (pS 0 2); let st105 := mkInitSt rho r (pS 1 0) (pS 1 1) (pS 0 2)
  let st110 := mkInitSt rho r (pS 2 0) (pS 2 1) (pS 0 2); let st115 := mkInitSt rho r (pS 2 0) (pS 2 1) (pS 1 2)
  have hcert89 : checkGlueFast 1 89 90 (a89Of r) sl89Lit (some (8, r)) eqId (some (r, false)) a90L sl90L = true := by
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · exact cert_b89_0
    · exact cert_b89_1
    · exact cert_b89_2
  have hcert94 : checkGlueFast 1 94 95 (e94L.set 7 (.w64 (.const (BitVec.ofNat 64 r)))) (sSlotsSet64 sl90L 2288 (sC (BitVec.ofNat 64 r))) (some (7, r)) eqId (some (r, true)) a95L sl95L = true := by
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · exact cert_b94_0
    · exact cert_b94_1
    · exact cert_b94_2
  have hCompA89 : sEnvCompat (fun a b => a == 0 && b == 0) none (a89Of r) (a89Of r) = true := by
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · decide
    · decide
    · decide
  have hEq0_90 : ∀ a b, (a == 0 && b == 0) = true → st89Of rho r a = st90 b := fun _ _ h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  refine glueFast_ok (stFn1 := st90) (stFn2 := st90) hCtx hClosed 1 89 90 (a89Of r) sl89Lit (some (8, r)) eqId (some (r, false)) a90L sl90L
    hcert89 (rhoInSt0_of_rhoSt st90 hCtx.dk_len rfl) (fun _ _ h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hMeta0)
    (fun _ _ h => by simp only [eqId, Nat.beq_eq] at h; rw [h])
    (fun _ _ h => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, hRhoK, fun col _ hc => ?_, hMeta0⟩
      rcases hc with ⟨_, hc2⟩ | ⟨hF, _⟩
      · match col, hc2 with | 0, _ | 1, _ => rfl
      · cases hF)
    (sEnvMatch_of_compat (dkBs := dkBs) hEq0_90 (fun _ _ h => by cases h) hCompA89 hArgs)
    (sSlotsMatch_of_compat (dkBs := dkBs) (initRow? := none) hEq0_90 (fun _ _ h => by cases h) cert_sl89_compat hSlots) (fun a90 s90 ha90 hs90 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 1 2 0 90 94 a90L e94L sl90L sl90L cert_k1 ha90 hs90 (fun a94 s94 ha94 hs94 => ?_)
  have h94_eq : (fun st => if st == 1 || st == 2 then keccakF1600 (st90 st) else st90 st) = st95 := by
    funext st; match st with | 1 | 2 => simp [st90, st95, mkInitSt, pS, hAbsEq, CryptoGames.SHA3.keccakPermuteN] | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
  rw [h94_eq] at ha94 hs94
  have ha94' := sEnvMatch_replaceAt 7 (vL 14 0) (.w64 (.const (BitVec.ofNat 64 r))) (by decide) (fun v hv => by simp only [SValMatch, evalS64] at hv ⊢; rw [hv]; exact congrArg (Val.int .w64) hMeta0) ha94
  refine glueFast_ok (stFn1 := st95) (stFn2 := st95) hCtx hClosed 1 94 95 (e94L.set 7 (.w64 (.const (BitVec.ofNat 64 r)))) (sSlotsSet64 sl90L 2288 (sC (BitVec.ofNat 64 r))) (some (7, r)) eqId (some (r, true)) a95L sl95L
    hcert94 (rhoInSt0_of_rhoSt st95 hCtx.dk_len rfl) (fun _ _ h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hMeta0)
    (fun _ _ h => by simp only [eqId, Nat.beq_eq] at h; rw [h])
    (fun _ _ h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; refine ⟨by omega, hRhoK, fun _ _ hc => ?_, hMeta0⟩; rcases hc with ⟨hF, _⟩ | ⟨_, rfl⟩; cases hF; rfl)
    ha94' (sSlotsMatch_replace2288_r hMeta0 hs94) (fun a95 s95 ha95 hs95 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 3 3 0 95 99 a95L e99L sl95L sl99L cert_k2 ha95 hs95 (fun a99 s99 ha99 hs99 => ?_)
  refine gluePlain_ok (stFn1 := fun st => if st == 3 || st == 3 then keccakF1600 (st95 st) else st95 st) (stFn2 := st100) hCtx hClosed 1 99 100 e99L sl99L eq12_45 a100L sl100L cert_b99 (rhoInSt0_of_rhoSt _ hCtx.dk_len rfl)
    (fun a b h => by
      simp only [eq12_45, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with (rfl | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · match a with | 3 => exact ite_true_eq rfl (by simpa [st95, st100, mkInitSt, pS, CryptoGames.SHA3.keccakPermuteN] using hAbsEq 2) | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
      · rfl
      · rfl)
    ha99 hs99 (fun a100 s100 ha100 hs100 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 1 2 0 100 104 a100L e104L sl100L sl104L cert_k3 ha100 hs100 (fun a104 s104 ha104 hs104 => ?_)
  refine gluePlain_ok (stFn1 := fun st => if st == 1 || st == 2 then keccakF1600 (st100 st) else st100 st) (stFn2 := st105) hCtx hClosed 1 104 105 e104L sl104L eq12_78 a105L sl105L cert_b104 (rhoInSt0_of_rhoSt _ hCtx.dk_len rfl)
    (fun a b h => by
      simp only [eq12_78, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with (rfl | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · match a with | 1 => exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 0)).symm | 2 => exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 1)).symm | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
      · exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 0)).symm
      · exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 1)).symm)
    ha104 hs104 (fun a105 s105 ha105 hs105 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 1 2 0 105 109 a105L e109L sl105L sl109L cert_k4 ha105 hs105 (fun a109 s109 ha109 hs109 => ?_)
  refine gluePlain_ok (stFn1 := fun st => if st == 1 || st == 2 then keccakF1600 (st105 st) else st105 st) (stFn2 := st110) hCtx hClosed 1 109 110 e109L sl109L eq3_6 a110L sl110L cert_b109 (rhoInSt0_of_rhoSt _ hCtx.dk_len rfl)
    (fun a b h => by
      simp only [eq3_6, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with rfl | ⟨rfl, rfl⟩
      · match a with | 1 => exact ite_true_eq rfl (keccakPermuteN_succ_right 1 (sAbsRow rho r 0)).symm | 2 => exact ite_true_eq rfl (keccakPermuteN_succ_right 1 (sAbsRow rho r 1)).symm | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
      · rfl)
    ha109 hs109 (fun a110 s110 ha110 hs110 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 3 3 0 110 114 a110L e114L sl110L sl110L cert_k5 ha110 hs110 (fun a114 s114 ha114 hs114 => ?_)
  refine gluePlain_ok (stFn1 := fun st => if st == 3 || st == 3 then keccakF1600 (st110 st) else st110 st) (stFn2 := st115) hCtx hClosed 1 114 115 e114L sl110L eq3_9 a115L sl115L cert_b114 (rhoInSt0_of_rhoSt _ hCtx.dk_len rfl)
    (fun a b h => by
      simp only [eq3_9, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with rfl | ⟨rfl, rfl⟩
      · match a with | 3 => exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 2)).symm | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
      · exact ite_true_eq rfl (keccakPermuteN_succ_right 0 (sAbsRow rho r 2)).symm)
    ha114 hs114 (fun a115 s115 ha115 hs115 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 3 3 0 115 119 a115L e119L sl115L sl115L cert_k6 ha115 hs115 (fun a119 s119 ha119 hs119 => ?_)
  have h119_eq : (fun st => if st == 3 || st == 3 then keccakF1600 (st115 st) else st115 st) = rowStFn rho r 0 0 0 0 := by
    funext st; match st with
    | 3 => exact ite_true_eq rfl (keccakPermuteN_succ_right 1 (sAbsRow rho r 2)).symm
    | 13 => simp only [st115, mkInitSt, rowStFn, ctrStOf, keccakZeroState]; apply Array.ext_getElem?; intro i; by_cases hi : i < 25 <;> simp [hi]
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | _ + 15 => rfl
  rw [h119_eq] at ha119 hs119
  obtain ⟨aN, tN, hRunF, hA0, hAN, hSlSubT, hOutT⟩ := checkB119Res_sound cert_b119
  obtain ⟨slN, hRun, hEqT⟩ := sRunSlotsFast_sound hRunF
  have hSlSub : sSlotsSubFast slN sl126Inv = true := Eq.trans (st_congr (fun g => sSlotsSubWith g sl126Inv) hEqT).symm hSlSubT
  have hOut : initOutCheck slN = true := Eq.trans (st_congr initOutCheckWith hEqT).symm hOutT
  refine jump_of_sRunN (round := 0) hCtx (rhoInSt0_of_rhoSt (rowStFn rho r 0 0 0 0) hCtx.dk_len rfl) hClosed 6 (fun a126 s126 ha126 hs126 => ?_) hRun ha119 hs119
  have ha126_0 := sEnvMatch_replaceAt 0 (.w64 (.laneAdd1 14 0)) (.w64 (s64Lane 14 1)) (sValBeq_sound hA0) (fun v hv => by
    simp only [SValMatch, evalS64, rowStFn] at hv ⊢; rw [hv, hMeta0, hMeta1]
    exact congrArg (Val.int .w64) (BitVec.eq_of_toNat_eq (by simp))) ha126
  rw [listEqBy_sound sValBeq_sound hAN] at ha126_0; unfold initOutCheck initOutCheckWith at hOut; simp only [Bool.and_eq_true] at hOut; rcases hOut with ⟨⟨⟨hBlocks, hc0⟩, hc1⟩, hc2⟩
  have hShake : ∀ col < 3, (s126.drop (22528 + 504 * col)).take 504 = shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) 3 := fun col hcol => by
    have hBlk : ∀ blk < 3, (s126.drop (22528 + 504 * col + 168 * blk)).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) blk := fun blk hblk =>
      slice168_eq_shake128BlockAt s126 (22528 + 504 * col + 168 * blk) _ blk (by have := hs126.1; omega) fun ln hln => by
        have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hBlocks col (by simp; omega)) blk (by simp; omega)) ln (List.mem_range.mpr hln)
        rw [show 22528 + col * 504 + blk * 168 + 8 * ln = 22528 + 504 * col + 168 * blk + 8 * ln by omega] at h3
        have hm := readW64_of_sSlotsEq hs126 h3 (by intro hx; cases hx); simp only [S64ValMatch, evalS64_s64Lane (by omega : ln < 25)] at hm; rw [hm]
        match col, hcol, blk, hblk with | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => rfl
    exact slice504_eq_shake128FirstBlocks3 s126 (22528 + 504 * col) _ (by simpa using hBlk 0 (by omega)) (by simpa using hBlk 1 (by omega)) (by simpa using hBlk 2 (by omega))
  exact hCont a126 s126 ha126_0 (sSlotsMatch_of_sub (sSlotsSubFast_sound hSlSub) hs126) hShake
    (readW64_of_sSlotsEq hs126 hc0 (by intro h; cases h)) (readW64_of_sSlotsEq hs126 hc1 (by intro h; cases h)) (readW64_of_sSlotsEq hs126 hc2 (by intro h; cases h))

private theorem b169_to_b183_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (r extra c0 c1 c2 : Nat) {args169 : List Val} {stkBs169 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 a169Sym args169)
    (hSlots : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs169 (slWithCtrs sl169Inv))
    (hCont : ∀ args183 stkBs183, let rho := (dkBs.drop 2304).take 32
      SEnvMatch sBases (rowStFn rho r (extra + 1) c0 c1 c2) 0 a183Sym args183 → SSlotsMatch sBases (rowStFn rho r (extra + 1) c0 c1 c2) 0 stkBs183 sl183Inv →
      (∀ col < 3, (stkBs183.drop (20832 + 168 * col)).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3)) →
      readW64 stkBs183 19296 = BitVec.ofNat 64 c0 → readW64 stkBs183 19304 = BitVec.ofNat 64 c1 → readW64 stkBs183 19312 = BitVec.ofNat 64 c2 →
      (ptsTo (sBases 0) .full stkBs183 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 183 args183) :
    (ptsTo (sBases 0) .full stkBs169 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit jump 169 args169 := by
  let rho := (dkBs.drop 2304).take 32; let st0 := rowStFn rho r extra c0 c1 c2
  obtain ⟨a170S, t170S, hStep169F, hAL, hSlLT⟩ := checkB169Res_sound cert_b169
  obtain ⟨sl170S, hStep169, hEq170⟩ := sStepSlotsFast_sound hStep169F
  have hSlL : sSlotsSubFast sl170S sl170L = true := Eq.trans (st_congr (fun g => sSlotsSubWith g sl170L) hEq170).symm hSlLT
  refine wpBlockStep_of_sStepBlock (round := 0) hCtx (rhoInSt0_of_rhoSt st0 hCtx.dk_len rfl) hStep169 hArgs hSlots (fun a170 s170 ha170 hs170 => ?_)
  rw [listEqBy_sound sValBeq_sound hAL] at ha170
  refine keccakLoop24Flat_ok hCtx hClosed 1 2 1 170 174 a170L e174L sl170L sl170L cert_k7 ha170 (sSlotsMatch_of_sub (sSlotsSubFast_sound hSlL) hs170) (fun a174 s174 ha174 hs174 => ?_)
  let st174 := fun st => if st == 1 || st == 2 then keccakF1600 (st0 st) else st0 st
  refine gluePlain_ok (stFn1 := st174) (stFn2 := st174) hCtx hClosed 2 174 176 e174L sl170L eqId a176L sl176L cert_b174 (rhoInSt0_of_rhoSt st174 hCtx.dk_len rfl)
    (fun _ _ h => by simp only [eqId, Nat.beq_eq] at h; rw [h]) ha174 hs174 (fun a176 s176 ha176 hs176 => ?_)
  refine keccakLoop24Flat_ok hCtx hClosed 3 3 18 176 180 a176L e180L sl176L sl176L cert_k8 ha176 hs176 (fun a180 s180 ha180 hs180 => ?_)
  have hStNext : (fun st => if st == 3 || st == 3 then keccakF1600 (if st == 1 || st == 2 then keccakF1600 (st0 st) else st0 st)
      else if st == 1 || st == 2 then keccakF1600 (st0 st) else st0 st) = rowStFn rho r (extra + 1) c0 c1 c2 := by
    funext st; match st with | 1 | 2 | 3 => simp [st0, rowStFn, ← keccakPermuteN_succ_right, Nat.add_assoc] | 0 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl
  rw [hStNext] at ha180 hs180
  obtain ⟨a183S, t183S, hRun180F, hA183, hSl183T, hRefOutT⟩ := checkB180Res_sound cert_b180
  obtain ⟨slN2, hRun180, hEq183⟩ := sRunSlotsFast_sound hRun180F
  have hSl183 : sSlotsSubFast slN2 sl183Inv = true := Eq.trans (st_congr (fun g => sSlotsSubWith g sl183Inv) hEq183).symm hSl183T
  have hRefOut : refillOutCheck slN2 = true := Eq.trans (st_congr refillOutCheckWith hEq183).symm hRefOutT
  refine jump_of_sRunN (round := 0) hCtx (rhoInSt0_of_rhoSt (rowStFn rho r (extra + 1) c0 c1 c2) hCtx.dk_len rfl) hClosed 2 (fun a183 s183 ha183 hs183 => ?_) hRun180 ha180 hs180
  rw [listEqBy_sound sValBeq_sound hA183] at ha183; unfold refillOutCheck refillOutCheckWith at hRefOut; simp only [Bool.and_eq_true] at hRefOut; rcases hRefOut with ⟨⟨⟨hBlocks, hc0⟩, hc1⟩, hc2⟩
  have hC0 := readW64_of_sSlotsEq hs183 hc0 (by intro h; cases h); have hC1 := readW64_of_sSlotsEq hs183 hc1 (by intro h; cases h); have hC2 := readW64_of_sSlotsEq hs183 hc2 (by intro h; cases h)
  simp only [S64ValMatch, evalS64_s64Lane (by omega : 0 < 25), evalS64_s64Lane (by omega : 1 < 25), evalS64_s64Lane (by omega : 2 < 25),
    rowStFn, ctrStOf, array_ofFn_getD _ _ (by omega : 0 < 25), array_ofFn_getD _ _ (by omega : 1 < 25), array_ofFn_getD _ _ (by omega : 2 < 25),
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte] at hC0 hC1 hC2
  have hShake : ∀ col < 3, (s183.drop (20832 + 168 * col)).take 168 = CryptoGames.SHA3.shake128BlockAt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3) := fun col hcol =>
    slice168_eq_shake128BlockAt s183 (20832 + 168 * col) _ (extra + 3) (by have := hs183.1; omega) fun ln hln => by
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp hBlocks col (by simp; omega)) ln (List.mem_range.mpr hln)
      rw [show 20832 + col * 168 + 8 * ln = 20832 + 168 * col + 8 * ln by omega] at h2
      have hm := readW64_of_sSlotsEq hs183 h2 (by intro h; cases h); simp only [S64ValMatch, evalS64_s64Lane (by omega : ln < 25)] at hm; rw [hm]
      match col, hcol with | 0, _ | 1, _ | 2, _ => rfl
  exact hCont a183 s183 ha183 (sSlotsMatch_of_sub (sSlotsSubFast_sound hSl183) hs183) hShake hC0 hC1 hC2

/-! ### Section 4b: Rejection Sampling 24-Byte Chunk DAG (`b130..b163 -> b127`, `b187..b220 -> b184`) -/

section RejDag

open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
  (packHalfwordsLE packHalfwordsLE_cons)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
  (RVal checkRejLadderWith rejTopoOffs bufReaches_rejLadderWith_flat_of_check jump_of_bufReaches)

private theorem exists_packHalfwordsLE :
    ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length = 2 * n →
      ∃ hws : List (BitVec 16), hws.length = n ∧ bs = packHalfwordsLE hws
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | n + 1, b0 :: b1 :: rest, hlen => by
    obtain ⟨hws, hl, hEq⟩ := exists_packHalfwordsLE (n := n) (bs := rest) (by simp at hlen; omega)
    let w : BitVec 16 := b0.zeroExtend 16 ||| (b1.zeroExtend 16 <<< 8)
    refine ⟨w :: hws, by simp [hl], ?_⟩
    simp only [packHalfwordsLE_cons, List.cons_append, List.nil_append, ← hEq, List.cons.injEq, and_true]
    exact ⟨by bv_solve, by bv_solve⟩

private def StkPreservesOutside5808_7440 (s0 s1 : List (BitVec 8)) : Prop :=
  s0.length = 25792 ∧ s1.length = 25792 ∧
  ∀ off, (off < 5808 ∨ 7440 ≤ off) → s1.getD off 0#8 = s0.getD off 0#8

private theorem stkPres_refl {s : List (BitVec 8)} (hl : s.length = 25792) :
    StkPreservesOutside5808_7440 s s :=
  ⟨hl, hl, fun _ _ => rfl⟩

private theorem stkPres_trans {s0 s1 s2 : List (BitVec 8)}
    (h1 : StkPreservesOutside5808_7440 s0 s1) (h2 : StkPreservesOutside5808_7440 s1 s2) :
    StkPreservesOutside5808_7440 s0 s2 :=
  ⟨h1.1, h2.2.1, fun off ho => (h2.2.2 off ho).trans (h1.2.2 off ho)⟩

private theorem stkPres_readW64 {s0 s1 : List (BitVec 8)}
    (hp : StkPreservesOutside5808_7440 s0 s1) (off : Nat) (ho : off + 8 ≤ 5808 ∨ 7440 ≤ off) :
    readW64 s1 off = readW64 s0 off := by
  have h1 := decodeLE_w64_slice s1 off
  have h0 := decodeLE_w64_slice s0 off
  have hEq : (s1.drop off).take 8 = (s0.drop off).take 8 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 8
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
      have heq := hp.2.2 (off + i) (by omega)
      simp only [List.getD_eq_getElem?_getD] at heq
      by_cases hb : off + i < 25792
      · rw [List.getElem?_eq_getElem (by rw [hp.2.1]; exact hb),
            List.getElem?_eq_getElem (by rw [hp.1]; exact hb)] at heq ⊢
        simpa using heq
      · rw [List.getElem?_eq_none (by rw [hp.2.1]; omega), List.getElem?_eq_none (by rw [hp.1]; omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [hEq, h0] at h1
  simp only [Val.int.injEq, true_and, heq_eq_eq] at h1
  exact h1.symm

private theorem stkPres_slice {s0 s1 : List (BitVec 8)}
    (hp : StkPreservesOutside5808_7440 s0 s1) (off len : Nat) (ho : 7440 ≤ off) :
    (s1.drop off).take len = (s0.drop off).take len := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < len
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
    have heq := hp.2.2 (off + i) (by omega)
    simp only [List.getD_eq_getElem?_getD] at heq
    by_cases hb : off + i < 25792
    · rw [List.getElem?_eq_getElem (by rw [hp.2.1]; exact hb),
          List.getElem?_eq_getElem (by rw [hp.1]; exact hb)] at heq ⊢
      simpa using heq
    · rw [List.getElem?_eq_none (by rw [hp.2.1]; omega), List.getElem?_eq_none (by rw [hp.1]; omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private def sSlotsMaxLt (sl : SSlots) (lim : Nat) : Bool :=
  sl.all fun p => p.1 + 8 ≤ lim

private theorem sl126Inv_maxLt : sSlotsMaxLt sl126Inv 5808 = true := by decide +kernel
private theorem sl183Inv_maxLt : sSlotsMaxLt sl183Inv 5808 = true := by decide +kernel

private def rejInitEnv (P : Nat) : List RVal :=
  (List.range P).map RVal.pass ++ [.sampled, .slotPtr, .ldAddr 11, .pass (P + 3)]

private def rejExitEnv (P : Nat) : List RVal :=
  rejInitEnv P ++ [.acc 0]

private def rejTopoOffsDecaps : List Nat :=
  [0, 1, 2, 3, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28,
   14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33]

private def checkRejDag (baseBid P : Nat) : Bool :=
  checkRejLadderWith mlkemV5Decaps768_l1 (baseBid + 3) baseBid (rejInitEnv P) (rejExitEnv P)
    (rejTopoOffsDecaps.map (baseBid + 3 + ·))

private theorem rej_chunk_dag_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp}
    {baseBid P col cnt chunkOff : Nat} {passVals : List Val}
    {ab0 : BitVec 64} {chunk stkBs0 : List (BitVec 8)} {F : SepProp}
    (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (hChk : checkRejDag baseBid P = true)
    (_hstkNw : ab0.toNat + 25792 ≤ 2 ^ 64)
    (hcol : col < 3) (hcnt : cnt < 256)
    (hchunkOff : 7440 ≤ chunkOff ∧ chunkOff + 24 ≤ 25792)
    (hchunkEq : (stkBs0.drop chunkOff).take 24 = chunk)
    (hstkLen : stkBs0.length = 25792)
    (hPassLen : passVals.length = P + 4)
    (hP : passVals.getD P (.int .w64 0#64) = .int .w64 (BitVec.ofNat 64 cnt))
    (hP1 : passVals.getD (P + 1) (.int .w64 0#64) = .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 544 * col)))
    (hP2 : passVals.getD (P + 2) (.int .w64 0#64) = .int .w64 (ab0 + BitVec.ofNat 64 (chunkOff + 11)))
    (hCont : ∀ stkBs1,
      StkPreservesOutside5808_7440 stkBs0 stkBs1 →
      (ptsTo ab0 .full stkBs1 ∗ F) ⊢
        jump baseBid (passVals ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)])) :
    (ptsTo ab0 .full stkBs0 ∗ F) ⊢ jump (baseBid + 3) passVals := by
  let slotOff := 5808 + 544 * col
  obtain ⟨hws, hHwsLen, hSlot⟩ :=
    exists_packHalfwordsLE (n := 272) (bs := (stkBs0.drop slotOff).take 544) (by simp [slotOff, hstkLen]; omega)
  have hMapInit : ∀ acc,
      (rejInitEnv P).map (RVal.denote passVals cnt (ab0 + BitVec.ofNat 64 slotOff)
        (ab0 + BitVec.ofNat 64 chunkOff) ((stkBs0.drop chunkOff).take 24) acc) = passVals := by
    intro acc
    have hAt : ∀ i (hi : i < passVals.length), passVals.getD i (.int .w64 0#64) = passVals[i] := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hMap : (rejInitEnv P).map (RVal.denote passVals cnt (ab0 + BitVec.ofNat 64 slotOff)
        (ab0 + BitVec.ofNat 64 chunkOff) ((stkBs0.drop chunkOff).take 24) acc) =
        (List.range P).map (fun i => passVals.getD i (.int .w64 0#64)) ++
        [passVals.getD P (.int .w64 0#64), passVals.getD (P + 1) (.int .w64 0#64),
         passVals.getD (P + 2) (.int .w64 0#64), passVals.getD (P + 3) (.int .w64 0#64)] := by
      simp only [rejInitEnv, List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, RVal.denote, bv64_add_ofNat_add, hP, hP1, hP2, slotOff]
    rw [hMap]
    apply List.ext_getElem?; intro i
    by_cases hlt : i < P
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · by_cases hi : i < P + 4
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        have : i = P ∨ i = P + 1 ∨ i = P + 2 ∨ i = P + 3 := by omega
        rcases this with h | h | h | h
        · rw [h, Nat.sub_self]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : P < passVals.length)]
        · rw [h, Nat.add_sub_cancel_left]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : P + 1 < passVals.length)]
        · rw [h, show P + 2 - P = 2 by omega]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : P + 2 < passVals.length)]
        · rw [h, show P + 3 - P = 3 by omega]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : P + 3 < passVals.length)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have hMain := jump_of_bufReaches (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) (F := F) hClosed
    (bufReaches_rejLadderWith_flat_of_check (fn := mlkemV5Decaps768_l1) (symAddr := envCtx.symAddr)
      (ab := ab) (tls := cfg.tlsBase) (rs := []) (m := [.init ab0 .full stkBs0]) (stkIdx := 0)
      (Stop := fun out m' => ∃ stkBsFinal, m' = [.init ab0 .full stkBsFinal] ∧
        StkPreservesOutside5808_7440 stkBs0 stkBsFinal ∧
        out = .jump baseBid (passVals ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)]) [])
      hChk hcnt (by dsimp only [slotOff]; omega) hchunkOff.2 (Or.inl (by dsimp only [slotOff]; omega))
      hstkLen (by decide) hHwsLen hSlot rfl fun stkBsFinal hLenF _ hOutF => by
        have hPres : StkPreservesOutside5808_7440 stkBs0 stkBsFinal :=
          ⟨hstkLen, hLenF, fun off ho => by
            simp only [List.getD_eq_getElem?_getD]
            rw [hOutF off (by dsimp only [slotOff]; omega)]⟩
        have hExitEq :
            (rejExitEnv P).map (RVal.denote passVals cnt (ab0 + BitVec.ofNat 64 slotOff)
              (ab0 + BitVec.ofNat 64 chunkOff) ((stkBs0.drop chunkOff).take 24)
              (parseRej12Chunk24 ((stkBs0.drop chunkOff).take 24)).length) =
            passVals ++ [.int .w64 (BitVec.ofNat 64 (parseRej12Chunk24 chunk).length)] := by
          simp only [rejExitEnv, List.map_append, List.map_cons, List.map_nil, RVal.denote, Nat.add_zero]
          rw [hMapInit, hchunkEq]
        rw [hExitEq]
        exact ProofLib.Core.V5.BufReaches.done _ _ _ _ ⟨stkBsFinal, rfl, hPres, rfl⟩)
    (fun nb nvs nrs m' hS => by
      rcases hS with ⟨stkBsFinal, rfl, hPres, hEq⟩; cases hEq
      simpa only [MlKemV5SymEngine.interpBufMem_singleton_init] using hCont stkBsFinal hPres)
    (fun _ _ _ hS => by rcases hS with ⟨_, _, _, hEq⟩; cases hEq)
  simp only [MlKemV5SymEngine.interpBufMem_singleton_init] at hMain
  rwa [hMapInit 0] at hMain

private def checkRejDagBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (baseBid P : Nat) : Bool :=
  let base := baseBid + 3
  let exitEnv := rejExitEnv P
  let topoBids := rejTopoOffsDecaps.map (base + ·)
  if !exitEnv.all RVal.isLive then false
  else
    match MlKemV5RejKeccak.buildRejRankTrie topoBids 0 .empty with
    | none => false
    | some rank =>
      MlKemV5RejKeccak.forceTrie rank fun rank' =>
        match rank'.get? base with
        | none => false
        | some _ =>
          let init : MlKemV5RejKeccak.RejNode := { bid := base, envIn := rejInitEnv P, stage := 0, pend := none, accIsZero := true }
          MlKemV5RejKeccak.checkRejTopoFast bt baseBid exitEnv rank' 0 (NatTrie.empty.set base (some init)) topoBids

private theorem checkRejDagBt_eq (baseBid P : Nat) :
    checkRejDagBt dec768BlocksTree baseBid P = checkRejDag baseBid P := by
  unfold checkRejDagBt checkRejDag checkRejLadderWith; dsimp only
  split
  · rfl
  · cases MlKemV5RejKeccak.buildRejRankTrie (rejTopoOffsDecaps.map (baseBid + 3 + ·)) 0 .empty with
    | none => rfl
    | some rank => simp only [forceTrie_eq]; rfl

private theorem cert_rej_dag_init : checkRejDag 127 37 = true := by
  rw [← checkRejDagBt_eq]; exact of_forceDec768 (P := fun bt => checkRejDagBt bt 127 37) (by decide +kernel)
private theorem cert_rej_dag_refill : checkRejDag 184 35 = true := by
  rw [← checkRejDagBt_eq]; exact of_forceDec768 (P := fun bt => checkRejDagBt bt 184 35) (by decide +kernel)

end RejDag

/-! ### Section 4c: Rejection Sampling Chunk & Column Loops (`b125..b129 -> b164`, `b182..b186 -> b221`) -/

section RejCtrl

open ProofLib.V4 (evalBinOp evalCmpPred)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
  (parseRej12Chunk24_length_le_16 parseRej12Candidates_take_chunks
   parseRej12Candidates_shake128FirstBlocks_succ shake128FirstBlocks_length shake128BlockAt_length)

private def RejCtrInv (n c : Nat) : Prop := min c 256 = min n 256 ∧ c ≤ 271
private theorem rejCtrInv_zero : RejCtrInv 0 0 := ⟨rfl, by omega⟩
private theorem rejCtrInv_step {n c k : Nat} (h : RejCtrInv n c) (hk : k ≤ 16) : RejCtrInv (n + k) (if c < 256 then c + k else c) := by
  by_cases hc : c < 256 <;> simp only [RejCtrInv, hc, ↓reduceIte] at h ⊢ <;> omega
private theorem rejCtrInv_of_clamped {n c : Nat} (h : RejCtrInv n c) : RejCtrInv n (min c 256) := by simp only [RejCtrInv] at h ⊢; omega

private theorem list_drop_take_24 {bs : List (BitVec 8)} {base k i : Nat} (hi : 24 * (i + 1) ≤ 24 * k) :
    ((bs.drop base).take (24 * k) |>.drop (24 * i)).take 24 = (bs.drop (base + 24 * i)).take 24 := by
  rw [List.drop_take, List.drop_drop, List.take_take, show min 24 (24 * k - 24 * i) = 24 by omega]

private theorem parseRej12Candidates_take_succ_chunk {bs : List (BitVec 8)} {k : Nat} (hk : 24 * (k + 1) ≤ bs.length) :
    (parseRej12Candidates (bs.take (24 * (k + 1)))).length =
      (parseRej12Candidates (bs.take (24 * k))).length + (parseRej12Chunk24 ((bs.drop (24 * k)).take 24)).length := by
  rw [parseRej12Candidates_take_chunks bs (k + 1) hk, parseRej12Candidates_take_chunks bs k (by omega),
      List.range_succ, List.map_append, List.flatten_append, List.length_append]; simp

private inductive CVal where
  | any | orig (i : Nat) | pass (i : Nat) | c64 (c : BitVec 64) | c32 (c : BitVec 32)
  | ctrBase | polyBase0 | col | colPlus1 | colMul544 | colShl3 | polyBase | ctrAddr
  | inPtr (delta : Nat) | cnt | acc | cntNext | rem | remSub1 | isFull | isRemZero | subCol3 | isCol3
  deriving DecidableEq, Repr

private def CVal.eval (origVals passVals : List Val) (ab0 : BitVec 64) (col inOff cnt acc rem : Nat) : CVal → Val
  | .any => .int .w64 0#64 | .orig i => origVals.getD i (.int .w64 0#64) | .pass i => passVals.getD i (.int .w64 0#64)
  | .c64 c => .int .w64 c | .c32 c => .int .w32 c
  | .ctrBase => .int .w64 (ab0 + 19296#64) | .polyBase0 => .int .w64 (ab0 + 5808#64)
  | .col => .int .w64 (BitVec.ofNat 64 col) | .colPlus1 => .int .w64 (BitVec.ofNat 64 (col + 1))
  | .colMul544 => .int .w64 (BitVec.ofNat 64 (544 * col)) | .colShl3 => .int .w64 (BitVec.ofNat 64 (8 * col))
  | .polyBase => .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 544 * col)) | .ctrAddr => .int .w64 (ab0 + BitVec.ofNat 64 (19296 + 8 * col))
  | .inPtr d => .int .w64 (ab0 + BitVec.ofNat 64 (inOff + d)) | .cnt => .int .w64 (BitVec.ofNat 64 cnt)
  | .acc => .int .w64 (BitVec.ofNat 64 acc) | .cntNext => .int .w64 (BitVec.ofNat 64 (cnt + acc))
  | .rem => .int .w64 (BitVec.ofNat 64 rem) | .remSub1 => .int .w64 (BitVec.ofNat 64 (rem - 1))
  | .isFull => .bool (decide (256 ≤ cnt)) | .isRemZero => .bool (decide (rem = 1))
  | .subCol3 => .int .w64 (BitVec.ofNat 64 (col + 1) - 3#64) | .isCol3 => .bool (decide (col + 1 = 3))

private def CValMatch (origVals passVals : List Val) (ab0 : BitVec 64) (col inOff cnt acc rem : Nat) : CVal → Val → Prop
  | .any, _ => True | cv, v => v = cv.eval origVals passVals ab0 col inOff cnt acc rem

private abbrev CEnvMatch (origVals passVals : List Val) (ab0 : BitVec 64) (col inOff cnt acc rem : Nat) : List CVal → List Val → Prop :=
  List.Forall₂ (CValMatch origVals passVals ab0 col inOff cnt acc rem)

private theorem cEnvMatch_getD {origVals passVals env : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat} {cenv : List CVal}
    (h : CEnvMatch origVals passVals ab0 col inOff cnt acc rem cenv env) (i : Nat) :
    CValMatch origVals passVals ab0 col inOff cnt acc rem (cenv.getD i .any) (envGet env i) := by
  induction h generalizing i with | nil => simp [envGet, CValMatch] | cons h0 _ ih => cases i with | zero => simpa [envGet] using h0 | succ i' => simpa [envGet] using ih i'

private theorem cEnvMatch_map_args {origVals passVals env : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat} {cenv : List CVal}
    (h : CEnvMatch origVals passVals ab0 col inOff cnt acc rem cenv env) (args : List VarId) :
    CEnvMatch origVals passVals ab0 col inOff cnt acc rem (args.map (cenv.getD · .any)) (envGetList env args) := by
  induction args with | nil => exact .nil | cons v vs ih => exact .cons (cEnvMatch_getD h v) ih

private theorem cEnvMatch_eq_map {origVals passVals vs : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat} {cs : List CVal}
    (h : CEnvMatch origVals passVals ab0 col inOff cnt acc rem cs vs) (hNo : ∀ c ∈ cs, c ≠ .any) :
    vs = cs.map (CVal.eval origVals passVals ab0 col inOff cnt acc rem) := by
  induction h with | nil => rfl | cons ha _ ih =>
    rename_i c v _ _ _; have hc := hNo c (by simp)
    have hv : v = c.eval origVals passVals ab0 col inOff cnt acc rem := by cases c with | any => exact absurd rfl hc | _ => exact ha
    simp only [List.map_cons, hv, ih (fun x hx => hNo x (by simp [hx]))]

private theorem cEnvMatch_of_eq_map {origVals passVals : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat} (cs : List CVal) :
    CEnvMatch origVals passVals ab0 col inOff cnt acc rem cs (cs.map (CVal.eval origVals passVals ab0 col inOff cnt acc rem)) := by
  induction cs with | nil => exact .nil | cons c _ ih => exact .cons (by cases c <;> simp [CValMatch]) ih

private def cEvalPure : CorePureOp → List CVal → CVal
  | .const .w64 c, [] => .c64 c | .const .w32 c, [] => .c32 c | .zext .w32 .w64, [.c32 c] => .c64 (c.zeroExtend 64)
  | .bin .mul .w64, [.col, .c64 c] | .bin .mul .w64, [.c64 c, .col] => if c == 544#64 then .colMul544 else .any
  | .bin .shl .w64, [.col, .c64 c] => if c == 3#64 then .colShl3 else .any
  | .bin .add .w64, [.polyBase0, .colMul544] => .polyBase | .bin .add .w64, [.ctrBase, .colShl3] => .ctrAddr
  | .bin .add .w64, [.col, .c64 c] => if c == 1#64 then .colPlus1 else .any
  | .bin .add .w64, [.acc, .cnt] | .bin .add .w64, [.cnt, .acc] => .cntNext
  | .bin .add .w64, [.inPtr d, .c64 c] => .inPtr (d + c.toNat)
  | .bin .or .w64, [.c64 c, .col] => if c == 0#64 then .col else .any
  | .bin .or .w64, [.c64 c, .inPtr d] => if c == 0#64 then .inPtr d else .any
  | .bin .sub .w64, [.rem, .c64 c] => if c == 1#64 then .remSub1 else .any
  | .bin .sub .w64, [.colPlus1, .c64 c] => if c == 3#64 then .subCol3 else .any
  | .cmp .uge .w64, [.cnt, .c64 c] => if c == 256#64 then .isFull else .any
  | .cmp .eq .w64, [.remSub1, .c64 c] => if c == 0#64 then .isRemZero else .any
  | .cmp .eq .w64, [.subCol3, .c64 c] => if c == 0#64 then .isCol3 else .any
  | _, _ => .any

private theorem cEvalPure_sound {ab : AllocaId → BitVec 64} {envCtx : Arm64EnvCtx} {tls : BitVec 64}
    {origVals passVals : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat}
    (hcol : col < 3) (hcnt : cnt ≤ 271) (_hacc : acc ≤ 16) (hrem : 1 ≤ rem ∧ rem ≤ 21)
    {op : CorePureOp} {cargs : List CVal} {vargs : List Val}
    (hArgs : CEnvMatch origVals passVals ab0 col inOff cnt acc rem cargs vargs) :
    CValMatch origVals passVals ab0 col inOff cnt acc rem (cEvalPure op cargs) (evalCorePureOp envCtx.symAddr ab tls op vargs) := by
  have hBvAdd : ∀ a b : Nat, BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := fun a b => by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hBin : ∀ (bop : BinOp) (a b : BitVec 64), evalCorePureOp envCtx.symAddr ab tls (.bin bop .w64) [.int .w64 a, .int .w64 b] = .int .w64 (evalBinOp bop .w64 a b) := fun _ _ _ => rfl
  unfold cEvalPure; split
  · cases hArgs; rfl
  · cases hArgs; rfl
  · rcases hArgs with _ | ⟨ha, _ | _⟩; simp only [CValMatch, CVal.eval] at ha ⊢; rw [ha]; rfl
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [evalBinOp, BitVec.toNat_mul, Nat.mul_comm]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [evalBinOp, BitVec.toNat_mul]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [evalBinOp, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h3 : 3 % 2 ^ 64 % 64 = 3 := rfl; have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; rw [h3, hpow]; omega
  · rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; simp only [evalBinOp, BitVec.add_assoc, hBvAdd]
  · rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; simp only [evalBinOp, BitVec.add_assoc, hBvAdd]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; exact congrArg (Val.int .w64) (hBvAdd col 1)
  · rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; exact congrArg (Val.int .w64) (by rw [evalBinOp, hBvAdd, Nat.add_comm])
  · rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; exact congrArg (Val.int .w64) (hBvAdd cnt acc)
  · rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; simp only [evalBinOp, BitVec.add_assoc]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; simp [evalBinOp]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]; simp [evalBinOp]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb, hBin]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [evalBinOp, BitVec.toNat_sub, BitVec.toNat_ofNat]; have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; rw [hpow]; omega
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb]; rfl
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb]
    change Val.bool (BitVec.ule 256#64 (BitVec.ofNat 64 cnt)) = Val.bool (decide (256 ≤ cnt))
    congr 1; simp [BitVec.ule, show cnt % 18446744073709551616 = cnt by omega]
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb]
    change Val.bool (BitVec.ofNat 64 (rem - 1) == 0#64) = Val.bool (decide (rem = 1))
    congr 1; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by have := congrArg BitVec.toNat h; simp at this; omega, fun h => by subst h; rfl⟩
  · split; swap; trivial; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
    rcases hArgs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩; simp only [CValMatch, CVal.eval] at ha hb ⊢; rw [ha, hb]
    change Val.bool (BitVec.ofNat 64 (col + 1) - 3#64 == 0#64) = Val.bool (decide (col + 1 = 3))
    rcases (by omega : col = 0 ∨ col = 1 ∨ col = 2) with rfl | rfl | rfl <;> decide
  · trivial

private def cStepOp (op : Op) (st : List CVal × Bool × Bool) : Option (List CVal × Bool × Bool) :=
  let (cenv, dl, ds) := st
  match op with
  | .pure cop args => some (cEvalPure cop (args.map (cenv.getD · .any)) :: cenv, dl, ds)
  | .load .w64 addrVar => match cenv.getD addrVar .any with | .ctrAddr => if !dl && !ds then some (.cnt :: cenv, true, false) else none | _ => none
  | .store .w64 addrVar valVar => match cenv.getD addrVar .any, cenv.getD valVar .any with | .ctrAddr, .cnt => if !dl && !ds then some (cenv, false, true) else none | _, _ => none
  | _ => none

private def cStepOps : List Op → List CVal × Bool × Bool → Option (List CVal × Bool × Bool)
  | [], st => some st | op :: ops, st => match cStepOp op st with | some st' => cStepOps ops st' | none => none

private theorem cStepOps_mono {ops : List Op} {c0 c1 : List CVal} {dl ds fl fs : Bool}
    (h : cStepOps ops (c0, dl, ds) = some (c1, fl, fs)) : (dl = true → fl = true) ∧ (ds = true → fs = true) := by
  induction ops generalizing c0 dl ds with
  | nil => simp only [cStepOps, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨id, id⟩
  | cons op rest ih =>
    simp only [cStepOps] at h; cases hop : cStepOp op (c0, dl, ds) with | none => rw [hop] at h; cases h | some st1 =>
    rw [hop] at h; rcases st1 with ⟨c', l', s'⟩
    have h1 : (dl = true → l' = true) ∧ (ds = true → s' = true) := by
      cases op with
      | pure _ _ => simp only [cStepOp, Option.some.injEq, Prod.mk.injEq] at hop; rcases hop with ⟨_, rfl, rfl⟩; exact ⟨id, id⟩
      | load mw _ | store mw _ _ =>
        cases mw <;> simp only [cStepOp] at hop <;> try cases hop
        split at hop
        · split at hop <;> [simp only [Option.some.injEq, Prod.mk.injEq] at hop; cases hop]
          rcases hop with ⟨_, rfl, rfl⟩; simp_all
        · cases hop
      | _ => simp [cStepOp] at hop
    have h2 := ih h; exact ⟨fun a => h2.1 (h1.1 a), fun a => h2.2 (h1.2 a)⟩

private theorem wpOps_cStepOps {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {origVals passVals : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem : Nat}
    (hcol : col < 3) (hcnt : cnt ≤ 271) (hacc : acc ≤ 16) (hrem : 1 ≤ rem ∧ rem ≤ 21)
    {stkBs : List (BitVec 8)} (hstkLen : stkBs.length = 25792)
    {ops : List Op} {cenv cenv' : List CVal} {env : List Val} {Q : List Val → SepProp} {F : SepProp} {dl ds fl fs : Bool}
    (hNoBoth : ¬ (fl = true ∧ fs = true))
    (hCtrVal : dl = false → fl = true → readW64 stkBs (19296 + 8 * col) = BitVec.ofNat 64 cnt)
    (hStep : cStepOps ops (cenv, dl, ds) = some (cenv', fl, fs))
    (hMatch : CEnvMatch origVals passVals ab0 col inOff cnt acc rem cenv env)
    (hQ : ∀ env', CEnvMatch origVals passVals ab0 col inOff cnt acc rem cenv' env' →
      (ptsTo ab0 .full (if !ds && fs then writeSlice stkBs (19296 + 8 * col) (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cnt))) else stkBs) ∗ F) ⊢ Q env') :
    (ptsTo ab0 .full stkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env Q := by
  have hFocusCtr : ∀ (bs : List (BitVec 8)), bs.length = 25792 → ∃ R : SepProp,
      (ptsTo ab0 .full bs ∗ F) = (ptsTo (ab0 + BitVec.ofNat 64 (19296 + 8 * col)) .full ((bs.drop (19296 + 8 * col)).take 8) ∗ R) ∧
      ∀ patch : List (BitVec 8), patch.length = 8 → (R ∗ ptsTo (ab0 + BitVec.ofNat 64 (19296 + 8 * col)) .full patch) = (ptsTo ab0 .full (writeSlice bs (19296 + 8 * col) patch) ∗ F) := fun bs hbs =>
    ⟨ptsTo ab0 .full (bs.take (19296 + 8 * col)) ∗ ptsTo (ab0 + BitVec.ofNat 64 (19296 + 8 * col + 8)) .full (bs.drop (19296 + 8 * col + 8)) ∗ F,
     by rw [ptsTo_split3 (base := ab0) (dq := .full) (bs := bs) (off := 19296 + 8 * col) (len := 8) (by omega) (by omega)]; sep_perm,
     fun patch hp => by have hre := ptsTo_reassemble3 (base := ab0) (dq := .full) (bs := bs) (patch := patch) (off := 19296 + 8 * col) (by omega) (by omega); rw [hp] at hre; rw [← hre]; sep_perm⟩
  induction ops generalizing cenv env dl ds stkBs with
  | nil => simp only [cStepOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl, rfl⟩; cases ds <;> exact hQ env hMatch
  | cons op rest ih =>
    simp only [cStepOps] at hStep; cases hop : cStepOp op (cenv, dl, ds) with | none => rw [hop] at hStep; cases hStep | some st1 =>
    rw [hop] at hStep; rcases st1 with ⟨c1, l1, s1⟩
    cases op with
    | pure cop args =>
      simp only [cStepOp, Option.some.injEq, Prod.mk.injEq] at hop; rcases hop with ⟨rfl, rfl, rfl⟩
      exact wpOps_cons_pure_erased (ih hstkLen hCtrVal hStep (.cons (cEvalPure_sound hcol hcnt hacc hrem (cEnvMatch_map_args hMatch args)) hMatch) hQ)
    | load mw addrVar =>
      cases mw <;> simp only [cStepOp] at hop <;> try cases hop
      cases hA : cenv.getD addrVar .any <;> rw [hA] at hop <;> try cases hop
      cases hFlag : (!dl && !ds) <;> rw [hFlag] at hop; cases hop
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hop; rcases hop with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hFlag; rcases hFlag with ⟨rfl, rfl⟩
      have hfl := (cStepOps_mono hStep).1 rfl; have hAddrM := cEnvMatch_getD hMatch addrVar; rw [hA] at hAddrM; simp only [CValMatch, CVal.eval] at hAddrM
      obtain ⟨R, hPre, _⟩ := hFocusCtr stkBs hstkLen; rw [hPre]
      apply wpOps_cons_load_erased (addr := ab0 + BitVec.ofNat 64 (19296 + 8 * col)) (hAddr := by rw [hAddrM]) (hLen := by simp [hstkLen]; omega)
      rw [AtomSep.sepConj_comm, ← hPre, decodeLE_w64_slice, hCtrVal rfl hfl]
      exact ih hstkLen (fun h => by cases h) hStep (.cons rfl hMatch) hQ
    | store mw addrVar valVar =>
      cases mw <;> simp only [cStepOp] at hop <;> try cases hop
      cases hA : cenv.getD addrVar .any <;> rw [hA] at hop <;> try cases hop
      cases hV : cenv.getD valVar .any <;> rw [hV] at hop <;> try cases hop
      cases hFlag : (!dl && !ds) <;> rw [hFlag] at hop; cases hop
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hop; rcases hop with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hFlag; rcases hFlag with ⟨rfl, rfl⟩
      have hfs := (cStepOps_mono hStep).2 rfl; have hfl : fl = false := by cases fl <;> [rfl; exact absurd ⟨rfl, hfs⟩ hNoBoth]
      have hAddrM := cEnvMatch_getD hMatch addrVar; have hValM := cEnvMatch_getD hMatch valVar
      rw [hA] at hAddrM; rw [hV] at hValM; simp only [CValMatch, CVal.eval] at hAddrM hValM
      let patch := Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cnt))
      obtain ⟨R, hPre, hPost⟩ := hFocusCtr stkBs hstkLen; rw [hPre]
      apply wpOps_cons_store_full_erased (addr := ab0 + BitVec.ofNat 64 (19296 + 8 * col)) (hAddr := by rw [hAddrM]) (hLen := by simp [hstkLen]; omega)
      rw [hValM, hPost patch (by simp [patch, Val.encodeLE])]
      exact ih (by rw [writeSlice_length (by simp [patch, Val.encodeLE]; omega), hstkLen]) (fun _ hf => by simp [hfl] at hf) hStep hMatch (by simpa [hfs, patch] using hQ)
    | _ => simp [cStepOp] at hop

private def colInitEnv (N colIdx inPtrIdx strideIdx ctrIdx polyIdx : Nat) : List CVal :=
  (List.range N).map fun i => if i == colIdx then .col else if i == inPtrIdx then .inPtr 0 else if i == strideIdx then .c64 544#64 else if i == ctrIdx then .ctrBase else if i == polyIdx then .polyBase0 else .orig i

private def colExitEnv (N colIdx inPtrIdx strideIdx ctrIdx polyIdx : Nat) : List CVal :=
  ((colInitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx).eraseIdx (if colIdx < inPtrIdx then inPtrIdx else colIdx)).eraseIdx (if colIdx < inPtrIdx then colIdx else inPtrIdx)

private def colNextEnv (N colIdx inPtrIdx strideIdx ctrIdx polyIdx stride : Nat) : List CVal :=
  ((colInitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx).set colIdx .colPlus1).set inPtrIdx (.inPtr stride)

private def cValIndepOfCnt : CVal → Bool | .cnt | .acc | .cntNext | .rem | .remSub1 | .isFull | .isRemZero | .pass _ => false | _ => true

private theorem cEnvMatch_indepOfCnt {origVals pass1 pass2 : List Val} {ab0 : BitVec 64} {col inOff c1 c2 a1 a2 r1 r2 : Nat} {cenv : List CVal} {vs : List Val}
    (hind : cenv.all cValIndepOfCnt = true) (hm : CEnvMatch origVals pass1 ab0 col inOff c1 a1 r1 cenv vs) :
    CEnvMatch origVals pass2 ab0 col inOff c2 a2 r2 cenv vs := by
  induction hm with
  | nil => exact .nil
  | cons h0 _ ih => simp only [List.all_cons, Bool.and_eq_true] at hind; refine .cons ?_ (ih hind.2)
                    cases ‹CVal› <;> simp only [cValIndepOfCnt, CValMatch, CVal.eval] at hind h0 ⊢ <;> first | exact h0 | cases hind.1

private def cPass (P : Nat) : List CVal := (List.range P).map CVal.pass

private def checkRejCtrl (baseBid P N colIdx inPtrIdx strideIdx ctrIdx polyIdx nChunks stride exitBid : Nat) : Bool :=
  match mlkemV5Decaps768_l1.blocks.drop (baseBid - 2) with
  | bColDone :: bColHdr :: bDagJoin :: bChunkDone :: bChunkHdr :: _ =>
    let initE := colInitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx
    let tail4 : List CVal := [.cnt, .polyBase, .inPtr 0, .rem]
    match cStepOps bColHdr.ops (initE.reverse, false, false), bColHdr.term with
    | some (eH, true, false), .br tgtH targsH =>
      let passSpec := (targsH.take P).map (eH.getD · .any)
      if tgtH == baseBid + 2 && targsH.length == P + 4 &&
          ((targsH.drop P).map (eH.getD · .any) == [.cnt, .polyBase, .inPtr 0, .c64 (BitVec.ofNat 64 nChunks)]) &&
          passSpec.all cValIndepOfCnt then
        match cStepOps bColDone.ops ((passSpec ++ ([.cnt] : List CVal)).reverse, false, false), bColDone.term,
              cStepOps bChunkHdr.ops ((cPass P ++ tail4).reverse, false, false), bChunkHdr.term,
              cStepOps bDagJoin.ops ((cPass P ++ tail4 ++ ([.acc] : List CVal)).reverse, false, false), bDagJoin.term,
              cStepOps bChunkDone.ops ((cPass P ++ tail4).reverse, false, false), bChunkDone.term with
        | some (eD, false, true), .condBr cD tExit aExit tLoop aLoop,
          some (eCH, false, false), .condBr cCH tSkip aSkip tDag aDag,
          some (eDJ, false, false), .br tJ aJ,
          some (eCD, false, false), .condBr cCD tDone aDone tNext aNext =>
          (eD.getD cD .any == .isCol3) && (tExit == exitBid) && (tLoop == baseBid - 1) &&
          (aExit.map (eD.getD · .any) == colExitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx) &&
          (aLoop.map (eD.getD · .any) == colNextEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx stride) &&
          (eCH.getD cCH .any == .isFull) && (tSkip == baseBid + 1) && (tDag == baseBid + 3) &&
          (aSkip.map (eCH.getD · .any) == cPass P ++ tail4) && (aDag.map (eCH.getD · .any) == cPass P ++ tail4) &&
          (tJ == baseBid + 1) && (aJ.map (eDJ.getD · .any) == cPass P ++ [.cntNext, .polyBase, .inPtr 0, .rem]) &&
          (eCD.getD cCD .any == .isRemZero) && (tDone == baseBid - 2) && (tNext == baseBid + 2) &&
          (aDone.map (eCD.getD · .any) == cPass P ++ [.cnt]) && (aNext.map (eCD.getD · .any) == cPass P ++ [.cnt, .polyBase, .inPtr 24, .remSub1])
        | _, _, _, _, _, _, _, _ => false
      else false
    | _, _ => false
  | _ => false

private theorem writeSlice_w64_readW64_eq {s : List (BitVec 8)} {off : Nat} {w : BitVec 64} (hs : off + 8 ≤ s.length) :
    readW64 (writeSlice s off (Val.encodeLE .w64 (.int .w64 w))) off = w := readW64_writeSlice_eq s off w hs

private theorem writeSlice_w64_readW64_disj {s : List (BitVec 8)} {off q : Nat} {w : BitVec 64} (hs : off + 8 ≤ s.length) (hd : q + 8 ≤ off ∨ off + 8 ≤ q) :
    readW64 (writeSlice s off (Val.encodeLE .w64 (.int .w64 w))) q = readW64 s q := by
  have hL := encodeLE_w64_length w; exact readW64_writeSlice_disjoint s _ off q (by omega) (by omega)

private theorem writeSlice_w64_slice_disj_right {s : List (BitVec 8)} {off q n : Nat} {w : BitVec 64} (hs : off + 8 ≤ s.length) (hd : off + 8 ≤ q) :
    ((writeSlice s off (Val.encodeLE .w64 (.int .w64 w))).drop q).take n = (s.drop q).take n := by
  have hL := encodeLE_w64_length w; exact writeSlice_slice_disjoint (by omega) (Or.inl (by omega))

private theorem list_map_cPass_eval {origV passV : List Val} {ab0 : BitVec 64} {col inOff cnt acc rem P : Nat} (hPLen : passV.length = P) :
    (cPass P).map (CVal.eval origV passV ab0 col inOff cnt acc rem) = passV := by
  apply List.ext_getElem (by simp [cPass, hPLen]); intro i _ h2; simp [cPass, CVal.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem cPass_noAny (P : Nat) : ∀ c ∈ cPass P, c ≠ .any := fun c hc => by
  simp only [cPass, List.mem_map, List.mem_range] at hc; rcases hc with ⟨_, _, rfl⟩; intro h; cases h

private theorem colInitEnv_noAny (N colIdx inPtrIdx strideIdx ctrIdx polyIdx : Nat) : ∀ c ∈ colInitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx, c ≠ .any := fun c hc => by
  simp only [colInitEnv, List.mem_map, List.mem_range] at hc; rcases hc with ⟨_, _, rfl⟩; split_ifs <;> intro h <;> cases h

private theorem list_eraseIdx_set_eq {α : Type _} (l : List α) (j k : Nat) (v : α) (hjk : j ≤ k) :
    ((l.set j v).eraseIdx k) = if j = k then l.eraseIdx k else (l.eraseIdx k).set j v := by
  induction l generalizing j k with | nil => split_ifs <;> simp | cons x xs ih =>
    cases k with
    | zero => cases j with | zero => simp | succ _ => omega
    | succ k' => cases j with | zero => simp | succ j' => simp only [List.set_cons_succ, List.eraseIdx_cons_succ, ih j' k' (by omega)]; split_ifs <;> simp_all

private theorem rej_cols_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp} {ab0 : BitVec 64} {F : SepProp}
    (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump) (hstkNw : ab0.toNat + 25792 ≤ 2 ^ 64)
    (baseBid P N colIdx inPtrIdx strideIdx ctrIdx polyIdx nChunks stride exitBid inBase : Nat)
    (hBaseGe2 : 2 ≤ baseBid) (hStride : stride = 24 * nChunks) (hNChunks : 1 ≤ nChunks ∧ nChunks ≤ 21) (hInBase : 20832 ≤ inBase ∧ inBase + 3 * stride ≤ 25792)
    (hIdx : colIdx < N ∧ inPtrIdx < N ∧ colIdx ≠ inPtrIdx ∧ strideIdx < N ∧ ctrIdx < N ∧ polyIdx < N ∧
      strideIdx ≠ colIdx ∧ strideIdx ≠ inPtrIdx ∧ ctrIdx ≠ colIdx ∧ ctrIdx ≠ inPtrIdx ∧ polyIdx ≠ colIdx ∧ polyIdx ≠ inPtrIdx)
    (hDagCert : checkRejDag baseBid P = true)
    (hCtrlCert : checkRejCtrl baseBid P N colIdx inPtrIdx strideIdx ctrIdx polyIdx nChunks stride exitBid = true)
    {origArgs : List Val} (hOrigLen : origArgs.length = N)
    (hOrigCol : origArgs.getD colIdx (.int .w64 0#64) = .int .w64 0#64)
    (hOrigIn : origArgs.getD inPtrIdx (.int .w64 0#64) = .int .w64 (ab0 + BitVec.ofNat 64 (inBase + 11)))
    (hOrigStride : origArgs.getD strideIdx (.int .w64 0#64) = .int .w64 544#64)
    (hOrigCtr : origArgs.getD ctrIdx (.int .w64 0#64) = .int .w64 (ab0 + 19296#64))
    (hOrigPoly : origArgs.getD polyIdx (.int .w64 0#64) = .int .w64 (ab0 + 5808#64))
    {stkBs0 : List (BitVec 8)} (hstkLen0 : stkBs0.length = 25792) {n0 n1 n2 c0 c1 c2 : Nat}
    (hInv0 : RejCtrInv n0 c0) (hInv1 : RejCtrInv n1 c1) (hInv2 : RejCtrInv n2 c2)
    (hR0 : readW64 stkBs0 19296 = BitVec.ofNat 64 c0) (hR1 : readW64 stkBs0 19304 = BitVec.ofNat 64 c1) (hR2 : readW64 stkBs0 19312 = BitVec.ofNat 64 c2)
    {buf0 buf1 buf2 : List (BitVec 8)}
    (hBuf0 : (stkBs0.drop inBase).take stride = buf0) (hBuf1 : (stkBs0.drop (inBase + stride)).take stride = buf1) (hBuf2 : (stkBs0.drop (inBase + 2 * stride)).take stride = buf2)
    (hCont : ∀ stkBsF c0' c1' c2', stkBsF.length = 25792 → (∀ off, off + 8 ≤ 5808 → readW64 stkBsF off = readW64 stkBs0 off) →
      readW64 stkBsF 19296 = BitVec.ofNat 64 c0' → readW64 stkBsF 19304 = BitVec.ofNat 64 c1' → readW64 stkBsF 19312 = BitVec.ofNat 64 c2' →
      RejCtrInv (n0 + (parseRej12Candidates buf0).length) c0' → RejCtrInv (n1 + (parseRej12Candidates buf1).length) c1' →
      RejCtrInv (n2 + (parseRej12Candidates buf2).length) c2' →
      (ptsTo ab0 .full stkBsF ∗ F) ⊢ jump exitBid ((origArgs.eraseIdx (max colIdx inPtrIdx)).eraseIdx (min colIdx inPtrIdx))) :
    (ptsTo ab0 .full stkBs0 ∗ F) ⊢ jump (baseBid - 1) origArgs := by
  unfold checkRejCtrl at hCtrlCert
  cases hDrop : mlkemV5Decaps768_l1.blocks.drop (baseBid - 2) with | nil => rw [hDrop] at hCtrlCert; cases hCtrlCert | cons bColDone r1 =>
  cases r1 with | nil => rw [hDrop] at hCtrlCert; cases hCtrlCert | cons bColHdr r2 =>
  cases r2 with | nil => rw [hDrop] at hCtrlCert; cases hCtrlCert | cons bDagJoin r3 =>
  cases r3 with | nil => rw [hDrop] at hCtrlCert; cases hCtrlCert | cons bChunkDone r4 =>
  cases r4 with | nil => rw [hDrop] at hCtrlCert; cases hCtrlCert | cons bChunkHdr r5 =>
  rw [hDrop] at hCtrlCert; dsimp only at hCtrlCert
  have hBlkAt : ∀ d, mlkemV5Decaps768_l1.blocks[baseBid - 2 + d]? = (bColDone :: bColHdr :: bDagJoin :: bChunkDone :: bChunkHdr :: r5)[d]? := fun _ => by rw [← hDrop, List.getElem?_drop]
  have hBColDone : mlkemV5Decaps768_l1.blocks[baseBid - 2]? = some bColDone := by simpa using hBlkAt 0
  have hBColHdr : mlkemV5Decaps768_l1.blocks[baseBid - 1]? = some bColHdr := by have h := hBlkAt 1; rw [show baseBid - 2 + 1 = baseBid - 1 by omega] at h; simpa using h
  have hBDagJoin : mlkemV5Decaps768_l1.blocks[baseBid]? = some bDagJoin := by have h := hBlkAt 2; rw [show baseBid - 2 + 2 = baseBid by omega] at h; simpa using h
  have hBChunkDone : mlkemV5Decaps768_l1.blocks[baseBid + 1]? = some bChunkDone := by have h := hBlkAt 3; rw [show baseBid - 2 + 3 = baseBid + 1 by omega] at h; simpa using h
  have hBChunkHdr : mlkemV5Decaps768_l1.blocks[baseBid + 2]? = some bChunkHdr := by have h := hBlkAt 4; rw [show baseBid - 2 + 4 = baseBid + 2 by omega] at h; simpa using h
  split at hCtrlCert <;> try cases hCtrlCert
  rename_i eH _ targsH hSHdr hTHdr
  split at hCtrlCert <;> try cases hCtrlCert
  rename_i hHdrCond
  simp only [Bool.and_eq_true, beq_iff_eq] at hHdrCond; rcases hHdrCond with ⟨⟨⟨rfl, hLenH⟩, hTailH⟩, hIndep⟩
  let passSpec := (targsH.take P).map (eH.getD · .any)
  split at hCtrlCert <;> try cases hCtrlCert
  rename_i eD cD tExit aExit tLoop aLoop eCH cCH tSkip aSkip tDag aDag eDJ tJ aJ eCD cCD tDone aDone tNext aNext hSDone hTDoneB hSChunkHdr hTChunkHdr hSDagJoin hTDagJoin hSChunkDone hTChunkDone
  simp only [Bool.and_eq_true, beq_iff_eq] at hCtrlCert
  rcases hCtrlCert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCondD, hTExit⟩, rfl⟩, hAExit⟩, hALoop⟩, hCondCH⟩, rfl⟩, rfl⟩, hASkip⟩, hADag⟩, rfl⟩, hAJ⟩, hCondCD⟩, rfl⟩, rfl⟩, hADone⟩, hANext⟩
  subst tExit
  have hEnter : ∀ {bid : BlockId} {blk : V4Block} {args : List Val} {P0 : SepProp}, mlkemV5Decaps768_l1.blocks[bid]? = some blk →
      (P0 ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse (fun env' => wpTerm arm64V4Arch .erased envCtx bid jump post tailPost blk.term env')) → P0 ⊢ jump bid args :=
    fun hB hOps => Entails.trans (MlKemV5RejKeccak.wpBlockStep_enter_arm64 hB hOps) (hClosed _ _)
  have hEvalInit : ∀ (col inOff cnt : Nat), (colInitEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx).map (CVal.eval origArgs [] ab0 col inOff cnt 0 nChunks) =
      (origArgs.set colIdx (.int .w64 (BitVec.ofNat 64 col))).set inPtrIdx (.int .w64 (ab0 + BitVec.ofNat 64 inOff)) := fun col inOff cnt => by
    apply List.ext_getElem (by simp [colInitEnv, hOrigLen]); intro i _ h2; have hiL : i < origArgs.length := by simpa using h2
    simp only [List.getElem_map, colInitEnv, List.getElem_range]
    by_cases hiIn : i = inPtrIdx; · subst hiIn; rw [List.getElem_set_self]; simp [beq_false_of_ne hIdx.2.2.1.symm, CVal.eval]
    rw [List.getElem_set_ne (Ne.symm hiIn)]
    by_cases hiCol : i = colIdx; · subst hiCol; rw [List.getElem_set_self]; simp [CVal.eval]
    rw [List.getElem_set_ne (Ne.symm hiCol)]; simp only [beq_false_of_ne hiCol, beq_false_of_ne hiIn, Bool.false_eq_true, ↓reduceIte]
    by_cases hiS : i = strideIdx; · subst hiS; simpa [CVal.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL] using hOrigStride.symm
    simp only [beq_false_of_ne hiS, Bool.false_eq_true, ↓reduceIte]
    by_cases hiC : i = ctrIdx; · subst hiC; simpa [CVal.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL] using hOrigCtr.symm
    simp only [beq_false_of_ne hiC, Bool.false_eq_true, ↓reduceIte]
    by_cases hiP : i = polyIdx; · subst hiP; simpa [CVal.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL] using hOrigPoly.symm
    simp [beq_false_of_ne hiP, CVal.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
  have hChunkLoop : ∀ (col : Nat) (hcol : col < 3) (buf : List (BitVec 8)) (hbufLen : buf.length = stride)
      (passV : List Val) (hPLen : passV.length = P) (nInit rem : Nat) (hremLe : 1 ≤ rem ∧ rem ≤ nChunks)
      (cnt : Nat) (stkBs : List (BitVec 8)) (hStkLen : stkBs.length = 25792) (hBufInStk : (stkBs.drop (inBase + col * stride)).take stride = buf)
      (hInv : RejCtrInv (nInit + (parseRej12Candidates (buf.take (24 * (nChunks - rem)))).length) cnt)
      (hContC : ∀ cntF stkBsF, StkPreservesOutside5808_7440 stkBs stkBsF → RejCtrInv (nInit + (parseRej12Candidates buf).length) cntF →
        (ptsTo ab0 .full stkBsF ∗ F) ⊢ jump (baseBid - 2) (passV ++ [.int .w64 (BitVec.ofNat 64 cntF)])),
      (ptsTo ab0 .full stkBs ∗ F) ⊢ jump (baseBid + 2) (passV ++ [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 544 * col)),
        .int .w64 (ab0 + BitVec.ofNat 64 (inBase + col * stride + 24 * (nChunks - rem) + 11)), .int .w64 (BitVec.ofNat 64 rem)]) := by
    intro col hcol buf hbufLen passV hPLen nInit rem; induction rem with | zero => intro h; omega | succ rem' ihRem =>
    intro hremLe cnt stkBs hStkLen hBufInStk hInv hContC
    let done := nChunks - (rem' + 1); let chunkOff := inBase + col * stride + 24 * done; let inOff := chunkOff + 11
    let mkArgs4 (c : Nat) := passV ++ [.int .w64 (BitVec.ofNat 64 c), .int .w64 (ab0 + BitVec.ofNat 64 (5808 + 544 * col)), .int .w64 (ab0 + BitVec.ofNat 64 inOff), .int .w64 (BitVec.ofNat 64 (rem' + 1))]
    have hMkM4 : ∀ c, CEnvMatch origArgs passV ab0 col inOff c 0 (rem' + 1) (cPass P ++ [.cnt, .polyBase, .inPtr 0, .rem]) (mkArgs4 c) := fun c => by
      have h := cEnvMatch_of_eq_map (origVals := origArgs) (passVals := passV) (ab0 := ab0) (col := col) (inOff := inOff) (cnt := c) (acc := 0) (rem := rem' + 1) (cPass P ++ [.cnt, .polyBase, .inPtr 0, .rem])
      rw [List.map_append, list_map_cPass_eval hPLen] at h; simpa only [mkArgs4, List.map_cons, List.map_nil, CVal.eval, Nat.add_zero] using h
    have hFromDone : ∀ cnt' stkBs', StkPreservesOutside5808_7440 stkBs stkBs' → RejCtrInv (nInit + (parseRej12Candidates (buf.take (24 * (done + 1)))).length) cnt' →
        (ptsTo ab0 .full stkBs' ∗ F) ⊢ jump (baseBid + 1) (mkArgs4 cnt') := fun cnt' stkBs' hPres hInv' => by
      refine hEnter hBChunkDone (wpOps_cStepOps hcol hInv'.2 (by omega) (by omega) hPres.2.1 (by simp) (by simp) hSChunkDone (List.forall₂_reverse_iff.mpr (hMkM4 cnt')) fun envCD hMCD => ?_)
      simp only [Bool.and_false]; rw [hTChunkDone]; have hCond := cEnvMatch_getD hMCD cCD; rw [hCondCD] at hCond; simp only [CValMatch, CVal.eval] at hCond
      cases rem' with
      | zero =>
        apply wpTerm_condBr_true_erased (hCond := by rw [hCond]; rfl)
        have hM := cEnvMatch_map_args hMCD aDone; rw [hADone] at hM
        rw [cEnvMatch_eq_map hM (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl; exact cPass_noAny P _ h; intro h; cases h), List.map_append, list_map_cPass_eval hPLen]
        rw [List.take_of_length_le (by rw [hbufLen, hStride]; omega)] at hInv'; exact hContC cnt' stkBs' hPres hInv'
      | succ rem'' =>
        apply wpTerm_condBr_false_erased (hCond := by rw [hCond]; simp)
        have hM := cEnvMatch_map_args hMCD aNext; rw [hANext] at hM
        rw [cEnvMatch_eq_map hM (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl | rfl | rfl | rfl; exact cPass_noAny P _ h; all_goals (intro h; cases h)), List.map_append, list_map_cPass_eval hPLen]
        simp only [List.map_cons, List.map_nil, CVal.eval, show inOff + 24 = inBase + col * stride + 24 * (nChunks - (rem'' + 1)) + 11 by simp only [inOff, chunkOff, done]; omega, show rem'' + 1 + 1 - 1 = rem'' + 1 by omega]
        rw [show done + 1 = nChunks - (rem'' + 1) by simp only [done]; omega] at hInv'
        exact ihRem (by omega) cnt' stkBs' hPres.2.1 (by rw [stkPres_slice hPres (inBase + col * stride) stride (by omega), hBufInStk]) hInv' (fun cntF stkBsF hPres2 hInvF => hContC cntF stkBsF (stkPres_trans hPres hPres2) hInvF)
    refine hEnter hBChunkHdr (wpOps_cStepOps hcol hInv.2 (by omega) (by omega) hStkLen (by simp) (by simp) hSChunkHdr (List.forall₂_reverse_iff.mpr (hMkM4 cnt)) fun envCH hMCH => ?_)
    simp only [Bool.and_false]; rw [hTChunkHdr]; have hCond := cEnvMatch_getD hMCH cCH; rw [hCondCH] at hCond; simp only [CValMatch, CVal.eval] at hCond
    have hReconsCH : ∀ aL, aL.map (eCH.getD · .any) = cPass P ++ [.cnt, .polyBase, .inPtr 0, .rem] → envGetList envCH aL = mkArgs4 cnt := fun aL hL => by
      have hM := cEnvMatch_map_args hMCH aL; rw [hL] at hM
      simpa [mkArgs4, List.map_append, list_map_cPass_eval hPLen, CVal.eval] using cEnvMatch_eq_map hM (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl | rfl | rfl | rfl; exact cPass_noAny P _ h; all_goals (intro h; cases h))
    by_cases hFull : 256 ≤ cnt
    · apply wpTerm_condBr_true_erased (hCond := by rw [hCond]; simp [hFull]); rw [hReconsCH aSkip hASkip]
      refine hFromDone cnt stkBs (stkPres_refl hStkLen) ?_
      rw [parseRej12Candidates_take_succ_chunk (by rw [hbufLen, hStride]; omega), ← Nat.add_assoc]
      simpa [show ¬ (cnt < 256) by omega] using rejCtrInv_step hInv (parseRej12Chunk24_length_le_16 ((buf.drop (24 * done)).take 24))
    · apply wpTerm_condBr_false_erased (hCond := by rw [hCond]; simp [hFull]); rw [hReconsCH aDag hADag]
      let chunk := (buf.drop (24 * done)).take 24
      have hChunkInStk : (stkBs.drop chunkOff).take 24 = chunk := by have h1 := list_drop_take_24 (bs := stkBs) (base := inBase + col * stride) (k := nChunks) (i := done) (by omega); rw [← hStride, hBufInStk] at h1; simpa [chunkOff, chunk] using h1.symm
      refine rej_chunk_dag_ok (baseBid := baseBid) (P := P) (col := col) (cnt := cnt) (chunkOff := chunkOff) hClosed hDagCert hstkNw hcol (by omega)
        (by dsimp only [chunkOff, done]; rw [hStride] at *; rcases (by omega : col = 0 ∨ col = 1 ∨ col = 2) with rfl | rfl | rfl <;> omega)
        hChunkInStk hStkLen (by simp [mkArgs4, hPLen])
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hPLen, Nat.sub_self]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hPLen, show P + 1 - P = 1 by omega]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hPLen, show P + 2 - P = 2 by omega]; rfl) (fun stkBs' hPres' => ?_)
      let accVal := (parseRej12Chunk24 chunk).length; have hAccLe : accVal ≤ 16 := parseRej12Chunk24_length_le_16 chunk
      have hMDJ0 : CEnvMatch origArgs passV ab0 col inOff cnt accVal (rem' + 1) (cPass P ++ [.cnt, .polyBase, .inPtr 0, .rem] ++ [.acc]) (mkArgs4 cnt ++ [.int .w64 (BitVec.ofNat 64 accVal)]) := by
        have h := cEnvMatch_of_eq_map (origVals := origArgs) (passVals := passV) (ab0 := ab0) (col := col) (inOff := inOff) (cnt := cnt) (acc := accVal) (rem := rem' + 1) (cPass P ++ [.cnt, .polyBase, .inPtr 0, .rem] ++ [.acc])
        rw [List.map_append, List.map_append, list_map_cPass_eval hPLen] at h; simpa only [mkArgs4, List.map_cons, List.map_nil, CVal.eval, Nat.add_zero] using h
      refine hEnter hBDagJoin (wpOps_cStepOps hcol hInv.2 hAccLe (by omega) hPres'.2.1 (by simp) (by simp) hSDagJoin (List.forall₂_reverse_iff.mpr hMDJ0) fun envDJ hMDJ => ?_)
      simp only [Bool.and_false]; rw [hTDagJoin]; apply wpTerm_br_erased
      have hMJ := cEnvMatch_map_args hMDJ aJ; rw [hAJ] at hMJ
      rw [cEnvMatch_eq_map hMJ (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with h | rfl | rfl | rfl | rfl; exact cPass_noAny P _ h; all_goals (intro h; cases h)), List.map_append, list_map_cPass_eval hPLen]
      have hInvStep : RejCtrInv (nInit + (parseRej12Candidates (buf.take (24 * (done + 1)))).length) (cnt + accVal) := by
        rw [parseRej12Candidates_take_succ_chunk (by rw [hbufLen, hStride]; omega), ← Nat.add_assoc]; simpa [show cnt < 256 by omega] using rejCtrInv_step hInv hAccLe
      simpa [mkArgs4, CVal.eval] using hFromDone (cnt + accVal) stkBs' hPres' hInvStep
  have hOneCol : ∀ (col : Nat) (hcol : col < 3) (buf : List (BitVec 8)) (hbufLen : buf.length = stride) (nInit cInit : Nat) (hInvInit : RejCtrInv nInit cInit)
      (stkBs : List (BitVec 8)) (hStkLen : stkBs.length = 25792) (hCtrRd : readW64 stkBs (19296 + 8 * col) = BitVec.ofNat 64 cInit) (hBufInStk : (stkBs.drop (inBase + col * stride)).take stride = buf)
      (hContCol : ∀ cF stkBsF, stkBsF.length = 25792 → (∀ off, off + 8 ≤ 5808 → readW64 stkBsF off = readW64 stkBs off) →
        readW64 stkBsF (19296 + 8 * col) = BitVec.ofNat 64 cF → (∀ j < 3, j ≠ col → readW64 stkBsF (19296 + 8 * j) = readW64 stkBs (19296 + 8 * j)) →
        (∀ q n, 20832 ≤ q → (stkBsF.drop q).take n = (stkBs.drop q).take n) → RejCtrInv (nInit + (parseRej12Candidates buf).length) cF →
        (ptsTo ab0 .full stkBsF ∗ F) ⊢ if col + 1 = 3 then jump exitBid ((origArgs.eraseIdx (max colIdx inPtrIdx)).eraseIdx (min colIdx inPtrIdx))
          else jump (baseBid - 1) ((origArgs.set colIdx (.int .w64 (BitVec.ofNat 64 (col + 1)))).set inPtrIdx (.int .w64 (ab0 + BitVec.ofNat 64 (inBase + (col + 1) * stride + 11))))),
      (ptsTo ab0 .full stkBs ∗ F) ⊢ jump (baseBid - 1) ((origArgs.set colIdx (.int .w64 (BitVec.ofNat 64 col))).set inPtrIdx (.int .w64 (ab0 + BitVec.ofNat 64 (inBase + col * stride + 11)))) := by
    intro col hcol buf hbufLen nInit cInit hInvInit stkBs hStkLen hCtrRd hBufInStk hContCol; let inOff := inBase + col * stride + 11
    refine hEnter hBColHdr (wpOps_cStepOps (acc := 0) hcol hInvInit.2 (by omega) (by omega) hStkLen (by simp) (fun _ _ => hCtrRd) hSHdr
      (List.forall₂_reverse_iff.mpr (by rw [← hEvalInit col inOff cInit]; exact cEnvMatch_of_eq_map _)) fun envH hMH => ?_)
    simp only [Bool.and_false]; rw [hTHdr]; apply wpTerm_br_erased
    let passV := (envGetList envH targsH).take P; have hPLen : passV.length = P := by simp [passV, envGetList, hLenH]
    have hMPass : CEnvMatch origArgs [] ab0 col inOff cInit 0 nChunks passSpec passV := by simpa [passSpec, passV, envGetList, List.map_take] using cEnvMatch_map_args hMH (targsH.take P)
    have hMTail : CEnvMatch origArgs [] ab0 col inOff cInit 0 nChunks [.cnt, .polyBase, .inPtr 0, .c64 (BitVec.ofNat 64 nChunks)] ((envGetList envH targsH).drop P) := by
      have h1 := cEnvMatch_map_args hMH (targsH.drop P); rw [hTailH] at h1; simpa [envGetList, List.map_drop] using h1
    rw [← List.take_append_drop P (envGetList envH targsH), cEnvMatch_eq_map hMTail (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> (intro h; cases h))]
    simp only [List.map_cons, List.map_nil, CVal.eval, Nat.add_zero]
    rw [show inOff = inBase + col * stride + 24 * (nChunks - nChunks) + 11 by simp [inOff]]
    refine hChunkLoop col hcol buf hbufLen passV hPLen nInit nChunks ⟨hNChunks.1, Nat.le_refl _⟩ cInit stkBs hStkLen hBufInStk (by simpa [Nat.sub_self] using hInvInit) (fun cntF stkBs1 hPres1 hInvF => ?_)
    have hMD0 : CEnvMatch origArgs [] ab0 col inOff cntF 0 nChunks (passSpec ++ [.cnt]) (passV ++ [.int .w64 (BitVec.ofNat 64 cntF)]) := by
      have hApp : ∀ {l1 : List CVal} {l2 : List Val}, CEnvMatch origArgs [] ab0 col inOff cntF 0 nChunks l1 l2 → CEnvMatch origArgs [] ab0 col inOff cntF 0 nChunks (l1 ++ [.cnt]) (l2 ++ [.int .w64 (BitVec.ofNat 64 cntF)]) :=
        fun h => by induction h with | nil => exact .cons rfl .nil | cons ha _ ih => exact .cons ha ih
      exact hApp (cEnvMatch_indepOfCnt hIndep hMPass)
    refine hEnter hBColDone (wpOps_cStepOps (acc := 0) hcol hInvF.2 (by omega) (by omega) hPres1.2.1 (by simp) (by simp) hSDone (List.forall₂_reverse_iff.mpr hMD0) fun envD hMD => ?_)
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]; rw [hTDoneB]; have hCondD' := cEnvMatch_getD hMD cD; rw [hCondD] at hCondD'; simp only [CValMatch, CVal.eval] at hCondD'
    let stkBs2 := writeSlice stkBs1 (19296 + 8 * col) (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cntF)))
    have hLen2 : stkBs2.length = 25792 := by rw [writeSlice_length (by rw [hPres1.2.1, encodeLE_w64_length]; omega), hPres1.2.1]
    have hPresLow : ∀ off, off + 8 ≤ 5808 → readW64 stkBs2 off = readW64 stkBs off := fun off ho => by rw [writeSlice_w64_readW64_disj (by rw [hPres1.2.1]; omega) (Or.inl (by omega))]; exact stkPres_readW64 hPres1 off (Or.inl ho)
    have hCtrEq : readW64 stkBs2 (19296 + 8 * col) = BitVec.ofNat 64 cntF := writeSlice_w64_readW64_eq (by rw [hPres1.2.1]; omega)
    have hCtrOther : ∀ j < 3, j ≠ col → readW64 stkBs2 (19296 + 8 * j) = readW64 stkBs (19296 + 8 * j) := fun j hj hne => by rw [writeSlice_w64_readW64_disj (by rw [hPres1.2.1]; omega) (by omega)]; exact stkPres_readW64 hPres1 (19296 + 8 * j) (Or.inr (by omega))
    have hHighPres : ∀ q n, 20832 ≤ q → (stkBs2.drop q).take n = (stkBs.drop q).take n := fun q n hq => by rw [writeSlice_w64_slice_disj_right (by rw [hPres1.2.1]; omega) (by omega)]; exact stkPres_slice hPres1 q n (by omega)
    by_cases hEnd : col + 1 = 3
    · apply wpTerm_condBr_true_erased (hCond := by rw [hCondD']; simp [hEnd])
      have hMEx := cEnvMatch_map_args hMD aExit; rw [hAExit] at hMEx
      have hHi : (if colIdx < inPtrIdx then inPtrIdx else colIdx) = max colIdx inPtrIdx := by simp only [Nat.max_def]; split_ifs <;> omega
      have hLo : (if colIdx < inPtrIdx then colIdx else inPtrIdx) = min colIdx inPtrIdx := by simp only [Nat.min_def]; split_ifs <;> omega
      rw [cEnvMatch_eq_map hMEx (fun x hx => colInitEnv_noAny _ _ _ _ _ _ x (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hx))), colExitEnv, hHi, hLo, ← List.eraseIdx_map, ← List.eraseIdx_map, hEvalInit col inOff cntF]
      have hSE : (((origArgs.set colIdx (.int .w64 (BitVec.ofNat 64 col))).set inPtrIdx (.int .w64 (ab0 + BitVec.ofNat 64 inOff))).eraseIdx (max colIdx inPtrIdx)).eraseIdx (min colIdx inPtrIdx) =
          (origArgs.eraseIdx (max colIdx inPtrIdx)).eraseIdx (min colIdx inPtrIdx) := by
        by_cases hlt : colIdx < inPtrIdx
        · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega), list_eraseIdx_set_eq _ _ _ _ (Nat.le_refl _), list_eraseIdx_set_eq _ _ _ _ (by omega)]; simp only [↓reduceIte, show colIdx ≠ inPtrIdx by omega]; rw [list_eraseIdx_set_eq _ _ _ _ (Nat.le_refl _)]; simp only [↓reduceIte]
        · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega), list_eraseIdx_set_eq _ _ _ _ (by omega)]; simp only [show inPtrIdx ≠ colIdx by omega, ↓reduceIte]; rw [list_eraseIdx_set_eq _ _ _ _ (Nat.le_refl _)]; simp only [↓reduceIte]; rw [list_eraseIdx_set_eq _ _ _ _ (Nat.le_refl _)]; simp only [↓reduceIte]
      rw [hSE]; simpa [hEnd] using hContCol cntF stkBs2 hLen2 hPresLow hCtrEq hCtrOther hHighPres hInvF
    · apply wpTerm_condBr_false_erased (hCond := by rw [hCondD']; simp [hEnd])
      have hMLp := cEnvMatch_map_args hMD aLoop; rw [hALoop] at hMLp
      have hLpNo : ∀ x ∈ colNextEnv N colIdx inPtrIdx strideIdx ctrIdx polyIdx stride, x ≠ .any := fun x hx => by
        rcases List.mem_or_eq_of_mem_set hx with hx1 | rfl
        · rcases List.mem_or_eq_of_mem_set hx1 with hx0 | rfl
          · exact colInitEnv_noAny _ _ _ _ _ _ x hx0
          · intro h; cases h
        · intro h; cases h
      rw [cEnvMatch_eq_map hMLp hLpNo, colNextEnv, List.map_set, List.map_set, hEvalInit col inOff cntF]
      simp only [CVal.eval, show inOff + stride = inBase + (col + 1) * stride + 11 by simp only [inOff, Nat.add_mul, Nat.one_mul]; omega]
      rw [List.set_comm (l := origArgs.set colIdx _) _ _ (Ne.symm hIdx.2.2.1), List.set_set, List.set_set]
      simpa [hEnd] using hContCol cntF stkBs2 hLen2 hPresLow hCtrEq hCtrOther hHighPres hInvF
  have hOrigArgs0 : origArgs = (origArgs.set colIdx (.int .w64 (BitVec.ofNat 64 0))).set inPtrIdx (.int .w64 (ab0 + BitVec.ofNat 64 (inBase + 0 * stride + 11))) := by
    apply List.ext_getElem (by simp); intro i h1 _
    by_cases hiIn : i = inPtrIdx; · subst hiIn; rw [List.getElem_set_self]; simpa [Nat.zero_mul, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using hOrigIn
    rw [List.getElem_set_ne (Ne.symm hiIn)]
    by_cases hiCol : i = colIdx; · subst hiCol; rw [List.getElem_set_self]; simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using hOrigCol
    rw [List.getElem_set_ne (Ne.symm hiCol)]
  rw [hOrigArgs0]
  refine hOneCol 0 (by omega) buf0 (by rw [← hBuf0]; simp [hstkLen0]; omega) n0 c0 hInv0 stkBs0 hstkLen0 (by simpa using hR0) (by simpa using hBuf0) fun c0' stkBs1 hLen1 hLow1 hC0_1 hOther1 hHigh1 hInv0' => ?_
  simp only [show (0 + 1 = 3) ↔ False by decide, ↓reduceIte]
  refine hOneCol 1 (by omega) buf1 (by rw [← hBuf1]; simp [hstkLen0]; omega) n1 c1 hInv1 stkBs1 hLen1 (by rw [hOther1 1 (by omega) (by omega)]; simpa using hR1) (by rw [hHigh1 _ _ (by omega)]; simpa using hBuf1) fun c1' stkBs2 hLen2 hLow2 hC1_2 hOther2 hHigh2 hInv1' => ?_
  simp only [show (1 + 1 = 3) ↔ False by decide, ↓reduceIte]
  refine hOneCol 2 (by omega) buf2 (by rw [← hBuf2]; simp [hstkLen0]; omega) n2 c2 hInv2 stkBs2 hLen2 (by rw [hOther2 2 (by omega) (by omega), hOther1 2 (by omega) (by omega)]; simpa using hR2) (by rw [hHigh2 _ _ (by omega), hHigh1 _ _ (by omega)]; simpa [Nat.mul_comm] using hBuf2) fun c2' stkBs3 hLen3 hLow3 hC2_3 hOther3 _ hInv2' => ?_
  simp only [↓reduceIte]
  exact hCont stkBs3 c0' c1' c2' hLen3 (fun off ho => (hLow3 off ho).trans ((hLow2 off ho).trans (hLow1 off ho)))
    (by rw [hOther3 0 (by omega) (by omega), hOther2 0 (by omega) (by omega)]; simpa using hC0_1) (by rw [hOther3 1 (by omega) (by omega)]; simpa using hC1_2) (by simpa using hC2_3) hInv0' hInv1' hInv2'

private theorem cert_rej_ctrl_init : checkRejCtrl 127 37 36 1 10 2 13 19 21 504 164 = true := by decide +kernel
private theorem cert_rej_ctrl_refill : checkRejCtrl 184 35 34 18 1 2 12 17 7 168 221 = true := by decide +kernel
private def a164Sym : List SVal := (a126Sym.eraseIdx 10).eraseIdx 1
private def a221Sym : List SVal := (a183Sym.eraseIdx 18).eraseIdx 1

private theorem sEnvMatch_eraseIdx {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round idx : Nat} {svs : List SVal} {vs : List Val}
    (hm : SEnvMatch sBases stFn round svs vs) : SEnvMatch sBases stFn round (svs.eraseIdx idx) (vs.eraseIdx idx) := by
  induction hm generalizing idx with | nil => simp [SEnvMatch] | cons ha _ ih => cases idx with | zero => simpa [SEnvMatch] using ‹_› | succ k => exact .cons ha (ih (idx := k))

private theorem sSlotsMatch_of_lowPres {sBases : Nat → BitVec 64} {stFn : Nat → KeccakState} {round : Nat} {stkBs0 stkBs1 : List (BitVec 8)} {sl : SSlots}
    (hMax : sl.all (fun p => p.1 + 8 ≤ 5808) = true) (hLen1 : stkBs1.length = 25792) (hLow : ∀ off, off + 8 ≤ 5808 → readW64 stkBs1 off = readW64 stkBs0 off)
    (hm : SSlotsMatch sBases stFn round stkBs0 sl) : SSlotsMatch sBases stFn round stkBs1 sl := by
  refine ⟨hLen1, fun p hp => ?_⟩
  have hpLt : ∀ l : SSlots, l.all (fun p => p.1 + 8 ≤ 5808) = true → sSlotsGet l p ≠ .any → p + 8 ≤ 5808 := fun l => by
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons hd tl ih =>
      intro hM h; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hM; simp only [sSlotsGet] at h
      by_cases hpe : hd.1 = p; · omega
      · have hnb : Nat.beq hd.1 p = false := by rw [Bool.eq_false_iff]; intro h0; exact hpe (Nat.beq_eq.mp h0)
        simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h; exact ih hM.2 h
  rw [hLow p (hpLt sl hMax hp)]; exact hm.2 p hp

private theorem rej_cols_init_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump) (hstkNw : (sBases 0).toNat + 25792 ≤ 2 ^ 64)
    (r : Nat) {args126 : List Val} {stkBs126 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r 0 0 0 0) 0 a126Sym args126)
    (hSlots : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r 0 0 0 0) 0 stkBs126 sl126Inv)
    (hShake : ∀ col < 3, (stkBs126.drop (22528 + 504 * col)).take 504 = shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) 3)
    (hR0 : readW64 stkBs126 19296 = 0#64) (hR1 : readW64 stkBs126 19304 = 0#64) (hR2 : readW64 stkBs126 19312 = 0#64)
    (hCont : ∀ args164 stkBs164 c0 c1 c2, let rho := (dkBs.drop 2304).take 32
      SEnvMatch sBases (rowStFn rho r 0 0 0 0) 0 a164Sym args164 → SSlotsMatch sBases (rowStFn rho r 0 0 0 0) 0 stkBs164 sl126Inv →
      readW64 stkBs164 19296 = BitVec.ofNat 64 c0 → readW64 stkBs164 19304 = BitVec.ofNat 64 c1 → readW64 stkBs164 19312 = BitVec.ofNat 64 c2 →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 0]) 3)).length c0 →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 1]) 3)).length c1 →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 2]) 3)).length c2 →
      (ptsTo (sBases 0) .full stkBs164 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 164 args164) :
    (ptsTo (sBases 0) .full stkBs126 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 126 args126 := by
  have ha126 : a126Sym.length = 36 := by decide
  have hAt : ∀ i (hi : i < 36), SValMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r 0 0 0 0) 0 (a126Sym[i]'(by omega)) (args126.getD i (.int .w64 0#64)) := fun i hi => by
    have hl : args126.length = 36 := by rw [← hArgs.length_eq]; exact ha126
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact (List.forall₂_iff_get.mp hArgs).2 i (by omega) (by omega)
  refine rej_cols_ok (F := SampleRoSep sBases dqDk dkBs ∗ F) hClosed hstkNw 127 37 36 1 10 2 13 19 21 504 164 22528 (by omega) (by omega) (by omega) (by omega) (by omega)
    cert_rej_dag_init cert_rej_ctrl_init (by rw [← hArgs.length_eq]; decide)
    (by simpa [a126Sym, SValMatch, vC, evalS64] using hAt 1 (by omega)) (by simpa [a126Sym, SValMatch, vPtr] using hAt 10 (by omega))
    (by simpa [a126Sym, SValMatch, vC, evalS64] using hAt 2 (by omega)) (by simpa [a126Sym, SValMatch, vPtr] using hAt 13 (by omega))
    (by simpa [a126Sym, vPs, SValMatch, vPtr] using hAt 19 (by omega)) hSlots.1 rejCtrInv_zero rejCtrInv_zero rejCtrInv_zero hR0 hR1 hR2
    (by simpa using hShake 0 (by omega)) (by simpa using hShake 1 (by omega)) (by simpa using hShake 2 (by omega))
    fun stkBsF c0' c1' c2' hLenF hLowF hC0 hC1 hC2 hI0 hI1 hI2 =>
      hCont _ stkBsF c0' c1' c2' (sEnvMatch_eraseIdx (sEnvMatch_eraseIdx hArgs)) (sSlotsMatch_of_lowPres sl126Inv_maxLt hLenF hLowF hSlots) hC0 hC1 hC2 (by simpa using hI0) (by simpa using hI1) (by simpa using hI2)

private theorem rej_cols_refill_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump) (hstkNw : (sBases 0).toNat + 25792 ≤ 2 ^ 64)
    (r extra c0 c1 c2 : Nat) {args183 : List Val} {stkBs183 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r (extra + 1) c0 c1 c2) 0 a183Sym args183)
    (hSlots : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r (extra + 1) c0 c1 c2) 0 stkBs183 sl183Inv)
    (hShake : ∀ col < 3, (stkBs183.drop (20832 + 168 * col)).take 168 = CryptoGames.SHA3.shake128BlockAt (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3))
    (hR0 : readW64 stkBs183 19296 = BitVec.ofNat 64 c0) (hR1 : readW64 stkBs183 19304 = BitVec.ofNat 64 c1) (hR2 : readW64 stkBs183 19312 = BitVec.ofNat 64 c2)
    (hI0 : RejCtrInv (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 0]) (extra + 3))).length c0)
    (hI1 : RejCtrInv (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 1]) (extra + 3))).length c1)
    (hI2 : RejCtrInv (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 2]) (extra + 3))).length c2)
    (hCont : ∀ args221 stkBs221 c0' c1' c2', let rho := (dkBs.drop 2304).take 32
      SEnvMatch sBases (rowStFn rho r (extra + 1) c0 c1 c2) 0 a221Sym args221 → SSlotsMatch sBases (rowStFn rho r (extra + 1) c0 c1 c2) 0 stkBs221 sl183Inv →
      readW64 stkBs221 19296 = BitVec.ofNat 64 c0' → readW64 stkBs221 19304 = BitVec.ofNat 64 c1' → readW64 stkBs221 19312 = BitVec.ofNat 64 c2' →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 0]) (extra + 4))).length c0' →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 1]) (extra + 4))).length c1' →
      RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 2]) (extra + 4))).length c2' →
      (ptsTo (sBases 0) .full stkBs221 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 221 args221) :
    (ptsTo (sBases 0) .full stkBs183 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 183 args183 := by
  have ha183 : a183Sym.length = 34 := by decide
  have hAt : ∀ i (hi : i < 34), SValMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r (extra + 1) c0 c1 c2) 0 (a183Sym[i]'(by omega)) (args183.getD i (.int .w64 0#64)) := fun i hi => by
    have hl : args183.length = 34 := by rw [← hArgs.length_eq]; exact ha183
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact (List.forall₂_iff_get.mp hArgs).2 i (by omega) (by omega)
  refine rej_cols_ok (F := SampleRoSep sBases dqDk dkBs ∗ F) hClosed hstkNw 184 35 34 18 1 2 12 17 7 168 221 20832 (by omega) (by omega) (by omega) (by omega) (by omega)
    cert_rej_dag_refill cert_rej_ctrl_refill (by rw [← hArgs.length_eq]; decide)
    (by simpa [a183Sym, vPs, SValMatch, vC, evalS64] using hAt 18 (by omega)) (by simpa [a183Sym, vPs, SValMatch, vPtr] using hAt 1 (by omega))
    (by simpa [a183Sym, vPs, SValMatch, vC, evalS64] using hAt 2 (by omega)) (by simpa [a183Sym, vPs, SValMatch, vPtr] using hAt 12 (by omega))
    (by simpa [a183Sym, vPs, SValMatch, vPtr] using hAt 17 (by omega)) hSlots.1 hI0 hI1 hI2 hR0 hR1 hR2
    (by simpa using hShake 0 (by omega)) (by simpa using hShake 1 (by omega)) (by simpa using hShake 2 (by omega))
    fun stkBsF c0' c1' c2' hLenF hLowF hC0 hC1 hC2 hI0' hI1' hI2' => ?_
  have hSucc : ∀ col, (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3))).length +
      (parseRej12Candidates (CryptoGames.SHA3.shake128BlockAt (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3))).length =
      (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 4))).length := fun col => by
    have h1 := congrArg List.length (parseRej12Candidates_shake128FirstBlocks_succ (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 3))
    rw [List.length_append] at h1; simpa [Nat.add_assoc] using h1.symm
  rw [hSucc 0] at hI0'; rw [hSucc 1] at hI1'; rw [hSucc 2] at hI2'
  exact hCont _ stkBsF c0' c1' c2' (sEnvMatch_eraseIdx (sEnvMatch_eraseIdx hArgs)) (sSlotsMatch_of_lowPres sl183Inv_maxLt hLenF hLowF hSlots) hC0 hC1 hC2 hI0' hI1' hI2'

end RejCtrl

/-! ### Section 4d: Exit/Clamp Symbolic Evaluator (`b164..b168`, `b221..b223`) -/

section ExitClamp

private def stExitFn (rho : List (BitVec 8)) (r extra c0 c1 c2 : Nat) (s : Nat) : KeccakState :=
  if s == 12 then ctrStOf c0 c1 c2 else rowStFn rho r extra (min c0 256) (min c1 256) (min c2 256) s

private def slWithRawCtrs (sl : SSlots) : SSlots := sSlotsSet64 (sSlotsSet64 (sSlotsSet64 sl 19296 (sL 12 0)) 19304 (sL 12 1)) 19312 (sL 12 2)

private def a86Sym : List SVal := [vL 14 1, vC 544#64, .any, vPtr 0 20843, vPtr 0 21096, vPtr 0 20832, vPtr 0 25856, vL 14 0, vC 256#64, vPtr 0 19296, vPtr 0 5808, vPtr 2 0]

private def eCtrVal (c0 c1 c2 : Nat) (j : Nat) (cl : Bool) : Nat := let c := match j with | 0 => c0 | 1 => c1 | _ => c2; if cl then min c 256 else c
private def eFlagVal (c0 c1 c2 : Nat) (j : Nat) (neg : Bool) : Bool := decide (256 ≤ match j with | 0 => c0 | 1 => c1 | _ => c2) ^^ neg
private def matchCtrLane : SVal → Option (Nat × Bool) | .w64 (.lane 12 j) => if j < 3 then some (j, false) else none | .w64 (.lane 13 j) => if j < 3 then some (j, true) else none | _ => none

private theorem eCtrVal_le {c0 c1 c2 : Nat} (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271) (j : Nat) (cl : Bool) : eCtrVal c0 c1 c2 j cl ≤ 271 := by
  unfold eCtrVal; cases j with | zero => cases cl <;> simp [hc0] | succ j1 => cases j1 <;> cases cl <;> simp [hc1, hc2]

private theorem eCtrVal_ge256_iff (c0 c1 c2 j : Nat) (cl : Bool) : 256 ≤ eCtrVal c0 c1 c2 j cl ↔ 256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2) := by
  unfold eCtrVal; cases j with | zero => cases cl <;> simp | succ j1 => cases j1 <;> cases cl <;> simp

private theorem matchCtrLane_sound {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {sv : SVal} {v : Val} {j : Nat} {cl : Bool}
    (hm : SValMatch sBases (stExitFn rho r extra c0 c1 c2) 0 sv v) (hl : matchCtrLane sv = some (j, cl)) :
    j < 3 ∧ v = .int .w64 (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) := by
  unfold matchCtrLane at hl; split at hl
  · split at hl; swap; cases hl; rename_i j' hj; simp only [Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl⟩
    refine ⟨hj, hm.trans (congrArg (Val.int .w64) ?_)⟩
    simp only [evalS64, stExitFn, beq_self_eq_true, ↓reduceIte, ctrStOf, array_ofFn_getD _ _ (by omega : j' < 25), eCtrVal, Bool.false_eq_true]
    rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2) with rfl | rfl | rfl <;> rfl
  · split at hl; swap; cases hl; rename_i j' hj; simp only [Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl⟩
    refine ⟨hj, hm.trans (congrArg (Val.int .w64) ?_)⟩
    simp only [evalS64, stExitFn, show (13 == 12) = false from rfl, Bool.false_eq_true, ↓reduceIte, rowStFn, ctrStOf, array_ofFn_getD _ _ (by omega : j' < 25), eCtrVal]
    rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2) with rfl | rfl | rfl <;> rfl
  · cases hl

private inductive EVal where
  | sv (v : SVal) | sub (j : Nat) (cl : Bool) (k : BitVec 64) | eq (j : Nat) (cl : Bool) (k : BitVec 64)
  | ne (j : Nat) (cl : Bool) (k : BitVec 64) | uge (j : Nat) (cl : Bool) (k : BitVec 64) | ult (j : Nat) (cl : Bool) (k : BitVec 64) | flag (j : Nat) (neg : Bool)
  deriving BEq, DecidableEq, Repr

private def EVal.toSVal : EVal → SVal | .sv v => v | _ => .any

private def EValMatch (sBases : Nat → BitVec 64) (rho : List (BitVec 8)) (r extra c0 c1 c2 : Nat) : EVal → Val → Prop
  | .sv s, v => SValMatch sBases (stExitFn rho r extra c0 c1 c2) 0 s v
  | .sub j cl k, v => v = .int .w64 (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) - k)
  | .eq j cl k, v => v = .bool (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) == k)
  | .ne j cl k, v => v = .bool (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) != k)
  | .uge j cl k, v => v = .bool (!BitVec.ult (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) k)
  | .ult j cl k, v => v = .bool (BitVec.ult (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) k)
  | .flag j neg, v => v = .bool (eFlagVal c0 c1 c2 j neg)

private abbrev EEnvMatch (sBases : Nat → BitVec 64) (rho : List (BitVec 8)) (r extra c0 c1 c2 : Nat) (eenv : List EVal) (env : List Val) : Prop :=
  List.Forall₂ (EValMatch sBases rho r extra c0 c1 c2) eenv env

private theorem sValMatch_of_eValMatch {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {ev : EVal} {v : Val}
    (h : EValMatch sBases rho r extra c0 c1 c2 ev v) : SValMatch sBases (stExitFn rho r extra c0 c1 c2) 0 ev.toSVal v := by cases ev with | sv _ => exact h | _ => trivial

private theorem sEnvMatch_of_eEnvMatch {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {eenv : List EVal} {env : List Val}
    (h : EEnvMatch sBases rho r extra c0 c1 c2 eenv env) : SEnvMatch sBases (stExitFn rho r extra c0 c1 c2) 0 (eenv.map EVal.toSVal) env := by
  induction h with | nil => exact .nil | cons h1 _ ih => exact .cons (sValMatch_of_eValMatch h1) ih

private theorem eEnvMatch_getD {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {eenv : List EVal} {env : List Val}
    (h : EEnvMatch sBases rho r extra c0 c1 c2 eenv env) (i : Nat) : EValMatch sBases rho r extra c0 c1 c2 (eenv.getD i (.sv .any)) (env.getD i (.int .w64 0#64)) := by
  induction h generalizing i with | nil => simp [List.getD, EValMatch, SValMatch] | cons hx _ ih => cases i with | zero => simpa [List.getD] using hx | succ i' => simpa [List.getD] using ih i'

private theorem eEnvMatch_gather {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {eenv : List EVal} {env : List Val}
    (h : EEnvMatch sBases rho r extra c0 c1 c2 eenv env) (vars : List Nat) : EEnvMatch sBases rho r extra c0 c1 c2 (vars.map fun i => eenv.getD i (.sv .any)) (envGetList env vars) := by
  induction vars with | nil => exact .nil | cons v _ ih => exact .cons (eEnvMatch_getD h v) ih

private def eEvalPure (op : CorePureOp) (args : List EVal) : EVal :=
  let fb := fun () => EVal.sv (sEvalPure op (args.map EVal.toSVal))
  match op, args with
  | .bin .sub .w64, [.sv a, .sv (.w64 (.const k))] => match matchCtrLane a with | some (j, cl) => .sub j cl k | none => fb ()
  | .cmp .eq .w64, [.sub j cl k, .sv (.w64 (.const 0#64))] => if k == 256#64 && cl then .flag j false else .eq j cl k
  | .cmp .eq .w64, [.sv a, .sv (.w64 (.const k))] => match matchCtrLane a with | some (j, cl) => if k == 256#64 && cl then .flag j false else .eq j cl k | none => fb ()
  | .cmp .ne .w64, [.sub j cl k, .sv (.w64 (.const 0#64))] => if k == 256#64 && cl then .flag j true else .ne j cl k
  | .cmp .ne .w64, [.sv a, .sv (.w64 (.const k))] => match matchCtrLane a with | some (j, cl) => if k == 256#64 && cl then .flag j true else .ne j cl k | none => fb ()
  | .cmp .uge .w64, [.sv a, .sv (.w64 (.const k))] => match matchCtrLane a with | some (j, cl) => if k == 256#64 then .flag j false else .uge j cl k | none => fb ()
  | .cmp .ult .w64, [.sv a, .sv (.w64 (.const k))] => match matchCtrLane a with | some (j, cl) => if k == 256#64 then .flag j true else .ult j cl k | none => fb ()
  | .cmp .ugt .w64, [.sv a, .sv (.w64 (.const 255#64))] => match matchCtrLane a with | some (j, _) => .flag j false | none => fb ()
  | .cmp .ule .w64, [.sv a, .sv (.w64 (.const 255#64))] => match matchCtrLane a with | some (j, _) => .flag j true | none => fb ()
  | .boolNot, [.eq j cl k] => .ne j cl k | .boolNot, [.ne j cl k] => .eq j cl k | .boolNot, [.uge j cl k] => .ult j cl k | .boolNot, [.ult j cl k] => .uge j cl k | .boolNot, [.flag j neg] => .flag j (!neg)
  | .boolAnd, [.uge j cl 255#64, .ne j' cl' 255#64] | .boolAnd, [.ne j' cl' 255#64, .uge j cl 255#64] => if j == j' && cl == cl' then .flag j false else .sv .any
  | .boolOr, [.ult j cl 255#64, .eq j' cl' 255#64] | .boolOr, [.eq j' cl' 255#64, .ult j cl 255#64] => if j == j' && cl == cl' then .flag j true else .sv .any
  | .select (.int .w64), [.flag j false, .sv (.w64 (.const 256#64)), .sv a] | .select (.int .w64), [.flag j true, .sv a, .sv (.w64 (.const 256#64))] =>
    match matchCtrLane a with | some (j', false) => if j == j' then .sv (.w64 (s64Lane 13 j)) else .sv .any | _ => .sv .any
  | _, _ => fb ()

private theorem eEvalPure_sound {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {sBases : Nat → BitVec 64} {dkBs : List (BitVec 8)} {r extra c0 c1 c2 : Nat}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271)
    {op : CorePureOp} {eargs : List EVal} {vargs : List Val}
    (hm : EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eargs vargs) :
    EValMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 (eEvalPure op eargs) (evalCorePureOp envCtx.symAddr ab tls op vargs) := by
  let rho := (dkBs.drop 2304).take 32
  have hfb : EValMatch sBases rho r extra c0 c1 c2 (.sv (sEvalPure op (eargs.map EVal.toSVal))) (evalCorePureOp envCtx.symAddr ab tls op vargs) :=
    sEvalPure_sound (tls := tls) hCtx (sEnvMatch_of_eEnvMatch hm)
  have hSub0 : ∀ a b : BitVec 64, (a - b == 0#64) = (a == b) := fun a b => by
    by_cases h : a = b; · subst h; simp
    rw [beq_false_of_ne h, beq_eq_false_iff_ne]; intro hs; apply h; apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat hs; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod] at ht; have := a.isLt; have := b.isLt; omega
  have hSubNe0 : ∀ a b : BitVec 64, (a - b != 0#64) = (a != b) := fun a b => by simp [bne, hSub0]
  have hUleEq : ∀ a b : BitVec 64, BitVec.ule b a = !BitVec.ult a b := fun a b => by
    simp only [BitVec.ule, BitVec.ult]; by_cases h : a.toNat < b.toNat <;> simp [h, show b.toNat ≤ a.toNat ↔ ¬ a.toNat < b.toNat by omega]
  have hClEq : ∀ j, (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j true) == 256#64) = eFlagVal c0 c1 c2 j false := fun j => by
    have hle := eCtrVal_le hc0 hc1 hc2 j true; have hge := eCtrVal_ge256_iff c0 c1 c2 j true; have hm2 : eCtrVal c0 c1 c2 j true ≤ 256 := by unfold eCtrVal; simp
    simp only [eFlagVal, Bool.xor_false]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : eCtrVal c0 c1 c2 j true < 2 ^ 64)] at ht; exact hge.mp (by omega),
           fun h => by apply BitVec.eq_of_toNat_eq; have := hge.mpr h; simp; omega⟩
  have hUlt256 : ∀ j cl, BitVec.ult (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) 256#64 = eFlagVal c0 c1 c2 j true := fun j cl => by
    have hle := eCtrVal_le hc0 hc1 hc2 j cl; have hge := eCtrVal_ge256_iff c0 c1 c2 j cl
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : eCtrVal c0 c1 c2 j cl < 2 ^ 64), eFlagVal, Bool.xor_true]
    by_cases h : 256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2)
    · have := hge.mpr h; simp [h, show ¬ (eCtrVal c0 c1 c2 j cl < 256) by omega]
    · have : ¬ (256 ≤ eCtrVal c0 c1 c2 j cl) := mt hge.mp h; simp [h, show eCtrVal c0 c1 c2 j cl < 256 by omega]
  have hUgt255 : ∀ j cl, BitVec.ult 255#64 (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) = eFlagVal c0 c1 c2 j false := fun j cl => by
    have hle := eCtrVal_le hc0 hc1 hc2 j cl; have hge := eCtrVal_ge256_iff c0 c1 c2 j cl
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : eCtrVal c0 c1 c2 j cl < 2 ^ 64), eFlagVal, Bool.xor_false]
    by_cases h : 256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2)
    · have := hge.mpr h; simp [h, show 255 < eCtrVal c0 c1 c2 j cl by omega]
    · have : ¬ (256 ≤ eCtrVal c0 c1 c2 j cl) := mt hge.mp h; simp [h, show ¬ (255 < eCtrVal c0 c1 c2 j cl) by omega]
  have hAnd255 : ∀ j cl, ((!BitVec.ult (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) 255#64) && (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) != 255#64)) = eFlagVal c0 c1 c2 j false := fun j cl => by
    have hle := eCtrVal_le hc0 hc1 hc2 j cl; rw [← hUgt255 j cl]
    simp only [BitVec.ult, bne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : eCtrVal c0 c1 c2 j cl < 2 ^ 64)]
    have heq : (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) == 255#64) = decide (eCtrVal c0 c1 c2 j cl = 255) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => by have ht := congrArg BitVec.toNat h; simp at ht; omega, fun h => by rw [h]⟩
    rw [heq]; by_cases h255 : eCtrVal c0 c1 c2 j cl < 255; simp [h255, show ¬ (255 < eCtrVal c0 c1 c2 j cl) by omega]
    by_cases h256 : 255 < eCtrVal c0 c1 c2 j cl; simp [h255, h256, show eCtrVal c0 c1 c2 j cl ≠ 255 by omega]; simp [show eCtrVal c0 c1 c2 j cl = 255 by omega]
  have hOr255 : ∀ j cl, (BitVec.ult (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) 255#64 || (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) == 255#64)) = eFlagVal c0 c1 c2 j true := fun j cl => by
    simpa [Bool.not_and, Bool.not_not, bne, eFlagVal, Bool.xor_false, Bool.xor_true] using congrArg (·.not) (hAnd255 j cl)
  have hSel13 : ∀ j < 3, SValMatch sBases (stExitFn rho r extra c0 c1 c2) 0 (.w64 (s64Lane 13 j))
      (.int .w64 (if decide (256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2)) then 256#64 else BitVec.ofNat 64 (eCtrVal c0 c1 c2 j false))) := fun j hj => by
    simp only [SValMatch, evalS64, stExitFn, show (13 == 12) = false from rfl, Bool.false_eq_true, ↓reduceIte, rowStFn, ctrStOf, array_ofFn_getD _ _ (by omega : j < 25), eCtrVal]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · by_cases h : 256 ≤ c0 <;> simp [h, Nat.min_eq_left (Nat.le_of_not_le _)]
    · by_cases h : 256 ≤ c1 <;> simp [h, Nat.min_eq_left (Nat.le_of_not_le _)]
    · by_cases h : 256 ≤ c2 <;> simp [h, Nat.min_eq_left (Nat.le_of_not_le _)]
  unfold eEvalPure; dsimp only; split
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2 ⊢; rw [hv1, h2]; rfl
  · rename_i j cl k; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch, SValMatch, evalS64] at h1 h2; rw [h1, h2]
    change EValMatch sBases rho r extra c0 c1 c2 _ (.bool ((BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) - k) == 0#64)); rw [hSub0]
    split; swap; rfl; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; simp only [EValMatch, hClEq]
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]
    split; swap; rfl; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; exact congrArg Val.bool (hClEq j)
  · rename_i j cl k; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch, SValMatch, evalS64] at h1 h2; rw [h1, h2]
    change EValMatch sBases rho r extra c0 c1 c2 _ (.bool ((BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl) - k) != 0#64)); rw [hSubNe0]
    split; swap; rfl; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; simp only [EValMatch, bne, hClEq, eFlagVal, Bool.xor_false, Bool.xor_true]
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]
    split; swap; rfl; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; change EValMatch sBases rho r extra c0 c1 c2 _ (.bool (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j true) != 256#64)); simp only [EValMatch, bne, hClEq, eFlagVal, Bool.xor_false, Bool.xor_true]
  · rename_i k; split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]
    change EValMatch sBases rho r extra c0 c1 c2 _ (.bool (BitVec.ule k (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)))); rw [hUleEq]
    split; swap; rfl; rename_i hc; simp only [beq_iff_eq] at hc; subst hc; rw [hUlt256]; simp only [EValMatch, eFlagVal, Bool.xor_true, Bool.xor_false, Bool.not_not]
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]
    split; swap; rfl; rename_i hc; simp only [beq_iff_eq] at hc; subst hc; exact congrArg Val.bool (hUlt256 j cl)
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]; exact congrArg Val.bool (hUgt255 j cl)
  · split; swap; exact hfb; rename_i j cl hmc; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; obtain ⟨_, hv1⟩ := matchCtrLane_sound h1 hmc; simp only [EValMatch, SValMatch, evalS64] at h2; rw [hv1, h2]
    change EValMatch sBases rho r extra c0 c1 c2 _ (.bool (BitVec.ule (BitVec.ofNat 64 (eCtrVal c0 c1 c2 j cl)) 255#64)); rw [hUleEq]; simp only [EValMatch, hUgt255, eFlagVal, Bool.xor_false, Bool.xor_true]
  · rcases hm with _ | ⟨h1, _ | _⟩; simp only [EValMatch] at h1; rw [h1]; simp [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, EValMatch, bne]
  · rcases hm with _ | ⟨h1, _ | _⟩; simp only [EValMatch] at h1; rw [h1]; simp [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, EValMatch, bne]
  · rcases hm with _ | ⟨h1, _ | _⟩; simp only [EValMatch] at h1; rw [h1]; simp [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, EValMatch]
  · rcases hm with _ | ⟨h1, _ | _⟩; simp only [EValMatch] at h1; rw [h1]; simp [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, EValMatch]
  · rcases hm with _ | ⟨h1, _ | _⟩; simp only [EValMatch] at h1; rw [h1]; simp only [evalCorePureOp, ProofLib.V4.argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool, EValMatch, eFlagVal]; cases ‹Bool› <;> simp
  · split; swap; trivial; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch] at h1 h2; rw [h1, h2]; exact congrArg Val.bool (hAnd255 _ _)
  · split; swap; trivial; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch] at h1 h2; rw [h1, h2]; exact congrArg Val.bool (by rw [Bool.and_comm]; exact hAnd255 _ _)
  · split; swap; trivial; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch] at h1 h2; rw [h1, h2]; exact congrArg Val.bool (hOr255 _ _)
  · split; swap; trivial; rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩; rcases hm with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; simp only [EValMatch] at h1 h2; rw [h1, h2]; exact congrArg Val.bool (by rw [Bool.or_comm]; exact hOr255 _ _)
  · rename_i j _; split; swap; trivial; rename_i j' hmc; split; swap; trivial; rename_i hj; simp only [beq_iff_eq] at hj; subst hj
    rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; obtain ⟨hj3, hv3⟩ := matchCtrLane_sound h3 hmc; simp only [EValMatch, SValMatch, evalS64, eFlagVal, Bool.xor_false] at h1 h2; rw [h1, h2, hv3]
    have hs := hSel13 j hj3; by_cases h : 256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2) <;> simpa [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, Val.ty, EValMatch, h] using hs
  · rename_i j _; split; swap; trivial; rename_i j' hmc; split; swap; trivial; rename_i hj; simp only [beq_iff_eq] at hj; subst hj
    rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩; obtain ⟨hj3, hv2⟩ := matchCtrLane_sound h2 hmc; simp only [EValMatch, SValMatch, evalS64, eFlagVal, Bool.xor_true] at h1 h3; rw [h1, hv2, h3]
    have hs := hSel13 j hj3; by_cases h : 256 ≤ (match j with | 0 => c0 | 1 => c1 | _ => c2) <;> simpa [evalCorePureOp, ProofLib.V4.argAt, Val.asBool, Val.ty, EValMatch, h] using hs
  · exact hfb

private def eStepOp (op : Op) (eenv : List EVal) (slots : SSlots) : Option (List EVal × SSlots) :=
  match op with
  | .pure p args => some (eEvalPure p (args.map fun i => eenv.getD i (.sv .any)) :: eenv, slots)
  | .load w addrVar => (sLoadOp w (eenv.getD addrVar (.sv .any)).toSVal slots).map fun sv => (.sv sv :: eenv, slots)
  | .store w addrVar valVar => (sStoreOp w (eenv.getD addrVar (.sv .any)).toSVal (eenv.getD valVar (.sv .any)).toSVal slots).map (eenv, ·)
  | .isaRaw id args => (sEvalRaw id (args.map fun i => (eenv.getD i (.sv .any)).toSVal)).map fun sv => (.sv sv :: eenv, slots)
  | _ => none

private def eStepOps : List Op → List EVal → SSlots → Option (List EVal × SSlots)
  | [], eenv, slots => some (eenv, slots) | op :: rest, eenv, slots => (eStepOp op eenv slots).bind fun (e', s') => eStepOps rest e' s'

private theorem wpOps_eStepOp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271)
    {op : Op} {rest : List Op} {eenv eenv' : List EVal} {env : List Val} {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : eStepOp op eenv slots = some (eenv', slots')) (hEnv : EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eenv env)
    (hSlots : SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs slots)
    (hCont : ∀ env' stkBs', EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eenv' env' →
      SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (op :: rest) env k := by
  have hRho : RhoInSt0 dkBs (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) := rhoInSt0_of_rhoSt _ hCtx.dk_len rfl
  cases op with
  | pure p args =>
    simp only [eStepOp, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact wpOps_cons_pure_erased (hCont _ stkBs (.cons (eEvalPure_sound (tls := cfg.tlsBase) hCtx hc0 hc1 hc2 (eEnvMatch_gather hEnv args)) hEnv) hSlots)
  | load w addrVar =>
    simp only [eStepOp, Option.map_eq_some_iff, Prod.mk.injEq] at hStep; rcases hStep with ⟨sv, hs, rfl, rfl⟩
    exact wpOps_sLoadOp hCtx hRho hs (sValMatch_of_eValMatch (eEnvMatch_getD hEnv addrVar)) hSlots fun v hvm => hCont (v :: env) stkBs (.cons hvm hEnv) hSlots
  | store w addrVar valVar =>
    simp only [eStepOp, Option.map_eq_some_iff, Prod.mk.injEq] at hStep; rcases hStep with ⟨sl1, hs, rfl, rfl⟩
    exact wpOps_sStoreOp hCtx hs (sValMatch_of_eValMatch (eEnvMatch_getD hEnv addrVar)) (sValMatch_of_eValMatch (eEnvMatch_getD hEnv valVar)) hSlots fun stkBs' hSl' => hCont env stkBs' hEnv hSl'
  | isaRaw id args =>
    simp only [eStepOp, Option.map_eq_some_iff, Prod.mk.injEq] at hStep; rcases hStep with ⟨sv, he, rfl, rfl⟩
    have hmGather : SEnvMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 (args.map fun i => (eenv.getD i (.sv .any)).toSVal) (envGetList env args) := by
      simpa [List.map_map, Function.comp_def] using sEnvMatch_of_eEnvMatch (eEnvMatch_gather hEnv args)
    obtain ⟨vout, hRel, hUniq, hMatch⟩ := sEvalRaw_sound cfg hmGather he
    have hLen := ProofLib.Arm64.V4.arm64RawRel_len cfg id (envGetList env args) [vout] hRel
    cases htab : arm64RawTable id with | none => simp [ProofLib.V4.rawRetTys, htab] at hLen | some triple =>
    rcases triple with ⟨eff, timing, retTys⟩
    exact wpOps_cons_isaRaw_erased htab fun outs hOuts _ => by rw [hUniq outs hOuts]; exact hCont (vout :: env) stkBs (.cons hMatch hEnv) hSlots
  | _ => simp [eStepOp] at hStep

private theorem wpOps_eStepOps {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271)
    (ops : List Op) {eenv eenv' : List EVal} {env : List Val} {slots slots' : SSlots} {stkBs : List (BitVec 8)} {k : List Val → SepProp}
    (hStep : eStepOps ops eenv slots = some (eenv', slots')) (hEnv : EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eenv env)
    (hSlots : SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs slots)
    (hCont : ∀ env' stkBs', EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eenv' env' →
      SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs' slots' →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ k env') :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing eenv env slots stkBs with
  | nil => simp only [eStepOps, Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, rfl⟩; exact hCont env stkBs hEnv hSlots
  | cons op rest ih =>
    simp only [eStepOps, Option.bind_eq_some_iff] at hStep; rcases hStep with ⟨⟨e1, sl1⟩, h1, h2⟩
    exact wpOps_eStepOp hCtx hc0 hc1 hc2 h1 hEnv hSlots (fun env1 stkBs1 hE1 hS1 => ih h2 hE1 hS1)

private def eFlagAt (f0 f1 f2 : Bool) (j : Nat) (neg : Bool) : Bool := (match j with | 0 => f0 | 1 => f1 | _ => f2) ^^ neg

private def eStepBlock (f0 f1 f2 : Bool) (blkId : BlockId) (eargs : List EVal) (slots : SSlots) : Option (BlockId × List EVal × SSlots) :=
  match dec768BlocksTree.get? blkId with
  | none => none
  | some blk =>
    match eStepOps blk.ops eargs.reverse slots with
    | none => none
    | some (eenv', slots') =>
      let gather := fun xs : List Nat => xs.map fun i => eenv'.getD i (.sv .any)
      match blk.term with
      | .br tgt args => some (tgt, gather args, slots')
      | .condBr c tBlk tArgs fBlk fArgs =>
        match eenv'.getD c (.sv .any) with
        | .sv (.val (.bool true)) => some (tBlk, gather tArgs, slots')
        | .sv (.val (.bool false)) => some (fBlk, gather fArgs, slots')
        | .flag j neg => if eFlagAt f0 f1 f2 j neg then some (tBlk, gather tArgs, slots') else some (fBlk, gather fArgs, slots')
        | _ => none
      | _ => none

private def eRunExit (f0 f1 f2 : Bool) : Nat → BlockId → List EVal → SSlots → Option (BlockId × List EVal × SSlots)
  | 0, blkId, eargs, slots => some (blkId, eargs, slots)
  | n + 1, blkId, eargs, slots => if blkId == 86 || blkId == 169 then some (blkId, eargs, slots) else (eStepBlock f0 f1 f2 blkId eargs slots).bind fun (t, ea, sl) => eRunExit f0 f1 f2 n t ea sl

private theorem jump_of_eRunExit {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271)
    (n : Nat) {blkId tgt : BlockId} {eargs outEArgs : List EVal} {args : List Val} {slots outSlots : SSlots} {stkBs : List (BitVec 8)}
    (hRun : eRunExit (decide (256 ≤ c0)) (decide (256 ≤ c1)) (decide (256 ≤ c2)) n blkId eargs slots = some (tgt, outEArgs, outSlots))
    (hArgs : EEnvMatch sBases ((dkBs.drop 2304).take 32) r extra c0 c1 c2 eargs args)
    (hSlots : SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs slots)
    (hCont : ∀ vs stkBs', SEnvMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 (outEArgs.map EVal.toSVal) vs →
      SSlotsMatch sBases (stExitFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs' outSlots →
      (ptsTo (sBases 0) .full stkBs' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump tgt vs) :
    (ptsTo (sBases 0) .full stkBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump blkId args := by
  induction n generalizing blkId eargs args slots stkBs with
  | zero => simp only [eRunExit, Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stkBs (sEnvMatch_of_eEnvMatch hArgs) hSlots
  | succ n' ih =>
    unfold eRunExit at hRun; split at hRun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hRun; rcases hRun with ⟨rfl, rfl, rfl⟩; exact hCont args stkBs (sEnvMatch_of_eEnvMatch hArgs) hSlots
    · simp only [Option.bind_eq_some_iff] at hRun; rcases hRun with ⟨⟨tgt1, eargs1, slots1⟩, hstep, hRun⟩
      unfold eStepBlock at hstep; rw [dec768BlocksTree_get?] at hstep; cases hblk : mlkemV5Decaps768_l1.blocks[blkId]? with | none => rw [hblk] at hstep; cases hstep | some blk =>
      rw [hblk] at hstep; dsimp only at hstep; cases hops : eStepOps blk.ops eargs.reverse slots with | none => rw [hops] at hstep; cases hstep | some p =>
      rcases p with ⟨eenv', sl'⟩; rw [hops] at hstep; dsimp only at hstep
      refine AtomSep.Entails.trans ?_ (hClosed blkId args); unfold wpBlockStep; rw [hblk]; dsimp only
      rw [show arm64V4Arch.emitLeak .erased (ProofLib.V4.LeakEvent.blockEntry blkId) = emp from rfl]; change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
      refine wpOps_eStepOps hCtx hc0 hc1 hc2 blk.ops hops (List.forall₂_reverse_iff.mpr hArgs) hSlots fun env' stkBs' hE' hS' => ?_
      cases ht : blk.term <;> rw [ht] at hstep <;> dsimp only at hstep
      · simp only [Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩; exact wpTerm_br_erased (ih hRun (eEnvMatch_gather hE' _) hS')
      · rename_i c tBlk tArgs fBlk fArgs; have hC := eEnvMatch_getD hE' c
        cases hc : eenv'.getD c (.sv .any) with
        | sv sv =>
          rw [hc] at hstep hC
          cases sv with
          | val cv =>
            cases cv with
            | bool b =>
              cases b <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩; simp only [EValMatch, SValMatch] at hC)
              · exact wpTerm_condBr_false_erased (hCond := by simp only [envGet, hC]) (ih hRun (eEnvMatch_gather hE' fArgs) hS')
              · exact wpTerm_condBr_true_erased (hCond := by simp only [envGet, hC]) (ih hRun (eEnvMatch_gather hE' tArgs) hS')
            | _ => cases hstep
          | _ => cases hstep
        | flag j neg =>
          rw [hc] at hstep hC; dsimp only at hstep
          have hFeq : eFlagAt (decide (256 ≤ c0)) (decide (256 ≤ c1)) (decide (256 ≤ c2)) j neg = eFlagVal c0 c1 c2 j neg := by unfold eFlagAt eFlagVal; cases j with | zero => rfl | succ j1 => cases j1 <;> rfl
          rw [hFeq] at hstep; simp only [EValMatch] at hC
          cases hf : eFlagVal c0 c1 c2 j neg <;> rw [hf] at hstep hC
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            exact wpTerm_condBr_false_erased (hCond := by simp only [envGet, hC]) (ih hRun (eEnvMatch_gather hE' fArgs) hS')
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep; rcases hstep with ⟨rfl, rfl, rfl⟩
            exact wpTerm_condBr_true_erased (hCond := by simp only [envGet, hC]) (ih hRun (eEnvMatch_gather hE' tArgs) hS')
        | _ => rw [hc] at hstep; cases hstep
      all_goals cases hstep

private def checkExitCase (startBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) (f0 f1 f2 : Bool) : Bool :=
  match eRunExit f0 f1 f2 4 startBlk (inArgs.map .sv) (slWithRawCtrs inSlots) with
  | some (tgt, outEArgs, outSlots) =>
    let outArgs := outEArgs.map EVal.toSVal
    if f0 && f1 && f2 then tgt == 86 && listEqBy sValBeq outArgs a86Sym && sSlotsSubFast outSlots sl89Lit
    else tgt == 169 && listEqBy sValBeq outArgs a169Sym && sSlotsSubFast outSlots (slWithCtrs sl169Inv)
  | none => false

private def checkExitAll (startBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) : Bool :=
  [false, true].all fun f0 => [false, true].all fun f1 => [false, true].all fun f2 => checkExitCase startBlk inArgs inSlots f0 f1 f2

private def eStepOpsFast : List Op → FastEnv EVal → NatTrie S64Val → Option (FastEnv EVal × NatTrie S64Val)
  | [], env, t => some (env, t)
  | op :: rest, env, t =>
    match op with
    | .pure p args => fastEnvPushK env (eEvalPure p (args.map fun i => env.getD i (.sv .any))) fun env' => eStepOpsFast rest env' t
    | .load w addrVar =>
      match sLoadOpFast w (env.getD addrVar (.sv .any)).toSVal t with
      | some sv => fastEnvPushK env (.sv sv) fun env' => eStepOpsFast rest env' t | none => none
    | .store w addrVar valVar =>
      match sStoreOpFast w (env.getD addrVar (.sv .any)).toSVal (env.getD valVar (.sv .any)).toSVal t with
      | some t' => eStepOpsFast rest env t' | none => none
    | .isaRaw id args =>
      match sEvalRaw id (args.map fun i => (env.getD i (.sv .any)).toSVal) with
      | some sv => fastEnvPushK env (.sv sv) fun env' => eStepOpsFast rest env' t | none => none
    | _ => none

private theorem eStepOpsFast_sound :
    ∀ {ops : List Op} {fe fe' : FastEnv EVal} {eenv : List EVal} {t t' : NatTrie S64Val} {sl : SSlots},
    FastEnv.Equiv fe eenv → STrieEquiv t sl → eStepOpsFast ops fe t = some (fe', t') →
    ∃ eenv' sl', eStepOps ops eenv sl = some (eenv', sl') ∧ FastEnv.Equiv fe' eenv' ∧ STrieEquiv t' sl'
  | [], _, _, eenv, _, _, sl, hE, hT, h => by cases h; exact ⟨eenv, sl, rfl, hE, hT⟩
  | op :: rest, fe, fe', eenv, t, t', sl, hE, hT, h => by
    have hget : ∀ i, fe.getD i (.sv .any) = eenv.getD i (.sv .any) := fun i => FastEnv.equiv_getD hE i _
    have hmap : ∀ xs : List VarId, xs.map (fun i => fe.getD i (.sv .any)) = xs.map (fun i => eenv.getD i (.sv .any)) :=
      fun xs => List.map_congr_left fun i _ => hget i
    have hmapS : ∀ xs : List VarId, xs.map (fun i => (fe.getD i (.sv .any)).toSVal) = xs.map (fun i => (eenv.getD i (.sv .any)).toSVal) :=
      fun xs => List.map_congr_left fun i _ => congrArg EVal.toSVal (hget i)
    unfold eStepOpsFast at h; cases op with
    | pure p args =>
      simp only [fastEnvPushK_eq, hmap] at h
      obtain ⟨e', sl', hs, hE', hT'⟩ := eStepOpsFast_sound (FastEnv.equiv_push hE _) hT h
      exact ⟨e', sl', by simp only [eStepOps, eStepOp, Option.bind_some, hs], hE', hT'⟩
    | load w a =>
      dsimp only at h; rw [hget, sLoadOpFast_eq hT] at h
      cases hl : sLoadOp w (eenv.getD a (.sv .any)).toSVal sl with
      | none => rw [hl] at h; cases h
      | some sv =>
        rw [hl] at h; dsimp only at h; rw [fastEnvPushK_eq] at h
        obtain ⟨e', sl', hs, hE', hT'⟩ := eStepOpsFast_sound (FastEnv.equiv_push hE _) hT h
        exact ⟨e', sl', by simp only [eStepOps, eStepOp, hl, Option.map_some, Option.bind_some, hs], hE', hT'⟩
    | store w a v =>
      dsimp only at h; rw [hget, hget] at h
      cases hst : sStoreOpFast w (eenv.getD a (.sv .any)).toSVal (eenv.getD v (.sv .any)).toSVal t with
      | none => rw [hst] at h; cases h
      | some t1 =>
        rw [hst] at h
        obtain ⟨sl1, hsl1, hT1⟩ := sStoreOpFast_sound hT hst
        obtain ⟨e', sl', hs, hE', hT'⟩ := eStepOpsFast_sound hE hT1 h
        exact ⟨e', sl', by simp only [eStepOps, eStepOp, hsl1, Option.map_some, Option.bind_some, hs], hE', hT'⟩
    | isaRaw id args =>
      dsimp only at h; rw [hmapS] at h
      cases hr : sEvalRaw id (args.map fun i => (eenv.getD i (.sv .any)).toSVal) with
      | none => rw [hr] at h; cases h
      | some sv =>
        rw [hr] at h; dsimp only at h; rw [fastEnvPushK_eq] at h
        obtain ⟨e', sl', hs, hE', hT'⟩ := eStepOpsFast_sound (FastEnv.equiv_push hE _) hT h
        exact ⟨e', sl', by simp only [eStepOps, eStepOp, hr, Option.map_some, Option.bind_some, hs], hE', hT'⟩
    | _ => cases h

private def eFlagMatch (m : Option Bool) (b : Bool) : Bool :=
  match m with | none => true | some v => Bool.beq v b

private def eAllDone (m0 m1 m2 : Option Bool) : Bool :=
  (match m0 with | some true => true | _ => false) &&
  (match m1 with | some true => true | _ => false) &&
  (match m2 with | some true => true | _ => false)

private def eNotAllDone (m0 m1 m2 : Option Bool) : Bool :=
  (match m0 with | some false => true | _ => false) ||
  (match m1 with | some false => true | _ => false) ||
  (match m2 with | some false => true | _ => false)

private def eCheckExitTreeTBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (m0 m1 m2 : Option Bool) :
    Nat → BlockId → List EVal → NatTrie S64Val → Bool
  | fuel, blkId, eargs, t =>
    if Nat.beq blkId 86 || Nat.beq blkId 169 then
      let outArgs := eargs.map EVal.toSVal
      (eAllDone m0 m1 m2 && Nat.beq blkId 86 && listEqBy sValBeq outArgs a86Sym && sSlotsSubWith (sTrieGet t) sl89Lit) ||
      (eNotAllDone m0 m1 m2 && Nat.beq blkId 169 && listEqBy sValBeq outArgs a169Sym && sSlotsSubWith (sTrieGet t) (slWithCtrs sl169Inv))
    else
      match fuel with
      | 0 => false
      | n + 1 =>
        match bt.get? blkId with
        | none => false
        | some blk =>
          fastEnvOfArgsK eargs fun fe0 =>
          match eStepOpsFast blk.ops fe0 t with
          | none => false
          | some (fe', t') =>
            let gather := fun xs : List Nat => xs.map fun i => fe'.getD i (.sv .any)
            match blk.term with
            | .br tgt args => eCheckExitTreeTBt bt m0 m1 m2 n tgt (gather args) t'
            | .condBr c tBlk tArgs fBlk fArgs =>
              match fe'.getD c (.sv .any) with
              | .sv (.val (.bool true)) => eCheckExitTreeTBt bt m0 m1 m2 n tBlk (gather tArgs) t'
              | .sv (.val (.bool false)) => eCheckExitTreeTBt bt m0 m1 m2 n fBlk (gather fArgs) t'
              | .flag j neg =>
                let mj := match j with | 0 => m0 | 1 => m1 | _ => m2
                let setJ (v : Bool) : Option Bool × Option Bool × Option Bool :=
                  match j with | 0 => (some v, m1, m2) | 1 => (m0, some v, m2) | _ => (m0, m1, some v)
                let checkVal (v : Bool) : Bool :=
                  let (m0', m1', m2') := setJ v
                  if v ^^ neg then eCheckExitTreeTBt bt m0' m1' m2' n tBlk (gather tArgs) t'
                  else eCheckExitTreeTBt bt m0' m1' m2' n fBlk (gather fArgs) t'
                match mj with
                | some v => checkVal v
                | none => checkVal false && checkVal true
              | _ => false
            | _ => false

private def eCheckExitTreeT (m0 m1 m2 : Option Bool) :
    Nat → BlockId → List EVal → NatTrie S64Val → Bool :=
  eCheckExitTreeTBt dec768BlocksTree m0 m1 m2

private theorem eCheckExitTreeT_sound :
    ∀ {n : Nat} {m0 m1 m2 : Option Bool} {f0 f1 f2 : Bool} {blkId : BlockId} {eargs : List EVal} {t : NatTrie S64Val} {sl : SSlots},
    eFlagMatch m0 f0 = true → eFlagMatch m1 f1 = true → eFlagMatch m2 f2 = true →
    STrieEquiv t sl → eCheckExitTreeT m0 m1 m2 n blkId eargs t = true →
    (match eRunExit f0 f1 f2 n blkId eargs sl with
    | some (tgt, outEArgs, outSlots) =>
      let outArgs := outEArgs.map EVal.toSVal
      if f0 && f1 && f2 then tgt == 86 && listEqBy sValBeq outArgs a86Sym && sSlotsSubFast outSlots sl89Lit
      else tgt == 169 && listEqBy sValBeq outArgs a169Sym && sSlotsSubFast outSlots (slWithCtrs sl169Inv)
    | none => false) = true
  | n, m0, m1, m2, f0, f1, f2, blkId, eargs, t, sl, hm0, hm1, hm2, hT, hChk => by
    unfold eCheckExitTreeT eCheckExitTreeTBt at hChk; simp only [fastEnvOfArgsK_eq] at hChk
    by_cases hStop : (Nat.beq blkId 86 || Nat.beq blkId 169) = true
    · simp only [hStop, ↓reduceIte] at hChk
      have hStop' : (blkId == 86 || blkId == 169) = true := by
        simp only [Bool.or_eq_true, Nat.beq_eq, beq_iff_eq] at hStop ⊢; exact hStop
      have hRun : eRunExit f0 f1 f2 n blkId eargs sl = some (blkId, eargs, sl) := by
        cases n with | zero => rfl | succ _ => simp only [eRunExit, hStop', ↓reduceIte]
      rw [hRun]; dsimp only
      have hMF : ∀ {m : Option Bool} {f b : Bool}, eFlagMatch m f = true → m = some b → f = b := fun {m f b} hm hb => by
        subst hb; cases b <;> cases f <;> simp [eFlagMatch, Bool.beq] at hm ⊢
      have hAllF : eAllDone m0 m1 m2 = true → (f0 && f1 && f2) = true := fun h => by
        unfold eAllDone at h
        cases h0 : m0 with | none => simp [h0] at h | some b0 =>
        cases b0 with | false => simp [h0] at h | true =>
        cases h1 : m1 with | none => simp [h0, h1] at h | some b1 =>
        cases b1 with | false => simp [h0, h1] at h | true =>
        cases h2 : m2 with | none => simp [h0, h1, h2] at h | some b2 =>
        cases b2 with | false => simp [h0, h1, h2] at h | true =>
        rw [hMF hm0 h0, hMF hm1 h1, hMF hm2 h2]; rfl
      have hNotF : eNotAllDone m0 m1 m2 = true → (f0 && f1 && f2) = false := fun h => by
        unfold eNotAllDone at h; simp only [Bool.or_eq_true] at h
        rcases h with (h0 | h1) | h2
        · cases hm : m0 with | none => simp [hm] at h0 | some b0 =>
          cases b0 with | true => simp [hm] at h0 | false => rw [hMF hm0 hm]; rfl
        · cases hm : m1 with | none => simp [hm] at h1 | some b1 =>
          cases b1 with | true => simp [hm] at h1 | false => rw [hMF hm1 hm]; simp
        · cases hm : m2 with | none => simp [hm] at h2 | some b2 =>
          cases b2 with | true => simp [hm] at h2 | false => rw [hMF hm2 hm]; simp
      rw [Bool.or_eq_true] at hChk
      rcases hChk with h1 | h2
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h1
        simp only [hAllF h1.1.1.1, ↓reduceIte, h1.1.1.2, beq_self_eq_true, Bool.true_and, h1.1.2, sSlotsSubFast, ← st_congr (fun g => sSlotsSubWith g sl89Lit) hT]
        exact h1.2
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h2
        simp only [hNotF h2.1.1.1, Bool.false_eq_true, ↓reduceIte, h2.1.1.2, beq_self_eq_true, Bool.true_and, h2.1.2, sSlotsSubFast, ← st_congr (fun g => sSlotsSubWith g (slWithCtrs sl169Inv)) hT]
        exact h2.2
    · have hStopF : (Nat.beq blkId 86 || Nat.beq blkId 169) = false := Bool.eq_false_iff.mpr hStop
      have hStopF' : (blkId == 86 || blkId == 169) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hStopF ⊢
        exact ⟨fun h => by subst h; simp at hStopF, fun h => by subst h; simp at hStopF⟩
      simp only [hStopF, Bool.false_eq_true, ↓reduceIte] at hChk
      cases n with
      | zero => cases hChk
      | succ n' =>
        simp only [eRunExit, hStopF', Bool.false_eq_true, ↓reduceIte]
        cases hblk : dec768BlocksTree.get? blkId with
        | none => simp only [hblk] at hChk; cases hChk
        | some blk =>
          simp only [hblk] at hChk
          cases hops : eStepOpsFast blk.ops (FastEnv.ofArgs eargs) t with
          | none => simp only [hops] at hChk; cases hChk
          | some p =>
            rcases p with ⟨fe', t'⟩; simp only [hops] at hChk
            obtain ⟨eenv', sl', hOps, hE', hT'⟩ := eStepOpsFast_sound (FastEnv.equiv_ofArgs eargs) hT hops
            have hget : ∀ i, fe'.getD i (.sv .any) = eenv'.getD i (.sv .any) := fun i => FastEnv.equiv_getD hE' i _
            have hmap : ∀ xs : List Nat, xs.map (fun i => fe'.getD i (.sv .any)) = xs.map (fun i => eenv'.getD i (.sv .any)) :=
              fun xs => List.map_congr_left fun i _ => hget i
            simp only [eStepBlock, hblk, hOps]
            cases ht : blk.term <;> rw [ht] at hChk <;> dsimp only at hChk ⊢
            · rw [hmap] at hChk; simp only [Option.bind_some]; exact eCheckExitTreeT_sound hm0 hm1 hm2 hT' hChk
            · rename_i c tBlk tArgs fBlk fArgs; rw [hget] at hChk; rw [hmap, hmap] at hChk
              cases hc : eenv'.getD c (.sv .any) with
              | sv sv =>
                rw [hc] at hChk
                cases sv with
                | val cv => cases cv with
                  | bool b => cases b <;> (simp only [Option.bind_some]; exact eCheckExitTreeT_sound hm0 hm1 hm2 hT' hChk)
                  | _ => cases hChk
                | _ => cases hChk
              | flag j neg =>
                rw [hc] at hChk; dsimp only at hChk ⊢
                have hMF' : ∀ {f v : Bool}, eFlagMatch (some v) f = true → v = f := fun {f v} hm => by
                  cases v <;> cases f <;> simp [eFlagMatch, Bool.beq] at hm ⊢
                have hRefl : ∀ b : Bool, eFlagMatch (some b) b = true := fun b => by cases b <;> rfl
                rcases j with _ | _ | _ <;> simp only [eFlagAt] at hChk ⊢
                · cases m0 with
                  | some v =>
                    have hv := hMF' hm0; subst hv; dsimp only at hChk
                    cases hvn : v ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                      exact eCheckExitTreeT_sound (hRefl v) hm1 hm2 hT' hChk
                  | none =>
                    simp only [Bool.and_eq_true] at hChk
                    cases f0
                    · cases hvn : false ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound (hRefl false) hm1 hm2 hT' hChk.1
                    · cases hvn : true ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound (hRefl true) hm1 hm2 hT' hChk.2
                · cases m1 with
                  | some v =>
                    have hv := hMF' hm1; subst hv; dsimp only at hChk
                    cases hvn : v ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                      exact eCheckExitTreeT_sound hm0 (hRefl v) hm2 hT' hChk
                  | none =>
                    simp only [Bool.and_eq_true] at hChk
                    cases f1
                    · cases hvn : false ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound hm0 (hRefl false) hm2 hT' hChk.1
                    · cases hvn : true ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound hm0 (hRefl true) hm2 hT' hChk.2
                · cases m2 with
                  | some v =>
                    have hv := hMF' hm2; subst hv; dsimp only at hChk
                    cases hvn : v ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                      exact eCheckExitTreeT_sound hm0 hm1 (hRefl v) hT' hChk
                  | none =>
                    simp only [Bool.and_eq_true] at hChk
                    cases f2
                    · cases hvn : false ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound hm0 hm1 (hRefl false) hT' hChk.1
                    · cases hvn : true ^^ neg <;> simp only [hvn, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hChk ⊢ <;>
                        exact eCheckExitTreeT_sound hm0 hm1 (hRefl true) hT' hChk.2
              | _ => rw [hc] at hChk; cases hChk
            all_goals cases hChk

private def checkExitAllFastBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (startBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) : Bool :=
  match sTrieOfSlots? (slWithRawCtrs inSlots) with
  | some t => eCheckExitTreeTBt bt none none none 4 startBlk (inArgs.map .sv) t
  | none => false

private def checkExitAllFast (startBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) : Bool :=
  checkExitAllFastBt dec768BlocksTree startBlk inArgs inSlots

private theorem checkExitAllFast_sound {startBlk : BlockId} {inArgs : List SVal} {inSlots : SSlots}
    (h : checkExitAllFast startBlk inArgs inSlots = true) : checkExitAll startBlk inArgs inSlots = true := by
  unfold checkExitAllFast checkExitAllFastBt at h
  cases ht : sTrieOfSlots? (slWithRawCtrs inSlots) with | none => simp [ht] at h | some t =>
  simp only [ht] at h
  have hCase : ∀ f0 f1 f2, checkExitCase startBlk inArgs inSlots f0 f1 f2 = true := fun f0 f1 f2 =>
    eCheckExitTreeT_sound rfl rfl rfl (sTrieEquiv_ofSlots? ht) h
  simp only [checkExitAll, List.all_cons, List.all_nil, hCase, Bool.and_self]

private theorem sSlotsCompat_of_trie {stEq : Nat → Nat → Bool} {initRow? : Option (Nat × Bool)} {slA slT : SSlots}
    (h : (sTrieOfSlots? slA).elim false (fun t => sSlotsCompatWith stEq initRow? (sTrieGet t) slT) = true) :
    sSlotsCompat stEq initRow? slA slT = true := by
  cases ht : sTrieOfSlots? slA with
  | none => simp [ht] at h
  | some t => simp only [ht, Option.elim_some] at h; rw [sSlotsCompat, ← st_congr (sSlotsCompatWith stEq initRow? · slT) (sTrieEquiv_ofSlots? ht)]; exact h

private theorem cert_exit_init : checkExitAll 164 a164Sym sl126Inv = true :=
  checkExitAllFast_sound (of_forceDec768 (P := fun bt => checkExitAllFastBt bt 164 a164Sym sl126Inv) (by decide +kernel))
private theorem cert_exit_refill : checkExitAll 221 a221Sym sl183Inv = true :=
  checkExitAllFast_sound (of_forceDec768 (P := fun bt => checkExitAllFastBt bt 221 a221Sym sl183Inv) (by decide +kernel))
private theorem cert_exit_compat_164 : sEnvCompat (fun a b => a == b && a != 12 && a != 13) none a164Sym a164Sym = true ∧ sSlotsCompat (fun a b => a == b && a != 12 && a != 13) none sl126Inv sl126Inv = true :=
  ⟨by decide +kernel, sSlotsCompat_of_trie (by decide +kernel)⟩
private theorem cert_exit_compat_221 : sEnvCompat (fun a b => a == b && a != 12 && a != 13) none a221Sym a221Sym = true ∧ sSlotsCompat (fun a b => a == b && a != 12 && a != 13) none sl183Inv sl183Inv = true :=
  ⟨by decide +kernel, sSlotsCompat_of_trie (by decide +kernel)⟩
private theorem cert_exit_compat_out :
    sEnvCompat (fun a b => a == b && a != 12) none a169Sym a169Sym = true ∧ sSlotsCompat (fun a b => a == b && a != 12) none (slWithCtrs sl169Inv) (slWithCtrs sl169Inv) = true ∧
    sEnvCompat (fun a b => (a == 0 && b == 0) || (a == 14 && b == 14)) none a86Sym a86Sym = true ∧ sSlotsCompat (fun a b => a == 0 && b == 0) none sl89Lit sl89Lit = true :=
  ⟨by decide +kernel, sSlotsCompat_of_trie (by decide +kernel), by decide +kernel, sSlotsCompat_of_trie (by decide +kernel)⟩

private theorem sSlotsMatch_withRawCtrs {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat} {stkBs : List (BitVec 8)} {sl : SSlots}
    (hSlots : SSlotsMatch sBases (stExitFn rho r extra c0 c1 c2) 0 stkBs sl)
    (hR0 : readW64 stkBs 19296 = BitVec.ofNat 64 c0) (hR1 : readW64 stkBs 19304 = BitVec.ofNat 64 c1) (hR2 : readW64 stkBs 19312 = BitVec.ofNat 64 c2) :
    SSlotsMatch sBases (stExitFn rho r extra c0 c1 c2) 0 stkBs (slWithRawCtrs sl) := by
  have hL : ∀ k < 3, S64ValMatch sBases (stExitFn rho r extra c0 c1 c2) 0#64 (sL 12 k) (BitVec.ofNat 64 (match k with | 0 => c0 | 1 => c1 | _ => c2)) := fun k hk => by
    simp only [S64ValMatch, evalS64, stExitFn, beq_self_eq_true, ↓reduceIte, ctrStOf, array_ofFn_getD _ _ (by omega : k < 25)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
  refine ⟨hSlots.1, fun p hp => ?_⟩
  by_cases h2 : p = 19312; · subst h2; rw [slWithRawCtrs, sSlotsGet_set64_eq, hR2]; exact hL 2 (by omega)
  rw [slWithRawCtrs] at hp ⊢; obtain ⟨_, hg2⟩ := sSlotsGet_set64_ne h2 hp; rw [hg2] at hp ⊢
  by_cases h1 : p = 19304; · subst h1; rw [sSlotsGet_set64_eq, hR1]; exact hL 1 (by omega)
  obtain ⟨_, hg1⟩ := sSlotsGet_set64_ne h1 hp; rw [hg1] at hp ⊢
  by_cases h0 : p = 19296; · subst h0; rw [sSlotsGet_set64_eq, hR0]; exact hL 0 (by omega)
  obtain ⟨_, hg0⟩ := sSlotsGet_set64_ne h0 hp; rw [hg0] at hp ⊢; exact hSlots.2 p hp

private theorem sEnvMatch_a86Of_of_a86Sym {sBases : Nat → BitVec 64} {rho : List (BitVec 8)} {r : Nat} {args86 : List Val}
    (h : SEnvMatch sBases (st89Of rho r) 0 a86Sym args86) : SEnvMatch sBases (st89Of rho r) 0 (a86Of r) args86 := by
  have h14_0 : (st89Of rho r 14).getD 0 0#64 = BitVec.ofNat 64 r := by simp [st89Of, rowMetaSt, array_ofFn_getD _ _ (by omega : 0 < 25)]
  have h14_1 : (st89Of rho r 14).getD 1 0#64 = BitVec.ofNat 64 (r + 1) := by simp [st89Of, rowMetaSt, array_ofFn_getD _ _ (by omega : 1 < 25)]
  have h1 := sEnvMatch_replaceAt 0 (vL 14 1) (vC (BitVec.ofNat 64 (r + 1))) (by decide) (fun v hv => by simp only [SValMatch, evalS64, h14_1] at hv ⊢; exact hv) h
  simpa [a86Sym, a86Of, vC, vPtr] using sEnvMatch_replaceAt 7 (vL 14 0) (vC (BitVec.ofNat 64 r)) rfl (fun v hv => by simp only [SValMatch, evalS64, h14_0] at hv ⊢; exact hv) h1

private theorem rowStFn_eq_of_ne13 (rho : List (BitVec 8)) (r extra c0 c1 c2 c0' c1' c2' : Nat) :
    ∀ a, a ≠ 13 → rowStFn rho r extra c0 c1 c2 a = rowStFn rho r extra c0' c1' c2' a
  | 13, h => absurd rfl h | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 14, _ | _ + 15, _ => rfl

private theorem exit_common_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (startBlk : BlockId) (inArgs : List SVal) (inSlots : SSlots) (hChk : checkExitAll startBlk inArgs inSlots = true)
    (hCompatA : sEnvCompat (fun a b => a == b && a != 12 && a != 13) none inArgs inArgs = true)
    (hCompatS : sSlotsCompat (fun a b => a == b && a != 12 && a != 13) none inSlots inSlots = true)
    (r extra c0Old c1Old c2Old c0 c1 c2 : Nat) (hc0 : c0 ≤ 271) (hc1 : c1 ≤ 271) (hc2 : c2 ≤ 271)
    {argsIn : List Val} {stkBsIn : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0Old c1Old c2Old) 0 inArgs argsIn)
    (hSlots : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0Old c1Old c2Old) 0 stkBsIn inSlots)
    (hR0 : readW64 stkBsIn 19296 = BitVec.ofNat 64 c0) (hR1 : readW64 stkBsIn 19304 = BitVec.ofNat 64 c1) (hR2 : readW64 stkBsIn 19312 = BitVec.ofNat 64 c2)
    (hDone : 256 ≤ c0 → 256 ≤ c1 → 256 ≤ c2 → ∀ args86 stkBs86,
      SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a86Of r) args86 →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs86 sl89Lit →
      (ptsTo (sBases 0) .full stkBs86 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 86 args86)
    (hMore : ¬ (256 ≤ c0 ∧ 256 ≤ c1 ∧ 256 ≤ c2) → ∀ args169 stkBs169,
      SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra (min c0 256) (min c1 256) (min c2 256)) 0 a169Sym args169 →
      SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra (min c0 256) (min c1 256) (min c2 256)) 0 stkBs169 (slWithCtrs sl169Inv) →
      (ptsTo (sBases 0) .full stkBs169 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 169 args169) :
    (ptsTo (sBases 0) .full stkBsIn ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump startBlk argsIn := by
  let rho := (dkBs.drop 2304).take 32
  have hEqIn : ∀ a b, (a == b && a != 12 && a != 13) = true → rowStFn rho r extra c0Old c1Old c2Old a = stExitFn rho r extra c0 c1 c2 b := fun a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; rcases h with ⟨⟨rfl, h12⟩, h13⟩
    simp only [stExitFn, beq_eq_false_iff_ne.mpr h12, Bool.false_eq_true, ↓reduceIte]; exact rowStFn_eq_of_ne13 rho r extra c0Old c1Old c2Old _ _ _ a h13
  have hArgsE : EEnvMatch sBases rho r extra c0 c1 c2 (inArgs.map .sv) argsIn := by
    have hLift : ∀ {xs vs}, SEnvMatch sBases (stExitFn rho r extra c0 c1 c2) 0 xs vs → EEnvMatch sBases rho r extra c0 c1 c2 (xs.map .sv) vs :=
      fun h => by induction h with | nil => exact .nil | cons ha _ ih => exact .cons ha ih
    exact hLift (sEnvMatch_of_compat (dkBs := dkBs) hEqIn (fun _ _ h => by cases h) hCompatA hArgs)
  have hSlotsE := sSlotsMatch_withRawCtrs (sSlotsMatch_of_compat (dkBs := dkBs) hEqIn (fun _ _ h => by cases h) hCompatS hSlots) hR0 hR1 hR2
  have hCase : checkExitCase startBlk inArgs inSlots (decide (256 ≤ c0)) (decide (256 ≤ c1)) (decide (256 ≤ c2)) = true := by
    unfold checkExitAll at hChk; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hChk
    cases decide (256 ≤ c0) <;> cases decide (256 ≤ c1) <;> cases decide (256 ≤ c2) <;> simp_all
  unfold checkExitCase at hCase
  cases hRun : eRunExit (decide (256 ≤ c0)) (decide (256 ≤ c1)) (decide (256 ≤ c2)) 4 startBlk (inArgs.map .sv) (slWithRawCtrs inSlots) with
  | none => rw [hRun] at hCase; cases hCase
  | some res =>
    rcases res with ⟨tgt, outEArgs, outSlots⟩; rw [hRun] at hCase
    refine jump_of_eRunExit hCtx hClosed hc0 hc1 hc2 4 hRun hArgsE hSlotsE fun vs stkBs' hA hS => ?_
    by_cases hall : 256 ≤ c0 ∧ 256 ≤ c1 ∧ 256 ≤ c2
    · rw [show (decide (256 ≤ c0) && decide (256 ≤ c1) && decide (256 ≤ c2)) = true by simp [hall.1, hall.2.1, hall.2.2]] at hCase
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hCase; rcases hCase with ⟨⟨rfl, hAEq⟩, hSSub⟩; rw [listEqBy_sound sValBeq_sound hAEq] at hA
      have hEq86 : ∀ a b, ((a == 0 && b == 0) || (a == 14 && b == 14)) = true → stExitFn rho r extra c0 c1 c2 a = st89Of rho r b := fun _ _ h => by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hEq0 : ∀ a b, (a == 0 && b == 0) = true → stExitFn rho r extra c0 c1 c2 a = st89Of rho r b := fun _ _ h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      exact hDone hall.1 hall.2.1 hall.2.2 vs stkBs' (sEnvMatch_a86Of_of_a86Sym (sEnvMatch_of_compat (dkBs := dkBs) hEq86 (fun _ _ h => by cases h) cert_exit_compat_out.2.2.1 hA))
        (sSlotsMatch_of_compat (dkBs := dkBs) hEq0 (fun _ _ h => by cases h) cert_exit_compat_out.2.2.2 (sSlotsMatch_of_sub (sSlotsSubFast_sound hSSub) hS))
    · rw [show (decide (256 ≤ c0) && decide (256 ≤ c1) && decide (256 ≤ c2)) = false by by_cases h0 : 256 ≤ c0 <;> by_cases h1 : 256 ≤ c1 <;> by_cases h2 : 256 ≤ c2 <;> simp_all] at hCase
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hCase; rcases hCase with ⟨⟨rfl, hAEq⟩, hSSub⟩; rw [listEqBy_sound sValBeq_sound hAEq] at hA
      have hEqOut : ∀ a b, (a == b && a != 12) = true → stExitFn rho r extra c0 c1 c2 a = rowStFn rho r extra (min c0 256) (min c1 256) (min c2 256) b := fun _ _ h => by
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h; rcases h with ⟨rfl, h12⟩; simp only [stExitFn, beq_eq_false_iff_ne.mpr h12, Bool.false_eq_true, ↓reduceIte]
      exact hMore hall vs stkBs' (sEnvMatch_of_compat (dkBs := dkBs) hEqOut (fun _ _ h => by cases h) cert_exit_compat_out.1 hA)
        (sSlotsMatch_of_compat (dkBs := dkBs) hEqOut (fun _ _ h => by cases h) cert_exit_compat_out.2.1 (sSlotsMatch_of_sub (sSlotsSubFast_sound hSSub) hS))

end ExitClamp

/-! ### Section 4e: Coinductive Divergence & Row Loop Composition (`b85_diverge_ok`) -/

section DivLoop

open CryptoGames.MLKEM (Shake128SeedTerminates Shake128MatrixTerminates Mlkem768DecapsTerminates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (parseRej12Candidates_shake128_mono)

private def RowTerm3 (rho : List (BitVec 8)) (r : Nat) : Prop := ∀ col < 3, Shake128SeedTerminates (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col])

private def RowCtrsInv (rho : List (BitVec 8)) (r nBlk c0 c1 c2 : Nat) : Prop :=
  RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 0]) nBlk)).length c0 ∧
  RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 1]) nBlk)).length c1 ∧
  RejCtrInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 2]) nBlk)).length c2

private theorem false_of_not_rowTerm3_ge256 {rho : List (BitVec 8)} {r extra c0 c1 c2 : Nat}
    (hdiv : ¬ RowTerm3 rho r) (hI : RowCtrsInv rho r (extra + 3) c0 c1 c2) (hc0 : 256 ≤ c0) (hc1 : 256 ≤ c1) (hc2 : 256 ≤ c2) : False := by
  apply hdiv; intro col hcol; obtain rfl | rfl | rfl : col = 0 ∨ col = 1 ∨ col = 2 := by omega
  · exact ⟨extra, by have := hI.1.1; omega⟩
  · exact ⟨extra, by have := hI.2.1.1; omega⟩
  · exact ⟨extra, by have := hI.2.2.1; omega⟩

private theorem rowTerm3_maxWit {rho : List (BitVec 8)} {r : Nat} (ht : RowTerm3 rho r) :
    ∃ W : Nat, ∀ col < 3, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (W + 3))).length := by
  obtain ⟨w0, hw0⟩ := ht 0 (by omega); obtain ⟨w1, hw1⟩ := ht 1 (by omega); obtain ⟨w2, hw2⟩ := ht 2 (by omega)
  refine ⟨max w0 (max w1 w2), fun col hcol => ?_⟩
  obtain rfl | rfl | rfl : col = 0 ∨ col = 1 ∨ col = 2 := by omega
  · exact Nat.le_trans hw0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans hw2 (parseRej12Candidates_shake128_mono (by omega))

private theorem refill_iter_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (r extra c0 c1 c2 : Nat) {args169 : List Val} {stkBs169 : List (BitVec 8)}
    (hA : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 a169Sym args169)
    (hS : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs169 (slWithCtrs sl169Inv))
    (hI : RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 3) c0 c1 c2)
    (hDone : ∀ k0 k1 k2, RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 1 + 3) k0 k1 k2 → 256 ≤ k0 → 256 ≤ k1 → 256 ≤ k2 →
      ∀ args86 stkBs86, SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a86Of r) args86 →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs86 sl89Lit → (ptsTo (sBases 0) .full stkBs86 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 86 args86)
    (hMore : ∀ k0 k1 k2, RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 1 + 3) k0 k1 k2 → ¬ (256 ≤ k0 ∧ 256 ≤ k1 ∧ 256 ≤ k2) →
      ∀ args169' stkBs169', SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r (extra + 1) (min k0 256) (min k1 256) (min k2 256)) 0 a169Sym args169' →
      SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r (extra + 1) (min k0 256) (min k1 256) (min k2 256)) 0 stkBs169' (slWithCtrs sl169Inv) →
      (ptsTo (sBases 0) .full stkBs169' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 169 args169') :
    (ptsTo (sBases 0) .full stkBs169 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpBlockStep arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit jump 169 args169 := by
  refine b169_to_b183_ok hCtx hClosed r extra c0 c1 c2 hA hS fun args183 stkBs183 hA183 hS183 hSh hR0 hR1 hR2 => ?_
  refine rej_cols_refill_ok hClosed hCtx.stk_nw r extra c0 c1 c2 hA183 hS183 hSh hR0 hR1 hR2 hI.1 hI.2.1 hI.2.2 fun args221 stkBs221 k0 k1 k2 hA221 hS221 hC0 hC1 hC2 hJ0 hJ1 hJ2 => ?_
  have hJ : RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 1 + 3) k0 k1 k2 := ⟨by simpa [Nat.add_assoc] using hJ0, by simpa [Nat.add_assoc] using hJ1, by simpa [Nat.add_assoc] using hJ2⟩
  exact exit_common_ok hCtx hClosed 221 a221Sym sl183Inv cert_exit_refill cert_exit_compat_221.1 cert_exit_compat_221.2
    r (extra + 1) c0 c1 c2 k0 k1 k2 hJ0.2 hJ1.2 hJ2.2 hA221 hS221 hC0 hC1 hC2 (hDone k0 k1 k2 hJ) (hMore k0 k1 k2 hJ)

private theorem div_row_loop_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (r : Nat) (hdiv : ¬ RowTerm3 ((dkBs.drop 2304).take 32) r)
    {extra c0 c1 c2 : Nat} {args169 : List Val} {stkBs169 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 a169Sym args169)
    (hSlots : SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs169 (slWithCtrs sl169Inv))
    (hI : RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 3) c0 c1 c2) :
    (ptsTo (sBases 0) .full stkBs169 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit 169 args169 := by
  let rho := (dkBs.drop 2304).take 32
  let Inv : List Val → SepProp := fun vs => ∃ₛ (st : Nat × Nat × Nat × Nat × List (BitVec 8)),
    ⌜SEnvMatch sBases (rowStFn rho r st.1 st.2.1 st.2.2.1 st.2.2.2.1) 0 a169Sym vs ∧
     SSlotsMatch sBases (rowStFn rho r st.1 st.2.1 st.2.2.1 st.2.2.2.1) 0 st.2.2.2.2 (slWithCtrs sl169Inv) ∧
     RowCtrsInv rho r (st.1 + 3) st.2.1 st.2.2.1 st.2.2.2.1⌝ ∗ ptsTo (sBases 0) .full st.2.2.2.2 ∗ SampleRoSep sBases dqDk dkBs ∗ F
  have hMk : ∀ ex k0 k1 k2 sBs vs, SEnvMatch sBases (rowStFn rho r ex k0 k1 k2) 0 a169Sym vs → SSlotsMatch sBases (rowStFn rho r ex k0 k1 k2) 0 sBs (slWithCtrs sl169Inv) →
      RowCtrsInv rho r (ex + 3) k0 k1 k2 → (ptsTo (sBases 0) .full sBs ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ Inv vs := fun ex k0 k1 k2 sBs _ ha hs hi => by
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (ex, k0, k1, k2, sBs))
    exact AtomSep.pure_sepConj_intro_left ⟨ha, hs, hi⟩ (AtomSep.Entails.refl _)
  refine (hMk extra c0 c1 c2 stkBs169 args169 hArgs hSlots hI).trans
    (ProofLib.V4.wpBlockPartial_loop arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit 169 Inv (fun jump hLoop _ hClosed vs => ?_) args169)
  refine AtomSep.sepExists_elim fun ⟨ex, k0, k1, k2, sBs⟩ => AtomSep.pure_sepConj_elim_left fun ⟨hA, hS, hJ⟩ =>
    refill_iter_ok hCtx hClosed r ex k0 k1 k2 hA hS hJ
      (fun _ _ _ hJ' g0 g1 g2 _ _ _ _ => False.elim (false_of_not_rowTerm3_ge256 hdiv hJ' g0 g1 g2))
      (fun k0' k1' k2' hJ' _ a' s' ha' hs' => (hMk (ex + 1) (min k0' 256) (min k1' 256) (min k2' 256) s' a' ha' hs' ⟨rejCtrInv_of_clamped hJ'.1, rejCtrInv_of_clamped hJ'.2.1, rejCtrInv_of_clamped hJ'.2.2⟩).trans (hLoop a'))

private theorem term_row_loop_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump) (r W : Nat)
    (hW : ∀ col < 3, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (W + 3))).length) (rem : Nat) :
    ∀ {extra c0 c1 c2 : Nat} {args169 : List Val} {stkBs169 : List (BitVec 8)}, W ≤ extra + rem →
    SEnvMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 a169Sym args169 →
    SSlotsMatch sBases (rowStFn ((dkBs.drop 2304).take 32) r extra c0 c1 c2) 0 stkBs169 (slWithCtrs sl169Inv) →
    RowCtrsInv ((dkBs.drop 2304).take 32) r (extra + 3) c0 c1 c2 →
    (∀ args86 stkBs86, SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a86Of r) args86 →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs86 sl89Lit → (ptsTo (sBases 0) .full stkBs86 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 86 args86) →
    (ptsTo (sBases 0) .full stkBs169 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 169 args169 := by
  induction rem with
  | zero =>
    intro extra c0 c1 c2 args169 stkBs169 hle hA hS hI hDone
    refine (refill_iter_ok hCtx hClosed r extra c0 c1 c2 hA hS hI (fun _ _ _ _ _ _ _ => hDone) (fun k0 k1 k2 hJ hNotAll _ _ _ _ => False.elim <| hNotAll ?_)).trans (hClosed 169 args169)
    have hge : ∀ col < 3, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (((dkBs.drop 2304).take 32) ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 col]) (extra + 1 + 3))).length :=
      fun col hcol => Nat.le_trans (hW col hcol) (parseRej12Candidates_shake128_mono (by omega))
    have e0 := hJ.1.1; have e1 := hJ.2.1.1; have e2 := hJ.2.2.1; have g0 := hge 0 (by omega); have g1 := hge 1 (by omega); have g2 := hge 2 (by omega); omega
  | succ rem' ih =>
    intro extra c0 c1 c2 args169 stkBs169 hle hA hS hI hDone
    exact (refill_iter_ok hCtx hClosed r extra c0 c1 c2 hA hS hI (fun _ _ _ _ _ _ _ => hDone)
      (fun k0 k1 k2 hJ _ a' s' ha' hs' => ih (by omega) ha' hs' ⟨rejCtrInv_of_clamped hJ.1, rejCtrInv_of_clamped hJ.2.1, rejCtrInv_of_clamped hJ.2.2⟩ hDone)).trans (hClosed 169 args169)

private theorem term_row_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {jump : BlockId → List Val → SepProp}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (hClosed : JumpClosed envCtx cfg ab post tailPost onExit jump)
    (r : Nat) (hr : r < 2) (ht : RowTerm3 ((dkBs.drop 2304).take 32) r) {args89 : List Val} {stkBs89 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a89Of r) args89)
    (hSlots : SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs89 sl89Lit)
    (hCont : ∀ args89' stkBs89', SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) (r + 1)) 0 (a89Of (r + 1)) args89' →
      SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) (r + 1)) 0 stkBs89' sl89Lit → (ptsTo (sBases 0) .full stkBs89' ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 89 args89') :
    (ptsTo (sBases 0) .full stkBs89 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢ jump 89 args89 := by
  obtain ⟨W, hW⟩ := rowTerm3_maxWit ht
  refine b89_to_b126_ok hCtx hClosed r (by omega) hArgs hSlots fun a126 s126 hA126 hS126 hSh hR0 hR1 hR2 => ?_
  refine rej_cols_init_ok hClosed hCtx.stk_nw r hA126 hS126 hSh hR0 hR1 hR2 fun a164 s164 c0 c1 c2 hA164 hS164 hC0 hC1 hC2 hI0 hI1 hI2 => ?_
  exact exit_common_ok hCtx hClosed 164 a164Sym sl126Inv cert_exit_init cert_exit_compat_164.1 cert_exit_compat_164.2
    r 0 0 0 0 c0 c1 c2 hI0.2 hI1.2 hI2.2 hA164 hS164 hC0 hC1 hC2
    (fun _ _ _ a86 s86 hA86 hS86 => b86_to_b89_ok hCtx hClosed r hr hA86 hS86 hCont)
    (fun _ a169 s169 hA169 hS169 => term_row_loop_ok hCtx hClosed r W hW W (by omega) hA169 hS169 ⟨rejCtrInv_of_clamped hI0, rejCtrInv_of_clamped hI1, rejCtrInv_of_clamped hI2⟩
      (fun a86 s86 hA86 hS86 => b86_to_b89_ok hCtx hClosed r hr hA86 hS86 hCont))

private theorem b89_diverge_row_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkBs : List (BitVec 8)} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkBs) (r : Nat) (hr : r < 3) (hdiv : ¬ RowTerm3 ((dkBs.drop 2304).take 32) r)
    {args89 : List Val} {stkBs89 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 (a89Of r) args89)
    (hSlots : SSlotsMatch sBases (st89Of ((dkBs.drop 2304).take 32) r) 0 stkBs89 sl89Lit) :
    (ptsTo (sBases 0) .full stkBs89 ∗ SampleRoSep sBases dqDk dkBs ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit 89 args89 := by
  have hClosed : JumpClosed envCtx cfg ab post tailPost onExit (wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit) :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit b vs
  refine b89_to_b126_ok hCtx hClosed r hr hArgs hSlots fun a126 s126 hA126 hS126 hSh hR0 hR1 hR2 => ?_
  refine rej_cols_init_ok hClosed hCtx.stk_nw r hA126 hS126 hSh hR0 hR1 hR2 fun a164 s164 c0 c1 c2 hA164 hS164 hC0 hC1 hC2 hI0 hI1 hI2 => ?_
  exact exit_common_ok hCtx hClosed 164 a164Sym sl126Inv cert_exit_init cert_exit_compat_164.1 cert_exit_compat_164.2
    r 0 0 0 0 c0 c1 c2 hI0.2 hI1.2 hI2.2 hA164 hS164 hC0 hC1 hC2
    (fun g0 g1 g2 _ _ _ _ => False.elim (false_of_not_rowTerm3_ge256 (extra := 0) hdiv ⟨hI0, hI1, hI2⟩ g0 g1 g2))
    (fun _ a169 s169 hA169 hS169 => div_row_loop_ok hCtx r hdiv hA169 hS169 ⟨rejCtrInv_of_clamped hI0, rejCtrInv_of_clamped hI1, rejCtrInv_of_clamped hI2⟩)

private theorem b85_diverge_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sBases : Nat → BitVec 64} {dqDk : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {F : SepProp}
    (hCtx : SampleCtx envCtx ab sBases dkVec.toList) (hdiv : ¬ Mlkem768DecapsTerminates dkVec)
    {args85 : List Val} {stkBs85 : List (BitVec 8)}
    (hArgs : SEnvMatch sBases (st89Of ((dkVec.toList.drop 2304).take 32) 0) 0 a85Init args85)
    (hSlots : SSlotsMatch sBases (st89Of ((dkVec.toList.drop 2304).take 32) 0) 0 stkBs85 sl85Init) :
    (ptsTo (sBases 0) .full stkBs85 ∗ SampleRoSep sBases dqDk dkVec.toList ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit 85 args85 := by
  have hClosed : JumpClosed envCtx cfg ab post tailPost onExit (wpBlockPartial arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit) :=
    fun b vs => ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased envCtx cfg mlkemV5Decaps768_l1 ab post tailPost onExit b vs
  let rho := (dkVec.toList.drop 2304).take 32
  have hNotAllRows : ¬ (RowTerm3 rho 0 ∧ RowTerm3 rho 1 ∧ RowTerm3 rho 2) := fun ⟨hr0, hr1, hr2⟩ => by
    apply hdiv; intro i j hi hj; rw [List.take_of_length_le (by simp [rho] : rho.length ≤ 32)]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact hr0 j hj
    · exact hr1 j hj
    · exact hr2 j hj
  refine b85_to_b89_ok hCtx hClosed hArgs hSlots fun a0 s0 hA0 hS0 => ?_
  by_cases h0 : RowTerm3 rho 0
  · refine term_row_ok hCtx hClosed 0 (by omega) h0 hA0 hS0 fun a1 s1 hA1 hS1 => ?_
    by_cases h1 : RowTerm3 rho 1
    · exact term_row_ok hCtx hClosed 1 (by omega) h1 hA1 hS1 fun a2 s2 hA2 hS2 => b89_diverge_row_ok hCtx 2 (by omega) (fun ht2 => hNotAllRows ⟨h0, h1, ht2⟩) hA2 hS2
    · exact b89_diverge_row_ok hCtx 1 (by omega) h1 hA1 hS1
  · exact b89_diverge_row_ok hCtx 0 (by omega) h0 hA0 hS0
end DivLoop

/-! ## Section 5: Top-Level V5 Partial ABI Bridges & `step_decaps_diverge_execAt_of_onStop` -/

public instance instSepNoStopDecaps768LoadedCtx (pl : LinkPlacement) :
    SepNoStop (Decaps768LoadedCtx pl) := by
  unfold Decaps768LoadedCtx ConstantTimeOpsCtx
    LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeSelect.IsNonZeroCtx
    LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.KeccakNeonLoadedCtx
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768RodataCtx
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768Rodata8Ctx
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768RodataMisc16Ctx
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768RodataCbdCtx
  infer_instance

section TopBridge

open AtomSep.ObjLink (roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (fnSpecAt_of_abiCallOk_conseq)
open ProofLib.Arm64.V4 (frameChunksAb frameChunksNoLocalAllocas arm64CalleeHasJump26
  frameChunksTopNonAllocaBytes arm64TailTop_of_all_not_jump26)

private def dfracHalveLocal : Dfrac → Dfrac
  | .own q => .own q.div2
  | .discarded => .discarded

private theorem ptsTo_dfracHalveLocal (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ptsTo addr (dfracHalveLocal dq) bs ∗ ptsTo addr (dfracHalveLocal dq) bs := by
  cases dq with
  | discarded => exact AtomSep.Entails.of_eq (AtomSep.pers_dup _)
  | own q => exact AtomSep.Entails.of_eq (AtomSep.ptsTo_halve addr q bs)

private theorem abiCallOk_conseq_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : AtomSep.ABI.V2.CallSpec}
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed)
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ |==> abi.pre rb)
    (hpost : ∀ rb rb', AtomSep.CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hok : AbiCallOk onExit entry ctx abi spec.sig.flavor) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  apply fnSpecAt_of_abiCallOk
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp (Nat.le_trans hstack hcap)
  refine AtomSep.Reaches.bupd_left ?_ (AtomSep.Reaches.conseq (AtomSep.Entails.refl _) (fun pc' => ?_) h1)
  · refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (hpre rb)))).trans ?_
    refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))).trans ?_
    refine (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans ?_
    exact AtomSep.bupd_frame_l _ _
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_elim fun rb' => ?_)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    refine AtomSep.pure_sepConj_elim_left fun hcs => ?_
    exact AtomSep.pure_sepConj_intro_left hcs (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (hpost rb rb' hcs)))

private theorem abiFlavor_eq_of_beq {a b : AtomSep.AbiFlavor} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem stackMatchesSegs_prepend {sOff sLen hi : Nat} {bs1 bs2 : List (BitVec 8)}
    (hbs1 : bs1.length = sLen) :
    ∀ {lo' : Nat} {ss : List StackSeg},
      segsContig lo' ss hi → sOff + sLen ≤ lo' →
      stackMatchesSegs (sOff + sLen) bs2 ss → stackMatchesSegs sOff (bs1 ++ bs2) ss
  | _, [], _, _, _ => trivial
  | lo', s :: tl, hc, hge, hm => by
    have hSlice : ∀ off len, sOff + sLen ≤ off →
        ((bs1 ++ bs2).drop (off - sOff)).take len = (bs2.drop (off - (sOff + sLen))).take len := by
      intro off len hoff
      have hle : bs1.length ≤ off - sOff := by omega
      rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append, hbs1,
        show off - sOff - sLen = off - (sOff + sLen) by omega]
    cases s with
    | uninit o l =>
      rcases hc with ⟨rfl, _, hr⟩; simp only [stackMatchesSegs] at hm ⊢
      exact stackMatchesSegs_prepend hbs1 hr (by omega) hm
    | zero o l =>
      rcases hc with ⟨rfl, _, hr⟩; simp only [stackMatchesSegs] at hm ⊢; rcases hm with ⟨h1, h2⟩
      exact ⟨by rw [hSlice o l hge]; exact h1, stackMatchesSegs_prepend hbs1 hr (by omega) h2⟩
    | init o l b =>
      rcases hc with ⟨rfl, _, _, hr⟩; simp only [stackMatchesSegs] at hm ⊢; rcases hm with ⟨h1, h2⟩
      exact ⟨by rw [hSlice o l hge]; exact h1, stackMatchesSegs_prepend hbs1 hr (by omega) h2⟩

private theorem reaches_materialize_stackSegs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → SepProp} (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg} {R : SepProp},
      segsContig lo segs hi → hi - lo ≤ 2 ^ 64 →
      (∀ bs : List (BitVec 8), bs.length = hi - lo → stackMatchesSegs lo bs segs →
        Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 lo) .full bs ∗ R) post) →
      Reaches onExit pc (interpStackSegs base segs ∗ R) post
  | _, _, [], _, hC, _, hCont => by
    subst hC
    exact AtomSep.Reaches.conseq (AtomSep.Entails.of_eq (by simp only [interpStackSegs, AtomSep.ptsTo_nil]))
      (fun _ => AtomSep.Entails.refl _) (hCont [] (by simp) trivial)
  | _, hi, .uninit sOff sLen :: rest, R, hC, hBnd, hCont => by
    rcases hC with ⟨rfl, _, hRest⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hRest
    simp only [interpStackSegs, StackSeg.interp]
    rw [show ((ptsToUninit (base + BitVec.ofNat 64 sOff) sLen ∗ interpStackSegs base rest) ∗ R) =
        (ptsToUninit (base + BitVec.ofNat 64 sOff) sLen ∗ (interpStackSegs base rest ∗ R)) by sep_perm]
    refine AtomSep.Reaches.materialize_uninit (base + BitVec.ofNat 64 sOff) sLen fun bs1 hbs1 => ?_
    rw [show (ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ (interpStackSegs base rest ∗ R)) =
        (interpStackSegs base rest ∗ (ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ R)) by sep_perm]
    refine reaches_materialize_stackSegs base hRest (by omega) fun bs2 hbs2 hm2 => ?_
    have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (bs1 ++ bs2) =
        (ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs2) := by
      rw [AtomSep.ptsTo_append (by simp [hbs1, hbs2]; omega), hbs1, bv64_add_ofNat_add]
    exact AtomSep.Reaches.conseq (AtomSep.Entails.of_eq (by rw [hApp]; sep_perm)) (fun _ => AtomSep.Entails.refl _)
      (hCont (bs1 ++ bs2) (by simp [hbs1, hbs2]; omega) (by simp only [stackMatchesSegs]; exact stackMatchesSegs_prepend hbs1 hRest (Nat.le_refl _) hm2))
  | _, hi, .zero sOff sLen :: rest, R, hC, hBnd, hCont => by
    rcases hC with ⟨rfl, _, hRest⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hRest
    simp only [interpStackSegs, StackSeg.interp]
    rw [show ((ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗ interpStackSegs base rest) ∗ R) =
        (interpStackSegs base rest ∗ (ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗ R)) by sep_perm]
    refine reaches_materialize_stackSegs base hRest (by omega) fun bs2 hbs2 hm2 => ?_
    have hbs1 : (List.replicate sLen 0#8).length = sLen := List.length_replicate
    have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8 ++ bs2) =
        (ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗ ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs2) := by
      rw [AtomSep.ptsTo_append (by simp [hbs1, hbs2]; omega), hbs1, bv64_add_ofNat_add]
    exact AtomSep.Reaches.conseq (AtomSep.Entails.of_eq (by rw [hApp]; sep_perm)) (fun _ => AtomSep.Entails.refl _)
      (hCont (List.replicate sLen 0#8 ++ bs2) (by simp [hbs1, hbs2]; omega) ⟨by simp, stackMatchesSegs_prepend hbs1 hRest (Nat.le_refl _) hm2⟩)
  | _, hi, .init sOff sLen bs1 :: rest, R, hC, hBnd, hCont => by
    rcases hC with ⟨rfl, hbs1, _, hRest⟩; have hLe := MlKemV5SymEngine.segsContig_end_le hRest
    simp only [interpStackSegs, StackSeg.interp]
    rw [show ((ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ interpStackSegs base rest) ∗ R) =
        (interpStackSegs base rest ∗ (ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ R)) by sep_perm]
    refine reaches_materialize_stackSegs base hRest (by omega) fun bs2 hbs2 hm2 => ?_
    have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (bs1 ++ bs2) =
        (ptsTo (base + BitVec.ofNat 64 sOff) .full bs1 ∗ ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs2) := by
      rw [AtomSep.ptsTo_append (by simp [hbs1, hbs2]; omega), hbs1, bv64_add_ofNat_add]
    exact AtomSep.Reaches.conseq (AtomSep.Entails.of_eq (by rw [hApp]; sep_perm)) (fun _ => AtomSep.Entails.refl _)
      (hCont (bs1 ++ bs2) (by simp [hbs1, hbs2]; omega) ⟨by simp [hbs1], stackMatchesSegs_prepend hbs1 hRest (Nat.le_refl _) hm2⟩)

private def msMemcpySegsV4Spec (dq : Dfrac) (segs : List StackSeg) (base : BitVec 64)
    (offDst : Nat) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
      ⌜dst = base + BitVec.ofNat 64 offDst ∧ len = BitVec.ofNat 64 srcBs.length ∧
       segsContig 0 segs 25792 ∧ offDst + srcBs.length ≤ 25792 ∧ base.toNat + 25792 ≤ 2 ^ 64⌝ ∗
      ptsTo src dq srcBs ∗ interpStackSegs base segs
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [r] =>
      match r, args with
      | .int .w64 ret, [.int .w64 dst, .int .w64 src, .int .w64 _] =>
        ⌜ret = dst⌝ ∗ ptsTo src dq srcBs ∗
        AtomSep.sepExists fun bs : List (BitVec 8) =>
          ⌜bs.length = 25792 ∧ stackMatchesSegs 0 bs segs⌝ ∗
          ptsTo base .full (updateBytes bs offDst srcBs)
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private theorem decapsCtx_memcpy_segs_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dq : Dfrac) (segs : List StackSeg) (base : BitVec 64)
    (offDst : Nat) (srcBs : List (BitVec 8)) :
    Decaps768LoadedCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "memcpy")
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 0, flavor := .sysv }
          (msMemcpySegsV4Spec dq segs base offDst srcBs)) := by
  apply fnSpecAt_of_abiCallOk; rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  simp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec,
    AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read,
    AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact, List.map_cons, List.map_nil, msMemcpySegsV4Spec]
  rw [show (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ⌜rb.x0 = base + BitVec.ofNat 64 offDst ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
       segsContig 0 segs 25792 ∧ offDst + srcBs.length ≤ 25792 ∧ base.toNat + 25792 ≤ 2 ^ 64⌝ ∗
      ptsTo rb.x1 dq srcBs ∗ interpStackSegs base segs) =
      (⌜rb.x0 = base + BitVec.ofNat 64 offDst ∧ rb.x2 = BitVec.ofNat 64 srcBs.length ∧
       segsContig 0 segs 25792 ∧ offDst + srcBs.length ≤ 25792 ∧ base.toNat + 25792 ≤ 2 ^ 64⌝ ∗
       (interpStackSegs base segs ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x1 dq srcBs))) by sep_perm]
  refine AtomSep.Reaches.pure_left fun ⟨hdst, hlen, hContig, hoff, hnw⟩ =>
    reaches_materialize_stackSegs base hContig (by decide) fun bs hbs hmatch => ?_
  simp only [BitVec.add_zero]
  have hSplit1 := ptsTo_split_slice (base := base) (dq := .full) (bs := bs) (off := offDst) (len := srcBs.length) (by omega) (by omega)
  have hOk := decapsCtx_memcpy_ok (onExit := onExit) hpl dq ((bs.drop offDst).take srcBs.length) srcBs
  rw [AbiCallOk.def_iff] at hOk
  refine AtomSep.Reaches.conseq ?_ (fun pc' => ?_) (AtomSep.Reaches.frame
    (ptsTo base .full (bs.take offDst) ∗ ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)))
    (hOk rb cap hsp (by simp [memcpySpec])))
  · simp only [memcpySpec]; rw [hSplit1, ← hdst]
    have hx2 : rb.x2.toNat = srcBs.length := by rw [hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hx0nw : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hdst, hx2]; exact bv64_add_noWrap hnw hoff
    rw [show (ptsTo base .full (bs.take offDst) ∗ ptsTo rb.x0 .full ((bs.drop offDst).take srcBs.length) ∗
        ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length))) ∗
        Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x1 dq srcBs =
        (ptsTo rb.x1 dq srcBs ∗ (ptsTo base .full (bs.take offDst) ∗ ptsTo rb.x0 .full ((bs.drop offDst).take srcBs.length) ∗
         ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)) ∗
         Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap)) by sep_perm]
    refine (AtomSep.sepConj_mono_left _ (shallow_ptsTo_noWrap rb.x1 dq srcBs)).trans ?_
    rw [AtomSep.sepConj_assoc]
    exact AtomSep.pure_sepConj_elim_left fun hx1nw =>
      (AtomSep.pure_sepConj_intro_left (φ := ((bs.drop offDst).take srcBs.length).length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
        ⟨by simp [hbs, hx2]; omega, hx2.symm, hx0nw, by rw [hx2]; exact hx1nw⟩ (AtomSep.Entails.refl _)).trans (AtomSep.Entails.of_eq (by sep_perm))
  · simp only [memcpySpec]
    rw [show ((⌜pc' = rb.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ∗
        (ptsTo base .full (bs.take offDst) ∗ ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)))) =
        (⌜pc' = rb.x30⌝ ∗ (AtomSep.sepExists fun rb' => ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ∗
         (ptsTo base .full (bs.take offDst) ∗ ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)))) by sep_perm]
    refine AtomSep.sepConj_mono_right _ ((AtomSep.Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)).trans (AtomSep.sepExists_elim fun rb' =>
      AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb')))
    rw [show ((⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ∗
        (ptsTo base .full (bs.take offDst) ∗ ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)))) =
        (⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x1 dq srcBs ∗
         (ptsTo base .full (bs.take offDst) ∗ ptsTo rb.x0 .full srcBs ∗
          ptsTo (base + BitVec.ofNat 64 (offDst + srcBs.length)) .full (bs.drop (offDst + srcBs.length)))) by sep_perm]
    refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))))
    rw [hdst, ptsTo_merge_slice (by omega) (by omega) rfl]
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    exact AtomSep.pure_sepConj_intro_left ⟨by omega, hmatch⟩ (AtomSep.Entails.refl _)

private def decapsNeonSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
  | none =>
    match mlkemV5Decaps768_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private def decapsNeonEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := decapsNeonSymAddr pl
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ dq dstBs srcBs, spec = msMemcpyV4Spec dq dstBs srcBs) ∨
    (sym = 0 ∧ ccId = 1 ∧ ∃ dq segs base offDst srcBs, spec = msMemcpySegsV4Spec dq segs base offDst srcBs) ∨
    (sym = 1 ∧ ccId = 1 ∧ ∃ oldBs, spec = msMemsetV4Spec oldBs) ∨
    (sym = 10 ∧ ccId = 2 ∧ ∃ dq inBs oldOut, spec = msDeser4V4Spec dq inBs oldOut) ∨
    (sym = 18 ∧ ccId = 1 ∧ ∃ dqDesc dq p msg old0 old1, spec = msKeccak72V4Spec dqDesc dq p msg old0 old1) ∨
    (sym = 19 ∧ ccId = 3 ∧ ∃ outLen dqDesc dq p msg old0 old1, spec = msKeccak136V4Spec outLen dqDesc dq p msg old0 old1)
  callsInd := fun _ _ _ => False

private def decapsNeonCalleeStack (d : Arm64AtomCalleeDesc) : Nat :=
  if d.sym == 0 || d.sym == 1 then 0
  else if d.sym == 10 then 16
  else if d.sym == 18 then 720
  else 1136

private theorem decapsNeon_dataRefs_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Decaps768_hints.dataRefs,
      decapsNeonSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  have hCheck : mlkemV5Decaps768_hints.dataRefs.all (fun desc =>
      match mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == desc.sym) with
      | some d => d.target == desc.target && d.addend - d.symAddend == desc.addend - desc.symAddend
      | none => false) = true := by decide
  intro desc hmem
  have h1 := List.all_eq_true.mp hCheck desc hmem
  unfold decapsNeonSymAddr
  cases hf : mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == desc.sym) with
  | none => rw [hf] at h1; cases h1
  | some d =>
    dsimp only
    rw [hf] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨htgt, hdiff⟩
    rw [htgt]
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget]
    have hbv : BitVec.ofInt 64 d.addend + (-BitVec.ofInt 64 d.symAddend + BitVec.ofInt 64 desc.symAddend) =
        BitVec.ofInt 64 desc.addend := by
      rw [← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
      exact congrArg (BitVec.ofInt 64) (by omega)
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, hbv]

private theorem decapsNeon_syms_ok (pl : LinkPlacement) :
    ∀ desc ∈ mlkemV5Decaps768_hints.syms,
      decapsNeonSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  have hCheck : mlkemV5Decaps768_hints.syms.all (fun desc =>
      (mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == desc.sym)).isNone &&
      match mlkemV5Decaps768_hints.syms.find? (fun d => d.sym == desc.sym) with
      | some d => d.target == desc.target && d.addend == desc.addend
      | none => false) = true := by decide
  intro desc hmem
  have h1 := List.all_eq_true.mp hCheck desc hmem
  simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨hNone, hSym⟩
  unfold decapsNeonSymAddr
  cases hdf : mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == desc.sym) with
  | some _ => rw [hdf] at hNone; cases hNone
  | none =>
    cases hsf : mlkemV5Decaps768_hints.syms.find? (fun d => d.sym == desc.sym) with
    | none => rw [hsf] at hSym; cases hSym
    | some d =>
      dsimp only
      rw [hsf] at hSym
      simp only [Bool.and_eq_true, beq_iff_eq] at hSym
      rw [hSym.1, hSym.2]

private theorem decapsNeon_liveVeneers_ok {pl : LinkPlacement} (hpl : Decaps768Placement pl) :
    emp ⊢ AtomLiveVeneersLoaded decapsulateNeonAtom mlkemV5Decaps768_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hAll : decapsulateNeonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.decapsNeonCallOffs.contains r.offset ||
        decide (56656 ≤ r.offset)
      else true) = true := by decide
  have hBlks : mlkemV5Decaps768_hints.blocks.all (fun b =>
      b.dead || decide (b.off + b.insnsLen * 4 ≤ 56656)) = true := by decide +kernel
  rcases hlive with ⟨b, hbMem, hbLive, _, hlt⟩
  have hb1 := List.all_eq_true.mp hBlks b hbMem
  simp only [hbLive, Bool.false_or, decide_eq_true_eq] at hb1
  have hlt56 : r.offset < 56656 := Nat.lt_of_lt_of_le hlt hb1
  have h1 := List.all_eq_true.mp hAll r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hIn | hGe
  · exact hpl.veneer_neon r.offset (List.contains_iff_mem.mp hIn)
  · omega

private theorem decapsNeon_callees_check :
    mlkemV5Decaps768_hints.callees.all (fun d =>
      if d.sym == 0 then d.ccId == 1 && d.target == .sym "memcpy" false && d.addend == 0 && d.flavor == .sysv
      else if d.sym == 1 then d.ccId == 1 && d.target == .sym "memset" false && d.addend == 0 && d.flavor == .sysv
      else if d.sym == 10 then d.ccId == 2 && d.target == .sym deserialize4Sym false && d.addend == 0 && d.flavor == .sysv
      else if d.sym == 18 then d.ccId == 1 && d.target == .atom keccak2_72_06Atom.id 0 && d.addend == 0 && d.flavor == .sysv
      else if d.sym == 19 then d.ccId == 3 && d.target == .atom keccak2_136_1fAtom.id 0 && d.addend == 0 && d.flavor == .sysv
      else true) = true := by decide

private theorem decapsNeon_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl) (decapsNeonEnvCtx pl) mlkemV5Decaps768_cc
      (mlkemV5Decaps768_hints.frameSize + 1136) .sysv
      (FrameChunksAbLayout mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks)
      mlkemV5Decaps768_l1 := by
  refine arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers onExit decapsulateNeonAtom pl
    (Decaps768LoadedCtx pl) mlkemV5Decaps768_ccTable mlkemV5Decaps768_cc mlkemV5Decaps768_hints
    mlkemV5Decaps768_l1 (decapsNeonEnvCtx pl) 1136 decapsNeonCalleeStack
    (by decide) (fun _ h => h)
    (by unfold Decaps768LoadedCtx; exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))
    (by rw [← AtomSep.emp_sepConj (Decaps768LoadedCtx pl)]; exact (AtomSep.sepConj_elim_left _ _).trans (decapsNeon_liveVeneers_ok hpl))
    mlkemV5Decaps768_atom_ok mlkemV5Decaps768_no_tpidr
    (fun d _ => by unfold decapsNeonCalleeStack; split_ifs <;> omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => ?_)
    (decapsNeon_dataRefs_ok pl) (hSyms := decapsNeon_syms_ok pl) (hProg := by decide +kernel)
  have hInfo := List.all_eq_true.mp decapsNeon_callees_check desc hmem
  have hSigOf : ∀ {cid stk : Nat} {s : AtomSep.ABI.V2.CallSig},
      desc.ccId = cid → decapsNeonCalleeStack desc = stk → (desc.flavor == .sysv) = true →
      (mlkemV5Decaps768_ccTable.lookup cid).bind (fun c => callConvToCallSig? c stk .sysv) = some s → sig = s := by
    intro cid stk s hcid hstk hfl hev
    rw [abiFlavor_eq_of_beq hfl, hstk] at hsig; rw [hcid] at hcc
    rw [hcc, Option.bind_some, hsig] at hev; exact Option.some.inj hev
  have hBupd2 : ∀ {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n : Nat} {b1 b2 : List (BitVec 8)},
      b1.length = n → b2.length = n →
      (P1 ∗ P2 ∗ ptsTo a1 .full b1 ∗ ptsTo a2 .full b2) ⊢ |==> (P1 ∗ P2 ∗ ptsToUninit a1 n ∗ ptsToUninit a2 n) := by
    intro P1 P2 a1 a2 n b1 b2 h1 h2
    have hbm : (|==> ptsToUninit a1 n ∗ |==> ptsToUninit a2 n) ⊢ |==> (ptsToUninit a1 n ∗ ptsToUninit a2 n) :=
      (AtomSep.bupd_frame_r _ _).trans ((AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)).trans (AtomSep.Entails.of_eq (AtomSep.bupd_trans _)))
    refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      ((AtomSep.sepConj_mono (AtomSep.stackFrame_ptsTo_to_uninit_len h1) (AtomSep.stackFrame_ptsTo_to_uninit_len h2)).trans hbm))).trans ?_
    exact (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)).trans (AtomSep.bupd_frame_l _ _)
  rcases hcall with ⟨hsym, hccId, dq, dstBs, srcBs, rfl⟩ |
    ⟨hsym, hccId, dq, segs, base, offDst, srcBs, rfl⟩ | ⟨hsym, hccId, oldBs, rfl⟩ |
    ⟨hsym, hccId, dq, inBs, oldOut, rfl⟩ | ⟨hsym, hccId, dqDesc, dq, p, msg, old0, old1, rfl⟩ |
    ⟨hsym, hccId, outLen, dqDesc, dq, p, msg, old0, old1, rfl⟩
  · simp only [hsym, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 0, flavor := .sysv }) rfl,
      show pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    exact fnSpecAt_of_abiCallOk_conseq (abi := memcpySpec dq dstBs srcBs) (by simp [memcpySpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec])
      (fun _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs, msMemcpyV4Spec, memcpySpec]; exact AtomSep.Entails.refl _)
      (fun _ _ _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact, List.map_cons, List.map_nil, msMemcpyV4Spec, memcpySpec]; exact AtomSep.Entails.of_eq (by sep_perm))
      (decapsCtx_memcpy_ok hpl dq dstBs srcBs)
  · simp only [hsym, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 0, flavor := .sysv }) rfl,
      show pl.resolveTarget (.sym "memcpy" false) 0 = pl.symAddr "memcpy" by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    exact decapsCtx_memcpy_segs_ok hpl dq segs base offDst srcBs
  · simp only [hsym, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 0, flavor := .sysv }) rfl,
      show pl.resolveTarget (.sym "memset" false) 0 = pl.symAddr "memset" by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    exact fnSpecAt_of_abiCallOk_conseq (abi := memsetSpec oldBs) (by simp [memsetSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec])
      (fun _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs, msMemsetV4Spec, memsetSpec]; exact AtomSep.Entails.refl _)
      (fun _ _ _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact, List.map_cons, List.map_nil, msMemsetV4Spec, memsetSpec]; exact AtomSep.Entails.of_eq (by sep_perm))
      (decapsCtx_memset_ok hpl oldBs)
  · simp only [hsym, show (10 == 0) = false from rfl, show (10 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .sret], retLocs := [], stackNeed := 16, flavor := .sysv }) rfl,
      show pl.resolveTarget (.sym deserialize4Sym false) 0 = pl.symAddr deserialize4Sym by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    by_cases h8 : inBs.length = 8
    · rcases inBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩; all_goals try (simp at h8; done)
      exact abiCallOk_conseq_bupd (abi := deserialize4Spec dq b0 b1 b2 b3 b4 b5 b6 b7) (by simp [deserialize4Spec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec])
        (fun rb => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msDeser4V4Spec, deserialize4Spec]; exact AtomSep.pure_sepConj_elim_left fun ⟨h8, _, hold⟩ =>
          ((AtomSep.sepConj_mono_right _ (AtomSep.stackFrame_ptsTo_to_uninit_len hold)).trans (AtomSep.bupd_frame_l _ _)).trans (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left h8 (AtomSep.Entails.refl _))))
        (fun _ _ _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msDeser4V4Spec, deserialize4Spec]; refine AtomSep.sepConj_mono_right _ (AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (deserialize4Out b0 b1 b2 b3 b4 b5 b6 b7))); exact AtomSep.pure_sepConj_intro_left (by simp [deserialize4Out, AsmCore.leBytes16]) (AtomSep.Entails.refl _))
        (decapsCtx_deserialize4_ok hpl dq b0 b1 b2 b3 b4 b5 b6 b7)
    · apply fnSpecAt_of_abiCallOk; rw [AbiCallOk.def_iff]; intro rb cap _ _
      simp only [AtomSep.ABI.V2.CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec, AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.RegLoc.read, ProofLib.Arm64.V4.abiValToValExact, List.map_cons, List.map_nil, msDeser4V4Spec]
      rw [show (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜8 ≤ rb.x1.toNat ∧ inBs.length = 8 ∧ oldOut.length = 32⌝ ∗ ptsTo rb.x0 dq inBs ∗ ptsTo rb.x8 .full oldOut) =
          (⌜8 ≤ rb.x1.toNat ∧ inBs.length = 8 ∧ oldOut.length = 32⌝ ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 dq inBs ∗ ptsTo rb.x8 .full oldOut)) by sep_perm]
      exact AtomSep.Reaches.pure_left fun h => False.elim (h8 h.2.1)
  · simp only [hsym, show (18 == 0) = false from rfl, show (18 == 1) = false from rfl, show (18 == 10) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 720, flavor := .sysv }) rfl,
      show pl.resolveTarget (.atom keccak2_72_06Atom.id 0) 0 = pl.atomAddr keccak2_72_06Atom.id by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    exact abiCallOk_conseq_bupd (abi := keccak2_72_06SingleSpec dqDesc dq p msg) (by simp [keccak2_72_06SingleSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec])
      (fun _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msKeccak72V4Spec, keccak2_72_06SingleSpec]; exact AtomSep.pure_sepConj_elim_left fun ⟨hml, hpnw, h0, h1⟩ => (hBupd2 h0 h1).trans (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left ⟨hml, hpnw⟩ (AtomSep.Entails.refl _))))
      (fun _ _ _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msKeccak72V4Spec, keccak2_72_06SingleSpec]; have hlen : (CryptoGames.SHA3.sha3_512List msg).length = 64 := (by simp [CryptoGames.SHA3.sha3_512List, CryptoGames.SHA3.keccakSponge]); refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (CryptoGames.SHA3.sha3_512List msg)); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (CryptoGames.SHA3.sha3_512List msg)); exact AtomSep.pure_sepConj_intro_left ⟨hlen, hlen⟩ (AtomSep.Entails.refl _))
      (decapsCtx_keccak2_72_06_single_ok (keccak_neon_holds hpl.toKeccakNeonPlacement) dqDesc dq p msg)
  · simp only [hsym, show (19 == 0) = false from rfl, show (19 == 1) = false from rfl, show (19 == 10) = false from rfl, show (19 == 18) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hInfo; rcases hInfo with ⟨⟨⟨_, htgt⟩, hadd⟩, hflav⟩; rw [htgt, hadd]
    refine ⟨rfl, (AtomSep.sepConj_elim_right _ _).trans ?_⟩
    rw [hSigOf hccId (by simp [decapsNeonCalleeStack, hsym]) hflav (s := { argLocs := [.x 0, .x 1, .x 2, .x 3, .x 4], retLocs := [.x 0], stackNeed := 1136, flavor := .sysv }) rfl,
      show pl.resolveTarget (.atom keccak2_136_1fAtom.id 0) 0 = pl.atomAddr keccak2_136_1fAtom.id by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
    exact abiCallOk_conseq_bupd (abi := keccak2_136_1fSingleSpec outLen dqDesc dq p msg) (by simp [keccak2_136_1fSingleSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec])
      (fun _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msKeccak136V4Spec, keccak2_136_1fSingleSpec]; exact AtomSep.pure_sepConj_elim_left fun ⟨ho, hl0, hl1, hml, hpnw, h0, h1⟩ => (hBupd2 h0 h1).trans (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left ⟨ho, hl0, hl1, hml, hpnw⟩ (AtomSep.Entails.refl _))))
      (fun _ _ _ => by simp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, msKeccak136V4Spec, keccak2_136_1fSingleSpec]; have hlen : (CryptoGames.SHA3.shake256List outLen msg).length = outLen := (by simp [CryptoGames.SHA3.shake256List, CryptoGames.SHA3.keccakSponge]); refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (CryptoGames.SHA3.shake256List outLen msg)); refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ (CryptoGames.SHA3.shake256List outLen msg)); exact AtomSep.pure_sepConj_intro_left ⟨hlen, hlen⟩ (AtomSep.Entails.refl _))
      (decapsCtx_keccak2_136_1f_single_ok (keccak_neon_holds hpl.toKeccakNeonPlacement) outLen dqDesc dq p msg)

private def decapsBasesOf (pl : LinkPlacement) (ab0 dkPtr ct1Ptr ct2Ptr : BitVec 64) : Nat → BitVec 64
  | 0 => ab0
  | 1 => dkPtr
  | 2 => ct1Ptr
  | 3 => ct2Ptr
  | 4 => pl.atomAddr zetasAtom.id
  | 5 => pl.atomAddr keccakRcAtom.id
  | 6 => pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id
  | 7 => pl.atomAddr cst8_off18Atom.id
  | 8 => pl.atomAddr cst8_off20Atom.id
  | 9 => pl.atomAddr cst8_off28Atom.id
  | 10 => pl.atomAddr cst8_off30Atom.id
  | 11 => pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id
  | 12 => pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id
  | 13 => pl.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id
  | 14 => pl.atomAddr libcrux_ml_kem_cst16_off400Atom.id
  | 15 => pl.atomAddr libcrux_ml_kem_cst16_off410Atom.id
  | 16 => pl.atomAddr libcrux_ml_kem_cst16_off420Atom.id
  | 17 => pl.atomAddr libcrux_ml_kem_cst16_off430Atom.id
  | 18 => pl.atomAddr libcrux_ml_kem_cst16_off450Atom.id
  | 19 => pl.atomAddr libcrux_ml_kem_cst16_off440Atom.id
  | _ => 0#64

private def decapsSBasesOf (bases : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => bases 0
  | 1 => bases 1
  | 2 => bases 5
  | 3 => bases 17
  | 4 => bases 18
  | 5 => bases 19
  | _ => 0#64

private def decapsNeonDivV4Spec (pl : LinkPlacement) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Bs ct2Bs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3] =>
      match a0, a1, a2, a3 with
      | .int .w64 _, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr =>
        ⌜ct1Bs.length = 960 ∧ ct2Bs.length = 128 ∧ ¬ Mlkem768DecapsTerminates dkVec⌝ ∗
        Decaps768LoadedCtx pl ∗
        ptsTo dkPtr dqDk dkVec.toList ∗
        ptsTo ct1Ptr dqCt1 ct1Bs ∗
        ptsTo ct2Ptr dqCt2 ct2Bs
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private abbrev SegSpec := Nat × Nat × Option (MemW × ExtVal)

private def evalSegSpec (bases : Nat → BitVec 64) : SegSpec → StackSeg
  | (off, len, none) => .uninit off len
  | (off, len, some (w, ev)) => .init off len (Val.encodeLE w (ev.eval bases))

private def stepSegSpec : List SegSpec → Nat → MemW → ExtVal → Option (List SegSpec)
  | [], _, _, _ => none
  | (sOff, sLen, none) :: rest, off, w, ev =>
    if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
      let pre := if Nat.beq sOff off then [] else [(sOff, off - sOff, none)]
      let mid := (off, w.bytes, some (w, ev))
      let post := if Nat.beq (off + w.bytes) (sOff + sLen) then []
                  else [(off + w.bytes, sOff + sLen - (off + w.bytes), none)]
      some (pre ++ [mid] ++ post ++ rest)
    else (stepSegSpec rest off w ev).map ((sOff, sLen, none) :: ·)
  | (sOff, sLen, some (w0, ev0)) :: rest, off, w, ev =>
    if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then none
    else (stepSegSpec rest off w ev).map ((sOff, sLen, some (w0, ev0)) :: ·)

private def stepSegSpecOp (op : Op) (senv : List ExtVal) (specs : List SegSpec) :
    Option (List ExtVal × List SegSpec) :=
  match op with
  | .pure p argVars =>
    match stepExtPure { align0 := true, allowAny := false } msSymMap msAllocaMap p (argVars.map (extEnvGet senv)) with
    | some ev => if extValIsExact ev then some (ev :: senv, specs) else none
    | none => none
  | .store w addrVar valVar =>
    match extEnvGet senv addrVar with
    | .ptr 0 off =>
      let sv := extEnvGet senv valVar
      if extValIsExact sv then (stepSegSpec specs off w sv).map fun sp' => (senv, sp')
      else none
    | _ => none
  | _ => none

private def stepSegSpecOps : List Op → List ExtVal → List SegSpec → Option (List ExtVal × List SegSpec)
  | [], senv, specs => some (senv, specs)
  | op :: rest, senv, specs =>
    (stepSegSpecOp op senv specs).bind fun (senv', specs') => stepSegSpecOps rest senv' specs'

private theorem stepSegSpec_sound (bases : Nat → BitVec 64) {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {specs specs' : List SegSpec},
      stepSegSpec specs off w ev = some specs' →
      stepSegStore bases (specs.map (evalSegSpec bases)) off w ev = some (specs'.map (evalSegSpec bases))
  | [], _, h => by cases h
  | (sOff, sLen, none) :: rest, _, h => by
    simp only [stepSegSpec] at h; split at h
    · cases h; rename_i hc
      simp only [List.map_cons, evalSegSpec, stepSegStore, hc, ↓reduceIte, List.map_append]
      congr 1; congr 1; congr 1
      · by_cases h0 : Nat.beq sOff off = true <;> simp [h0, evalSegSpec]
      · by_cases h0 : Nat.beq (off + w.bytes) (sOff + sLen) = true <;> simp [h0, evalSegSpec]
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨r', hr', rfl⟩
      rename_i hc
      simp only [List.map_cons, evalSegSpec, stepSegStore, hc, Bool.false_eq_true, ↓reduceIte,
        stepSegSpec_sound bases hr', Option.map_some]
  | (sOff, sLen, some (w0, ev0)) :: rest, _, h => by
    simp only [stepSegSpec] at h; split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨r', hr', rfl⟩
      rename_i hc
      simp only [List.map_cons, evalSegSpec, stepSegStore, hc, Bool.false_eq_true, ↓reduceIte,
        stepSegSpec_sound bases hr', Option.map_some]

private theorem stepSegSpecOps_sound (bases : Nat → BitVec 64) :
    ∀ {ops : List Op} {senv senv' : List ExtVal} {specs specs' : List SegSpec},
      stepSegSpecOps ops senv specs = some (senv', specs') →
      stepUninitOpsFast { align0 := true, allowAny := false } bases msSymMap msAllocaMap ops senv
        (specs.map (evalSegSpec bases)) = some (senv', specs'.map (evalSegSpec bases))
  | [], _, _, _, _, h => by simp only [stepSegSpecOps, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | op :: rest, senv, senv', specs, specs', h => by
    rw [stepUninitOpsFast_eq]
    simp only [stepSegSpecOps, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨s1, sp1⟩, h1, h2⟩
    have hOp : stepUninitOp { align0 := true, allowAny := false } bases msSymMap msAllocaMap op senv
        (specs.map (evalSegSpec bases)) = some (s1, sp1.map (evalSegSpec bases)) := by
      cases op with
      | pure p vs =>
        simp only [stepSegSpecOp] at h1
        cases hp : stepExtPure { align0 := true, allowAny := false } msSymMap msAllocaMap p (vs.map (extEnvGet senv)) with
        | none => rw [hp] at h1; cases h1
        | some ev =>
          rw [hp] at h1; dsimp only at h1; split at h1; swap; cases h1
          rename_i hex; simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
          simp [stepUninitOp, hp, hex]
      | store w a v =>
        simp only [stepSegSpecOp] at h1
        cases ha : extEnvGet senv a with
        | ptr b off =>
          cases b with
          | succ _ => rw [ha] at h1; cases h1
          | zero =>
            rw [ha] at h1
            change (if extValIsExact (extEnvGet senv v) = true then
              Option.map (fun sp' => (senv, sp')) (stepSegSpec specs off w (extEnvGet senv v)) else none) = some (s1, sp1) at h1
            split at h1; swap; cases h1
            rename_i hex
            cases hst : stepSegSpec specs off w (extEnvGet senv v) with
            | none => rw [hst] at h1; cases h1
            | some sp' =>
              rw [hst] at h1; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨rfl, rfl⟩
              unfold stepUninitOp; dsimp only; rw [ha]
              rw [hex]; simp only [↓reduceIte, stepSegSpec_sound bases hst, Option.map_some]
        | _ => rw [ha] at h1; cases h1
      | _ => simp [stepSegSpecOp] at h1
    simp only [stepUninitOps, hOp, Option.bind_some]
    rw [← stepUninitOpsFast_eq]; exact stepSegSpecOps_sound bases h2

private def segSpecsContig (lo : Nat) : List SegSpec → Nat → Bool
  | [], hi => lo == hi
  | (sOff, sLen, none) :: rest, hi => (sOff == lo) && Nat.ble sLen (2 ^ 64) && segSpecsContig (lo + sLen) rest hi
  | (sOff, sLen, some (w, _)) :: rest, hi =>
    (sOff == lo) && (w.bytes == sLen) && Nat.ble sLen (2 ^ 64) && segSpecsContig (lo + sLen) rest hi

private theorem segSpecsContig_sound (bases : Nat → BitVec 64) :
    ∀ {lo hi : Nat} {specs : List SegSpec},
      segSpecsContig lo specs hi = true → segsContig lo (specs.map (evalSegSpec bases)) hi
  | lo, hi, [], h => by simpa [segSpecsContig, segsContig] using h
  | lo, hi, (sOff, sLen, none) :: rest, h => by
    simp only [segSpecsContig, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
    exact ⟨h.1.1, h.1.2, segSpecsContig_sound bases h.2⟩
  | lo, hi, (sOff, sLen, some (w, ev)) :: rest, h => by
    simp only [segSpecsContig, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
    exact ⟨h.1.1.1, by rw [Val.encodeLE_length, h.1.1.2], h.1.2, segSpecsContig_sound bases h.2⟩

private def segSpecsSlots : List SegSpec → List (Nat × MemW × ExtVal)
  | [] => []
  | (_, _, none) :: rest => segSpecsSlots rest
  | (sOff, _, some (w, ev)) :: rest => (sOff, w, ev) :: segSpecsSlots rest

private theorem segSpecsSlots_matches (bases : Nat → BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 25792) :
    ∀ {cur : Nat} {specs : List SegSpec},
      segsContig cur (specs.map (evalSegSpec bases)) 25792 →
      stackMatchesSegs 0 bs (specs.map (evalSegSpec bases)) →
      ∀ off w ev, (off, w, ev) ∈ segSpecsSlots specs →
        extValIsExact ev = true →
        MlKemV5SymEngine.extValMatchesWidth w ev = true →
        off + w.bytes ≤ 25792 ∧ ev.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes))
  | _, [], _, _, _, _, _, hm, _, _ => by cases hm
  | cur, (sOff, sLen, none) :: rest, hC, hM, off, w, ev, hm, hEx, hMw => by
    rcases hC with ⟨rfl, _, hR⟩
    exact segSpecsSlots_matches bases hbs hR hM off w ev hm hEx hMw
  | cur, (sOff, sLen, some (w0, ev0)) :: rest, hC, hM, off, w, ev, hm, hEx, hMw => by
    rcases hC with ⟨rfl, hLen0, _, hR⟩
    rcases hM with ⟨hSl0, hMR⟩
    rcases List.mem_cons.mp hm with hHead | hTail
    · cases hHead
      have hLe := MlKemV5SymEngine.segsContig_end_le hR
      rw [Val.encodeLE_length] at hLen0
      simp only [Nat.sub_zero, ← hLen0] at hSl0
      refine ⟨by omega, ?_⟩
      rw [hSl0]
      have hTy : (ev0.eval bases).ty = w0.toTy := by
        cases w0 <;> cases ev0 with
        | ptr _ off => cases off <;> simp [MlKemV5SymEngine.extValMatchesWidth, ExtVal.eval, Val.ty, MemW.toTy] at hMw ⊢
        | val vv => cases vv with | int ww _ => cases ww <;> simp [MlKemV5SymEngine.extValMatchesWidth, ExtVal.eval, Val.ty, MemW.toTy] at hMw ⊢ | _ => simp [MlKemV5SymEngine.extValMatchesWidth, ExtVal.eval, Val.ty, MemW.toTy] at hMw ⊢
        | _ => simp [MlKemV5SymEngine.extValMatchesWidth, ExtVal.eval, Val.ty, MemW.toTy] at hMw ⊢
      rw [Val.decodeLE_encodeLE w0 hTy]
      exact MlKemV5SymEngine.ExtVal.matches_of_exact hEx
    · exact segSpecsSlots_matches bases hbs hR hMR off w ev hTail hEx hMw

private def checkB0Prefix49AndDrop50To9 : Bool :=
  match mlkemV5Decaps768_l1.blocks[0]? with
  | none => false
  | some blk0 =>
    match stepSegSpecOps (blk0.ops.take 49) ([ExtVal.ptr 20 0, .ptr 1 0, .ptr 2 0, .ptr 3 0].reverse) [(0, 25792, none)] with
    | none => false
    | some (senv49, specs49) =>
      segSpecsContig 0 specs49 25792 &&
      (blk0.ops[49]? == some (.call 0 1 [9, 7, 5])) &&
      (match extEnvGet senv49 9, extEnvGet senv49 7, extEnvGet senv49 5 with
       | .ptr 0 od, .ptr bs os, .val (.int .w64 nlen) =>
         let n := nlen.toNat
         (bs != 0) &&
         (match initMSBufs[bs]? with
          | some ebs => Nat.ble (od + n) 25792 && Nat.ble (os + n) ebs.len
          | none => false) &&
         let rawSlots := (segSpecsSlots specs49).filter fun (_, w, ev) =>
           (w == .w64) && extValIsExact ev && MlKemV5SymEngine.extValMatchesWidth w ev
         let slots50 := dropOverlapSlots od n rawSlots
         let ebufs50 := msBufsWithSlots slots50
         let senv50 := ExtVal.ptr 0 od :: senv49
         match msStepOps (blk0.ops.drop 50) senv50 ebufs50 with
         | some (senvEnd, ebufsEnd) =>
           match blk0.term with
           | .br tgt targs =>
             msCheckStep mlkemV5Decaps768_l1 53 tgt (targs.map (extEnvGet senvEnd)) ebufsEnd
               9 (argsB9 0 12000 3482) (msBufsWithSlots slotsB9)
           | _ => false
         | none => false
       | _, _, _ => false)

private def msStepBlockBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (bid : BlockId) (sargs : List ExtVal) (ebufs : List ExtBuf) : Option (BlockId × List ExtVal × List ExtBuf) :=
  match bt.get? bid with
  | none => none
  | some blk =>
    match msStepOps blk.ops sargs.reverse ebufs with
    | none => none
    | some (senv', ebufs') =>
      match blk.term with
      | .br tgt targs => MlKemV5SymEngine.strictExtValList (targs.map (extEnvGet senv')) fun a' => some (tgt, a', ebufs')
      | .condBr cVar tBlk targs fBlk fargs =>
        match extEnvGet senv' cVar with
        | .val (.bool true) => MlKemV5SymEngine.strictExtValList (targs.map (extEnvGet senv')) fun a' => some (tBlk, a', ebufs')
        | .val (.bool false) => MlKemV5SymEngine.strictExtValList (fargs.map (extEnvGet senv')) fun a' => some (fBlk, a', ebufs')
        | _ => none
      | _ => none

private theorem msStepBlockBt_eq (bid : BlockId) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    msStepBlockBt dec768BlocksTree bid sargs ebufs = msStepBlock mlkemV5Decaps768_l1 bid sargs ebufs := by
  simp only [msStepBlockBt, msStepBlock, dec768BlocksTree_get?]

private def msRunNBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) : Nat → BlockId → List ExtVal → List ExtBuf → Option (BlockId × List ExtVal × List ExtBuf)
  | 0, bid, sargs, ebufs => some (bid, sargs, ebufs)
  | n + 1, bid, sargs, ebufs => match msStepBlockBt bt bid sargs ebufs with | some (b', a', e') => msRunNBt bt n b' a' e' | none => none

private theorem msRunNBt_eq : ∀ n bid sargs ebufs,
    msRunNBt dec768BlocksTree n bid sargs ebufs = msRunN mlkemV5Decaps768_l1 n bid sargs ebufs
  | 0, _, _, _ => rfl
  | n + 1, bid, sargs, ebufs => by
    simp only [msRunNBt, msRunN, msStepBlockBt_eq]
    cases msStepBlock mlkemV5Decaps768_l1 bid sargs ebufs with | none => rfl | some p => exact msRunNBt_eq n p.1 p.2.1 p.2.2

private def msCheckStepBt (bt : ProofLib.Arm64.V4.IdxTree V4Block) (n : Nat) (b0 : BlockId) (a0 : List ExtVal) (e0 : List ExtBuf) (b1 : BlockId) (a1 : List ExtVal) (e1 : List ExtBuf) : Bool :=
  match msRunNBt bt n b0 a0 e0 with | some (b', a', e') => b' == b1 && listEqBy extValSub a' a1 && listEqBy msBufSub e' e1 | none => false

private theorem msCheckStepBt_eq (n : Nat) (b0 : BlockId) (a0 : List ExtVal) (e0 : List ExtBuf) (b1 : BlockId) (a1 : List ExtVal) (e1 : List ExtBuf) :
    msCheckStepBt dec768BlocksTree n b0 a0 e0 b1 a1 e1 = msCheckStep mlkemV5Decaps768_l1 n b0 a0 e0 b1 a1 e1 := by
  simp only [msCheckStepBt, msCheckStep, msRunNBt_eq]

private def checkB0Prefix49AndDrop50To9Fast : Bool :=
  forceIdxTree dec768BlocksTree fun bt =>
  match bt.get? 0 with
  | none => false
  | some blk0 =>
    match stepSegSpecOps (blk0.ops.take 49) ([ExtVal.ptr 20 0, .ptr 1 0, .ptr 2 0, .ptr 3 0].reverse) [(0, 25792, none)] with
    | none => false
    | some (senv49, specs49) =>
      segSpecsContig 0 specs49 25792 &&
      (blk0.ops[49]? == some (.call 0 1 [9, 7, 5])) &&
      (match extEnvGet senv49 9, extEnvGet senv49 7, extEnvGet senv49 5 with
       | .ptr 0 od, .ptr bs os, .val (.int .w64 nlen) =>
         let n := nlen.toNat
         (bs != 0) &&
         (match initMSBufs[bs]? with
          | some ebs => Nat.ble (od + n) 25792 && Nat.ble (os + n) ebs.len
          | none => false) &&
         let rawSlots := (segSpecsSlots specs49).filter fun (_, w, ev) =>
           (w == .w64) && extValIsExact ev && MlKemV5SymEngine.extValMatchesWidth w ev
         let slots50 := dropOverlapSlots od n rawSlots
         let ebufs50 := msBufsWithSlots slots50
         let senv50 := ExtVal.ptr 0 od :: senv49
         match msStepOps (blk0.ops.drop 50) senv50 ebufs50 with
         | some (senvEnd, ebufsEnd) =>
           match blk0.term with
           | .br tgt targs =>
             msCheckStepBt bt 53 tgt (targs.map (extEnvGet senvEnd)) ebufsEnd
               9 (argsB9 0 12000 3482) (msBufsWithSlots slotsB9)
           | _ => false
         | none => false
       | _, _, _ => false)

private theorem cert_b0_to_b9_fast : checkB0Prefix49AndDrop50To9Fast = true := by decide +kernel

private theorem cert_b0_to_b9 : checkB0Prefix49AndDrop50To9 = true := by
  have h := cert_b0_to_b9_fast
  unfold checkB0Prefix49AndDrop50To9Fast at h
  rw [forceIdxTree_eq, dec768BlocksTree_get?] at h
  simp only [msCheckStepBt_eq] at h
  exact h


private theorem decapsNeonSymAddr_of_find (pl : LinkPlacement) (s : SymId) (id : AtomSep.ObjLink.AtomId)
    (off : Nat) (delta : Int)
    (h : (match mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => d.target == .atom id off && d.addend - d.symAddend == delta
      | none => false) = true) :
    decapsNeonSymAddr pl s = pl.atomAddr id + BitVec.ofNat 64 off + BitVec.ofInt 64 delta := by
  unfold decapsNeonSymAddr
  cases hf : mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == s) with
  | none => rw [hf] at h; cases h
  | some d =>
    dsimp only
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨htgt, hdel⟩
    rw [htgt]
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
      ← Int.sub_eq_add_neg, hdel]

private theorem decapsNeonSymAddr_of_sym (pl : LinkPlacement) (s : SymId) (id : AtomSep.ObjLink.AtomId)
    (off : Nat) (add : Int)
    (h : ((mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == s)).isNone &&
      match mlkemV5Decaps768_hints.syms.find? (fun d => d.sym == s) with
      | some d => d.target == .atom id off && d.addend == add
      | none => false) = true) :
    decapsNeonSymAddr pl s = pl.atomAddr id + BitVec.ofNat 64 off + BitVec.ofInt 64 add := by
  simp only [Bool.and_eq_true] at h
  unfold decapsNeonSymAddr
  cases hdf : mlkemV5Decaps768_hints.dataRefs.find? (fun d => d.sym == s) with
  | some _ => rw [hdf] at h; cases h.1
  | none =>
    cases hsf : mlkemV5Decaps768_hints.syms.find? (fun d => d.sym == s) with
    | none => rw [hsf] at h; cases h.2
    | some d =>
      dsimp only
      rw [hsf] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.2.1, h.2.2]
      simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem decapsNeon_symAddr_map (pl : LinkPlacement) :
    decapsNeonSymAddr pl 7 = pl.atomAddr zetasAtom.id ∧ decapsNeonSymAddr pl 11 = pl.atomAddr zetasAtom.id + 134#64 ∧
    decapsNeonSymAddr pl 13 = pl.atomAddr zetasAtom.id + 248#64 ∧ decapsNeonSymAddr pl 15 = pl.atomAddr zetasAtom.id + 124#64 ∧
    decapsNeonSymAddr pl 20 = pl.atomAddr keccakRcAtom.id ∧ decapsNeonSymAddr pl 2 = pl.atomAddr libcrux_ml_kem_cst16_off3c0Atom.id ∧
    decapsNeonSymAddr pl 3 = pl.atomAddr cst8_off18Atom.id ∧ decapsNeonSymAddr pl 4 = pl.atomAddr cst8_off20Atom.id ∧
    decapsNeonSymAddr pl 5 = pl.atomAddr cst8_off28Atom.id ∧ decapsNeonSymAddr pl 6 = pl.atomAddr cst8_off30Atom.id ∧
    decapsNeonSymAddr pl 8 = pl.atomAddr libcrux_ml_kem_cst16_off3d0Atom.id ∧ decapsNeonSymAddr pl 9 = pl.atomAddr libcrux_ml_kem_cst16_off3e0Atom.id ∧
    decapsNeonSymAddr pl 12 = pl.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id ∧ decapsNeonSymAddr pl 14 = pl.atomAddr libcrux_ml_kem_cst16_off400Atom.id ∧
    decapsNeonSymAddr pl 16 = pl.atomAddr libcrux_ml_kem_cst16_off410Atom.id ∧ decapsNeonSymAddr pl 17 = pl.atomAddr libcrux_ml_kem_cst16_off420Atom.id ∧
    decapsNeonSymAddr pl 21 = pl.atomAddr libcrux_ml_kem_cst16_off430Atom.id ∧ decapsNeonSymAddr pl 22 = pl.atomAddr libcrux_ml_kem_cst16_off450Atom.id ∧
    decapsNeonSymAddr pl 23 = pl.atomAddr libcrux_ml_kem_cst16_off440Atom.id :=
  ⟨by simpa using decapsNeonSymAddr_of_sym pl 7 zetasAtom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_sym pl 11 zetasAtom.id 0 134 (by decide),
   by simpa using decapsNeonSymAddr_of_sym pl 13 zetasAtom.id 0 248 (by decide),
   by simpa using decapsNeonSymAddr_of_sym pl 15 zetasAtom.id 0 124 (by decide),
   by simpa using decapsNeonSymAddr_of_sym pl 20 keccakRcAtom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 2 libcrux_ml_kem_cst16_off3c0Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 3 cst8_off18Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 4 cst8_off20Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 5 cst8_off28Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 6 cst8_off30Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 8 libcrux_ml_kem_cst16_off3d0Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 9 libcrux_ml_kem_cst16_off3e0Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 12 libcrux_ml_kem_cst16_off3f0Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 14 libcrux_ml_kem_cst16_off400Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 16 libcrux_ml_kem_cst16_off410Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 17 libcrux_ml_kem_cst16_off420Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 21 libcrux_ml_kem_cst16_off430Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 22 libcrux_ml_kem_cst16_off450Atom.id 0 0 (by decide),
   by simpa using decapsNeonSymAddr_of_find pl 23 libcrux_ml_kem_cst16_off440Atom.id 0 0 (by decide)⟩

private theorem decapsNeon_ab0_align {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hLay with ⟨sp0, hsp0, rfl⟩
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks 0 =
      -25952 := by decide
  change (sp0 + ProofLib.V4.L1.intToBv64
    (ProofLib.Arm64.V4.frameChunkAllocaOff mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks 0)).toNat % 16 = 0
  rw [hOff]
  have h25952 : (ProofLib.V4.L1.intToBv64 (-25952)).toNat % 16 = 0 := by decide
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  omega

private theorem b0_uninit_to_b85_ok {pl : LinkPlacement} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bases : Nat → BitVec 64} {dqs : Nat → Dfrac} {mTail : BufMem} {F : SepProp}
    (hCalls : MSCallsOk (decapsNeonEnvCtx pl)) (hAlign : (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, msSymMap s addend = some ev →
      ev.Matches bases (.int .w64 ((decapsNeonEnvCtx pl).symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, msAllocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hNW : ∀ i eb, initMSBufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64)
    (hTail : ∀ stkBs0 : List (BitVec 8), stkBs0.length = 25792 →
      ExtBufsMatch bases (withBases bases dqs initMSBufs) (.init (bases 0) .full stkBs0 :: mTail))
    (hCont : ∀ m85, ExtBufsMatch bases (withBases bases dqs (msBufsWithSlots slotsB85)) m85 →
      (interpBufMem arm64V4Arch.logic m85 ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased (decapsNeonEnvCtx pl) cfg mlkemV5Decaps768_l1 ab post tailPost onExit 85
          [.int .w64 (bases 4), .int .w64 (bases 0 + 21096#64), .int .w64 (bases 0 + 20832#64), .int .w64 (bases 0 + 25856#64)]) :
    (ptsToUninit (bases 0) 25792 ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased (decapsNeonEnvCtx pl) cfg mlkemV5Decaps768_l1 ab post tailPost onExit 0
        [.int .w64 (bases 20), .int .w64 (bases 1), .int .w64 (bases 2), .int .w64 (bases 3)] := by
  have hCert := cert_b0_to_b9; unfold checkB0Prefix49AndDrop50To9 at hCert
  cases hblk0 : mlkemV5Decaps768_l1.blocks[0]? with | none => rw [hblk0] at hCert; cases hCert | some blk0 =>
  rw [hblk0] at hCert; dsimp only at hCert
  cases hUn49 : stepSegSpecOps (blk0.ops.take 49) ([ExtVal.ptr 20 0, .ptr 1 0, .ptr 2 0, .ptr 3 0].reverse) [(0, 25792, none)] with
  | none => rw [hUn49] at hCert; cases hCert
  | some p49 =>
    rcases p49 with ⟨senv49, specs49⟩; rw [hUn49] at hCert; simp only [Bool.and_eq_true, beq_iff_eq] at hCert
    rcases hCert with ⟨⟨hContigB, hOp49⟩, hRest49⟩
    cases h9 : extEnvGet senv49 9 <;> try (rw [h9] at hRest49; cases hRest49)
    rename_i bd od; cases bd with | succ _ => rw [h9] at hRest49; cases hRest49 | zero =>
    rw [h9] at hRest49
    cases h7 : extEnvGet senv49 7 <;> try (rw [h7] at hRest49; cases hRest49)
    rename_i bs os; rw [h7] at hRest49
    cases h5 : extEnvGet senv49 5 <;> try (rw [h5] at hRest49; cases hRest49)
    rename_i vn; rw [h5] at hRest49; cases vn <;> try cases hRest49
    rename_i wn nlen; cases wn <;> try cases hRest49
    simp only [Bool.and_eq_true, bne_iff_ne] at hRest49; rcases hRest49 with ⟨⟨hbsNe, hBnds⟩, hDrop50⟩
    cases hbsGet : initMSBufs[bs]? with | none => rw [hbsGet] at hBnds; cases hBnds | some ebs =>
    rw [hbsGet] at hBnds; simp only [Bool.and_eq_true, Nat.ble_eq] at hBnds; rcases hBnds with ⟨hDstBnd, hSrcBnd⟩
    let rawSlots := (segSpecsSlots specs49).filter fun (_, w, ev) =>
      (w == .w64) && extValIsExact ev && MlKemV5SymEngine.extValMatchesWidth w ev
    let slots50 := dropOverlapSlots od nlen.toNat rawSlots
    let ebufs50 := msBufsWithSlots slots50
    let senv50 := ExtVal.ptr 0 od :: senv49
    cases hOps50 : msStepOps (blk0.ops.drop 50) senv50 ebufs50 with
    | none => rw [hOps50] at hDrop50; cases hDrop50
    | some pEnd =>
      rcases pEnd with ⟨senvEnd, ebufsEnd⟩; rw [hOps50] at hDrop50; dsimp only at hDrop50
      cases hterm : blk0.term <;> try (rw [hterm] at hDrop50; cases hDrop50)
      rename_i tgt targs; rw [hterm] at hDrop50
      have hOpsSplit : blk0.ops = blk0.ops.take 49 ++ (Op.call 0 1 [9, 7, 5] :: blk0.ops.drop 50) := by
        have hlt : 49 < blk0.ops.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hOp49; cases hOp49
        have hget : blk0.ops[49] = Op.call 0 1 [9, 7, 5] := by rw [List.getElem?_eq_getElem hlt] at hOp49; exact Option.some.inj hOp49
        have hdrop : blk0.ops.drop 49 = Op.call 0 1 [9, 7, 5] :: blk0.ops.drop 50 := by rw [List.drop_eq_getElem_cons hlt, hget]
        rw [← hdrop, List.take_append_drop]
      have hContig := segSpecsContig_sound bases hContigB
      have hDq0Init : ∀ i eb, i ≠ 0 → initMSBufs[i]? = some eb → eb.dq = .discarded := fun i eb hne hi => by
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i20
        · exact absurd rfl hne
        all_goals simp only [initMSBufs, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at hi; first | (subst hi; rfl) | cases hi
      have hDq0Slots : ∀ sl i eb, i ≠ 0 → (msBufsWithSlots sl)[i]? = some eb → eb.dq = .discarded := fun _ i eb hne hi => by
        cases i with | zero => exact absurd rfl hne | succ i' => exact hDq0Init (i' + 1) eb (Nat.succ_ne_zero _) hi
      have hNWSlots : ∀ sl i eb, (msBufsWithSlots sl)[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64 := fun _ i eb hi => by
        cases i with | zero => simp only [msBufsWithSlots, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa using hNW 0 _ rfl | succ i' => exact hNW (i' + 1) eb hi
      refine AtomSep.Entails.trans ?_ (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (decapsNeonEnvCtx pl) cfg mlkemV5Decaps768_l1 ab post tailPost onExit 0 [.int .w64 (bases 20), .int .w64 (bases 1), .int .w64 (bases 2), .int .w64 (bases 3)])
      simp only [ProofLib.V4.wpBlockStep, hblk0, arm64V4Arch.emitLeak_erased]
      change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj, hOpsSplit]
      rw [show (ptsToUninit (bases 0) 25792 ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) = (interpStackSegs (bases 0) [.uninit 0 25792] ∗ (interpBufMem arm64V4Arch.logic mTail ∗ F)) by simp only [interpStackSegs, StackSeg.interp, BitVec.add_zero, AtomSep.sepConj_emp]]
      refine wpOps_of_stepUninitOpsFast (ecfg := { align0 := true, allowAny := false }) (bases := bases) (symMap := msSymMap) (allocaMap := msAllocaMap) (ops := blk0.ops.take 49)
        (senv := [ExtVal.ptr 20 0, .ptr 1 0, .ptr 2 0, .ptr 3 0].reverse) (segs := [.uninit 0 25792]) (R := interpBufMem arm64V4Arch.logic mTail ∗ F)
        (fun _ => hAlign) hSym hAlloca (by decide) (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact (by decide : 25792 ≤ 2 ^ 64)) (stepSegSpecOps_sound bases hUn49) ?_
      have hEnv49 : ExtEnvMatches bases senv49 (senv49.map (ExtVal.eval bases)) := by
        have hPres : ∀ ops s0 sp0 s1 sp1, extEnvAllExact s0 = true → stepSegSpecOps ops s0 sp0 = some (s1, sp1) → extEnvAllExact s1 = true := by
          intro ops; induction ops with
          | nil => intro _ _ _ _ hex h; cases h; exact hex
          | cons o r ih =>
            intro s0 sp0 s1 sp1 hex h; simp only [stepSegSpecOps, Option.bind_eq_some_iff] at h; rcases h with ⟨⟨sm, spm⟩, h1, h2⟩; refine ih sm spm s1 sp1 ?_ h2
            unfold stepSegSpecOp at h1; dsimp only at h1; split at h1
            · split at h1; swap; cases h1; split at h1; swap; cases h1; cases h1; simp [extEnvAllExact, *]
            · split at h1; swap; cases h1; split at h1; swap; cases h1; simp only [Option.map_eq_some_iff] at h1; rcases h1 with ⟨_, _, hEq⟩; cases hEq; exact hex
            · cases h1
        exact extEnvMatches_map_eval (hPres _ _ _ _ _ (by decide) hUn49)
      have hDstVal : envGet (senv49.map (ExtVal.eval bases)) 9 = .int .w64 (bases 0 + BitVec.ofNat 64 od) := by have hm := extEnvGet_matches hEnv49 9; rwa [h9] at hm
      have hSrcVal : envGet (senv49.map (ExtVal.eval bases)) 7 = .int .w64 (bases bs + BitVec.ofNat 64 os) := by have hm := extEnvGet_matches hEnv49 7; rwa [h7] at hm
      have hLenVal : envGet (senv49.map (ExtVal.eval bases)) 5 = .int .w64 nlen := by have hm := extEnvGet_matches hEnv49 5; rwa [h5] at hm
      obtain ⟨bs', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbsNe
      have hFull0 := hTail (List.replicate 25792 0#8) List.length_replicate
      obtain ⟨cbsCell, hcbsGet, ⟨srcFullBs, rfl, hSrcFullLen, hSrc64, _, _, _⟩⟩ := hFull0.2 (bs' + 1) _ (by rw [withBases_getElem?, hbsGet]; rfl)
      obtain ⟨Rtail, hRtailEq, _⟩ := interpBufMem_focus_one (show mTail[bs']? = some (.init (bases (bs' + 1)) (dqs (bs' + 1)) srcFullBs) from hcbsGet)
      let srcSlice := (srcFullBs.drop os).take nlen.toNat
      have hSrcSliceLen : srcSlice.length = nlen.toNat := by simp [srcSlice, hSrcFullLen]; omega
      have hSplitSrc := ptsTo_split_slice (base := bases (bs' + 1)) (dq := dqs (bs' + 1)) (bs := srcFullBs) (off := os) (len := nlen.toNat) (by rw [hSrcFullLen]; exact hSrcBnd) (by rw [hSrcFullLen]; exact hSrc64)
      refine wpOps_cons_call_arm64 (F := ptsTo (bases (bs' + 1)) (dqs (bs' + 1)) (srcFullBs.take os) ∗ ptsTo (bases (bs' + 1) + BitVec.ofNat 64 (os + nlen.toNat)) (dqs (bs' + 1)) (srcFullBs.drop (os + nlen.toNat)) ∗ Rtail ∗ F)
        (msMemcpySegsV4Spec (dqs (bs' + 1)) (specs49.map (evalSegSpec bases)) (bases 0) od srcSlice)
        (Or.inr (Or.inl ⟨rfl, rfl, dqs (bs' + 1), specs49.map (evalSegSpec bases), bases 0, od, srcSlice, rfl⟩)) ?_ fun rets => ?_
      · simp only [envGetList, List.map_cons, List.map_nil, hDstVal, hSrcVal, hLenVal, msMemcpySegsV4Spec]; rw [hRtailEq]; simp only [interpBufCell_init_eq]; rw [hSplitSrc]
        exact entails_pure_frame ⟨trivial, by rw [hSrcSliceLen]; apply BitVec.eq_of_toNat_eq; simp, hContig, by rw [hSrcSliceLen]; exact hDstBnd, by simpa using hNW 0 _ rfl⟩ (by sep_perm)
      · simp only [envGetList, List.map_cons, List.map_nil, hDstVal, hSrcVal, hLenVal, msMemcpySegsV4Spec]
        rcases rets with _ | ⟨rv, _ | _⟩
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · cases rv with
          | int wr rv64 =>
            cases wr <;> try (rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim)
            rw [show ((ptsTo (bases (bs' + 1)) (dqs (bs' + 1)) (srcFullBs.take os) ∗ ptsTo (bases (bs' + 1) + BitVec.ofNat 64 (os + nlen.toNat)) (dqs (bs' + 1)) (srcFullBs.drop (os + nlen.toNat)) ∗ Rtail ∗ F) ∗
                ⌜rv64 = bases 0 + BitVec.ofNat 64 od⌝ ∗ ptsTo (bases (bs' + 1) + BitVec.ofNat 64 os) (dqs (bs' + 1)) srcSlice ∗
                AtomSep.sepExists fun bs : List (BitVec 8) => ⌜bs.length = 25792 ∧ stackMatchesSegs 0 bs (specs49.map (evalSegSpec bases))⌝ ∗ ptsTo (bases 0) .full (updateBytes bs od srcSlice)) =
                (⌜rv64 = bases 0 + BitVec.ofNat 64 od⌝ ∗ (AtomSep.sepExists fun bs : List (BitVec 8) => ⌜bs.length = 25792 ∧ stackMatchesSegs 0 bs (specs49.map (evalSegSpec bases))⌝ ∗ ptsTo (bases 0) .full (updateBytes bs od srcSlice)) ∗
                ((ptsTo (bases (bs' + 1)) (dqs (bs' + 1)) (srcFullBs.take os) ∗ ptsTo (bases (bs' + 1) + BitVec.ofNat 64 os) (dqs (bs' + 1)) srcSlice ∗
                  ptsTo (bases (bs' + 1) + BitVec.ofNat 64 (os + nlen.toNat)) (dqs (bs' + 1)) (srcFullBs.drop (os + nlen.toNat))) ∗ Rtail ∗ F)) by sep_perm]
            refine AtomSep.pure_sepConj_elim_left fun hrvEq => (AtomSep.Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)).trans (AtomSep.sepExists_elim fun bs49 => ?_)
            rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hbs49Len, hbs49Match⟩ => ?_
            let m50 : BufMem := .init (bases 0) .full (updateBytes bs49 od srcSlice) :: mTail
            rw [show (ptsTo (bases 0) .full (updateBytes bs49 od srcSlice) ∗ (ptsTo (bases (bs' + 1)) (dqs (bs' + 1)) (srcFullBs.take os) ∗ ptsTo (bases (bs' + 1) + BitVec.ofNat 64 os) (dqs (bs' + 1)) srcSlice ∗
                 ptsTo (bases (bs' + 1) + BitVec.ofNat 64 (os + nlen.toNat)) (dqs (bs' + 1)) (srcFullBs.drop (os + nlen.toNat))) ∗ Rtail ∗ F) = (interpBufMem arm64V4Arch.logic m50 ∗ F) by
              simp only [m50, interpBufMem_cons_eq, interpBufCell_init_eq]; rw [hRtailEq]; simp only [interpBufCell_init_eq]; rw [hSplitSrc]; dsimp only [srcSlice]; sep_perm]
            have hRawM : ({ base := bases 0, len := 25792, dq := .full, slots := rawSlots } : ExtBuf).Matches bases (.init (bases 0) .full bs49) :=
              ⟨bs49, rfl, hbs49Len, (by decide : 25792 ≤ 2 ^ 64), by simp, by simp, fun o w ev hm => by
                have hf := List.mem_filter.mp hm; simp only [Bool.and_eq_true] at hf; exact segSpecsSlots_matches bases hbs49Len hContig hbs49Match o w ev hf.1 hf.2.1.2 hf.2.2⟩
            have hBufs50 : ExtBufsMatch bases (withBases bases dqs ebufs50) m50 := by
              refine ⟨by have h1 := hFull0.1; rw [withBases_length] at h1 ⊢; exact h1, fun i eb hi => ?_⟩
              cases i with
              | zero =>
                simp only [ebufs50, msBufsWithSlots, withBases_getElem?, List.getElem?_cons_zero, Option.map_some, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hi; subst hi
                have hUpd := extBuf_matches_updateBytes (eb := { base := bases 0, len := 25792, dq := .full, slots := rawSlots }) (off := od) (patch := srcSlice) rfl hRawM (by rw [hSrcSliceLen]; exact hDstBnd)
                rw [hSrcSliceLen] at hUpd; exact ⟨_, rfl, hUpd⟩
              | succ j => exact hFull0.2 (j + 1) eb (by simpa [ebufs50, msBufsWithSlots, withBases_getElem?] using hi)
            refine wpOps_of_msStepOps hCalls hAlign hSym hAlloca (blk0.ops.drop 50) (hNWSlots slots50) (hDq0Slots slots50) hOps50 (.cons (by simp [ExtVal.Matches, hrvEq]) hEnv49) hBufs50 fun envEnd mEnd hEnvEnd hBufsEnd => ?_
            have ⟨hNWEnd, hDq0End⟩ := msLens_carry (msStepOps_preserves_lens hOps50) (hNWSlots slots50) (hDq0Slots slots50)
            rw [hterm]; refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
            obtain ⟨n1, hChk1⟩ := msAffCheckTop_sound rfl (by decide) ms_b9_to_b32
            obtain ⟨n2, hChk2⟩ := msAffCheckTop_sound rfl (by decide) ms_b32_to_b44
            obtain ⟨n3, hChk3⟩ := msAffCheckTop_sound rfl (by decide) ms_b44_to_b85
            refine wpBlockPartial_of_msCheckStep hCalls hAlign hSym hAlloca hNWEnd hDq0End hDrop50 (extEnvGetList_matches hEnvEnd targs) hBufsEnd fun _ _ ha1 hm1 =>
              wpBlockPartial_of_msCheckStep hCalls hAlign hSym hAlloca (hNWSlots slotsB9) (hDq0Slots slotsB9) hChk1 ha1 hm1 fun _ _ ha2 hm2 =>
              wpBlockPartial_of_msCheckStep hCalls hAlign hSym hAlloca (hNWSlots slotsB9) (hDq0Slots slotsB9) hChk2 ha2 hm2 fun _ _ ha3 hm3 =>
              wpBlockPartial_of_msCheckStep hCalls hAlign hSym hAlloca (hNWSlots slotsB9) (hDq0Slots slotsB9) hChk3 ha3 hm3 fun _ m11 ha11 hm11 => ?_
            rcases ha11 with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩; simp only [ExtVal.Matches, BitVec.add_zero] at h1 h2 h3 h4; subst h1 h2 h3 h4; exact hCont m11 hm11
          | _ => rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim
        · rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim

private theorem decapsNeon_pre_elim_args4 {pl : LinkPlacement} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    {L R Q : SepProp} {args : List Val}
    (hMain : ∀ sretPtr dkPtr ct1Ptr ct2Ptr : BitVec 64,
      args = [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr] →
      (L ∗ (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).pre args ∗ R) ⊢ Q) :
    (L ∗ (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).pre args ∗ R) ⊢ Q := by
  have hF : (L ∗ ⌜False⌝ ∗ R) ⊢ Q := by
    rw [show (L ∗ ⌜False⌝ ∗ R) = (⌜False⌝ ∗ L ∗ R) by sep_perm]; exact AtomSep.pure_sepConj_elim_left False.elim
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals dsimp only [decapsNeonDivV4Spec]
  · exact hF
  · exact hF
  · exact hF
  · exact hF
  · cases v0 with
    | int w0 p0 =>
      cases w0 <;> try exact hF
      cases v1 with
      | int w1 p1 =>
        cases w1 <;> try exact hF
        cases v2 with
        | int w2 p2 =>
          cases w2 <;> try exact hF
          cases v3 with
          | int w3 p3 =>
            cases w3 <;> try exact hF
            exact hMain p0 p1 p2 p3 rfl
          | _ => exact hF
        | _ => exact hF
      | _ => exact hF
    | _ => exact hF
  · exact hF

private theorem decapsNeon_wpFnPartial {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (args : List Val) (ab : AllocaId → BitVec 64)
    (hLay : FrameChunksAbLayout mlkemV5Decaps768_hints.frameSize mlkemV5Decaps768_hints.chunks ab) :
    (stopAllowedMon (partialStopMon onExit) ∗
      (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).pre args ∗
      ProofLib.Arm64.V4.allocaRes mlkemV5Decaps768_l1.allocas ab) ⊢
      wpFnPartial arm64V4Arch .erased (decapsNeonEnvCtx pl) { tlsBase := 0#64 } mlkemV5Decaps768_l1 ab
        (fun rets => |==> (ProofLib.Arm64.V4.allocaRes mlkemV5Decaps768_l1.allocas ab ∗
          (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).post args rets))
        (fun rets => |==> (ProofLib.Arm64.V4.allocaRes mlkemV5Decaps768_l1.allocas ab ∗
          (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).post args rets))
        (fun out _ => onExit out) args := by
  refine decapsNeon_pre_elim_args4 fun sretPtr dkPtr ct1Ptr ct2Ptr hEq => ?_
  subst hEq; dsimp only [decapsNeonDivV4Spec]
  have hAllocEq : mlkemV5Decaps768_l1.allocas = [{ size := 25792, align := 16 }] := by decide
  have hEntryEq : mlkemV5Decaps768_l1.entry = 0 := by decide
  unfold wpFnPartial; rw [hAllocEq, ProofLib.Arm64.V4.allocaRes_singleton, hEntryEq]
  rw [show (stopAllowedMon (partialStopMon onExit) ∗
      (⌜ct1Bs.length = 960 ∧ ct2Bs.length = 128 ∧ ¬ Mlkem768DecapsTerminates dkVec⌝ ∗
        Decaps768LoadedCtx pl ∗ ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs) ∗
      ⌜(ab 0).toNat + 25792 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 25792 ∗ emp) =
      (⌜(ct1Bs.length = 960 ∧ ct2Bs.length = 128 ∧ ¬ Mlkem768DecapsTerminates dkVec) ∧ (ab 0).toNat + 25792 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 25792 ∗ (Decaps768LoadedCtx pl ∗ ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗
          ptsTo ct2Ptr dqCt2 ct2Bs ∗ stopAllowedMon (partialStopMon onExit))) by
    simp only [AtomSep.sepConj_emp, ← AtomSep.pure_sepConj_pure]; sep_perm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨⟨hct1, hct2, hdiv⟩, habNw⟩ => ?_
  let bases : Nat → BitVec 64 := fun i => if i = 20 then sretPtr else decapsBasesOf pl (ab 0) dkPtr ct1Ptr ct2Ptr i
  let sBases := decapsSBasesOf bases
  let dqH := dfracHalveLocal dqDk
  let dqs : Nat → Dfrac := fun | 0 => .full | 1 => dqH | 2 => dqCt1 | 3 => dqCt2 | _ => .discarded
  have hRoExtract : Decaps768LoadedCtx pl ⊢
      (ptsTo (bases 4) .discarded zetasAtom.bytes ∗ ptsTo (bases 5) .discarded keccakRcAtom.bytes ∗
       ptsTo (bases 6) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗ ptsTo (bases 7) .discarded cst8_off18Atom.bytes ∗
       ptsTo (bases 8) .discarded cst8_off20Atom.bytes ∗ ptsTo (bases 9) .discarded cst8_off28Atom.bytes ∗
       ptsTo (bases 10) .discarded cst8_off30Atom.bytes ∗ ptsTo (bases 11) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗
       ptsTo (bases 12) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗ ptsTo (bases 13) .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
       ptsTo (bases 14) .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗ ptsTo (bases 15) .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗
       ptsTo (bases 16) .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗ ptsTo (bases 17) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
       ptsTo (bases 18) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗ ptsTo (bases 19) .discarded libcrux_ml_kem_cst16_off440Atom.bytes) ∗
      (ptsTo (bases 5) .discarded keccakRcAtom.bytes ∗ ptsTo (bases 17) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
       ptsTo (bases 18) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗ ptsTo (bases 19) .discarded libcrux_ml_kem_cst16_off440Atom.bytes) := by
    have hOne : ∀ a : AtomSep.ObjLink.ObjDataAtom, a.relocs = [] → a.bytes.length = a.size →
        RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded a.bytes := fun _ h hl => roDataAtomLoaded_noRelocs h (hlen := hl)
    have hDupRo : ∀ p bs, ptsTo p .discarded bs ⊢ ptsTo p .discarded bs ∗ ptsTo p .discarded bs :=
      fun _ _ => AtomSep.Entails.of_eq (AtomSep.pers_dup _)
    have hRc : Decaps768LoadedCtx pl ⊢ ptsTo (bases 5) .discarded keccakRcAtom.bytes := by
      unfold Decaps768LoadedCtx LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs.KeccakNeonLoadedCtx
      exact ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_left _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))))))))))).trans
        (hOne keccakRcAtom (by decide) (by decide +kernel))
    have hRod : Decaps768LoadedCtx pl ⊢
        ptsTo (bases 4) .discarded zetasAtom.bytes ∗ ptsTo (bases 6) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes ∗
        ptsTo (bases 7) .discarded cst8_off18Atom.bytes ∗ ptsTo (bases 8) .discarded cst8_off20Atom.bytes ∗
        ptsTo (bases 9) .discarded cst8_off28Atom.bytes ∗ ptsTo (bases 10) .discarded cst8_off30Atom.bytes ∗
        ptsTo (bases 11) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes ∗ ptsTo (bases 12) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes ∗
        ptsTo (bases 13) .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ ptsTo (bases 14) .discarded libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (bases 15) .discarded libcrux_ml_kem_cst16_off410Atom.bytes ∗ ptsTo (bases 16) .discarded libcrux_ml_kem_cst16_off420Atom.bytes ∗
        ptsTo (bases 17) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗ ptsTo (bases 18) .discarded libcrux_ml_kem_cst16_off450Atom.bytes ∗
        ptsTo (bases 19) .discarded libcrux_ml_kem_cst16_off440Atom.bytes := by
      unfold Decaps768LoadedCtx LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768RodataCtx
        LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768Rodata8Ctx LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs.Decaps768RodataMisc16Ctx
      refine ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))))).trans ?_
      refine (AtomSep.sepConj_mono (hOne zetasAtom (by decide) (by decide +kernel))
        (AtomSep.sepConj_mono
          (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (AtomSep.sepConj_mono (hOne _ (by decide) (by decide))
            (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (hOne _ (by decide) (by decide)))))
          ((AtomSep.sepConj_elim_left _ _).trans
            (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (AtomSep.sepConj_mono (hOne _ (by decide) (by decide))
              (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (AtomSep.sepConj_mono (hOne _ (by decide) (by decide))
                (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (AtomSep.sepConj_mono (hOne _ (by decide) (by decide))
                  (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) (AtomSep.sepConj_mono (hOne _ (by decide) (by decide))
                    (AtomSep.sepConj_mono (hOne _ (by decide) (by decide)) ((AtomSep.sepConj_elim_left _ _).trans (hOne _ (by decide) (by decide))))))))))))))).trans ?_
      exact AtomSep.Entails.of_eq (by simp only [bases, decapsBasesOf]; sep_perm)
    refine (AtomSep.Entails.of_eq (AtomSep.pers_dup _)).trans ((AtomSep.sepConj_mono hRc hRod).trans ?_)
    refine (AtomSep.sepConj_mono (hDupRo _ _)
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
            (AtomSep.sepConj_mono (hDupRo _ _) (AtomSep.sepConj_mono (hDupRo _ _) (hDupRo _ _)))))))))))))))).trans ?_
    exact AtomSep.Entails.of_eq (by sep_perm)
  let mTail : BufMem :=
    [ .init (bases 1) dqH dkVec.toList, .init (bases 2) dqCt1 ct1Bs, .init (bases 3) dqCt2 ct2Bs,
      .init (bases 4) .discarded zetasAtom.bytes, .init (bases 5) .discarded keccakRcAtom.bytes,
      .init (bases 6) .discarded libcrux_ml_kem_cst16_off3c0Atom.bytes, .init (bases 7) .discarded cst8_off18Atom.bytes,
      .init (bases 8) .discarded cst8_off20Atom.bytes, .init (bases 9) .discarded cst8_off28Atom.bytes,
      .init (bases 10) .discarded cst8_off30Atom.bytes, .init (bases 11) .discarded libcrux_ml_kem_cst16_off3d0Atom.bytes,
      .init (bases 12) .discarded libcrux_ml_kem_cst16_off3e0Atom.bytes, .init (bases 13) .discarded libcrux_ml_kem_cst16_off3f0Atom.bytes,
      .init (bases 14) .discarded libcrux_ml_kem_cst16_off400Atom.bytes, .init (bases 15) .discarded libcrux_ml_kem_cst16_off410Atom.bytes,
      .init (bases 16) .discarded libcrux_ml_kem_cst16_off420Atom.bytes, .init (bases 17) .discarded libcrux_ml_kem_cst16_off430Atom.bytes,
      .init (bases 18) .discarded libcrux_ml_kem_cst16_off450Atom.bytes, .init (bases 19) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ]
  have hExtractNW : ∀ (cells : BufMem) (R : SepProp), (interpBufMem arm64V4Arch.logic cells ∗ R) ⊢
      ⌜∀ p dq bs, (.init p dq bs : BufCell) ∈ cells → p.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (interpBufMem arm64V4Arch.logic cells ∗ R) := by
    intro cells; induction cells with
    | nil => intro _; exact AtomSep.pure_sepConj_intro_left (fun _ _ _ h => by cases h) (AtomSep.Entails.refl _)
    | cons c rest ih =>
      intro R; cases c with
      | uninit p n =>
        simp only [interpBufMem_cons_eq, interpBufCell_uninit_eq]
        rw [show ((ptsToUninit p n ∗ interpBufMem arm64V4Arch.logic rest) ∗ R) = (interpBufMem arm64V4Arch.logic rest ∗ (ptsToUninit p n ∗ R)) by sep_perm]
        exact (ih _).trans (AtomSep.pure_sepConj_elim_left fun htl => AtomSep.pure_sepConj_intro_left (fun _ _ _ hx => by rcases List.mem_cons.mp hx with h | h; exact absurd h (by intro h'; cases h'); exact htl _ _ _ h) (AtomSep.Entails.of_eq (by sep_perm)))
      | init p dq bs =>
        simp only [interpBufMem_cons_eq, interpBufCell_init_eq]
        rw [show ((ptsTo p dq bs ∗ interpBufMem arm64V4Arch.logic rest) ∗ R) = (ptsTo p dq bs ∗ (interpBufMem arm64V4Arch.logic rest ∗ R)) by sep_perm]
        refine (AtomSep.sepConj_mono_left _ (shallow_ptsTo_noWrap p dq bs)).trans ?_
        rw [show ((⌜p.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo p dq bs) ∗ interpBufMem arm64V4Arch.logic rest ∗ R) = (⌜p.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (interpBufMem arm64V4Arch.logic rest ∗ ptsTo p dq bs ∗ R)) by sep_perm]
        exact AtomSep.pure_sepConj_elim_left fun hhd => (ih _).trans (AtomSep.pure_sepConj_elim_left fun htl => AtomSep.pure_sepConj_intro_left (fun _ _ _ hx => by
          rcases List.mem_cons.mp hx with h | h
          · cases h; exact hhd
          · exact htl _ _ _ h) (AtomSep.Entails.of_eq (by sep_perm)))
  have hSetup : (ptsToUninit (ab 0) 25792 ∗ Decaps768LoadedCtx pl ∗ ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ stopAllowedMon (partialStopMon onExit)) ⊢
      (interpBufMem arm64V4Arch.logic mTail ∗ ptsToUninit (bases 0) 25792 ∗ SampleRoSep sBases dqH dkVec.toList ∗ stopAllowedMon (partialStopMon onExit)) :=
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono hRoExtract (AtomSep.sepConj_mono_left _ (ptsTo_dfracHalveLocal dkPtr dqDk dkVec.toList)))).trans
      (AtomSep.Entails.of_eq (by simp only [mTail, interpBufMem_cons_eq, interpBufMem_nil_eq, interpBufCell_init_eq, SampleRoSep, sBases, decapsSBasesOf, bases, decapsBasesOf, AtomSep.sepConj_emp]; sep_perm))
  refine hSetup.trans ((hExtractNW mTail _).trans (AtomSep.pure_sepConj_elim_left fun hNW => ?_))
  have hNWAt : ∀ (i : Nat) (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)), mTail[i]? = some (.init p dq bs) → p.toNat + bs.length ≤ 2 ^ 64 := fun _ p dq bs h => hNW p dq bs (List.mem_of_getElem? h)
  have hZLen : zetasAtom.bytes.length = 256 := by decide +kernel
  have hRcLen : keccakRcAtom.bytes.length = 192 := by decide +kernel
  have hCallsOk : MSCallsOk (decapsNeonEnvCtx pl) :=
    { call_memcpy := fun dq d s => Or.inl ⟨rfl, rfl, dq, d, s, rfl⟩, call_memset := fun o => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, o, rfl⟩))
      call_deser4 := fun dq i o => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dq, i, o, rfl⟩)))
      call_keccak72 := fun dd dq p m o0 o1 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dd, dq, p, m, o0, o1, rfl⟩))))
      call_keccak136 := fun ol dd dq p m o0 o1 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ol, dd, dq, p, m, o0, o1, rfl⟩)))) }
  have hSymsMap := decapsNeon_symAddr_map pl
  have hSymOk : ∀ s addend ev, msSymMap s addend = some ev → ev.Matches bases (.int .w64 ((decapsNeonEnvCtx pl).symAddr s + BitVec.ofInt 64 addend)) := by
    intro s addend ev h; cases addend with | negSucc _ => cases h | ofNat off =>
    rcases hSymsMap with ⟨h7, h11, h13, h15, h20, h2, h3, h4, h5, h6, h8, h9, h12, h14, h16, h17, h21, h22, h23⟩
    unfold msSymMap at h; dsimp only at h; split at h <;> cases h
    all_goals simp [ExtVal.Matches, decapsNeonEnvCtx, bases, decapsBasesOf, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17, h20, h21, h22, h23, BitVec.add_assoc, BitVec.ofNat_add]
  have hAllocaOk : ∀ slot off ev, msAllocaMap slot off = some ev → ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) := by
    intro slot off ev h; cases slot with | succ _ => cases h | zero => cases off with | negSucc _ => cases h | ofNat n =>
    simp only [msAllocaMap, Option.some.injEq] at h; subst h; simp [ExtVal.Matches, bases, decapsBasesOf]
  have hNWInit : ∀ i eb, initMSBufs[i]? = some eb → (bases i).toNat + eb.len ≤ 2 ^ 64 := by
    intro i eb hi; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i20
    all_goals simp only [initMSBufs, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at hi
    · subst hi; exact habNw
    · subst hi; simpa [dkVec.2] using hNWAt 0 _ _ _ rfl
    · subst hi; simpa [hct1] using hNWAt 1 _ _ _ rfl
    · subst hi; simpa [hct2] using hNWAt 2 _ _ _ rfl
    · subst hi; have h := hNWAt 3 _ _ _ rfl; rwa [hZLen] at h
    · subst hi; have h := hNWAt 4 _ _ _ rfl; rwa [hRcLen] at h
    all_goals first | (subst hi; exact hNWAt 5 _ _ _ rfl) | (subst hi; exact hNWAt 6 _ _ _ rfl) | (subst hi; exact hNWAt 7 _ _ _ rfl) | (subst hi; exact hNWAt 8 _ _ _ rfl) | (subst hi; exact hNWAt 9 _ _ _ rfl) | (subst hi; exact hNWAt 10 _ _ _ rfl) | (subst hi; exact hNWAt 11 _ _ _ rfl) | (subst hi; exact hNWAt 12 _ _ _ rfl) | (subst hi; exact hNWAt 13 _ _ _ rfl) | (subst hi; exact hNWAt 14 _ _ _ rfl) | (subst hi; exact hNWAt 15 _ _ _ rfl) | (subst hi; exact hNWAt 16 _ _ _ rfl) | (subst hi; exact hNWAt 17 _ _ _ rfl) | (subst hi; exact hNWAt 18 _ _ _ rfl) | cases hi
  have hPlain : ∀ (b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat) (rc : Bool), bs.length = n → n ≤ 2 ^ 64 → ({ base := b, len := n, dq := dq, readConst := rc } : ExtBuf).Matches bases (.init b dq bs) :=
    fun _ _ bs _ _ hl h64 => ⟨bs, rfl, hl, h64, by simp, by simp, by simp⟩
  have hBufsTail : ∀ stkBs0 : List (BitVec 8), stkBs0.length = 25792 → ExtBufsMatch bases (withBases bases dqs initMSBufs) (.init (bases 0) .full stkBs0 :: mTail) := by
    intro stkBs0 hstkLen
    have hZMatch : ({ base := bases 4, len := 256, dq := dqs 4, constBytes := some zetasAtom.bytes, readConst := true } : ExtBuf).Matches bases (.init (bases 4) (dqs 4) zetasAtom.bytes) :=
      ⟨zetasAtom.bytes, rfl, hZLen, (by decide : 256 ≤ 2 ^ 64), by simp, by simp, by simp⟩
    have h64_16 : 16 ≤ 2 ^ 64 := by decide
    have h64_8 : 8 ≤ 2 ^ 64 := by decide
    dsimp only [withBases, initMSBufs, mTail, List.mapIdx, List.mapIdx.go, beq_self_eq_true, ↓reduceIte, show ∀ k, (k + 1 == 0) = false from fun _ => rfl, Bool.false_eq_true]
    refine extBufsMatch_cons (hPlain _ _ _ _ _ hstkLen (by decide)) (extBufsMatch_cons (hPlain _ _ _ _ _ dkVec.2 (by decide))
      (extBufsMatch_cons (hPlain _ _ _ _ _ hct1 (by decide)) (extBufsMatch_cons (hPlain _ _ _ _ _ hct2 (by decide))
        (extBufsMatch_cons hZMatch (extBufsMatch_cons (hPlain _ _ _ _ _ hRcLen (by decide)) ?_)))))
    repeat' refine extBufsMatch_cons (hPlain _ _ _ _ _ rfl (by first | exact h64_16 | exact h64_8)) ?_
    exact extBufsMatch_nil _
  rw [show (interpBufMem arm64V4Arch.logic mTail ∗ ptsToUninit (bases 0) 25792 ∗ SampleRoSep sBases dqH dkVec.toList ∗ stopAllowedMon (partialStopMon onExit)) =
      (ptsToUninit (bases 0) 25792 ∗ interpBufMem arm64V4Arch.logic mTail ∗ (SampleRoSep sBases dqH dkVec.toList ∗ stopAllowedMon (partialStopMon onExit))) by sep_perm]
  refine b0_uninit_to_b85_ok hCallsOk (decapsNeon_ab0_align (ab := ab) hLay) hSymOk hAllocaOk hNWInit hBufsTail fun m85 hBufs85 => ?_
  rcases extBufsMatch_cons_elim hBufs85 with ⟨c0, rest85, rfl, ⟨stkBs85, rfl, hLen0, _, _, _, hSlotsM0⟩, _⟩
  have hSampleCtx : SampleCtx (decapsNeonEnvCtx pl) ab sBases dkVec.toList :=
    { ab0 := rfl, ab0_align := decapsNeon_ab0_align (ab := ab) hLay
      sym20 := hSymsMap.2.2.2.2.1, sym21 := hSymsMap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      sym22 := hSymsMap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sym23 := hSymsMap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      stk_nw := habNw, dk_len := dkVec.2
      dk_nw := by simpa [sBases, decapsSBasesOf, bases, decapsBasesOf, dkVec.2] using hNWAt 0 _ _ _ rfl
      rc_nw := by have h := hNWAt 4 _ _ _ rfl; rwa [hRcLen] at h
      c430_nw := hNWAt 16 _ _ _ rfl, c450_nw := hNWAt 17 _ _ _ rfl, c440_nw := hNWAt 18 _ _ _ rfl, calls := hCallsOk }
  have hSlotAt : ∀ off b o, (off, .w64, .ptr b o) ∈ slotsB85 → readW64 stkBs85 off = bases b + BitVec.ofNat 64 o := fun off b o hmem => by
    have ⟨_, hmv⟩ := hSlotsM0 off .w64 (.ptr b o) hmem; rw [decodeLE_w64_slice stkBs85 off] at hmv
    simp only [ExtVal.Matches, Val.int.injEq] at hmv; exact eq_of_heq hmv.2
  have hSlots85 : SSlotsMatch sBases (st89Of ((dkVec.toList.drop 2304).take 32) 0) 0 stkBs85 sl85Init := by
    refine ⟨hLen0, fun p hp => ?_⟩
    by_cases h240 : p = 240
    · subst h240; simpa [sl85Init, sSlotsGet, S64ValMatch, sBases, decapsSBasesOf] using hSlotAt 240 0 13520 (by simp [slotsB85])
    · by_cases h2080 : p = 2080
      · subst h2080; simpa [sl85Init, sSlotsGet, S64ValMatch, sBases, decapsSBasesOf] using hSlotAt 2080 1 0 (by simp [slotsB85])
      · by_cases h248 : p = 248
        · subst h248; simpa [sl85Init, sSlotsGet, S64ValMatch, sBases, decapsSBasesOf] using hSlotAt 248 0 22792 (by simp [slotsB85])
        · simp [sl85Init, sSlotsGet, Nat.beq_eq, Ne.symm h240, Ne.symm h2080, Ne.symm h248] at hp
  simp only [interpBufMem_cons_eq, interpBufCell_init_eq, beq_self_eq_true, ↓reduceIte]
  rw [show ((ptsTo (bases 0) .full stkBs85 ∗ interpBufMem arm64V4Arch.logic rest85) ∗ SampleRoSep sBases dqH dkVec.toList ∗ stopAllowedMon (partialStopMon onExit)) =
      (ptsTo (sBases 0) .full stkBs85 ∗ SampleRoSep sBases dqH dkVec.toList ∗ (interpBufMem arm64V4Arch.logic rest85 ∗ stopAllowedMon (partialStopMon onExit))) by sep_perm]
  exact b85_diverge_ok hSampleCtx hdiv (.cons trivial (.cons rfl (.cons rfl (.cons rfl .nil)))) hSlots85

private def decapsWrapEnvCtx (pl : LinkPlacement) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Bs ct2Bs : List (BitVec 8)) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ spec = decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs
  callsInd := fun _ _ _ => False

private theorem decapsWrap_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Bs ct2Bs : List (BitVec 8)) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith onExit (pl.atomAddr decapsulateWrapperAtom.id)
      (Decaps768LoadedCtx pl) (decapsWrapEnvCtx pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs)
      mlkemV5Decaps768Wrap_cc (mlkemV5Decaps768Wrap_hints.frameSize + 27088) .sysv
      (FrameChunksAbLayout mlkemV5Decaps768Wrap_hints.frameSize mlkemV5Decaps768Wrap_hints.chunks)
      mlkemV5Decaps768Wrap_l1 := by
  have hNeonSig : callConvToCallSig? mlkemV5Decaps768_cc (mlkemV5Decaps768_hints.frameSize + 1136) .sysv =
      some { argLocs := [.x 0, .x 1, .x 2, .x 3], retLocs := [], stackNeed := 27088, flavor := .sysv } := rfl
  have hNeonFn : (stopAllowedMon (partialStopMon onExit) ∗ Decaps768LoadedCtx pl) ⊢
      FnSpecAt onExit (pl.atomAddr decapsulateNeonAtom.id)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          { argLocs := [.x 0, .x 1, .x 2, .x 3], retLocs := [], stackNeed := 27088, flavor := .sysv }
          (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs)) :=
    fnSpecAt_of_abiLowerSoundPartialMonNoTpidrWith hNeonSig (decapsNeon_lowerSound hpl)
      (fun args ab hLay => decapsNeon_wpFnPartial args ab hLay)
  have hWrapCallees : mlkemV5Decaps768Wrap_hints.callees.all (fun d =>
      d.sym == 0 && d.ccId == 1 && d.target == .atom decapsulateNeonAtom.id 0 &&
      d.addend == 0 && d.flavor == .sysv) = true := by decide
  refine arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers onExit decapsulateWrapperAtom pl
    (Decaps768LoadedCtx pl) mlkemV5Decaps768Wrap_ccTable mlkemV5Decaps768Wrap_cc
    mlkemV5Decaps768Wrap_hints mlkemV5Decaps768Wrap_l1
    (decapsWrapEnvCtx pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs) 27088 (fun _ => 27088)
    (by decide) (fun _ h => h)
    (by unfold Decaps768LoadedCtx; exact AtomSep.sepConj_elim_left _ _)
    (by
      rw [← AtomSep.emp_sepConj (Decaps768LoadedCtx pl)]
      refine (AtomSep.sepConj_elim_left _ _).trans (atomLiveVeneersLoaded_of_relocs fun r hr hkind _ => ?_)
      have hOff : decapsulateWrapperAtom.relocs.all (fun r =>
          if r.kind == .call26 || r.kind == .jump26 then r.offset == 0x10 else true) = true := by decide
      have h1 := List.all_eq_true.mp hOff r hr
      have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
      simp only [hk, ↓reduceIte, beq_iff_eq] at h1
      rw [h1]; exact hpl.ven_wrapper)
    mlkemV5Decaps768Wrap_atom_ok mlkemV5Decaps768Wrap_no_tpidr
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => ?_)
    (hProg := by decide +kernel)
  have hInfo := List.all_eq_true.mp hWrapCallees desc hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hInfo
  rcases hInfo with ⟨⟨⟨⟨_, _⟩, htgt⟩, hadd⟩, hflav⟩
  rcases hcall with ⟨_, hcc1, rfl⟩
  rw [htgt, hadd]
  refine ⟨rfl, ?_⟩
  have hsigEq : sig = { argLocs := [.x 0, .x 1, .x 2, .x 3], retLocs := [], stackNeed := 27088, flavor := .sysv } := by
    rw [abiFlavor_eq_of_beq hflav] at hsig
    have hEval : (mlkemV5Decaps768Wrap_ccTable.lookup 1).bind (fun c => callConvToCallSig? c 27088 .sysv) =
        some { argLocs := [.x 0, .x 1, .x 2, .x 3], retLocs := [], stackNeed := 27088, flavor := .sysv } := rfl
    rw [hcc1] at hcc
    rw [hcc, Option.bind_some, hsig] at hEval; exact Option.some.inj hEval
  rw [hsigEq, show pl.resolveTarget (.atom decapsulateNeonAtom.id 0) 0 = pl.atomAddr decapsulateNeonAtom.id by
    simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]]
  exact hNeonFn

private theorem decapsWrap_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Bs ct2Bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr decapsulateWrapperAtom.id)
      (stopAllowedMon (partialStopMon onExit) ∗ Decaps768LoadedCtx pl)
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5Decaps768Wrap_cc
        (mlkemV5Decaps768Wrap_hints.frameSize + 27088)
        (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs)) .sysv := by
  refine abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith (decapsWrap_lowerSound hpl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs) fun args ab _ => ?_
  refine decapsNeon_pre_elim_args4 fun sretPtr dkPtr ct1Ptr ct2Ptr hEq => ?_
  subst hEq
  have hAllocNil : mlkemV5Decaps768Wrap_l1.allocas = [] := by decide
  have hEntry0 : mlkemV5Decaps768Wrap_l1.entry = 0 := by decide
  unfold wpFnPartial; rw [hAllocNil, ProofLib.Arm64.V4.allocaRes_nil, hEntry0]
  refine AtomSep.Entails.trans ?_
    (ProofLib.V4.wpBlockPartial_fold arm64V4Arch .erased (decapsWrapEnvCtx pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs)
      { tlsBase := 0#64 } mlkemV5Decaps768Wrap_l1 ab _ _ (fun out _ => onExit out) 0
      [.int .w64 sretPtr, .int .w64 dkPtr, .int .w64 ct1Ptr, .int .w64 ct2Ptr])
  have hBlk0 : mlkemV5Decaps768Wrap_l1.blocks[0]? =
      some { params := [.int .w64, .int .w64, .int .w64, .int .w64],
             ops := [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 4],
                     .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 7], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 10]],
             term := .tailCall 0 1 [0, 2, 4, 6] } := by decide
  unfold wpBlockStep; rw [hBlk0]; dsimp only
  rw [show arm64V4Arch.emitLeak .erased (ProofLib.V4.LeakEvent.blockEntry 0) = emp from rfl]
  change _ ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  repeat apply wpOps_cons_pure_erased
  apply ProofLib.Arm64.V4.wpOps_nil_erased
  refine AtomSep.Entails.trans ?_
    (ProofLib.Arm64.V4.wpTerm_tailCall_erased (P := stopAllowedMon (partialStopMon onExit))
      (⟨rfl, rfl, rfl⟩ : (decapsWrapEnvCtx pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs).calls 0 1 _) fun retVals => ?_)
  · simp only [envGetList, envGet, evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, Val.asInt,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.zero_or]
    exact AtomSep.Entails.of_eq (by simp only [AtomSep.sepConj_emp]; sep_perm)
  · simp only [decapsNeonDivV4Spec]; rw [AtomSep.sepConj_comm]; exact AtomSep.pure_sepConj_elim_left False.elim

end TopBridge

public theorem step_decaps_diverge_execAt_of_onStop
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400}
    {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0)
    (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960)
    (hct2 : ct2Bs.length = 128)
    (hdiv : ¬ Mlkem768DecapsTerminates dkVec)
    (hstop : ∀ u : State,
      u.status = .Running →
      u.pc = pl.symAddr mlkemDecapsSym →
      MachineRegs.ofState u = rb →
      u.mem.readBytes rb.x0 2400 = dkVec.toList →
      (∀ (mu : Arm64.Process.MtState) (mon : Bool), Arm64.Process.IsSingleThreadMonOf mu u mon →
        ∀ msf : Arm64.Process.MtState, Arm64.Process.MtSteps Program.pureMem mu msf →
          msf.procStatus = .Running) →
      onStop u) :
    (stopAllowed onStop ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
       ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) := by
  let P_entry : SepProp :=
    Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
    ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs
  have hobs : P_entry ⊢ regsOwn rb ∗ ptsTo rb.x0 dqDk dkVec.toList := by
    dsimp only [P_entry]
    rw [show (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs) =
        ((regsOwn rb ∗ ptsTo rb.x0 dqDk dkVec.toList) ∗
         (Decaps768LoadedCtx pl ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) by sep_perm]
    exact AtomSep.sepConj_elim_left _ _
  have hPart : (stopAllowedMon (partialStopMon (fun _ => False)) ∗ P_entry) ⊢
      ExecAt (fun _ => False) (pl.symAddr mlkemDecapsSym) := by
    have hOk := decapsWrap_abiCallOk (onExit := fun _ => False) hpl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs
    rw [AbiCallOk.def_iff] at hOk
    have hStackEq : mlkemV5Decaps768Wrap_hints.frameSize + 27088 = 27088 := by decide
    have hReach := hOk rb stackNeed hsp (by
      simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]; omega)
    rw [← hpl.sym_decaps] at hReach
    have hReadArgs : readCallConvArgs mlkemV5Decaps768Wrap_cc rb =
        [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
    have hPre : (stopAllowedMon (partialStopMon (fun _ => False)) ∗ P_entry) ⊢
        ((stopAllowedMon (partialStopMon (fun _ => False)) ∗ Decaps768LoadedCtx pl) ∗
         regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
         (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec mlkemV5Decaps768Wrap_cc
           (mlkemV5Decaps768Wrap_hints.frameSize + 27088)
           (decapsNeonDivV4Spec pl dqDk dqCt1 dqCt2 dkVec ct1Bs ct2Bs)).pre rb) := by
      dsimp only [P_entry, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
      rw [hReadArgs]
      dsimp only [decapsNeonDivV4Spec]
      have hDup : Decaps768LoadedCtx pl ⊢ Decaps768LoadedCtx pl ∗ Decaps768LoadedCtx pl :=
        AtomSep.Entails.of_eq (AtomSep.pers_dup _)
      refine (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hDup)).trans ?_
      refine (AtomSep.pure_sepConj_intro_left
        (φ := ct1Bs.length = 960 ∧ ct2Bs.length = 128 ∧ ¬ Mlkem768DecapsTerminates dkVec)
        ⟨hct1, hct2, hdiv⟩ (AtomSep.Entails.refl _)).trans ?_
      exact AtomSep.Entails.of_eq (by sep_perm)
    refine hPre.trans (hReach.to_execAt fun pc' => ?_)
    refine (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepExists_elim fun rb' => ?_)
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, decapsNeonDivV4Spec]
    rw [show (⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ ⌜False⌝) =
        (⌜False⌝ ∗ ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed) by sep_perm]
    exact AtomSep.pure_sepConj_elim_left False.elim
  exact AtomSep.ExecAt.stop_of_partial_false_mt hobs hPart (fun u hst hpc hregs hmem hsteps =>
    hstop u hst hpc hregs (by simpa [dkVec.2] using hmem) hsteps)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Decaps
