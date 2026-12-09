/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Spqr.InitApiInner -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 Export 31 Entrypoint: `spqr::initial_state` (`InitApi`)

Verifies **Export 31** `spqrInitialStateSym` (`spqrInitialStateAtom`, `spqr::initial_state`)
against `spqrInitialStateSpec` — including the NEON `cmeq v1.2s, v0.2s, v1.2s; bic v8.8b, v0.8b,
v1.8b` `ChainParams → ChainParamsPB` conversion, `spqr::init_inner`, `PqRatchetState::encode_to_vec`,
and `drop_in_place<PqRatchetState>` — and re-exports `spqr_init_inner_atom_ok` in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.InitApi

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj ptsTo_append leBytes64_eq_append32
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left pers_dup bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version ChainParams Params DEFAULT_CHAIN_PARAMS
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrInitialStateSym extMaxLogLevelFilterSym vecNoneNicheWord
  SpqrByteVecOwn OptChainParamsPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ParamsOwn ByteVecResultOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  pqRatchetEncodeToVecSpec_frameX16 pqRatchetEncodeToVecSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrInitInnerAtom spqrInitialStateAtom
  initInnerPbVal spqrInitInnerSpec_frameX16 spqrInitInnerSpec_frameX30
  initialStateRes spqrInitialStateSpec
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SimdD8To15Eq SpqrInitApiPlacement SpqrInitApiCodeCtx SpqrMaxLogOffCtx SpqrInitApiDeps
  optAllocPhysCost optAllocSlotsCost
  initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed
  initPqRatchetState initialStatePhysNeed initialStateSlotsNeed initialStateStackNeed
  initialStateRes_v0 initialStateRes_v1 initPqRatchetState_encode_len_lt req_le_max_of_phys_avail
  ptsToU64_pair_eq pack_cloned_byteVec sp_off_props ofNat64_ne_zero_of_pos
)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  spqr_init_inner_atom_ok
  split_uninit_zero split_uninit_off
  simd_step1 simd_stepN
)
open LibsignalBinary.Generated.Spqr (cst8_off10Atom)

export LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  spqrInitInnerSpec_frameX16 spqrInitInnerSpec_frameX30
  pqRatchetEncodeToVecSpec_frameX16 pqRatchetEncodeToVecSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. NEON `cmeq` + `bic` `ChainParams::into_pb` Bridge & Byte Helpers -/

private theorem zext_trunc32_1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl

private theorem cst8_off10_bytes :
    cst8_off10Atom.bytes = leBytes64 0x000007d0000061a8#64 := by decide

private theorem leBytes64_concat32 (lo hi : BitVec 32) :
    leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
  rw [leBytes64_eq_append32]
  congr 1
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp only [hi_lt, decide_true, Bool.true_and, ↓reduceIte]
  · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    have hn : ¬(32 + i < 32) := by omega
    have hs : 32 + i - 32 = i := by omega
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi_lt, hn, hs, decide_true, Bool.true_and, ↓reduceIte]

private theorem ptsToU32_pair_eq (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) =
      ptsToU64 addr dq (hi ++ lo) := by
  have h1 : (leBytes32 lo).length = 4 := rfl
  have h2 : (leBytes32 hi).length = 4 := rfl
  unfold ptsToU32 ptsToU64
  rw [leBytes64_concat32,
      ptsTo_append (addr := addr) (bs1 := leBytes32 lo) (bs2 := leBytes32 hi)
        (by rw [h1, h2]; decide),
      h1]

private theorem ofNat64_msb_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow h]

private theorem bring_to_front (X : SepProp) : X ⊢ emp ∗ X :=
  (emp_sepConj X).symm ▸ Entails.rfl

private theorem reaches_with_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P R : SepProp} [SepPersistent C] {post : BitVec 64 → SepProp}
    (hp : C ⊢ P) (hk : Reaches onExit pc (C ∗ P ∗ R) post) : Reaches onExit pc (C ∗ R) post := by
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup C))) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right C (sepConj_mono_left R hp)

private theorem reaches_pull_pure_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ rest) post) : Reaches onExit pc (A ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ rest)) (Reaches.pure_left hk)

private theorem reaches_pull_pure_5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ rest))
    (Reaches.pure_left hk)

private theorem reaches_drop_pure_7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_cancel) hk

private theorem reaches_unpack_budget_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {P : Nat → Nat → Prop} {Body : Nat → Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa sa : Nat, P pa sa → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Body pa sa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa) ∗ rest) ⊢
    (∃ₛ pa : Nat, (∃ₛ sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa)) ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa
  exact Reaches.mono_pre (by sep_perm : (⌜P pa sa⌝ ∗ Body pa sa) ∗ (A ∗ B ∗ C ∗ D ∗ rest) ⊢
    ⌜P pa sa⌝ ∗ (A ∗ B ∗ C ∗ D ∗ Body pa sa ∗ rest)) (Reaches.pure_left (hk pa sa))

private theorem reaches_unpack_drop_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D rest : SepProp} {P : Nat → Prop} {Body : Nat → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ pa : Nat, P pa → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Body pa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ rest) ⊢
    (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  exact Reaches.mono_pre (by sep_perm : (⌜P pa⌝ ∗ Body pa) ∗ (A ∗ B ∗ C ∗ D ∗ rest) ⊢
    ⌜P pa⌝ ∗ (A ∗ B ∗ C ∗ D ∗ Body pa ∗ rest)) (Reaches.pure_left (hk pa))

private theorem reaches_unpack_exists_pure_5th {α : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C D rest : SepProp} {P : α → Prop} {Body : α → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, P x → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Body x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ x : α, ⌜P x⌝ ∗ Body x) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ (∃ₛ x : α, ⌜P x⌝ ∗ Body x) ∗ rest) ⊢
    (∃ₛ x : α, ⌜P x⌝ ∗ Body x) ∗ (A ∗ B ∗ C ∗ D ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro x
  exact Reaches.mono_pre (by sep_perm : (⌜P x⌝ ∗ Body x) ∗ (A ∗ B ∗ C ∗ D ∗ rest) ⊢
    ⌜P x⌝ ∗ (A ∗ B ∗ C ∗ D ∗ Body x ∗ rest)) (Reaches.pure_left (hk x))

private theorem cs_for_128 {rb b cur : MachineRegs}
    {akPtr bPtr : BitVec 64} {akLen : Nat}
    (hs : SimdD8To15Eq rb b)
    (hsp : cur.sp = rb.sp - 480#64 := by rfl) (hx19 : cur.x19 = rb.x8 := by rfl)
    (hx20 : cur.x20 = rb.x0 := by rfl) (hx21 : cur.x21 = BitVec.ofNat 64 akLen := by rfl)
    (hx22 : cur.x22 = akPtr := by rfl) (hx23 : cur.x23 = bPtr := by rfl)
    (hx25 : cur.x25 = 1#64 := by rfl)
    (hx26 : cur.x26 = rb.x26 := by rfl) (hx27 : cur.x27 = rb.x27 := by rfl)
    (h8 : cur.simd.v8 = b.simd.v8 := by rfl) (h9 : cur.simd.v9 = b.simd.v9 := by rfl)
    (h10 : cur.simd.v10 = b.simd.v10 := by rfl) (h11 : cur.simd.v11 = b.simd.v11 := by rfl)
    (h12 : cur.simd.v12 = b.simd.v12 := by rfl) (h13 : cur.simd.v13 = b.simd.v13 := by rfl)
    (h14 : cur.simd.v14 = b.simd.v14 := by rfl) (h15 : cur.simd.v15 = b.simd.v15 := by rfl) :
    CalleeSavedPreserved
      { rb with sp := rb.sp - 480#64, x19 := rb.x8, x20 := rb.x0,
                x21 := BitVec.ofNat 64 akLen, x22 := akPtr, x23 := bPtr,
                x24 := cur.x24, x25 := 1#64, x28 := cur.x28, x29 := cur.x29 } cur :=
  { x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22, x23_eq := hx23,
    x24_eq := rfl, x25_eq := hx25, x26_eq := hx26, x27_eq := hx27, x28_eq := rfl,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := by rw [h8, hs.d8_eq], d9_eq := by rw [h9, hs.d9_eq],
    d10_eq := by rw [h10, hs.d10_eq], d11_eq := by rw [h11, hs.d11_eq],
    d12_eq := by rw [h12, hs.d12_eq], d13_eq := by rw [h13, hs.d13_eq],
    d14_eq := by rw [h14, hs.d14_eq], d15_eq := by rw [h15, hs.d15_eq] }

private theorem neon_lane_mask_eq (x defVal : BitVec 32) :
    (((x.zeroExtend 128) == (defVal.zeroExtend 128)) = (x == defVal)) := by
  by_cases h : x = defVal
  · subst h; simp
  · have hne128 : x.zeroExtend 128 ≠ defVal.zeroExtend 128 := by
      intro heq
      apply h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v : BitVec 128 => v.getLsbD i) heq
      have hi128 : i < 128 := by omega
      dsimp only [BitVec.zeroExtend] at hbit
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth] at hbit
      simpa [hi128] using hbit
    simp [h, hne128]

private theorem mask32_128_getLsbD {i : Nat} (hi : i < 128) :
    (0xffffffff#128).getLsbD i = decide (i < 32) := by
  have hc : ∀ k : Fin 128, (0xffffffff#128).getLsbD k.val = decide (k.val < 32) := by decide
  exact hc ⟨i, hi⟩

private theorem neon_chainParams_d8_eq (cp : ChainParams) :
    let v0 : BitVec 128 := (cp.maxOooKeys ++ cp.maxJump).zeroExtend 128
    let v1 : BitVec 128 := 0x000007d0000061a8#128
    let m1 := zipSimdLanes false 32 v0 v1 (fun a b =>
      if (a == b) = true then 0xffffffff#128 else 0#128)
    let v8 := ((v0 &&& ~~~m1).truncate 64).zeroExtend 128
    v8.truncate 64 = cp.intoPb.maxOooKeys ++ cp.intoPb.maxJump := by
  intro v0 v1 m1 v8
  have ha0 : (v0 >>> 0) &&& 0xffffffff#128 = cp.maxJump.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [v0, BitVec.zeroExtend]
    rw [BitVec.ushiftRight_zero, BitVec.getLsbD_and, mask32_128_getLsbD hi,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp only [hi, h32, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte]
    · have hge : 32 ≤ i := by omega
      rw [cp.maxJump.getLsbD_of_ge i hge]
      simp only [h32, decide_false, Bool.and_false]
  have ha1 : (v0 >>> 32) &&& 0xffffffff#128 = cp.maxOooKeys.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [v0, BitVec.zeroExtend]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask32_128_getLsbD hi,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · have h128 : 32 + i < 128 := by omega
      have hn32 : ¬(32 + i < 32) := by omega
      have hsub : 32 + i - 32 = i := by omega
      simp only [hi, h32, h128, hn32, hsub, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte]
    · have hge : 32 ≤ i := by omega
      rw [cp.maxOooKeys.getLsbD_of_ge i hge]
      simp only [h32, decide_false, Bool.and_false]
  have hb0 : (v1 >>> 0) &&& 0xffffffff#128 = (25000#32).zeroExtend 128 := by decide
  have hb1 : (v1 >>> 32) &&& 0xffffffff#128 = (2000#32).zeroExtend 128 := by decide
  have hfold : m1 =
      (((if ((v0 >>> 0) &&& 0xffffffff#128) == ((v1 >>> 0) &&& 0xffffffff#128)
         then 0xffffffff#128 else 0#128) &&& 0xffffffff#128) <<< 0) |||
      (((if ((v0 >>> 32) &&& 0xffffffff#128) == ((v1 >>> 32) &&& 0xffffffff#128)
         then 0xffffffff#128 else 0#128) &&& 0xffffffff#128) <<< 32) := by
    have hf : m1 =
        (List.range 2).foldl (fun acc idx =>
          acc ||| (((if (((v0 >>> (idx * 32)) &&& 0xffffffff#128) ==
                         ((v1 >>> (idx * 32)) &&& 0xffffffff#128)) = true
                     then 0xffffffff#128 else 0#128) &&& 0xffffffff#128) <<< (idx * 32)))
          0#128 := by
      dsimp only [m1, zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    have hr2 : List.range 2 = [0, 1] := rfl
    rw [hf, hr2]
    dsimp only [List.foldl, Nat.zero_mul, Nat.one_mul]
    rw [BitVec.zero_or]
  rw [ha0, ha1, hb0, hb1,
      neon_lane_mask_eq cp.maxJump 25000#32, neon_lane_mask_eq cp.maxOooKeys 2000#32] at hfold
  dsimp only [v8, ChainParams.intoPb, DEFAULT_CHAIN_PARAMS]
  rw [hfold]
  rcases cp with ⟨mj, mo⟩
  dsimp only at v0 hfold ⊢
  by_cases hj : mj = 25000#32 <;> by_cases ho : mo = 2000#32
  · subst hj ho; decide
  · subst hj
    have hob : (mo == 2000#32) = false := beq_eq_false_iff_ne.mpr ho
    simp only [beq_self_eq_true, hob, Bool.false_eq_true, ↓reduceIte]
    have hc : ~~~(((0xffffffff#128 &&& 0xffffffff#128) <<< 0) |||
        ((0#128 &&& 0xffffffff#128) <<< 32)) = ~~~0xffffffff#128 := by decide
    rw [hc]
    have hm : ∀ k : Fin 64, (~~~0xffffffff#128).getLsbD k.val = !decide (k.val < 32) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := by omega
    dsimp only [v0, BitVec.zeroExtend]
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        hm ⟨i, hi⟩, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp only [hi, hi128, h32, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
        ↓reduceIte, BitVec.getLsbD_zero]
    · simp only [hi, hi128, h32, decide_false, decide_true, Bool.true_and, Bool.not_false,
        Bool.and_true, ↓reduceIte]
  · subst ho
    have hjb : (mj == 25000#32) = false := beq_eq_false_iff_ne.mpr hj
    simp only [hjb, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hc : ~~~(((0#128 &&& 0xffffffff#128) <<< 0) |||
        ((0xffffffff#128 &&& 0xffffffff#128) <<< 32)) = ~~~0xffffffff00000000#128 := by decide
    rw [hc]
    have hm : ∀ k : Fin 64, (~~~0xffffffff00000000#128).getLsbD k.val = decide (k.val < 32) := by
      decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := by omega
    dsimp only [v0, BitVec.zeroExtend]
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        hm ⟨i, hi⟩, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp only [hi, hi128, h32, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte]
    · simp only [hi, hi128, h32, decide_false, decide_true, Bool.true_and, Bool.and_false,
        ↓reduceIte, BitVec.getLsbD_zero]
  · have hjb : (mj == 25000#32) = false := beq_eq_false_iff_ne.mpr hj
    have hob : (mo == 2000#32) = false := beq_eq_false_iff_ne.mpr ho
    simp only [hjb, hob, Bool.false_eq_true, ↓reduceIte]
    have hc : ~~~(((0#128 &&& 0xffffffff#128) <<< 0) |||
        ((0#128 &&& 0xffffffff#128) <<< 32)) = ~~~0#128 := by decide
    rw [hc]
    have hm : ∀ k : Fin 64, (~~~0#128).getLsbD k.val = true := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := by omega
    dsimp only [v0, BitVec.zeroExtend]
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
        hm ⟨i, hi⟩]
    simp only [hi, hi128, decide_true, Bool.true_and, Bool.and_true]

/-! ## 2. Shared Epilogue (`+0x128 .. +0x1b0`) & Top-Level **Export 31** Proof -/

private theorem d8_of_cs {a b : MachineRegs} (hcs : CalleeSavedPreserved a b) :
    b.simd.v8.truncate 64 = a.simd.v8.truncate 64 := hcs.d8_eq

private def InitialStateFrameSavedOwn (rb : MachineRegs) (stackNeed : Nat) : SepProp :=
  let spF := rb.sp - 480#64
  ptsTo (spF + 384#64) .full (leBytes64 (rb.simd.v8.truncate 64)) ∗
  ptsToUninit (spF + 392#64) 8 ∗
  ptsTo (spF + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (spF + 392#64 + 24#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x25) ∗
  ptsTo (spF + 392#64 + 24#64 + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (spF + 392#64 + 24#64 + 16#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (spF + 392#64 + 24#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  StackBelow spF (stackNeed - 480)

set_option maxHeartbeats 400000 in
private theorem initial_state_from_128 (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrInitApiDeps F onExit pl ctx m)
    (rb rbM : MachineRegs)
    (authKeyPtr bufPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (pad : List (BitVec 8)) (extraPre : SepProp)
    (physAvail slotsAvail paAfterClone saAfterClone : Nat)
    (hpl : SpqrInitApiPlacement pl)
    (hcode_ii : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl)
    (hcode_is : ctx ⊢ CodeAtomLoaded spqrInitialStateAtom pl)
    (hro_cst : ctx ⊢ RODataAtomLoaded cst8_off10Atom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 480 ≤ rb.sp.toNat)
    (hparams_bnd : rb.x0.toNat + 0x28 ≤ 2 ^ 64)
    (hpad : pad.length = 4)
    (hsret_al : rb.x8.toNat % 8 = 0)
    (hsret_bnd : rb.x8.toNat + 0x20 ≤ 2 ^ 64)
    (hak_nz : authKeyPtr ≠ 0#64)
    (hak_lt61 : params.authKey.length < 2 ^ 61)
    (hak_bnd : authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64)
    (hver : params.version = .v1)
    (hmax_ii : params.authKey.length ≤ MAX_MALLOC_REQ ∨ paAfterClone ≤ MAX_MALLOC_REQ)
    (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + params.authKey.length ≤ 2 ^ 64)
    (hpa_cl : physAvail - optAllocPhysCost params.authKey.length ≤ paAfterClone)
    (hsa_cl : slotsAvail - optAllocSlotsCost params.authKey.length ≤ saAfterClone)
    (hphys_rem :
      initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey +
        deps.encPhys (initPqRatchetState F K params) ≤ paAfterClone)
    (hslots_rem :
      initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey +
        deps.encSlots (initPqRatchetState F K params) ≤ saAfterClone)
    (hcsM : CalleeSavedPreserved
      { rb with sp := rb.sp - 480#64, x19 := rb.x8, x20 := rb.x0,
                x21 := BitVec.ofNat 64 params.authKey.length,
                x22 := authKeyPtr, x23 := bufPtr, x24 := rbM.x24,
                x25 := 1#64, x28 := rbM.x28, x29 := rbM.x29 } rbM) :
    let spF := rb.sp - 480#64
    let sn := initialStateStackNeed deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN
    Reaches onExit (pl.atomAddr spqrInitialStateAtom.id + 0x128#64)
      (ctx ∗
        regsOwn rbM ∗
        ptsToUninit spF 32 ∗
        ptsToUninit (spF + 0x20#64) 128 ∗
        ptsToUninit (spF + 0xa0#64) 0xe0 ∗
        InitialStateFrameSavedOwn rb sn ∗
        ptsToUninit rb.x8 0x20 ∗
        ptsToU64 rb.x0 dqParams authKeyPtr ∗
        ptsToU64 (rb.x0 + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
        ptsToU32 (rb.x0 + 0x10#64) dqParams params.chainParams.maxJump ∗
        ptsToU32 (rb.x0 + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
        ptsToU32 (rb.x0 + 0x18#64) dqParams params.direction.toI32 ∗
        ptsToU32 (rb.x0 + 0x1c#64) dqParams params.version.toI32 ∗
        ptsToU32 (rb.x0 + 0x20#64) dqParams params.minVersion.toI32 ∗
        ptsTo (rb.x0 + 0x24#64) dqParams pad ∗
        ptsTo authKeyPtr dqKey params.authKey ∗
        (if params.authKey.length = 0 then emp
         else ptsTo bufPtr .full params.authKey ∗ m.Block bufPtr params.authKey.length) ∗
        m.Heap paAfterClone saAfterClone ∗
        extraPre)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp sn ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAfter ∧
              slotsAvail - initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAfter⌝ ∗
            ByteVecResultOwn m.Block rb.x8 .full (initialStateRes F K params) ∗
            ParamsOwn rb.x0 authKeyPtr dqParams dqKey params ∗
            m.Heap physAfter slotsAfter ∗
            extraPre)) := by
  intro spF sn
  have hven_ii := hpl.ven_is_init_inner
  have hven_enc := hpl.ven_is_encode
  have hven_drop := hpl.ven_is_drop
  unfold InitialStateFrameSavedOwn
  dsimp only [sn, spF, initialStateStackNeed] at *
  have hrbM : rbM = { rbM with
      sp := rb.sp - 480#64, x19 := rb.x8, x20 := rb.x0,
      x21 := BitVec.ofNat 64 params.authKey.length,
      x22 := authKeyPtr, x23 := bufPtr, x25 := 1#64 } := by
    have hspM := hcsM.sp_eq; have hx19M := hcsM.x19_eq; have hx20M := hcsM.x20_eq
    have hx21M := hcsM.x21_eq; have hx22M := hcsM.x22_eq; have hx23M := hcsM.x23_eq
    have hx25M := hcsM.x25_eq
    cases rbM; simp_all
  conv in regsOwn _ => rw [hrbM]
  refine reaches_with_pers
    (Entails.trans hro_cst (roDataAtomLoaded_ptsTo_bounds (atom := cst8_off10Atom))) ?_
  simp only [sepConj_assoc]
  refine reaches_pull_pure_2 fun ⟨_, hcst_bnd48⟩ => ?_
  have hro_bnd : (pl.atomAddr cst8_off10Atom.id).toNat + 8 ≤ 2 ^ 64 := by omega
  rw [cst8_off10_bytes]
  have hcode_is_cst :
      (ctx ∗ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded (leBytes64 0x000007d0000061a8#64)) ⊢
        CodeAtomLoaded spqrInitialStateAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode_is
  have hcp_pair :
      (ptsToU32 (rb.x0 + 0x10#64) dqParams params.chainParams.maxJump ∗
        ptsToU32 (rb.x0 + 0x14#64) dqParams params.chainParams.maxOooKeys) =
      ptsToU64 (rb.x0 + 0x10#64) dqParams
        (params.chainParams.maxOooKeys ++ params.chainParams.maxJump) := by
    have ha14 : rb.x0 + 0x14#64 = (rb.x0 + 0x10#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha14, ptsToU32_pair_eq]
  sep_rw [Entails.of_eq hcp_pair]
  obtain ⟨hsp20_nz, hsp20_al, hsp20_bnd⟩ :=
    sp_off_props rb.sp 0x1e0 0x20 0x160 hsp hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨hspa0_nz, hspa0_al, hspa0_bnd⟩ :=
    sp_off_props rb.sp 0x1e0 0xa0 0xe0 hsp hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd
  have hsret8_al : (rb.x8 + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (rb.x8.toNat + 8) % 18446744073709551616 % 8 = 0
    omega
  sym_steps
  simp only [zext_trunc32_1]
  have hii_call := spqr_init_inner_atom_ok F K m deps
    ((rb.sp - 480#64) + 0xa0#64) authKeyPtr dqKey
    .v1 params.direction params.authKey emp paAfterClone saAfterClone
    hpl hcode_ii hmax_ii
  sym_call hii_call
  have hd8_ii := d8_of_cs (by assumption)
  refine reaches_unpack_budget_5th fun pa_ii sa_ii ⟨hpa_ii, hsa_ii⟩ => ?_
  simp only [sepConj_assoc]
  rw [split_uninit_off (rb.sp - 480#64) 0x20#64 0x30#64 16 112 128,
      split_uninit_off (rb.sp - 480#64) 0x30#64 0x38#64 8 104 112,
      split_uninit_off (rb.sp - 480#64) 0x38#64 0x3c#64 4 100 104,
      split_uninit_off (rb.sp - 480#64) 0x3c#64 0x44#64 8 92 100,
      split_uninit_off (rb.sp - 480#64) 0x44#64 0x4c#64 8 84 92,
      split_uninit_off (rb.sp - 480#64) 0x4c#64 0x50#64 4 80 84,
      split_uninit_off (rb.sp - 480#64) 0x50#64 0x58#64 8 72 80]
  sep_rw [bring_to_front (ptsToUninit ((rb.sp - 480#64) + 0x4c#64) 4)]
  refine Reaches.materialize_uninit ((rb.sp - 480#64) + 0x4c#64) 4 fun vnPad hvnPad => ?_
  sep_rw [bring_to_front (ptsToUninit ((rb.sp - 480#64) + 0x58#64) 72)]
  refine Reaches.materialize_uninit ((rb.sp - 480#64) + 0x58#64) 72 fun chainTail hchainTail => ?_
  sym_steps
  rw [hd8_ii]; dsimp only; rw [neon_chainParams_d8_eq params.chainParams]
  -- Pack PqRatchetStatePBOwn at spF + 0x20
  have hpack_pq :
      (ptsTo ((rb.sp - 480#64) + 0x20#64) .full
          (leBytes64 (BitVec.ofNat 64 params.authKey.length) ++ leBytes64 bufPtr) ∗
        ptsTo ((rb.sp - 480#64) + 0x30#64) .full
          (leBytes64 (BitVec.ofNat 64 params.authKey.length)) ∗
        (if params.authKey.length = 0 then emp
         else ptsTo bufPtr .full params.authKey ∗ m.Block bufPtr params.authKey.length) ∗
        ptsTo ((rb.sp - 480#64) + 0x38#64) .full (leBytes32 (BitVec.truncate 32 1#64)) ∗
        ptsTo ((rb.sp - 480#64) + 0x3c#64) .full
          (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) ∗
        ptsTo ((rb.sp - 480#64) + 0x44#64) .full
          (leBytes32 params.direction.toI32 ++ leBytes32 params.minVersion.toI32) ∗
        ptsTo ((rb.sp - 480#64) + 0x4c#64) .full vnPad ∗
        ptsTo ((rb.sp - 480#64) + 0x50#64) .full (leBytes64 (-1#64)) ∗
        ptsTo ((rb.sp - 480#64) + 0x58#64) .full chainTail ∗
        OptPqRatchetInnerPBOwn m.Block ((rb.sp - 480#64) + 0xa0#64) .full
          (initInnerPbVal F K .v1 params.direction params.authKey)) ⊢
      PqRatchetStatePBOwn m.Block ((rb.sp - 480#64) + 0x20#64) .full
        (initPqRatchetState F K params) := by
    rw [← ptsToU64_pair_eq ((rb.sp - 480#64) + 0x20#64)
          (BitVec.ofNat 64 params.authKey.length) bufPtr]
    have ha30 : (rb.sp - 480#64) + 0x30#64 = ((rb.sp - 480#64) + 0x20#64) + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha30]
    have hsp20_bnd24 : ((rb.sp - 480#64) + 0x20#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have hpv := pack_cloned_byteVec m.Block ((rb.sp - 480#64) + 0x20#64) bufPtr params.authKey
      hsp20_bnd24 (by omega) hbuf_nz hbuf_bnd
    sep_rw [hpv]
    have hcp_split :
        ptsTo ((rb.sp - 480#64) + 0x3c#64) .full
          (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) =
        (ptsToU32 ((rb.sp - 480#64) + 0x3c#64) .full params.chainParams.intoPb.maxJump ∗
          ptsToU32 ((rb.sp - 480#64) + 0x40#64) .full params.chainParams.intoPb.maxOooKeys) := by
      have ha40 : (rb.sp - 480#64) + 0x40#64 = ((rb.sp - 480#64) + 0x3c#64) + 4#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha40, ptsToU32_pair_eq]; rfl
    have hdm_split :
        ptsTo ((rb.sp - 480#64) + 0x44#64) .full
          (leBytes32 params.direction.toI32 ++ leBytes32 params.minVersion.toI32) =
        (ptsToU32 ((rb.sp - 480#64) + 0x44#64) .full params.direction.toI32 ∗
          ptsToU32 ((rb.sp - 480#64) + 0x48#64) .full params.minVersion.toI32) := by
      have h1 : (leBytes32 params.direction.toI32).length = 4 := rfl
      have h2 : (leBytes32 params.minVersion.toI32).length = 4 := rfl
      unfold ptsToU32
      rw [ptsTo_append (by rw [h1, h2]; decide), h1, BitVec.add_assoc]; rfl
    rw [hcp_split, hdm_split]
    unfold PqRatchetStatePBOwn initPqRatchetState OptVersionNegotiationPBOwn
      VersionNegotiationPBOwn OptChainParamsPBOwn OptChainPBOwn
    have hvn_bnd : ((rb.sp - 480#64) + 0x20#64).toNat + 0x30 ≤ 2 ^ 64 := by omega
    have hcp_bnd : ((rb.sp - 480#64) + 0x38#64).toNat + 12 ≤ 2 ^ 64 :=
      (sp_off_props rb.sp 0x1e0 0x38 12 hsp hsp_bound (by decide) (by decide)
        (by decide) (by decide) (by decide)).2.2
    have hch_bnd : ((rb.sp - 480#64) + 0x50#64).toNat + 0x50 ≤ 2 ^ 64 :=
      (sp_off_props rb.sp 0x1e0 0x50 0x50 hsp hsp_bound (by decide) (by decide)
        (by decide) (by decide) (by decide)).2.2
    have ho18 : ((rb.sp - 480#64) + 0x20#64) + 0x18#64 = (rb.sp - 480#64) + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have ho1c : ((rb.sp - 480#64) + 0x38#64) + 4#64 = (rb.sp - 480#64) + 0x3c#64 := by rw [BitVec.add_assoc]; rfl
    have ho20 : ((rb.sp - 480#64) + 0x38#64) + 8#64 = (rb.sp - 480#64) + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have ho24 : ((rb.sp - 480#64) + 0x20#64) + 0x24#64 = (rb.sp - 480#64) + 0x44#64 := by rw [BitVec.add_assoc]; rfl
    have ho28 : ((rb.sp - 480#64) + 0x20#64) + 0x28#64 = (rb.sp - 480#64) + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    have ho2c : ((rb.sp - 480#64) + 0x20#64) + 0x2c#64 = (rb.sp - 480#64) + 0x4c#64 := by rw [BitVec.add_assoc]; rfl
    have ho30 : ((rb.sp - 480#64) + 0x20#64) + 0x30#64 = (rb.sp - 480#64) + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have ho38 : ((rb.sp - 480#64) + 0x50#64) + 8#64 = (rb.sp - 480#64) + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    have ho80 : ((rb.sp - 480#64) + 0x20#64) + 0x80#64 = (rb.sp - 480#64) + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only; rw [ho18, ho1c, ho20, ho24, ho28, ho2c, ho30, ho38, ho80]
    refine pure_sepConj_intro_left hsp20_bnd ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ vnPad))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hvn_bnd, hvnPad⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hcp_bnd Entails.rfl))))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ chainTail)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hch_bnd, hchainTail⟩ Entails.rfl)))
    unfold vecNoneNicheWord; simp only [ptsToU64, ptsToU32]; sep_cancel
  sep_rw [hpack_pq]
  rw [split_uninit_zero rb.x8 8#64 8 24 32]
  have henc_len := initPqRatchetState_encode_len_lt F K params hak_lt61
  have henc_call := deps.encode_to_vec_ok (rb.x8 + 8#64) ((rb.sp - 480#64) + 0x20#64) .full
    (initPqRatchetState F K params) pa_ii sa_ii hsret8_bnd hsret8_al hsp20_bnd hsp20_al
  sym_call henc_call
  refine reaches_unpack_budget_5th fun pa_enc sa_enc ⟨hpa_enc, hsa_enc⟩ => ?_
  simp only [sepConj_assoc]; sym_steps
  have hdrop_call := deps.drop_pq_state_ok ((rb.sp - 480#64) + 0x20#64)
    (initPqRatchetState F K params) pa_enc sa_enc hsp20_bnd hsp20_al
  sym_call hdrop_call
  refine reaches_unpack_drop_5th fun pa_dr hpa_dr => ?_
  simp only [sepConj_assoc]; sym_steps; sym_stack_free; sym_ret
  rw [← hcp_pair, initialStateRes_v1 F K params hver]
  dsimp only [initialStatePhysNeed, initialStateSlotsNeed, ByteVecResultOwn]
  rw [hver]; dsimp only
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa_dr)
  refine Entails.trans ?_ (sepExists_intro _ sa_enc)
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsret_bnd Entails.rfl))
  unfold ParamsOwn
  rw [hver]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left
    ⟨hparams_bnd, hpad, hak_nz, by omega, hak_bnd⟩ Entails.rfl)))
  simp only [ptsToU64, ptsToU32]; sep_cancel

set_option maxHeartbeats 400000 in
/-- Verifies **Export 31** `spqrInitialStateSym` (`spqr::initial_state`) against
`spqrInitialStateSpec`. -/
theorem spqr_initial_state_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrInitApiDeps F onExit pl ctx m)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (extraPre : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrInitApiPlacement pl)
    (hcode : ctx ⊢ SpqrInitApiCodeCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hmax : params.authKey.length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateSpec F K m.Heap m.Block paramsPtr authKeyPtr sretPtr dqParams dqKey params
        extraPre extraPre physAvail slotsAvail
        (initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params)
        (initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params)
        (initialStateStackNeed deps.allocSN deps.authNewSN deps.intoPbSN
          deps.encSN deps.dropPqSN)) := by
  have hven_s := hpl.ven_is_shim; have hven_a := hpl.ven_is_alloc
  have hven_m := hpl.ven_is_memcpy
  have hcode_ii : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  have hcode_is : ctx ⊢ CodeAtomLoaded spqrInitialStateAtom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_cst : ctx ⊢ RODataAtomLoaded cst8_off10Atom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  rw [hpl.sym_initial_state]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrInitialStateSpec]
  refine reaches_pull_pure_4 fun
    ⟨hx0, hx8, _, _, _, hsret_al, hsret_bnd, hak_lt61, hphys, hslots⟩ => ?_
  subst hx0 hx8
  -- Unpack ParamsOwn in precondition only and introduce persistent MAX_LOG_LEVEL_FILTER
  refine Reaches.mono_pre (by unfold ParamsOwn; exact Entails.rfl) ?_
  refine reaches_unpack_exists_pure_5th fun pad ⟨hparams_bnd, hpad, hak_nz, _, hak_bnd⟩ => ?_
  simp only [sepConj_assoc]
  have hlog' : ctx ⊢ ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64) :=
    hlog
  refine reaches_with_pers hlog' ?_
  have hcode_is_log :
      (ctx ∗ ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64)) ⊢
        CodeAtomLoaded spqrInitialStateAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode_is
  have hlog_bnd : (pl.symAddr extMaxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by
    have := hpl.max_log_bound; omega
  dsimp only [initialStateStackNeed]
  sym_stack_alloc 0x1e0
  sym_steps
  cases hver : params.version with
  | v0 =>
    dsimp only [Version.toI32]
    rw [split_uninit_zero rb.x8 16#64 16 16 32]
    sym_steps
    simp only [zext_trunc32_1]
    sym_stack_free
    sym_ret
    rw [initialStateRes_v0 F K params hver]
    dsimp only [initialStatePhysNeed, initialStateSlotsNeed, ByteVecResultOwn]
    rw [hver]; dsimp only
    rw [← ptsToU64_pair_eq rb.x8 0#64 0#64,
        ← ptsToU64_pair_eq (rb.x8 + 16#64) 1#64 0#64]
    have ha16_8 : rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    have ha24_8 : (rb.x8 + 16#64) + 8#64 = (rb.x8 + 8#64) + 16#64 := by
      simp [BitVec.add_assoc]
    rw [ha24_8, ha16_8]
    have hsret8_bnd : (rb.x8 + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd
    have hpv0 := pack_cloned_byteVec m.Block (rb.x8 + 8#64) 1#64 []
      hsret8_bnd (by decide) (by decide) (by decide)
    simp only [List.length_nil, ↓reduceIte] at hpv0
    sep_rw [hpv0]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsret_bnd Entails.rfl))
    unfold ParamsOwn
    rw [hver]; dsimp only [Version.toI32]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by omega, hpad, hak_nz, by omega, hak_bnd⟩ Entails.rfl)))
    simp only [ptsToU64, ptsToU32]; sep_cancel
  | v1 =>
    dsimp only [initialStatePhysNeed, initialStateSlotsNeed] at hphys hslots
    rw [hver] at hphys hslots
    dsimp only [Version.toI32]
    have hlt63 : params.authKey.length < 2 ^ 63 := by omega
    have hlt64 : params.authKey.length < 2 ^ 64 := by omega
    have htoNat : (BitVec.ofNat 64 params.authKey.length).toNat = params.authKey.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    rw [split_uninit_zero (rb.sp - 480#64) 0x20#64 32 352 384,
        split_uninit_off (rb.sp - 480#64) 0x20#64 0xa0#64 128 224 352]
    sym_steps
    -- tbz x21, #0x3f, 0xec
    sym_branch htbz63
    · sym_steps
      simp only [zext_trunc32_1]
      by_cases hkz : params.authKey.length = 0
      · have hbv0 : BitVec.ofNat 64 params.authKey.length = 0#64 := by rw [hkz]
        rw [hbv0]
        sym_steps to 0x128
        simp only [zext_trunc32_1, ← hbv0]
        dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
        simp only [hkz, ↓reduceIte, Nat.zero_add] at hphys hslots
        sym_bind_regs rbCur
        have hcont := initial_state_from_128 F K m deps rb rbCur authKeyPtr 1#64 dqParams dqKey params pad
          extraPre physAvail slotsAvail physAvail slotsAvail hpl hcode_ii hcode_is hro_cst
          hsp hsp_bound (by omega) hpad hsret_al hsret_bnd hak_nz hak_lt61 hak_bnd hver
          (Or.inl (by omega))
          (by decide) (by rw [hkz]; decide)
          (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
          (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
          (by omega) (by omega) {}
        refine Reaches.mono_pre ?_ hcont
        unfold InitialStateFrameSavedOwn
        rw [hver]
        dsimp only [Version.toI32, initialStateStackNeed]
        simp only [hkz, ↓reduceIte]
        sep_cancel
      · dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
        simp only [hkz, ↓reduceIte] at hphys hslots
        have hreq_max := req_le_max_of_phys_avail (req := params.authKey.length) (by omega) hmax
        sym_branch hcbz
        · exfalso
          exact ofNat64_ne_zero_of_pos hkz hlt64 (beq_iff_eq.mp hcbz)
        · sym_call deps.shim_ok
          have hs1 := simd_step1 rb (by assumption)
          sym_steps
          simp only [zext_trunc32_1]
          have hreq1 : 1 ≤ (BitVec.ofNat 64 params.authKey.length).toNat := by rw [htoNat]; omega
          have hreqM : (BitVec.ofNat 64 params.authKey.length).toNat ≤ MAX_MALLOC_REQ := by
            rw [htoNat]; exact hreq_max
          have hreqP : mallocPhysCost (BitVec.ofNat 64 params.authKey.length).toNat ≤ physAvail := by
            rw [htoNat]; omega
          have hreqS : mallocSlotsCost (BitVec.ofNat 64 params.authKey.length).toNat ≤ slotsAvail := by
            rw [htoNat]; omega
          have halloc := deps.alloc_ok physAvail slotsAvail
          sym_call halloc
          have hs2 := simd_stepN (by assumption) hs1
          refine reaches_pull_pure_5 fun ⟨hbuf_nz, _, hbuf_bnd, _⟩ => ?_
          sym_branch hcbz_oom
          · exfalso
            exact hbuf_nz (beq_iff_eq.mp hcbz_oom)
          · sym_steps
            simp only [htoNat] at hbuf_bnd ⊢
            have hsrc_mc : authKeyPtr.toNat + (BitVec.ofNat 64 params.authKey.length).toNat ≤ 2 ^ 64 := by
              rw [htoNat]; exact hak_bnd
            have hlen_mc : params.authKey.length = (BitVec.ofNat 64 params.authKey.length).toNat :=
              htoNat.symm
            have hmc := deps.memcpy_ok dqKey params.authKey
            sym_call hmc
            have hs3 := simd_stepN (by assumption) hs2
            refine reaches_drop_pure_7 ?_
            sym_steps to 0x128
            sym_bind_regs rbCur
            have hbuf_bnd_cur : rbCur.x23.toNat + params.authKey.length ≤ 2 ^ 64 := by
              dsimp only [rbCur]; exact Nat.le_trans hbuf_bnd (by decide)
            have hcont := initial_state_from_128 F K m deps rb rbCur authKeyPtr rbCur.x23
              dqParams dqKey params pad extraPre physAvail slotsAvail
              (physAvail - mallocPhysCost params.authKey.length)
              (slotsAvail - mallocSlotsCost params.authKey.length)
              hpl hcode_ii hcode_is hro_cst
              hsp hsp_bound (by omega) hpad hsret_al hsret_bnd hak_nz hak_lt61 hak_bnd hver
              (Or.inl hreq_max)
              hbuf_nz hbuf_bnd_cur
              (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
              (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
              (by omega) (by omega)
              (cs_for_128 (cur := rbCur) (akPtr := authKeyPtr)
                (bPtr := rbCur.x23) (akLen := params.authKey.length) hs3)
            refine Reaches.mono_pre ?_ hcont
            unfold InitialStateFrameSavedOwn
            rw [hver]
            dsimp only [Version.toI32, initialStateStackNeed, rbCur]
            simp only [hkz, ↓reduceIte]
            sep_cancel
    · exfalso
      have hmsb := ofNat64_msb_false hlt63
      rw [hmsb] at htbz63
      simp at htbz63

end LibsignalBinary.Proofs.Spqr.InitApi
