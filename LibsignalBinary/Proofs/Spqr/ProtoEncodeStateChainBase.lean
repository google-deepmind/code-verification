/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Chain Base (`ProtoEncodeStateChainBase`)

Shared leading-word specs, `Dfrac`-polymorphic peek/repack helpers, stack-spill `bupd` lemmas,
stride-`112` loop arithmetic, and `VersionNegotiation` raw-length calculation (`+0x034..+0x16c`)
for `PqRatchetState::encode_to_vec` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches regsOwn
  ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r goal_bupd_trans
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainPB VersionNegotiationPB PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (
  u32VarintFieldEncodedLen i32VarintFieldEncodedLen bytesFieldEncodedLen
  optChainParamsPBFieldEncodedLen versionNegotiationPBEncodedLen
  optChainParamsPBFieldEncodedLen_some versionNegotiationPBEncodedLen_eq_proto
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus3Word OptPqRatchetInnerPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  ubfm_lsr6 u32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq ofNat_add_eq
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  countLeadingZeros64_bitvec_eq_clz VecHdrFacts VecBody spqrByteVecOwn_pack bv64_len_toNat
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv sext32_trunc32 hw_i32_field_len_64 hw_u32_maxjump_len_64 hw_msg_wrap_len
  cmn_one_cap_eq_false reaches_peek_byteVec V1Word0Spec reaches_peek_v1State
  SavedRegs144 savedRegs144_step savedRegs144_call
)

/-! ## 1. Leading-Word Specs, Peek/Repack Helpers, & Spill / Loop Arithmetic -/

/-- Leading 64-bit word invariant at `selfPtr + 0x80` for `Option PqRatchetState.Inner`. -/
@[expose] def InnerWord0Spec (opt : Option PqRatchetState.Inner) (w : BitVec 64) : Prop :=
  match opt with
  | none => w = nicheMinus3Word
  | some (.v1 v) => V1Word0Spec v w

theorem innerWord0_cmn3_iff {opt : Option PqRatchetState.Inner} {w : BitVec 64}
    (hw : InnerWord0Spec opt w) : (w + 3#64 == 0#64) = opt.isNone := by
  cases opt with
  | none => dsimp only [InnerWord0Spec] at hw; subst hw; decide
  | some i => cases i with | v1 v => exact hw.1

theorem ldp_u32_fst (a b : BitVec 32) :
    word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a := by
  rw [Carbon.Pure.readSlice_zero_exact (by simp [leBytes32]),
      Carbon.word32OfBytesLE_append_leBytes32_zero]

theorem ldp_u32_snd (a b : BitVec 32) :
    word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b := by
  rw [Carbon.Pure.readSlice_zero_exact (by simp [leBytes32]),
      Carbon.word32OfBytesLE_append_leBytes32_four,
      ← List.append_nil (leBytes32 b), Carbon.word32OfBytesLE_append_leBytes32_zero]

theorem uninit_len_toNat {p : BitVec 64} {fbs : List (BitVec 8)} {c : Nat}
    (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    ptsToUninit p fbs.length = ptsToUninit p (BitVec.ofNat 64 fbs.length).toNat := by
  rw [bv64_len_toNat hle hc]

theorem add_off_al4 {base : BitVec 64} (off : BitVec 64)
    (hbnd : base.toNat + off.toNat < 2 ^ 64) (hb : base.toNat % 8 = 0)
    (ho : off.toNat % 4 = 0 := by decide) : (base + off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hbnd]; omega

theorem shl7_sub_shl4_eq_mul112 {n : Nat} (hn : n * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 n <<< 7) - (BitVec.ofNat 64 n <<< 4) = BitVec.ofNat 64 (n * 112) := by
  have h128 : n * 128 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h128,
      Nat.mod_eq_of_lt (by omega : n * 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 112 < 2 ^ 64)]; omega
  · rw [BitVec.le_def]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h128,
      Nat.mod_eq_of_lt (by omega : n * 16 < 2 ^ 64)]; omega

theorem subs_112_step {k : Nat} (hk : (k + 1) * 112 < 2 ^ 63) :
    BitVec.ofNat 64 ((k + 1) * 112) - 0x70#64 = BitVec.ofNat 64 (k * 112) := by
  have hlt64 : (k + 1) * 112 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def]; change 112 ≤ (BitVec.ofNat 64 ((k + 1) * 112)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
    Nat.mod_eq_of_lt (by omega : k * 112 < 2 ^ 64)]
  change (k + 1) * 112 - 112 = k * 112; omega

theorem split_sp0_24 (sp0 : BitVec 64) :
    ptsToUninit sp0 24 =
      (ptsToUninit sp0 12 ∗ ptsToUninit (sp0 + 0x0c#64) 4 ∗ ptsToUninit (sp0 + 0x10#64) 8) := by
  rw [ptsToUninit_add (addr := sp0) (m := 12) (n := 12) (by decide),
      ptsToUninit_add (addr := sp0 + 0x0c#64) (m := 4) (n := 8) (by decide),
      BitVec.add_assoc]; rfl

theorem forget_sp0_spills (sp0 : BitVec 64) (v32 : BitVec 32) (v64 : BitVec 64) :
    (ptsToUninit sp0 12 ∗ ptsTo (sp0 + 0x0c#64) .full (leBytes32 v32) ∗
      ptsTo (sp0 + 0x10#64) .full (leBytes64 v64)) ⊢ |==> ptsToUninit sp0 24 := by
  have h12 : (ptsTo (sp0 + 0x0c#64) .full (leBytes32 v32) ∗
      ptsTo (sp0 + 0x10#64) .full (leBytes64 v64)) ⊢
      |==> (ptsToUninit (sp0 + 0x0c#64) 4 ∗ ptsToUninit (sp0 + 0x10#64) 8) :=
    goal_bupd_trans _ _ _
      (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) (bupd_frame_r _ _))
      (Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ _)) (bupd_frame_l _ _))
  rw [split_sp0_24 sp0]; exact Entails.trans (sepConj_mono_right _ h12) (bupd_frame_l _ _)

theorem reaches_focus_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Rem : SepProp} (Target : SepProp) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ Target ∗ Rem := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (Target ∗ Rem) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm hk

theorem optCp_none_pack (p : BitVec 64) (dq : Dfrac) (t : List (BitVec 8))
    (hp : p.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8) :
    (ptsToU32 p dq 0#32 ∗ ptsTo (p + 4#64) dq t) ⊢ OptChainParamsPBOwn p dq none := by
  dsimp only [OptChainParamsPBOwn]; refine Entails.trans ?_ (sepExists_intro _ t)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem optCp_some_pack (base off off4 off8 : BitVec 64) (dq : Dfrac) (cp : ChainParamsPB)
    (h4 : (base + off) + 4#64 = base + off4 := by rw [BitVec.add_assoc]; rfl)
    (h8 : (base + off) + 8#64 = base + off8 := by rw [BitVec.add_assoc]; rfl)
    (hp : (base + off).toNat + 12 ≤ 2 ^ 64) :
    (ptsToU32 (base + off) dq 1#32 ∗ ptsToU32 (base + off4) dq cp.maxJump ∗
      ptsToU32 (base + off8) dq cp.maxOooKeys) ⊢
      OptChainParamsPBOwn (base + off) dq (some cp) := by
  dsimp only [OptChainParamsPBOwn]; rw [h4, h8]; exact pure_sepConj_intro_left hp Entails.rfl

theorem vn_pack (block : BitVec 64 → Nat → SepProp) (selfPtr akBuf : BitVec 64)
    (dq : Dfrac) (akCap : Nat) (vn : VersionNegotiationPB) (pad : List (BitVec 8))
    (hbnd : selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hak : VecHdrFacts selfPtr akBuf akCap vn.authKey) :
    (OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
      (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
        ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
        VecBody block akBuf dq akCap vn.authKey ∗
        ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
        ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad)) ⊢
      VersionNegotiationPBOwn block selfPtr dq vn := by
  dsimp only [VersionNegotiationPBOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine Entails.trans ?_ (pure_sepConj_intro_left hbnd Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
      ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
      VecBody block akBuf dq akCap vn.authKey) ∗
    (OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
      ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
      ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad)) ?_
  exact sepConj_mono_left _ (spqrByteVecOwn_pack block selfPtr akBuf dq akCap vn.authKey hak)

theorem vn_sum_eq (vn : VersionNegotiationPB) :
    BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) +
      BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) +
      (BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) +
        BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams)) =
      BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
  rw [ofNat_add_comm_eq, ofNat_add_eq, ofNat_add_eq]
  have hvneq := versionNegotiationPBEncodedLen_eq_proto vn
  dsimp only [VersionNegotiationPB.encodedLen, versionNegotiationPBEncodedLen] at hvneq
  congr 1; omega

theorem reaches_peek_optVn {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptVersionNegotiationPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptVersionNegotiationPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [OptVersionNegotiationPBOwn]
  cases opt with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
        OptVersionNegotiationPBOwn block p dq none := by
      dsimp only [OptVersionNegotiationPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord _ (by decide) hrep)
  | some vn =>
    dsimp only [VersionNegotiationPBOwn]
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    refine reaches_peek_byteVec p dq vn.authKey (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let vnTail := OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
      ptsToU32 (p + 0x24#64) dq vn.direction ∗ ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
      ptsTo (p + 0x2c#64) dq pad
    let rest := vrest ∗ vnTail
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
        OptVersionNegotiationPBOwn block p dq (some vn) := by
      dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, rest]
      rw [← Carbon.sepConj_assoc]
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact sepConj_mono_left _ hvrep
    exact Reaches.mono_pre (by dsimp only [rest, vnTail]; sep_perm)
      (hk (BitVec.ofNat 64 cap) rest (cmn_one_cap_eq_false hcap) hrep)

theorem reaches_peek_optChain {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ChainPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptChainPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptChainPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [OptChainPBOwn]
  cases opt with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
        OptChainPBOwn block p dq none := by
      dsimp only [OptChainPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord _ (by decide) hrep)
  | some pb =>
    dsimp only [ChainPBOwn]
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    let rest := ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 0x10#64) dq (BitVec.ofNat 64 pb.links.length) ∗
      (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr dq pb.links ∗
        (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
          ((cap - pb.links.length) * 112) ∗ block bufPtr (cap * 112) else emp)) ∗
      SpqrByteVecOwn block (p + 0x18#64) dq pb.nextRoot ∗
      ptsToU64 (p + 0x30#64) dq pb.currentEpoch ∗ ptsToU64 (p + 0x38#64) dq pb.sendEpoch ∗
      OptChainParamsPBOwn (p + 0x40#64) dq pb.params ∗ ptsToU32 (p + 0x4c#64) dq pb.direction
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptChainPBOwn block p dq (some pb) := by
      dsimp only [OptChainPBOwn, ChainPBOwn, rest]
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left hp Entails.rfl
    rw [Carbon.sepConj_assoc]
    exact hk (BitVec.ofNat 64 cap) rest (cmn_one_cap_eq_false (by omega)) hrep

theorem reaches_peek_optInner {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PqRatchetState.Inner) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPqRatchetInnerPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), InnerWord0Spec opt w →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [OptPqRatchetInnerPBOwn]
  cases opt with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq nicheMinus3Word ∗ ptsTo (p + 8#64) dq tail) ⊢
        OptPqRatchetInnerPBOwn block p dq none := by
      dsimp only [OptPqRatchetInnerPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk nicheMinus3Word _ rfl hrep)
  | some i =>
    cases i with | v1 v =>
    exact reaches_peek_v1State p dq v Entails.rfl fun w rest hw hrep => hk w rest hw hrep

theorem reaches_peek_optEpochDir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [OptEpochDirectionPBOwn]
  cases opt with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
        OptEpochDirectionPBOwn block p dq none := by
      dsimp only [OptEpochDirectionPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord _ (by decide) hrep)
  | some pb =>
    dsimp only [EpochDirectionPBOwn]
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    refine reaches_peek_byteVec p dq pb.next (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let dirTail := SpqrByteVecOwn block (p + 0x18#64) dq pb.prev ∗
      ptsToU32 (p + 0x30#64) dq pb.ctr ∗ ptsTo (p + 0x34#64) dq pad
    let rest := vrest ∗ dirTail
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
        OptEpochDirectionPBOwn block p dq (some pb) := by
      dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn, rest]
      rw [← Carbon.sepConj_assoc]
      refine Entails.trans ?_ (sepExists_intro _ pad)
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact sepConj_mono_left _ hvrep
    exact Reaches.mono_pre (by dsimp only [rest, dirTail]; sep_perm)
      (hk (BitVec.ofNat 64 cap) rest (cmn_one_cap_eq_false hcap) hrep)

theorem savedRegs144_of_sp {rb r r' : MachineRegs} (hs : SavedRegs144 rb r)
    (hsp : r'.sp = rb.sp - 144#64 := by rfl)
    (hsimd : r'.simd = r.simd := by rfl) : SavedRegs144 rb r' :=
  savedRegs144_step hs (hsp.trans hs.1.symm) hsimd

theorem savedRegs144_norm {rb r rMid rb_ret r' : MachineRegs} (hs : SavedRegs144 rb r)
    (hcs : CalleeSavedPreserved rMid rb_ret)
    (hmid_sp : rMid.sp = rb.sp - 144#64 := by rfl)
    (hmid : rMid.simd = r.simd := by rfl)
    (hsp : r'.sp = rb.sp - 144#64 := by rfl)
    (hsimd : r'.simd = rb_ret.simd := by rfl) : SavedRegs144 rb r' :=
  savedRegs144_call (savedRegs144_step hs (hmid_sp.trans hs.1.symm) hmid)
    hcs (hsp.trans hmid_sp.symm) hsimd

theorem reaches_perm_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {Rest1 Rest2 : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest2) post)
    (hperm : Rest1 ⊢ Rest2) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest1) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm)) hk

theorem reaches_perm_head1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {H ctx : SepProp} {r : MachineRegs} {Rest1 Rest2 : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest2) post)
    (hperm : H ∗ Rest1 ⊢ Rest2) :
    Reaches onExit pc (H ∗ ctx ∗ regsOwn r ∗ Rest1) post := by
  refine Reaches.mono_pre ?_ hk
  exact Entails.trans (by sep_perm : (H ∗ ctx ∗ regsOwn r ∗ Rest1) ⊢ ctx ∗ regsOwn r ∗ (H ∗ Rest1))
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm))

/-! ## 2. `VersionNegotiation` Raw-Length Calculation (`+0x034..+0x16c`) -/

private theorem vn_cp_some_0ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr vnWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (cp : ChainParamsPB)
    (rb rM : MachineRegs) (vnRest Frame : SepProp) {post : BitVec 64 → SepProp}
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hcp_bnd : (selfPtr + 0x18#64).toNat + 12 ≤ 2 ^ 64)
    (hsM : SavedRegs144 rb rM)
    (h20M : rM.x20 = selfPtr) (h25M : rM.x25 = vnWord0) (h27M : rM.x27 = outVecPtr)
    (h8M : rM.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey))
    (h9M : rM.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction))
    (h10M : rM.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion))
    (h144 : ∀ r : MachineRegs, SavedRegs144 rb r →
      r.x20 = selfPtr → r.x25 = vnWord0 → r.x27 = outVecPtr →
      r.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      r.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      r.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen (some cp)) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x144#64)
        (ctx ∗ regsOwn r ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp) ∗ vnRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x0ac#64)
      (ctx ∗ regsOwn rM ∗ ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗
        ptsToU32 (selfPtr + 0x1c#64) dq cp.maxJump ∗
        ptsToU32 (selfPtr + 0x20#64) dq cp.maxOooKeys ∗ vnRest ∗ Frame) post := by
  have hcode := env.code_self
  have _ := add_off_al4 0x1c#64 (by change selfPtr.toNat + 28 < _; omega) hself_al
  have _ := add_off_al4 0x20#64 (by change selfPtr.toNat + 32 < _; omega) hself_al
  have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
  have ha20 : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have hcp_some := optChainParamsPBFieldEncodedLen_some cp
  dsimp only [CryptoVerification.SpqrV1.ProtoRepr.chainParamsPBEncodedLen] at hcp_some
  let rM' : MachineRegs :=
    { rM with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
              x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
              x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
              x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
  have hrM : rM = rM' := by
    have hsp := hsM.1; cases rM; dsimp [rM'] at hsp h20M h25M h27M h8M h9M h10M ⊢
    subst hsp h20M h25M h27M h8M h9M h10M; rfl
  conv => arg 3; arg 2; arg 1; rw [hrM]
  dsimp only [rM']; sym_steps to 0x0b0
  sym_branch hmj <;> sym_steps <;> sym_branch hmo <;> sym_steps to 0x144
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20 hcp_bnd]
    refine reaches_perm_head1 (h144 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only
    rw [hcp_some, beq_iff_eq.mp hmj, show u32VarintFieldEncodedLen 0#32 = 0 from rfl, Nat.zero_add,
        u32_field_nonzero (Bool.eq_false_iff.mpr (by simpa using hmo)),
        show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = BitVec.ofNat 64 2 from rfl, ofNat_add_comm_eq]
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20 hcp_bnd]
    refine reaches_perm_head1 (h144 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl ?_) (by sep_perm)
    rw [hcp_some, beq_iff_eq.mp hmj, show cp.maxOooKeys = 0#32 by simpa using hmo]; rfl
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20 hcp_bnd]
    refine reaches_perm_head1 (h144 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only; rw [countLeadingZeros64_bitvec_eq_clz, hcp_some,
        hw_u32_maxjump_len_64 (fun h => by simp [h] at hmj), beq_iff_eq.mp hmo,
        show u32VarintFieldEncodedLen 0#32 = 0 from rfl, Nat.add_zero]
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20 hcp_bnd]
    refine reaches_perm_head1 (h144 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only
    rw [u32_field_nonzero hmo, countLeadingZeros64_bitvec_eq_clz,
        hw_u32_maxjump_len_64 (fun h => by simp [h] at hmj), hcp_some, ofNat_add_comm_eq, Nat.add_assoc]

private theorem vn_cp_len_0a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr vnWord0 off : BitVec 64) (dq : Dfrac) (vn : VersionNegotiationPB)
    (rb rC : MachineRegs) (vnRest Frame : SepProp) {post : BitVec 64 → SepProp}
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hfit_vn : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length < 2 ^ 62)
    (hoff : off = 0x0a0#64 ∨ off = 0x120#64) (hsC : SavedRegs144 rb rC)
    (h20 : rC.x20 = selfPtr) (h25 : rC.x25 = vnWord0) (h27 : rC.x27 = outVecPtr)
    (h8 : rC.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey))
    (h9 : rC.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction))
    (h10 : rC.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion))
    (hk : ∀ r1 : MachineRegs, SavedRegs144 rb r1 →
      r1.x20 = selfPtr → r1.x25 = vnWord0 → r1.x27 = outVecPtr →
      r1.x21 = BitVec.ofNat 64 (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x16c#64)
        (ctx ∗ regsOwn r1 ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
      (ctx ∗ regsOwn rC ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post := by
  have hcode := env.code_self
  have _ := add_off_al4 0x18#64 (by change selfPtr.toNat + 24 < _; omega) hself_al
  suffices h144 : ∀ r : MachineRegs, SavedRegs144 rb r →
      r.x20 = selfPtr → r.x25 = vnWord0 → r.x27 = outVecPtr →
      r.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      r.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      r.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x144#64)
        (ctx ∗ regsOwn r ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post by
    let rC' : MachineRegs :=
      { rC with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
                x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
                x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
                x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
    have hrC : rC = rC' := by
      have hsp := hsC.1; cases rC; dsimp [rC'] at hsp h20 h25 h27 h8 h9 h10 ⊢
      subst hsp h20 h25 h27 h8 h9 h10; rfl
    conv => arg 3; arg 2; arg 1; rw [hrC]
    cases hcp : vn.chainParams with
    | none =>
      refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x18#64) dq none) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptChainParamsPBOwn]
      rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun t => ?_
      rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun htp => ?_
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ctx ∗ regsOwn rC' ∗ ptsToU32 (selfPtr + 0x18#64) dq 0#32 ∗
        ptsTo ((selfPtr + 0x18#64) + 4#64) dq t ∗ vnRest ∗ Frame) ?_
      dsimp only [rC']
      rcases hoff with rfl | rfl <;> sym_steps to 0x144 <;>
        (sep_rw [optCp_none_pack (selfPtr + 0x18#64) dq t htp]
         exact reaches_perm_head1
           (h144 _ (savedRegs144_of_sp hsC) rfl rfl rfl rfl rfl rfl (by rw [hcp]; rfl))
           (by rw [hcp]; sep_perm))
    | some cp =>
      refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp)) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptChainParamsPBOwn]
      rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hcp_bnd => ?_
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ctx ∗ regsOwn rC' ∗ ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗
        ptsToU32 ((selfPtr + 0x18#64) + 4#64) dq cp.maxJump ∗
        ptsToU32 ((selfPtr + 0x18#64) + 8#64) dq cp.maxOooKeys ∗ vnRest ∗ Frame) ?_
      have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1c, ha20]; dsimp only [rC']
      rcases hoff with rfl | rfl <;> sym_steps to 0x0ac <;>
        exact vn_cp_some_0ac env selfPtr outVecPtr vnWord0 dq vn cp rb _ vnRest Frame
          hself_al hbnd48 hcp_bnd (savedRegs144_of_sp hsC) rfl rfl rfl rfl rfl rfl
          fun r hs h20_r h25_r h27_r h8_r h9_r h10_r h11_r =>
            reaches_perm_tail (h144 r hs h20_r h25_r h27_r h8_r h9_r h10_r (by rw [hcp]; exact h11_r))
              (by rw [hcp]; exact Entails.rfl)
  intro r144 hs144 h20_4 h25_4 h27_4 h8_4 h9_4 h10_4 h11_4
  let r144' : MachineRegs :=
    { r144 with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
                x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
                x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
                x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion),
                x11 := BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) }
  have hr144 : r144 = r144' := by
    have hsp := hs144.1; cases r144; dsimp [r144'] at hsp h20_4 h25_4 h27_4 h8_4 h9_4 h10_4 h11_4 ⊢
    subst hsp h20_4 h25_4 h27_4 h8_4 h9_4 h10_4 h11_4; rfl
  conv => arg 3; arg 2; arg 1; rw [hr144]
  dsimp only [r144']; sym_steps to 0x16c
  refine hk _ (savedRegs144_of_sp hs144) rfl rfl rfl ?_
  dsimp only; rw [countLeadingZeros64_bitvec_eq_clz, vn_sum_eq vn]
  exact hw_msg_wrap_len VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩ (by omega)

theorem vn_raw_len_034 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (env : StateEncEnv onExit pl ctx) {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr vnWord0 : BitVec 64) (dq : Dfrac) (vn : VersionNegotiationPB)
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hself_al : selfPtr.toNat % 8 = 0)
    (hfit_vn : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length < 2 ^ 62)
    (hs0 : SavedRegs144 rb r0) (hx20 : r0.x20 = selfPtr) (hx25 : r0.x25 = vnWord0)
    (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ r1 : MachineRegs, SavedRegs144 rb r1 →
      r1.x20 = selfPtr → r1.x25 = vnWord0 → r1.x27 = outVecPtr →
      r1.x21 = BitVec.ofNat 64 (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x16c#64)
        (ctx ∗ regsOwn r1 ∗ VersionNegotiationPBOwn block selfPtr dq vn ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x034#64)
      (ctx ∗ regsOwn r0 ∗ VersionNegotiationPBOwn block selfPtr dq vn ∗ Frame) post := by
  have hcode := env.code_self
  refine reaches_focus_left (VersionNegotiationPBOwn block selfPtr dq vn) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [VersionNegotiationPBOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd48, hpad⟩ => ?_
  refine reaches_focus_left (SpqrByteVecOwn block selfPtr dq vn.authKey) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SpqrByteVecOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun akCap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun akBuf => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hak_hdr => ?_
  have _ := add_off_al4 0x24#64 (by change selfPtr.toNat + 36 < _; omega) hself_al
  have _ := add_off_al4 0x28#64 (by change selfPtr.toNat + 40 < _; omega) hself_al
  let vnRest := ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗
    ptsToU64 (selfPtr + 8#64) dq akBuf ∗
    ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
    VecBody block akBuf dq akCap vn.authKey ∗
    ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
    ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad
  refine Reaches.mono_pre (by dsimp only [vnRest, VecBody]; sep_perm :
    _ ⊢ ctx ∗ regsOwn r0 ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) ?_
  have hr0 : r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr } := by
    have hsp := hs0.1; cases r0; dsimp at hsp hx20 hx25 hx27; subst hsp hx20 hx25 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  have hcp_t : ∀ (off : BitVec 64) (r : MachineRegs),
      (off = 0x0a0#64 ∨ off = 0x120#64) → SavedRegs144 rb r →
      r.x20 = selfPtr → r.x25 = vnWord0 → r.x27 = outVecPtr →
      r.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      r.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
        (ctx ∗ regsOwn r ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post :=
    fun off r hoff hs h20 h25 h27 h8 h9 h10 =>
      vn_cp_len_0a0 env selfPtr outVecPtr vnWord0 off dq vn rb r vnRest Frame hself_al hbnd48 hfit_vn
        hoff hs h20 h25 h27 h8 h9 h10 fun r1 hs1 h20_1 h25_1 h27_1 h21_1 => by
          dsimp only [vnRest]; sep_rw [vn_pack block selfPtr akBuf dq akCap vn pad ⟨hbnd48, hpad⟩ hak_hdr]
          exact reaches_perm_head1 (hk r1 hs1 h20_1 h25_1 h27_1 h21_1) (by sep_perm)
  suffices h58 : ∀ r : MachineRegs, SavedRegs144 rb r →
      r.x20 = selfPtr → r.x25 = vnWord0 → r.x27 = outVecPtr →
      r.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x058#64)
        (ctx ∗ regsOwn r ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post by
    dsimp only [vnRest]; sym_steps; sym_branch hak
    · exact reaches_perm_tail
        (h58 _ (savedRegs144_of_sp hs0) rfl rfl rfl (bytes_field_zero (by omega) hak))
        (by dsimp only [vnRest]; sep_perm)
    · sym_steps to 0x058
      exact reaches_perm_tail
        (h58 _ (savedRegs144_of_sp hs0) rfl rfl rfl (by dsimp only; exact bytes_field_nonzero hak))
        (by dsimp only [vnRest]; sep_perm)
  intro r58 hs58 h20 h25 h27 h8
  let r58' : MachineRegs :=
    { r58 with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
               x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) }
  have hr58 : r58 = r58' := by
    have hsp := hs58.1; cases r58; dsimp [r58'] at hsp h20 h25 h27 h8 ⊢
    subst hsp h20 h25 h27 h8; rfl
  conv => arg 3; arg 2; arg 1; rw [hr58]
  dsimp only [r58', vnRest]; sym_steps; sym_branch hdir
  · rw [sext32_trunc32] at hdir; have hd0 : vn.direction = 0#32 := beq_iff_eq.mp hdir
    sym_steps; sym_branch hmv
    · rw [sext32_trunc32] at hmv; sym_steps to 0x0a0
      exact reaches_perm_tail
        (hcp_t 0x0a0#64 _ (Or.inl rfl) (savedRegs144_of_sp hs58) rfl rfl rfl rfl (by rw [hd0]; rfl)
          (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (by simpa using hmv)))
        (by dsimp only [vnRest]; sep_perm)
    · rw [sext32_trunc32] at hmv; sym_steps to 0x120
      exact reaches_perm_tail
        (hcp_t 0x120#64 _ (Or.inr rfl) (savedRegs144_of_sp hs58) rfl rfl rfl rfl (by rw [hd0]; rfl)
          (by rw [show vn.minVersion = 0#32 by simpa using hmv]; rfl))
        (by dsimp only [vnRest]; sep_perm)
  · rw [sext32_trunc32] at hdir; have hdne : vn.direction ≠ 0#32 := fun h => by simp [h] at hdir
    sym_steps; sym_branch hmv
    · rw [sext32_trunc32] at hmv; sym_steps to 0x120
      exact reaches_perm_tail
        (hcp_t 0x120#64 _ (Or.inr rfl) (savedRegs144_of_sp hs58) rfl rfl rfl rfl
          (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne)
          (by rw [beq_iff_eq.mp hmv]; rfl))
        (by dsimp only [vnRest]; sep_perm)
    · rw [sext32_trunc32] at hmv; sym_steps to 0x0a0
      exact reaches_perm_tail
        (hcp_t 0x0a0#64 _ (Or.inl rfl) (savedRegs144_of_sp hs58) rfl rfl rfl rfl
          (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne)
          (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (fun h => by simp [h] at hmv)))
        (by dsimp only [vnRest]; sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase
