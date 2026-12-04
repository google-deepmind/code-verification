/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.Lift.AbiBridge
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.VDec.IR.WP
public meta import ProofLib.VDec.IR.Focus
public meta import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.FnTermSound

/-!
# SPQR v1.6.0 `States::into_pb` VDec Stepper & Materialized-Alloca Lift (`StatesIntoPbBranchHelpers`)

Generic untrusted (`Role::Proof`, `0` TCB edits) VDec infrastructure for `States::into_pb`:
1. Proto `Relocatable` instances extending `LibsignalBinary.Proofs.Spqr.RelocOwn`.
2. 8-byte `ptsToU64` + `ptsToUninit` carving/load/store `wpOps` rules and automated
   `vdec_w64_steps` / `vdec_carve_uninit` tactics.
3. Materialized-alloca `liftFnAtom_abi_sret_sound_alloca1_mat160` wrapper lifting `IRReaches`
   over a materialized 160-byte stack prefix (`[ab 0, ab 0 + 0xa0)`) to `Carbon.AbiCallOk`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPbBranchHelpers

public section

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow
  CalleeSavedPreservedFor regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  stackBelow_alloc stackBelow_free_uninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_elim_right sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
)
open Carbon.Pure (
  leBytes128_append word64OfBytesLE_leBytes128_lo word64OfBytesLE_leBytes128_hi
  word128OfBytesLE_leBytes128 leBytes64_word64OfBytesLE
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder Authenticator
  ProtoPolynomialEncoder ProtoPolynomialDecoder
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  AuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32
  relocatable_vecHdr24
)
open VDec.IR (
  Ty Op Val IRFn CalleeEnv AllocaId AllocaBaseOk IRCallSpec IRReaches
  wpOps wpBlock wpTerm allocasUninit envGet wpOps_step wpOps_loadQ
  wpOps_storeQ_uninit wpOps_storePairQ_uninit wpOps_store64_uninit wpOps_storePair64_uninit
)
open VDec.Lift (
  FnMachCFG FnMachBlock FnHints FnBlockInHint FnLiftState FrameLayout
  CalleeAbiEnv CalleeAddrOk FnAbiBridge OnlyArgsRetsSret
  abiEntryLocsSret abiRetRegs abiCallSpecSret abiCallPostSret
  checkFnDecompiled checkFnMachBlock checkFnMachAtom_block checkFnMachAtom_block_term_sym
  checkEntryBin initFnBlockState initFnBlockState_spec
  liftFn liftFnBlock liftFnBlocks
  liftFnInsts liftFnInsts_delta liftFnInsts_sound
  liftFnTerm liftFnTerm_delta liftFnTerm_sound
  fnMachInstsByteLen allocaBaseOf framePrivateOwn framePartition_split framePartition_remerge
  frameLayout_alloca_pos allocaBaseOf_nonNull_and_align8 allocasUninit_va_bounds_all
  fnAbiBridge_of_only_sret
  checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
  valsMatchEntryLocs envGet_reverse_of_getElem?'
  FnStateRel SimdCalleePreservedMask CalleeReg
)

/-! ## 1. Arithmetic & Proto `Relocatable` Helpers -/

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem add_bound_le {p : BitVec 64} {k m total : Nat}
    (hbnd : p.toNat + total ≤ 2 ^ 64) (hle : k + m ≤ total := by omega) :
    (p + BitVec.ofNat 64 k).toNat + m ≤ 2 ^ 64 :=
  add_ofNat_bound (by omega)

theorem add_align8_le {p : BitVec 64} {k total : Nat}
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + total ≤ 2 ^ 64)
    (hk8 : k % 8 = 0 := by decide) (hlt : k < total := by omega) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hp := p.isLt
  have hk64 : k < 2 ^ 64 := by omega
  have hsum : p.toNat + k < 2 ^ 64 := by omega
  have hmod : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [BitVec.toNat_add, hmod, Nat.mod_eq_of_lt hsum]
  omega

theorem relocatable_spqrNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => SpqrNestedByteVecOwn block p .full vecs) := by
  unfold SpqrNestedByteVecOwn
  apply Relocatable.sepExists; intro cap
  apply Relocatable.sepExists; intro bufPtr
  let R : SepProp :=
    if cap = 0 then emp
    else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
         block bufPtr (cap * 24)
       else emp)
  let φ : Prop :=
    vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64
  have hcore := Relocatable.bound_left (Relocatable.pure_left φ fun _ =>
    Relocatable.frame_const R (relocatable_vecHdr24 (BitVec.ofNat 64 cap) bufPtr
      (BitVec.ofNat 64 vecs.length)))
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) hcore
  · apply pure_sepConj_elim_left; intro hp'
    apply pure_sepConj_elim_left; intro hrest
    refine Entails.trans ?_ (pure_intro_left ⟨hp', hrest⟩)
    dsimp only [R]; sep_perm
  · dsimp only [R]
    apply pure_sepConj_elim_left; rintro ⟨hp', hrest⟩
    exact Entails.trans (by sep_perm) (Entails.trans (pure_intro_left hrest) (pure_intro_left hp'))

@[simp]
theorem optProtoAuthenticatorOwn_some_intoPb {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (auth : Authenticator) :
    OptProtoAuthenticatorOwn block ptr dq (some ((spqrAuthApi F).into_pb auth)) =
      AuthenticatorOwn block ptr dq auth := rfl

@[simp]
theorem optPolyEncoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (enc : PolyEncoder) :
    OptPolyEncoderPBOwn block ptr dq (some (spqrPolyApi.encoder_into_pb enc)) =
      ProtoPolyEncoderOwn block ptr dq enc.intoPb := rfl

@[simp]
theorem optPolyDecoderPBOwn_some_intoPb
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (dec : PolyDecoder) :
    OptPolyDecoderPBOwn block ptr dq (some (spqrPolyApi.decoder_into_pb dec)) =
      ProtoPolyDecoderOwn block ptr dq dec.intoPb := rfl

theorem relocatable_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialEncoder) :
    Relocatable 0x38 (fun p => ProtoPolyEncoderOwn block p .full pb) := by
  have hbody : ∀ pad : List (BitVec 8), pad.length = 4 →
      Relocatable 0x38 (fun p =>
        SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys ∗
        ptsToU32 (p + 0x30#64) .full pb.idx ∗
        ptsTo (p + 0x34#64) .full pad) := by
    intro pad hpad
    have h56 := Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
          (relocatable_spqrNestedByteVecOwn block pb.polys))
        (relocatable_ptsToU32 pb.idx))
      (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h56
    · change (((SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys) ∗
        ptsToU32 (p + 0x30#64) .full pb.idx) ∗ ptsTo (p + 0x34#64) .full pad) ⊢ _
      sep_perm
    · change _ ⊢ (((SpqrNestedByteVecOwn block p .full pb.pts ∗
        SpqrNestedByteVecOwn block (p + 0x18#64) .full pb.polys) ∗
        ptsToU32 (p + 0x30#64) .full pb.idx) ∗ ptsTo (p + 0x34#64) .full pad)
      sep_perm
  unfold ProtoPolyEncoderOwn
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.sepExists fun pad =>
      Relocatable.bound_left (Relocatable.pure_left (pad.length = 4) fun hp => hbody pad hp))
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hpad
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hbnd, hpad⟩
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left hpad) (pure_intro_left hbnd)

theorem relocatable_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (pb : ProtoPolynomialDecoder) :
    Relocatable 0x28 (fun p => ProtoPolyDecoderOwn block p .full pb) := by
  have hbody : ∀ pad : List (BitVec 8), pad.length = 7 →
      Relocatable 0x28 (fun p =>
        SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (p + 0x21#64) .full pad) := by
    intro pad hpad
    have h40 := Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq
          (Relocatable.seq (relocatable_spqrNestedByteVecOwn block pb.pts)
            (relocatable_ptsToU32 pb.ptsNeeded))
          (relocatable_ptsToU32 pb.polys))
        (relocatable_ptsToU8 (if pb.isComplete then 1#8 else 0#8)))
      (relocatable_ptsTo pad hpad)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h40
    · change ((((SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded) ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys) ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x21#64) .full pad) ⊢ _
      sep_perm
    · change _ ⊢ ((((SpqrNestedByteVecOwn block p .full pb.pts ∗
        ptsToU32 (p + 0x18#64) .full pb.ptsNeeded) ∗
        ptsToU32 (p + 0x1c#64) .full pb.polys) ∗
        ptsToU8 (p + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8)) ∗
        ptsTo (p + 0x21#64) .full pad)
      sep_perm
  unfold ProtoPolyDecoderOwn
  refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩)
    (Relocatable.sepExists fun pad =>
      Relocatable.bound_left (Relocatable.pure_left (pad.length = 7) fun hp => hbody pad hp))
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; intro hbnd
    apply pure_sepConj_elim_left; intro hpad
    apply Entails.trans _ (sepExists_intro _ pad)
    exact pure_intro_left ⟨hbnd, hpad⟩
  · apply sepExists_elim; intro pad
    apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad⟩
    apply Entails.trans _ (sepExists_intro _ pad)
    exact Entails.trans (pure_intro_left hpad) (pure_intro_left hbnd)

/-! ## 2. 8-Byte Word-Cell `wpOps` Rules & Uninit Carving Lemmas -/

theorem leBytes128_eq_extractLsb' (v : BitVec 128) :
    leBytes128 v = leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64) := by
  have hv : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_append]
    by_cases h : i < 64
    · rw [dite_eq_left h, BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
    · rw [dite_eq_right h, BitVec.getElem_extractLsb', show 64 + (i - 64) = i by omega,
          BitVec.getLsbD_eq_getElem hi]
  conv => lhs; rw [hv]
  exact leBytes128_append _ _

theorem word128OfBytesLE_append_leBytes64 (lo hi : BitVec 64) :
    word128OfBytesLE (leBytes64 lo ++ leBytes64 hi) 0 = hi ++ lo := by
  rw [← leBytes128_append, word128OfBytesLE_leBytes128]

theorem ptsTo_append_u64 (a : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    ptsTo a dq (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 a dq v1 ∗ ptsToU64 (a + 8#64) dq v2) :=
  ptsTo_append (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp)

theorem wpOps_loadQ_u64 {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {a1 a2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = a1)
    (haddr2 : a1 + 8#64 = a2)
    (hent : P ⊢ ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R)
    (hnext : wpOps callees allocaBase rest (.v128 (v2 ++ v1) :: env)
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R) k) :
    wpOps callees allocaBase (.loadQ addrIdx :: rest) env P k := by
  have hmerge : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2) =
      ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← haddr2]; exact (ptsTo_append_u64 a1 dq v1 v2).symm
  refine wpOps_loadQ (dq := dq) (bs := leBytes64 v1 ++ leBytes64 v2) (R := R) rfl ?_ ?_
  · rw [haddr1, ← hmerge]; exact Entails.trans hent (Entails.of_eq (sepConj_assoc _ _ _).symm)
  · rw [word128OfBytesLE_append_leBytes64, haddr1, ← hmerge]
    exact wpOps.conseq (Entails.of_eq (sepConj_assoc _ _ _)) hnext

theorem wpOps_loadPairQ_u64 {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {a1 a2 a3 a4 : BitVec 64} {dq : Dfrac} {v1 v2 v3 v4 : BitVec 64}
    {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = a1)
    (haddr2 : a1 + 8#64 = a2) (haddr3 : a1 + 16#64 = a3) (haddr4 : a1 + 24#64 = a4)
    (hent : P ⊢ ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R)
    (hnext : wpOps callees allocaBase rest (.v128 (v4 ++ v3) :: .v128 (v2 ++ v1) :: env)
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R) k) :
    wpOps callees allocaBase (.loadPairQ addrIdx :: rest) env P k := by
  have hm1 : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2) =
      ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← haddr2]; exact (ptsTo_append_u64 a1 dq v1 v2).symm
  have ha38 : a3 + 8#64 = a4 := by
    rw [← haddr3, ← haddr4, BitVec.add_assoc]; rfl
  have hm2 : (ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4) =
      ptsTo a3 dq (leBytes64 v3 ++ leBytes64 v4) := by
    rw [← ha38]; exact (ptsTo_append_u64 a3 dq v3 v4).symm
  refine wpOps_step ⟨dq, leBytes64 v1 ++ leBytes64 v2, leBytes64 v3 ++ leBytes64 v4, R, rfl, rfl, ?_, ?_⟩
  · rw [haddr1, haddr3, ← hm1, ← hm2]
    exact Entails.trans hent (by sep_perm)
  · rw [word128OfBytesLE_append_leBytes64, word128OfBytesLE_append_leBytes64, haddr1, haddr3, ← hm1, ← hm2]
    exact wpOps.conseq (by sep_perm) hnext

theorem wpOps_store64_bupd {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr newV : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv : (envGet env valIdx).as64 = newV)
    (hcarve : P ⊢ |==> (ptsToUninit addr 8 ∗ R))
    (hnext : wpOps callees allocaBase rest env (ptsToU64 addr .full newV ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  refine wpOps.conseq hcarve (wpOps.bupd ?_)
  refine wpOps_store64_uninit (R := R) (by rw [haddr]; exact Entails.rfl) ?_
  rw [haddr, hv]
  exact hnext

theorem wpOps_storePair64_bupd {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr a2 new1 new2 : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (ha2 : addr + 8#64 = a2)
    (hv1 : (envGet env v1Idx).as64 = new1)
    (hv2 : (envGet env v2Idx).as64 = new2)
    (hcarve : P ⊢ |==> (ptsToUninit addr 16 ∗ R))
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr .full new1 ∗ ptsToU64 a2 .full new2 ∗ R) k) :
    wpOps callees allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env P k := by
  refine wpOps.conseq hcarve (wpOps.bupd ?_)
  refine wpOps_storePair64_uninit (R := R) (by rw [haddr]; exact Entails.rfl) ?_
  rw [haddr, ha2, hv1, hv2]
  exact hnext

theorem wpOps_storeQ_bupd {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr a2 lo hi : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (ha2 : addr + 8#64 = a2)
    (hv : leBytes128 (envGet env valIdx).as128 = leBytes64 lo ++ leBytes64 hi)
    (hcarve : P ⊢ |==> (ptsToUninit addr 16 ∗ R))
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr .full lo ∗ ptsToU64 a2 .full hi ∗ R) k) :
    wpOps callees allocaBase (.storeQ addrIdx valIdx :: rest) env P k := by
  refine wpOps.conseq hcarve (wpOps.bupd ?_)
  refine wpOps_storeQ_uninit (R := R) (by rw [haddr]; exact Entails.rfl) ?_
  rw [haddr, hv, ptsTo_append_u64, ha2]
  exact wpOps.conseq (Entails.of_eq (sepConj_assoc _ _ _)) hnext

theorem wpOps_storePairQ_bupd {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr a2 a3 a4 lo1 hi1 lo2 hi2 : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (ha2 : addr + 8#64 = a2) (ha3 : addr + 16#64 = a3) (ha4 : addr + 24#64 = a4)
    (hv1 : leBytes128 (envGet env v1Idx).as128 = leBytes64 lo1 ++ leBytes64 hi1)
    (hv2 : leBytes128 (envGet env v2Idx).as128 = leBytes64 lo2 ++ leBytes64 hi2)
    (hcarve : P ⊢ |==> (ptsToUninit addr 32 ∗ R))
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr .full lo1 ∗ ptsToU64 a2 .full hi1 ∗
       ptsToU64 a3 .full lo2 ∗ ptsToU64 a4 .full hi2 ∗ R) k) :
    wpOps callees allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k := by
  have ha38 : a3 + 8#64 = a4 := by
    rw [← ha3, ← ha4, BitVec.add_assoc]; rfl
  refine wpOps.conseq hcarve (wpOps.bupd ?_)
  refine wpOps_storePairQ_uninit (R := R) (by rw [haddr]; exact Entails.rfl) ?_
  rw [haddr, hv1, hv2, ptsTo_append_u64, ptsTo_append_u64, ha2, ha3, ha38]
  exact wpOps.conseq (by sep_perm) hnext

theorem bupd_carve_u64 {P R : SepProp} {a target v : BitVec 64}
    (ha : a = target) (hent : P ⊢ ptsToU64 a .full v ∗ R) :
    P ⊢ |==> (ptsToUninit target 8 ∗ R) := by
  subst ha
  exact Entails.trans hent (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full a (leBytes64 v)))
    (bupd_frame_r _ R))

theorem bupd_carve_uninit_exact {P R : SepProp} {a target : BitVec 64} {n : Nat}
    (ha : a = target) (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target n ∗ R) := by
  subst ha; exact Entails.trans hent (bupd_intro _)

theorem bupd_carve_uninit_left {P R : SepProp} {a target aHi : BitVec 64} {n w nHi : Nat}
    (ha : a = target) (hn : w + nHi = n) (h64 : w + nHi ≤ 2 ^ 64)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit aHi nHi ∗ R)) := by
  subst ha; subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hHi, sepConj_assoc]
  exact Entails.rfl

theorem bupd_carve_uninit_right {P R : SepProp} {a target : BitVec 64} {n nLo w : Nat}
    (hn : nLo + w = n) (h64 : nLo + w ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64, hMid]
  sep_perm

theorem bupd_carve_uninit_mid {P R : SepProp} {a target aHi : BitVec 64} {n nLo w nHi : Nat}
    (hn : nLo + (w + nHi) = n) (h64a : nLo + (w + nHi) ≤ 2 ^ 64) (h64b : w + nHi ≤ 2 ^ 64)
    (hMid : a + BitVec.ofNat 64 nLo = target)
    (hHi : target + BitVec.ofNat 64 w = aHi)
    (hent : P ⊢ ptsToUninit a n ∗ R) :
    P ⊢ |==> (ptsToUninit target w ∗ (ptsToUninit a nLo ∗ ptsToUninit aHi nHi ∗ R)) := by
  subst hn
  refine Entails.trans hent (Entails.trans ?_ (bupd_intro _))
  rw [ptsToUninit_add h64a, hMid, ptsToUninit_add h64b, hHi]
  sep_perm

theorem bupd_carve_join {P R1 R2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 n : Nat}
    (hn : n1 + n2 = n) (h64 : n1 + n2 ≤ 2 ^ 64)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2)
    (h1 : P ⊢ |==> (ptsToUninit a1 n1 ∗ R1))
    (h2 : R1 ⊢ |==> (ptsToUninit a2 n2 ∗ R2)) :
    P ⊢ |==> (ptsToUninit a1 n ∗ R2) := by
  subst hn
  have hstep : (ptsToUninit a1 n1 ∗ R1) ⊢ |==> (ptsToUninit a1 (n1 + n2) ∗ R2) := by
    refine Entails.trans (sepConj_mono_right _ h2) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [ptsToUninit_add h64, ha2, sepConj_assoc]
    exact Entails.rfl
  exact Entails.trans h1 (Entails.trans (bupd_mono hstep) (Entails.of_eq (bupd_trans _)))

theorem wpOps_bupd_conseq {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P Q : SepProp} {k : List Val → SepProp → Prop}
    (h : P ⊢ |==> Q) (hnext : wpOps callees allocaBase ops env Q k) :
    wpOps callees allocaBase ops env P k :=
  wpOps.conseq h (wpOps.bupd hnext)

theorem irReaches_reloc_focus {fn : IRFn} {callees : CalleeEnv}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List Val}
    {sz : Nat} {Q : BitVec 64 → SepProp} {ptr : BitVec 64} {P R : SepProp}
    (hrel : Relocatable sz Q)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hperm : P ⊢ Q ptr ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst) →
      IRReaches fn callees ab post bid args (ptsTo ptr .full bs ∗ H ∗ R) tailPost) :
    IRReaches fn callees ab post bid args P tailPost := by
  refine IRReaches.conseq (Entails.trans hperm (sepConj_mono_left R (hrel ptr hbnd))) ?_
  rw [sepExists_sepConj_left]; apply IRReaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply IRReaches.exists_left; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst
  refine IRReaches.conseq
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ R))
    (IRReaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec)

theorem wpOps_reloc_focus {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {k : List Val → SepProp → Prop}
    {sz : Nat} {Q : BitVec 64 → SepProp} {ptr : BitVec 64} {P R : SepProp}
    (hrel : Relocatable sz Q)
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hperm : P ⊢ Q ptr ∗ R := by sep_frame; exact Entails.rfl)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst) →
      wpOps callees ab ops env (ptsTo ptr .full bs ∗ H ∗ R) k) :
    wpOps callees ab ops env P k := by
  refine wpOps.conseq (Entails.trans hperm (sepConj_mono_left R (hrel ptr hbnd))) ?_
  rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply wpOps.exists_left; intro H
  let φ := bs.length = sz ∧
    ∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ Q dst
  refine wpOps.conseq
    (by sep_perm : ((⌜φ⌝ ∗ ptsTo ptr .full bs ∗ H) ∗ R) ⊢ ⌜φ⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ R))
    (wpOps.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec)

theorem words64_split_8 {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 + n) :
    ∃ (w : BitVec 64) (rest : List (BitVec 8)),
      rest.length = n ∧ bs = leBytes64 w ++ rest := by
  refine ⟨word64OfBytesLE (bs.take 8) 0, bs.drop 8, by simp; omega, ?_⟩
  have htake : (bs.take 8).length = 8 := by simp; omega
  have hw : leBytes64 (word64OfBytesLE (bs.take 8) 0) = bs.take 8 := by
    rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  rw [hw, List.take_append_drop]

theorem bs_words2 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ∃ w0 w1 : BitVec 64, bs = leBytes64 w0 ++ leBytes64 w1 := by
  rcases words64_split_8 (n := 8) h with ⟨w0, r1, hr1, rfl⟩
  refine ⟨w0, word64OfBytesLE r1 0, ?_⟩
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
  rcases words64_split_8 (n := 16) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words2 hr1 with ⟨w1, w2, rfl⟩; exact ⟨w0, w1, w2, rfl⟩

theorem bs_words4 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) := by
  rcases words64_split_8 (n := 24) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words3 hr1 with ⟨w1, w2, w3, rfl⟩; exact ⟨w0, w1, w2, w3, rfl⟩

theorem bs_words5 {bs : List (BitVec 8)} (h : bs.length = 40) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4))) := by
  rcases words64_split_8 (n := 32) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words4 hr1 with ⟨w1, w2, w3, w4, rfl⟩; exact ⟨w0, w1, w2, w3, w4, rfl⟩

theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5)))) := by
  rcases words64_split_8 (n := 40) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words5 hr1 with ⟨w1, w2, w3, w4, w5, rfl⟩; exact ⟨w0, w1, w2, w3, w4, w5, rfl⟩

theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6))))) := by
  rcases words64_split_8 (n := 48) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words6 hr1 with ⟨w1, w2, w3, w4, w5, w6, rfl⟩; exact ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩

theorem ptsTo_split_u64_3 (a : BitVec 64) (w0 w1 w2 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp),
      ptsTo_append_u64, BitVec.add_assoc]; rfl

theorem ptsTo_split_u64_4 (a : BitVec 64) (w0 w1 w2 w3 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

theorem ptsTo_split_u64_5 (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4)))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_4]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

theorem ptsTo_split_u64_6 (a : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5))))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_5]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

theorem ptsTo_split_u64_7 (a : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    ptsTo a .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6)))))) =
      (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗
       ptsToU64 (a + 16#64) .full w2 ∗ ptsToU64 (a + 24#64) .full w3 ∗
       ptsToU64 (a + 32#64) .full w4 ∗ ptsToU64 (a + 40#64) .full w5 ∗
       ptsToU64 (a + 48#64) .full w6) := by
  rw [ptsTo_append (bs1 := leBytes64 w0) (by simp), ptsTo_split_u64_6]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

/-! ## 3. Materialized-Alloca `sret` VDec Lifter (`[ab 0, ab 0 + 0xa0)`) -/

private theorem initFnBlockState_entry_sret1_sound {pl : LinkPlacement} {lay : FrameLayout}
    {entryBin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty} {rb0 : MachineRegs}
    {atomBase : BitVec 64}
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret 1)
    (hchk : checkEntryBin entryBin = true)
    (hinit : initFnBlockState lay entryBin = some (st0, paramTys))
    (hsp_bound : lay.frameSize ≤ rb0.sp.toNat)
    (hsp_align : rb0.sp.toNat % 16 = 0) :
    let entryArgs : List Val := [.i64 rb0.x8, .i64 rb0.x0]
    FnStateRel pl lay rb0 st0 entryArgs.reverse rb0 atomBase ∧
    st0.slots = List.replicate lay.numSlots none := by
  intro entryArgs
  unfold checkEntryBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hsp0, hfl0⟩, hsymAll⟩, hssaAll⟩, _⟩ := hchk
  obtain ⟨hd, hvd, hspT, hspLo, hspHi, hspAl, hslLen, _, hflNext, hgprT, hvregT, hslotT⟩ :=
    initFnBlockState_spec hinit
  simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at hflNext
  have hlen : entryArgs.length = entryBin.ssaLocs.length := by simp [entryArgs, hlocs, abiEntryLocsSret, VDec.Lift.abiEntryLocs]
  have hslots_none : ∀ (sid : Nat) (sv : VDec.Lift.SymVal), (st0.slots[sid]?).join = some sv → False := by
    intro sid sv hs
    rcases hslotT sid sv hs with ⟨_, hmem⟩ | ⟨k, ty, _, hgetk, _, _⟩
    · have := hsymAll (.slot sid, sv) hmem; simp at this
    · have := hssaAll (.slot sid, ty) (List.mem_of_getElem? hgetk); simp at this
  have hslots_eq : st0.slots = List.replicate lay.numSlots none := by
    apply List.ext_getElem
    · simp [hslLen]
    · intro i hi1 hi2
      rw [List.getElem_replicate]
      cases hget : st0.slots[i] with
      | none => rfl
      | some sv =>
        exfalso; apply hslots_none i sv
        rw [List.getElem?_eq_getElem hi1, hget]; rfl
  refine ⟨{
    depth := hd, vdepth := hvd, slots_len := hslLen
    len_eq := by simp [hlen, hflNext.2]
    sp_bound := hsp_bound, sp_align := hsp_align
    sp_eq := by rw [hspT, hsp0]; simp
    sp_range := by rw [hspT]; exact ⟨hspLo, hspHi⟩
    sp_off_align := by rw [hspT]; exact hspAl
    d_saved := SimdCalleePreservedMask.refl _ rb0
    gpr_ok := ?_
    vreg_ok := by
      intro idx id hv
      obtain ⟨k, _, hgetk, _⟩ := hvregT idx id hv
      rw [hlocs] at hgetk
      rcases k with _ | _ | k <;> simp [abiEntryLocsSret, VDec.Lift.abiEntryLocs] at hgetk
    slots_wf := fun sid sv hs => (hslots_none sid sv hs).elim
    flags_ok := fun _ hf => by rw [hflNext.1] at hf; cases hf }, hslots_eq⟩
  intro idx sv h31 hg
  rcases hgprT idx sv h31 hg with ⟨hsym_sv, hmem⟩ | ⟨k, ty, hk, hgetk, _, rfl⟩
  · have h1 := hsymAll (.gpr idx, sv) hmem
    cases sv with
    | ssa _ _ | entrySp _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at h1
    | savedCallee c =>
      have hidx : idx = c.toIdx := beq_iff_eq.mp h1
      subst hidx
      exact ⟨trivial, (CalleeReg.read_eq_readReg64 rb0 c).symm⟩
  · rw [hlocs] at hgetk
    have hnext2 : st0.nextId = 2 := by simpa [hlocs, abiEntryLocsSret, VDec.Lift.abiEntryLocs] using hflNext.2
    rcases k with _ | _ | k
    · simp [abiEntryLocsSret, VDec.Lift.abiEntryLocs] at hgetk
      rcases hgetk with ⟨rfl, rfl⟩
      exact ⟨by rw [hnext2]; simp [VDec.Lift.symValWf], by simp [entryArgs, hnext2]; rfl⟩
    · simp [abiEntryLocsSret, VDec.Lift.abiEntryLocs] at hgetk
      rcases hgetk with ⟨rfl, rfl⟩
      exact ⟨by rw [hnext2]; simp [VDec.Lift.symValWf], by simp [entryArgs, hnext2]; rfl⟩
    · simp [abiEntryLocsSret, VDec.Lift.abiEntryLocs] at hgetk

private theorem liftFnBlocks_getElem? (flavor : Carbon.AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List VDec.IR.BasicBlock) (k : Nat) (irb : VDec.IR.BasicBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs →
      irbs[k]? = some irb →
      ∃ mb, mbs[k]? = some mb ∧ liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs
  induction mbs generalizing idx with
  | nil => intro irbs k irb h hget; simp only [liftFnBlocks, Option.some.injEq] at h; subst h; simp at hget
  | cons mb rest ih =>
    intro irbs k irb h hget
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        simp only [hrest, Option.some.injEq] at h; subst h
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; exact ⟨mb, rfl, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨mb', hmb', hlb'⟩ := ih (idx + 1) irRest k' irb hrest hget
          exact ⟨mb', hmb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

private theorem liftFnBlocks_of_mach_getElem? (flavor : Carbon.AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List VDec.IR.BasicBlock) (k : Nat) (mb : FnMachBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs →
      mbs[k]? = some mb →
      ∃ irb, liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs
  induction mbs generalizing idx with
  | nil => intro _ _ _ _ hget; simp at hget
  | cons mb0 rest ih =>
    intro irbs k mb h hget
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb0 flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; exact ⟨irb0, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨irb', hlb'⟩ := ih (idx + 1) irRest k' mb hrest hget
          exact ⟨irb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

private theorem stackBelow_le_sp (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  exact pure_sepConj_elim_left fun hcap => pure_sepConj_intro_left hcap (pure_sepConj_intro_left hcap Entails.rfl)

private theorem wpOps_nil_unreachable_reaches
    {onExit : ProcessOutcome → Prop} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {pc : BitVec 64} {F : SepProp}
    {post : BitVec 64 → SepProp} {ops : List Op} {env : List Val} {P : SepProp}
    {k : List Val → SepProp → Prop}
    (hops : ops = []) (hk : ∀ e Q, k e Q → False)
    (hwp : wpOps callees allocaBase ops env P k) :
    Reaches onExit pc (F ∗ P) post := by
  induction hwp with
  | nil h => exact False.elim (hk _ _ h)
  | step _ _ _ => cases hops
  | conseq hpre _ ih => exact Reaches.conseq (sepConj_mono_right F hpre) (fun _ => Entails.rfl) (ih hops hk)
  | bupd _ ih => exact Reaches.bupd_left (bupd_frame_l F _) (ih hops hk)
  | @pure_left _ _ φ P0 _ _ ih =>
    refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) (Reaches.pure_left fun hφ => ih hφ hops hk)
  | @exists_left α _ _ f _ _ ih =>
    refine Reaches.conseq (Entails.of_eq (by simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl)
      (Reaches.exists_left fun x => ih x hops hk)
  | @materialize_uninit _ _ R _ addr len _ ih =>
    exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
      (Reaches.materialize_uninit addr len fun bs hbs =>
        Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) (ih bs hbs hops hk))

/-- Lift a single-alloca `sret` function (`fn.allocas = [sz]`, `160 ≤ sz`) from an `IRReaches`
proof whose entry precondition receives `[ab 0, ab 0 + 160)` already materialized as
`ptsTo (ab 0) .full init160` (`init160.length = 160`), needed when Rust's epilogue copies
unwritten stack-enum tail padding bytes to `sret`. -/
theorem liftFnAtom_abi_sret_sound_alloca1_mat160
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (mcs sz : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret 1)
    (hrets : hints.retRegs = abiRetRegs 0)
    (hallocas : hints.layout.allocaSizes = [sz])
    (h160 : 160 ≤ sz) (hsz64 : sz ≤ 2 ^ 64)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs)
    (honly : OnlyArgsRetsSret 1 0 abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true)
    (hok : ∀ (ab : AllocaId → BitVec 64) (init160 : List (BitVec 8)) (sret self : BitVec 64),
      AllocaBaseOk [sz] ab → init160.length = 160 →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret abiSpec [.i64 sret, .i64 self] 0 rv ∗
          ptsToUninit (ab 0) sz ∗ emp)
        fn.entry [.i64 sret, .i64 self]
        (abiSpec.pre { x8 := sret, x0 := self } ∗
          ptsTo (ab 0) .full init160 ∗
          ptsToUninit (ab 0 + 160#64) (sz - 160))
        (tailPost := fun rv => abiCallPostSret abiSpec [.i64 sret, .i64 self] 0 rv))
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
  have hdec' : checkFnDecompiled atom m hints' fn = true :=
    checkFnDecompiled_withMaxCalleeStack mcs hdec
  have hall64' : hints'.allBlockIn64 = true := allBlockIn64_withMaxCalleeStack mcs hall64
  have hbridge : FnAbiBridge hints' entryBin (abiCallSpecSret 1 0 abiSpec) abiSpec :=
    fnAbiBridge_of_only_sret hlocs hrets hstack honly (by decide)
  have hallocas' : hints'.layout.allocaSizes = [sz] := hallocas
  have hentryBin' : hints'.blockIns[m.entry]? = some entryBin := hentryBin
  unfold checkFnDecompiled at hdec'
  obtain ⟨hchkAtom, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hlift : liftFn m hints' = some fn := beq_iff_eq.mp hliftEq
  unfold liftFn at hlift
  by_cases hvalid : hints'.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints'.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte, hentryBin', bind, Option.bind] at hlift
      cases hEntryMb : m.blocks[m.entry]? with
      | none => simp [hEntryMb] at hlift
      | some entryMb =>
        simp only [hEntryMb] at hlift
        by_cases hOff0 : (entryMb.startOff != 0) = true
        · simp [hOff0] at hlift
        · have hStart0 : entryMb.startOff = 0 := by
            simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hOff0
          simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
          by_cases hEchk : checkEntryBin entryBin = true
          · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            cases hirBlocks : liftFnBlocks m hints' 0 m.blocks with
            | none => simp [hirBlocks] at hlift
            | some irBlocks =>
              simp only [hirBlocks, Option.some.injEq] at hlift
              subst hlift
              let lay := hints'.layout
              have hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
                  ∃ bin stTgt paramTys, hints'.blockIns[bid]? = some bin ∧
                    initFnBlockState lay bin = some (stTgt, paramTys) := by
                intro bid b hb
                obtain ⟨_, hlb⟩ := liftFnBlocks_of_mach_getElem? .sysv m hints' 0 m.blocks irBlocks bid b hirBlocks hb
                rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                cases hbin : hints'.blockIns[bid]? with
                | none => simp [hbin] at hlb
                | some bin =>
                  simp only [hbin, bind, Option.bind] at hlb
                  cases hinit : initFnBlockState hints'.layout bin with
                  | none => simp [hinit] at hlb
                  | some p0 => exact ⟨bin, p0.1, p0.2, rfl, hinit⟩
              apply AbiCallOk.of_exact_stack
              intro rb0 hsp_align
              rw [hbridge.stackEq]
              have halloc : StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ⊢
                  ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
                    ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                    ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize := by
                refine Entails.trans (stackBelow_le_sp rb0.sp (lay.frameSize + lay.maxCalleeStack)) ?_
                have h := stackBelow_alloc (sp := rb0.sp)
                  (cap := lay.frameSize + lay.maxCalleeStack) (frame := lay.frameSize)
                  (Nat.le_add_right _ _)
                exact sepConj_mono_right _ (by simpa [Nat.add_sub_cancel_left] using h)
              have hpre_eq := Entails.of_eq (show
                  ctx ∗ regsOwn rb0 ∗
                    (⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
                      ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
                    (∃ₛ args, ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗
                      (abiCallSpecSret 1 0 abiSpec).pre args) =
                  ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
                    ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
                    (∃ₛ args, ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗
                      (ctx ∗ regsOwn rb0 ∗
                        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize ∗
                        (abiCallSpecSret 1 0 abiSpec).pre args))
                  by simp only [sepExists_sepConj_right]; congr 1; funext args; sep_perm)
              refine Reaches.conseq (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                (sepConj_mono halloc (hbridge.pre_ok rb0)))) hpre_eq) (fun _ => Entails.rfl) ?_
              apply Reaches.pure_left; intro hcap_bound
              apply Reaches.pure_left; intro hsp_bound
              apply Reaches.exists_left; intro entryArgs
              apply Reaches.pure_left; intro hEntryArgs
              have hArgsEq : entryArgs = [.i64 rb0.x8, .i64 rb0.x0] := by
                rw [hlocs] at hEntryArgs
                exact VDec.Lift.valsMatchEntryLocs_sret_eq hEntryArgs
              obtain ⟨entryBin', stEntry, entryParamTys, hentryBin', hinitEntry⟩ :=
                hInitOfMach m.entry entryMb hEntryMb
              rw [hentryBin] at hentryBin'; simp only [Option.some.injEq] at hentryBin'; subst hentryBin'
              obtain ⟨hrelEntry, hslotsEntry⟩ :=
                initFnBlockState_entry_sret1_sound (atomBase := pl.atomAddr atom.id) hlocs hEchk hinitEntry hsp_bound hsp_align
              rw [← hArgsEq] at hrelEntry
              have hsplit := framePartition_split (pl := pl) (rb0 := rb0) (env := entryArgs.reverse)
                (nextId := stEntry.nextId) (atomBase := pl.atomAddr atom.id) hvalid
              rw [← hslotsEntry] at hsplit
              refine Reaches.conseq
                (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
                  (sepConj_mono_right _ (sepConj_mono_left ((abiCallSpecSret 1 0 abiSpec).pre entryArgs) hsplit))))
                  (Entails.of_eq (show
                    ctx ∗ regsOwn rb0 ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                        framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id)) ∗
                      (abiCallSpecSret 1 0 abiSpec).pre entryArgs =
                    ctx ∗ regsOwn rb0 ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
                      ((abiCallSpecSret 1 0 abiSpec).pre entryArgs ∗
                        allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) by sep_perm)))
                (fun _ => Entails.rfl) ?_
              have hva_ent :
                  ctx ∗ regsOwn rb0 ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                    framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
                    ((abiCallSpecSret 1 0 abiSpec).pre entryArgs ∗
                      allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) ⊢
                  ⌜∀ (i sz' : Nat), lay.allocaSizes[i]? = some sz' →
                    (allocaBaseOf lay rb0.sp i).toNat + sz' ≤ USER_VA_LIMIT⌝ :=
                Entails.trans (sepConj_elim_right ctx _)
                  (Entails.trans (sepConj_elim_right (regsOwn rb0) _)
                    (Entails.trans (sepConj_elim_right _ _)
                      (Entails.trans (sepConj_elim_right _ _)
                        (Entails.trans (sepConj_elim_right _ _)
                          (allocasUninit_va_bounds_all (fun i sz' hi => frameLayout_alloca_pos hvalid hi))))))
              refine Reaches.assert_pure hva_ent fun hva_all => ?_
              -- Split `ptsToUninit (ab 0) sz` into `160 + (sz - 160)` and materialize the 160-byte prefix!
              have hsz_split : allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 =
                  (ptsToUninit (allocaBaseOf lay rb0.sp 0) 160 ∗
                   ptsToUninit (allocaBaseOf lay rb0.sp 0 + 160#64) (sz - 160)) := by
                rw [hallocas']
                dsimp only [allocasUninit]
                rw [sepConj_emp, ← ptsToUninit_add (by omega : 160 + (sz - 160) ≤ 2 ^ 64),
                    Nat.add_sub_of_le h160]
              refine Reaches.conseq
                (P' := ptsToUninit (allocaBaseOf lay rb0.sp 0) 160 ∗
                  (ctx ∗ regsOwn rb0 ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                    framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
                    (abiCallSpecSret 1 0 abiSpec).pre entryArgs ∗
                    ptsToUninit (allocaBaseOf lay rb0.sp 0 + 160#64) (sz - 160)))
                (Entails.of_eq (by rw [hsz_split]; sep_perm))
                (fun _ => Entails.rfl) ?_
              refine Reaches.materialize_uninit (allocaBaseOf lay rb0.sp 0) 160 fun init160 hinit160 => ?_
              have habOk : AllocaBaseOk [sz] (allocaBaseOf lay rb0.sp) := by
                intro i sz' hi
                have hi' : lay.allocaSizes[i]? = some sz' := by rw [hallocas']; exact hi
                have ⟨_, hnn, hal8⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap_bound hsp_align hi'
                exact ⟨hnn, hal8, hva_all i sz' hi'⟩
              have hir0 := hok (allocaBaseOf lay rb0.sp) init160 rb0.x8 rb0.x0 habOk hinit160
              let irTailPost : List Val → SepProp :=
                match lay.allocaSizes with
                | [] => fun rv => (abiCallSpecSret 1 0 abiSpec).post entryArgs rv ∗ allocasUninit (allocaBaseOf lay rb0.sp) [] 0
                | _ => (abiCallSpecSret 1 0 abiSpec).post entryArgs
              have hir : IRReaches
                  { name := "", entry := m.entry, params := entryBin.ssaLocs.map Prod.snd,
                    retTys := hints'.retRegs.map Prod.snd, allocas := lay.allocaSizes, blocks := irBlocks }
                  callees (allocaBaseOf lay rb0.sp)
                  (fun retVals => (abiCallSpecSret 1 0 abiSpec).post entryArgs retVals ∗
                    allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0)
                  m.entry entryArgs
                  ((abiCallSpecSret 1 0 abiSpec).pre entryArgs ∗
                    ptsTo (allocaBaseOf lay rb0.sp 0) .full init160 ∗
                    ptsToUninit (allocaBaseOf lay rb0.sp 0 + 160#64) (sz - 160))
                  (tailPost := irTailPost) := by
                dsimp only [irTailPost]
                rw [hArgsEq]
                have htail : (match lay.allocaSizes with
                  | [] => fun rv => (abiCallSpecSret 1 0 abiSpec).post [Val.i64 rb0.x8, Val.i64 rb0.x0] rv ∗ allocasUninit (allocaBaseOf lay rb0.sp) [] 0
                  | _ => (abiCallSpecSret 1 0 abiSpec).post [Val.i64 rb0.x8, Val.i64 rb0.x0]) =
                  fun rv => abiCallPostSret abiSpec [Val.i64 rb0.x8, Val.i64 rb0.x0] 0 rv := by
                  rw [hallocas']; rfl
                have hall : allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 =
                  ptsToUninit (allocaBaseOf lay rb0.sp 0) sz ∗ emp := by
                  rw [hallocas']; rfl
                rw [htail, hall]
                simpa only [abiCallSpecSret, VDec.Lift.abiCallPreSret_1] using hir0
              let finalPost : BitVec 64 → SepProp := fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                  abiSpec.post rb0 rb'
              have hmain : ∀ {bid args P},
                  IRReaches
                    { name := "", entry := m.entry, params := entryBin.ssaLocs.map Prod.snd,
                      retTys := hints'.retRegs.map Prod.snd, allocas := lay.allocaSizes, blocks := irBlocks }
                    callees (allocaBaseOf lay rb0.sp)
                    (fun retVals => (abiCallSpecSret 1 0 abiSpec).post entryArgs retVals ∗
                      allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0)
                    bid args P
                    (tailPost := irTailPost) →
                  ∀ (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
                    (rb : MachineRegs),
                    m.blocks[bid]? = some mb →
                    hints'.blockIns[bid]? = some bin →
                    initFnBlockState lay bin = some (st0, paramTys) →
                    VDec.Lift.FnStateRel pl lay rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
                    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
                      (ctx ∗ regsOwn rb ∗
                        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                        framePrivateOwn pl lay rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
                      finalPost := by
                intro bid args P hreach
                induction hreach with
                | conseq hpre _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel
                  exact Reaches.conseq (sepConj_mono_right ctx (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ hpre)))) (fun _ => Entails.rfl)
                    (ih mb bin st0 paramTys rb hmb hbin hinit hrel)
                | bupd hupd _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel
                  refine Reaches.bupd_left
                    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ hupd))))
                      (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                        (sepConj_mono_right _ (bupd_frame_l _ _))))
                        (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _ (bupd_frame_l _ _)))
                          (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _)))))
                    (ih mb bin st0 paramTys rb hmb hbin hinit hrel)
                | @pure_left _ args' φ P0 _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel
                  refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                    (Reaches.pure_left fun hφ => ih hφ mb bin st0 paramTys rb hmb hbin hinit hrel)
                | @exists_left α _ args' Φ _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel
                  refine Reaches.conseq (Entails.of_eq (by simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl)
                    (Reaches.exists_left fun x => ih x mb bin st0 paramTys rb hmb hbin hinit hrel)
                | @materialize_uninit _ args' R addr len _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel
                  exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                    (Reaches.materialize_uninit addr len fun bs hbs =>
                      Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                        (ih bs hbs mb bin st0 paramTys rb hmb hbin hinit hrel))
                | @step_block bid' args' P' irb K hgetIr hwp _ ih =>
                  intro mb bin st0 paramTys rb hmb hbin hinit hrel0
                  obtain ⟨mb', hmb', hlb⟩ :=
                    liftFnBlocks_getElem? .sysv m hints' 0 m.blocks irBlocks bid' irb hirBlocks hgetIr
                  rw [hmb] at hmb'; simp only [Option.some.injEq] at hmb'; subst hmb'
                  rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                  have hinit' : initFnBlockState hints'.layout bin = some (st0, paramTys) := hinit
                  simp only [hbin, hinit', bind, Option.bind] at hlb
                  by_cases hbu : mb.isUnreachable = true
                  · simp only [hbu, ↓reduceIte, Option.some.injEq] at hlb
                    subst hlb; unfold wpBlock at hwp; dsimp only [wpTerm] at hwp
                    exact Reaches.conseq
                      (Entails.of_eq (show
                        ctx ∗ regsOwn rb ∗
                          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                          framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P' =
                        (ctx ∗ regsOwn rb ∗
                          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                          framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id)) ∗ P'
                        by sep_perm))
                      (fun _ => Entails.rfl)
                      (wpOps_nil_unreachable_reaches rfl (fun _ _ h => h) hwp)
                  simp only [Bool.eq_false_iff.mpr hbu, Bool.false_eq_true, ↓reduceIte] at hlb
                  cases hinsts : liftFnInsts hints'.layout st0 mb.insts with
                  | none => simp [hinsts] at hlb
                  | some st1 =>
                    simp only [hinsts] at hlb
                    cases hterm : liftFnTerm m hints' st1 (mb.startOff + fnMachInstsByteLen mb.insts) mb.term with
                    | none => simp [hterm] at hlb
                    | some p2 =>
                      rcases p2 with ⟨irTerm, st2⟩
                      simp only [hterm, Option.some.injEq] at hlb; subst hlb
                      obtain ⟨hatom_al, hchkB, hchkSymInsts⟩ := checkFnMachAtom_block hchkAtom hmb
                      have hchkTermSym := checkFnMachAtom_block_term_sym hchkAtom hmb
                      unfold checkFnMachBlock at hchkB
                      obtain ⟨hchkInsts, hchkTerm⟩ := Bool.and_eq_true _ _ |>.mp hchkB
                      have hrev0 : st0.revOps = [] := (initFnBlockState_spec hinit).2.2.2.2.2.2.2.1
                      obtain ⟨dInsts, hdInsts⟩ := liftFnInsts_delta hvalid hinsts
                      obtain ⟨dTerm, hdTerm⟩ := liftFnTerm_delta hvalid hall64' hterm
                      have hops_eq : st2.revOps.reverse = dInsts.reverse ++ dTerm.reverse := by
                        rw [hdTerm, hdInsts, hrev0, List.append_nil, List.reverse_append]
                      unfold wpBlock at hwp; dsimp only at hwp; rw [hops_eq] at hwp
                      refine liftFnInsts_sound hvalid hctx hatom_al hcallees hchkInsts hchkSymInsts hinsts hdInsts
                        hrel0 hwp ?_ hcallAddr
                      intro env1 Q1 rb1 hrel1 hwp1
                      refine VDec.Lift.liftFnTerm_sound_tail hvalid hall64' hctx hatom_al (hcallees.toTail (Nat.le_add_left _ _)) hcallAddr
                        hchkTerm hchkTermSym hterm hdTerm hrel1 hwp1 hInitOfMach ?_ ?_ ?_
                      · intro nextBid nextMb nextBin nextSt0 nextPT nextArgs Q2
                            hnextMb hnextBin hnextInit hnextRel hK2
                        exact ih nextBid nextArgs Q2 hK2 nextMb nextBin nextSt0 nextPT rb1
                          hnextMb hnextBin hnextInit hnextRel
                      · intro retVals Q2 hcs hretMatch hpostIr
                        refine Reaches.bupd_left
                          (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                            (sepConj_mono_right _ (sepConj_mono_right _ hpostIr))))
                            (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                              (sepConj_mono_right _ (bupd_frame_l _ _))))
                              (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1) (bupd_frame_l _ _)))
                                (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _))))) ?_
                        have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
                          (env := env1) (nextId := st1.nextId) (slots := st1.slots) (atomBase := pl.atomAddr atom.id) hvalid
                        have hfree := stackBelow_free_uninit (sp := rb0.sp)
                          (rem := lay.maxCalleeStack) (frame := lay.frameSize) hsp_bound
                        rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
                        have hpost_abi := hbridge.post_ok rb0 rb1 entryArgs retVals hcs hEntryArgs hretMatch
                        have hbupd_fin :
                            ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              ((abiCallSpecSret 1 0 abiSpec).post entryArgs retVals ∗
                                allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) ⊢
                            |==> (ctx ∗ regsOwn rb1 ∗
                              StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                              abiSpec.post rb0 rb1) := by
                          refine Entails.trans (Entails.of_eq (show
                            ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              ((abiCallSpecSret 1 0 abiSpec).post entryArgs retVals ∗
                                allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) =
                            (ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              (abiCallSpecSret 1 0 abiSpec).post entryArgs retVals) ∗
                              (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id))
                            by sep_perm)) ?_
                          refine Entails.trans (sepConj_mono_right _ hremerge) ?_
                          refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
                          refine Entails.trans (Entails.of_eq (show
                            (ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              (abiCallSpecSret 1 0 abiSpec).post entryArgs retVals) ∗
                              ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
                            ctx ∗ regsOwn rb1 ∗
                              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                                ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
                              (abiCallSpecSret 1 0 abiSpec).post entryArgs retVals
                            by sep_perm)) ?_
                          rw [hfree]
                          exact sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                            (sepConj_mono_right _ hpost_abi))
                        refine Reaches.bupd_left hbupd_fin ?_
                        refine Reaches.conseq Entails.rfl ?_
                          (Reaches.refl onExit rb0.x30
                            (ctx ∗ regsOwn rb1 ∗
                              StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                              abiSpec.post rb0 rb1))
                        intro pc'
                        refine sepConj_mono_right ⌜pc' = rb0.x30⌝ ?_
                        refine Entails.trans (sepConj_elim_right ctx _) ?_
                        refine Entails.trans ?_ (sepExists_intro
                          (fun rb' => ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
                            StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            abiSpec.post rb0 rb') rb1)
                        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
                          (sepConj_mono (pure_intro hcs) Entails.rfl)
                      · intro rb' retVals Q2 hcs hretMatch hpostIr
                        have hpost_abi := hbridge.post_ok rb0 rb' entryArgs retVals hcs hEntryArgs hretMatch
                        have hq : Q2 ⊢ |==> abiSpec.post rb0 rb' := by
                          dsimp only [irTailPost] at hpostIr
                          rw [hallocas'] at hpostIr
                          exact Entails.trans hpostIr (bupd_mono hpost_abi)
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (sepConj_mono_right _ hq)) ?_
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (bupd_frame_l _ _)) ?_
                        refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
                        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
                        refine sepConj_mono (pure_intro rfl) ?_
                        refine Entails.trans ?_ (sepExists_intro
                          (fun rb'' => ⌜CalleeSavedPreservedFor .sysv rb0 rb''⌝ ∗ regsOwn rb'' ∗
                            StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            abiSpec.post rb0 rb'') rb')
                        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
                          (sepConj_mono (pure_intro hcs) Entails.rfl)
              have hrun := hmain hir entryMb entryBin stEntry entryParamTys rb0
                hEntryMb hentryBin hinitEntry hrelEntry
              rw [hStart0, show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by simp] at hrun
              exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) hrun
          · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift


open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def valTy : Expr := mkConst ``VDec.IR.Val
private meta def sepPropTy : Expr := mkConst ``Carbon.SepProp

private meta def mkBv64OfNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

private meta def mkSepConj (a b : Expr) : Expr :=
  mkApp2 (mkConst ``Carbon.sepConj) a b

private meta def mkEqRefl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty e

private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else none

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Carbon.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else
    acc.push e

private meta partial def getEnvElem? (env : Expr) (idx : Nat) : Option Expr :=
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (env.getArg! 1) else getEnvElem? (env.getArg! 2) (idx - 1)
  else none

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNatLit? (e.getArg! 1), getNatList? (e.getArg! 2) with
    | some n, some rest => some (n :: rest)
    | _, _ => none
  else none

private meta def mkValListExpr (vals : List Expr) : Expr :=
  vals.foldr (fun v acc => mkApp3 (mkConst ``List.cons [Level.zero]) valTy v acc)
    (mkApp (mkConst ``List.nil [Level.zero]) valTy)

private meta def mkBv64Canon (root : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then pure root
  else mkAppM ``HAdd.hAdd #[root, mkBv64OfNat off]

private meta def getBv64Lit? (e : Expr) : Option UInt64 :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then (getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then (getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else none
  else none

private meta def asBv64Add? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getArg! 4, e.getArg! 5) else none

private meta def asBv64Sub? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HSub.hSub 6 then some (e.getArg! 4, e.getArg! 5) else none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) : MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, true, mkApp (mkConst ``Carbon.bv64_canon_zero) e)
  if let some (lhs, rhs) := asBv64Add? e then
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kSum := k0 + k
      let hsum := mkApp (mkConst ``Carbon.bv64_rfl) (mkBv64OfNat kSum.toNat)
      return (root, kSum, isC, mkApp7 (mkConst ``Carbon.bv64_canon_add) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kSum.toNat) h1 hsum)
    else return (e, 0, false, mkApp (mkConst ``Carbon.bv64_canon_zero) e)
  if let some (lhs, rhs) := asBv64Sub? e then
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kDiff := k0 - k
      let hdiff := mkApp (mkConst ``Carbon.bv64_rfl) (mkBv64OfNat kDiff.toNat)
      return (root, kDiff, isC, mkApp7 (mkConst ``Carbon.bv64_canon_sub) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kDiff.toNat) h1 hdiff)
    else return (e, 0, false, mkApp (mkConst ``Carbon.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    let lctx ← getLCtx
    if let some decl := lctx.find? fid then
      if let some val := decl.value? then
        let (root, k0, isC, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 || !isC then return (root, k0, isC, hVal)
  return (e, 0, true, mkApp (mkConst ``Carbon.bv64_canon_zero) e)

private meta def proveBv64Eq (lhs rhs : Expr) : MetaM Expr := do
  if lhs == rhs then return mkEqRefl bv64Ty lhs
  if ← withReducible (isDefEq lhs rhs) then return mkEqRefl bv64Ty lhs
  let (rL, oL, _, hL) ← canonBv64 lhs
  let (rR, oR, _, hR) ← canonBv64 rhs
  if oL == oR then
    if ← withReducible (isDefEq rL rR) then
      return mkApp8 (mkConst ``Carbon.bv64_canon_eq)
        lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL)
  throwError "vdec_w64: cannot prove `{lhs} = {rhs}`"

private meta def mkPureSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for decl in #[``VDec.IR.evalPureOp, ``VDec.IR.envGet, ``VDec.IR.envGetList,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags] do
    thms ← thms.addDeclToUnfold decl
  for lem in #[``VDec.IR.bitVec_ofInt_zero, ``BitVec.add_zero, ``BitVec.sub_zero,
      ``BitVec.zero_or, ``BitVec.or_zero] do
    thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := true, beta := true, iota := true, proj := true,
    zeta := false, zetaDelta := false, decide := false
  }
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private meta def reduceValProj (e : Expr) : MetaM Expr := do
  let ctx ← mkPureSimpCtx
  let (e', _) ← Meta.dsimp e ctx
  return e'

private meta def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw := match getNatLit? valIdxExpr with
    | some idx => (getEnvElem? env idx).getD (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
    | none => mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr
  reduceValProj (mkApp (mkConst projName) raw)

private meta def canonizeAddrExpr (e : Expr) : MetaM (Expr × Nat × Expr × Expr) := do
  let (root, off, _, _) ← canonBv64 e
  let offNat := off.toNat
  let canonE ← mkBv64Canon root offNat
  let heq ← proveBv64Eq e canonE
  return (root, offNat, canonE, heq)

private meta def stepPureOps : TacticM Bool := do
  let mut stepped := false
  let simpCtx ← mkPureSimpCtx
  repeat do
    let mvarId ← getMainGoal
    let tgt ← instantiateMVars (← mvarId.getType)
    if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then break
    let callees := tgt.getArg! 0
    let ab := tgt.getArg! 1
    let ops := (tgt.getArg! 2).cleanupAnnotations
    let env := tgt.getArg! 3
    let P := tgt.getArg! 4
    let k := tgt.getArg! 5
    if !ops.isAppOfArity ``List.cons 3 then break
    let op := (ops.getArg! 1).cleanupAnnotations
    let rest := ops.getArg! 2
    if !op.isAppOfArity ``VDec.IR.Op.pure 2 then break
    let pureOp := op.getArg! 0
    let args := op.getArg! 1
    let symAddr := mkApp (mkConst ``VDec.IR.CalleeEnv.symAddr) callees
    let rawArgList := match getNatList? args with
      | some idxs =>
        match idxs.mapM (getEnvElem? env) with
        | some vals => mkValListExpr vals
        | none => mkApp2 (mkConst ``VDec.IR.envGetList) env args
      | none => mkApp2 (mkConst ``VDec.IR.envGetList) env args
    let rawVal := mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddr ab pureOp rawArgList
    let (res, _) ← Meta.simp rawVal simpCtx #[]
    let mut newVal := res.expr
    let mut hv := res.proof?.getD (mkEqRefl valTy newVal)
    if newVal.isAppOfArity ``VDec.IR.Val.i64 1 then
      let inner := newVal.appArg!
      if inner.isAppOfArity ``HAdd.hAdd 6 then
        let (root, off, _, _) ← canonBv64 inner
        let canonInner ← mkBv64Canon root off.toNat
        if canonInner != inner then
          if let some heq ← (try some <$> proveBv64Eq inner canonInner catch _ => pure none) then
            let newVal' := mkApp (mkConst ``VDec.IR.Val.i64) canonInner
            let hv2 ← mkCongrArg (mkConst ``VDec.IR.Val.i64) heq
            hv := mkEqTrans valTy rawVal newVal newVal' hv hv2
            newVal := newVal'
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy newVal env
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv P k)
    let prf := mkAppN (mkConst ``VDec.IR.wpOps_pure_intro_eq)
      #[callees, ab, pureOp, args, rest, env, P, k, newVal, hv, nextMVar]
    mvarId.assign prf
    setGoals [nextMVar.mvarId!]
    stepped := true
  return stepped

private meta def splitV128 (val128 : Expr) : MetaM (Expr × Expr × Expr) := do
  let v := val128.cleanupAnnotations
  if v.isAppOfArity ``HAppend.hAppend 6 then
    let hi := v.getArg! 4
    let lo := v.getArg! 5
    let hv := mkApp2 (mkConst ``Carbon.Pure.leBytes128_append) hi lo
    return (lo, hi, hv)
  let loE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 0) (mkNatLit 64)) v
  let hiE := mkApp (mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 64) (mkNatLit 64)) v
  let hv := mkApp (mkConst ``leBytes128_eq_extractLsb') v
  return (loE, hiE, hv)

private meta def findU64Cell (atoms : Array Expr) (root : Expr) (off : Nat) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``Carbon.ptsToU64 3 then
      let cAddr := a.getArg! 0
      let dq := a.getArg! 1
      let v := a.getArg! 2
      let (cRoot, cOff, _, _) ← canonBv64 cAddr
      if cOff.toNat == off then
        if ← withReducible (isDefEq cRoot root) then
          return some (a, cAddr, dq, v)
  return none

private meta partial def carveUninitCore (P root : Expr) (off w : Nat) :
    MetaM (Expr × Expr) := do
  let targetAddr ← mkBv64Canon root off
  let atoms := collectSepAtoms P
  for a in atoms do
    let a := a.cleanupAnnotations
    if a.isAppOfArity ``Carbon.ptsToUninit 2 then
      let slabAddr := a.getArg! 0
      let some slabLen := getNatLit? (a.getArg! 1) | continue
      let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
      let sOff := sOffBv.toNat
      if sOff ≤ off && off + w ≤ sOff + slabLen then
        if ← withReducible (isDefEq sRoot root) then
          let pullRes ← Carbon.pullAtomsToFront P a (dupPersistent := false)
          let R0 := pullRes.frameExpr
          let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P (mkSepConj a R0) pullRes.eqProof
          let nLo := off - sOff
          let nHi := (sOff + slabLen) - (off + w)
          if nLo == 0 && nHi == 0 then
            let ha ← proveBv64Eq slabAddr targetAddr
            let prf := mkAppN (mkConst ``bupd_carve_uninit_exact)
              #[P, R0, slabAddr, targetAddr, mkNatLit w, ha, hent]
            return (R0, prf)
          else if nLo == 0 then
            let aHi ← mkBv64Canon root (off + w)
            let ha ← proveBv64Eq slabAddr targetAddr
            let hHi ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat w]) aHi
            let hn ← mkDecideProof (← mkEq (mkNatLit (w + nHi)) (mkNatLit slabLen))
            let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (w + nHi), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) aHi (mkNatLit nHi)) R0
            let prf := mkAppN (mkConst ``bupd_carve_uninit_left)
              #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit w, mkNatLit nHi,
                ha, hn, h64, hHi, hent]
            return (Rnew, prf)
          else if nHi == 0 then
            let hMid ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[slabAddr, mkBv64OfNat nLo]) targetAddr
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + w)) (mkNatLit slabLen))
            let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (nLo + w), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) slabAddr (mkNatLit nLo)) R0
            let prf := mkAppN (mkConst ``bupd_carve_uninit_right)
              #[P, R0, slabAddr, targetAddr, mkNatLit slabLen, mkNatLit nLo, mkNatLit w,
                hn, h64, hMid, hent]
            return (Rnew, prf)
          else
            let aHi ← mkBv64Canon root (off + w)
            let hMid ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[slabAddr, mkBv64OfNat nLo]) targetAddr
            let hHi ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat w]) aHi
            let hn ← mkDecideProof (← mkEq (mkNatLit (nLo + (w + nHi))) (mkNatLit slabLen))
            let h64a ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (nLo + (w + nHi)), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let h64b ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (w + nHi), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
            let Rnew := mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) slabAddr (mkNatLit nLo))
              (mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) aHi (mkNatLit nHi)) R0)
            let prf := mkAppN (mkConst ``bupd_carve_uninit_mid)
              #[P, R0, slabAddr, targetAddr, aHi, mkNatLit slabLen, mkNatLit nLo, mkNatLit w, mkNatLit nHi,
                hn, h64a, h64b, hMid, hHi, hent]
            return (Rnew, prf)
  if w == 8 then
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``Carbon.ptsToU64 3 then
        let cAddr := a.getArg! 0
        let dq := a.getArg! 1
        let v := a.getArg! 2
        if ← withReducible (isDefEq dq (mkConst ``Carbon.Dfrac.full)) then
          let (cRoot, cOffBv, _, _) ← canonBv64 cAddr
          if cOffBv.toNat == off then
            if ← withReducible (isDefEq cRoot root) then
              let pullRes ← Carbon.pullAtomsToFront P a (dupPersistent := false)
              let R0 := pullRes.frameExpr
              let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P (mkSepConj a R0) pullRes.eqProof
              let ha ← proveBv64Eq cAddr targetAddr
              let prf := mkAppN (mkConst ``bupd_carve_u64)
                #[P, R0, cAddr, targetAddr, v, ha, hent]
              return (R0, prf)
  if w > 8 then
    let mut stepW := 8
    for a in atoms do
      let a := a.cleanupAnnotations
      if a.isAppOfArity ``Carbon.ptsToUninit 2 then
        let slabAddr := a.getArg! 0
        let some slabLen := getNatLit? (a.getArg! 1) | continue
        let (sRoot, sOffBv, _, _) ← canonBv64 slabAddr
        let sOff := sOffBv.toNat
        if sOff ≤ off && off < sOff + slabLen then
          if ← withReducible (isDefEq sRoot root) then
            let avail := (sOff + slabLen) - off
            if avail < w && avail > stepW then
              stepW := avail
    let (R1, h1) ← carveUninitCore P root off stepW
    let (R2, h2) ← carveUninitCore R1 root (off + stepW) (w - stepW)
    let a2 ← mkBv64Canon root (off + stepW)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[targetAddr, mkBv64OfNat stepW]) a2
    let hn ← mkDecideProof (← mkEq (mkNatLit (stepW + (w - stepW))) (mkNatLit w))
    let h64 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (stepW + (w - stepW)), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    let prf := mkAppN (mkConst ``bupd_carve_join)
      #[P, R1, R2, targetAddr, a2, mkNatLit stepW, mkNatLit (w - stepW), mkNatLit w,
        hn, h64, ha2, h1, h2]
    return (R2, prf)
  throwError "vdec_w64: cannot carve `ptsToUninit ({root} + {off}) {w}` from `{P}`"

private meta def stepW64Core : TacticM Unit := do
  if ← stepPureOps then return
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    throwError "vdec_w64_step: goal is not `wpOps`"
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops := (tgt.getArg! 2).cleanupAnnotations
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then
    throwError "vdec_w64_step: empty ops"
  let op := (ops.getArg! 1).cleanupAnnotations
  let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let fullC := mkConst ``Carbon.Dfrac.full
  let commit (newEnv newP : Expr) (mkPrf : Expr → Expr) : TacticM Unit := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv newP k)
    mvarId.assign (mkPrf nextMVar)
    setGoals [nextMVar.mvarId!]
    let _ ← stepPureOps
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations
    let s := (op.getArg! 1).cleanupAnnotations
    let o64 := (op.getArg! 2).cleanupAnnotations
    if w.isConstOf ``Arm64.MemWidth.X64 && s.isConstOf ``Bool.false && o64.isConstOf ``Bool.true then
      let addrIdx := op.getArg! 3
      let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
      let (root, off, _, _) ← canonizeAddrExpr targetAddr
      let some (atom, cAddr, dq, v) ← findU64Cell atoms root off
        | throwError "vdec_w64_step: no `ptsToU64` at `{targetAddr}`"
      let haddr ← proveBv64Eq targetAddr cAddr
      let pullRes ← Carbon.pullAtomsToFront P atom (dupPersistent := false)
      let frameR := pullRes.frameExpr
      let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P (mkSepConj atom frameR) pullRes.eqProof
      let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v) env
      let newP := mkSepConj atom frameR
      commit newEnv newP fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_load64_dq_at)
          #[callees, ab, addrIdx, rest, env, P, frameR, cAddr, dq, v, k, haddr, hent, nextMVar]
      return
    throwError "vdec_w64_step: unsupported load `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off
      | throwError "vdec_w64_step: no `ptsToU64` (1/2) at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8)
      | throwError "vdec_w64_step: no `ptsToU64` (2/2) at `{root} + {off + 8}`"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let pair := mkSepConj a1 a2
    let pullRes ← Carbon.pullAtomsToFront P pair (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let assoc := mkApp3 (mkConst ``Carbon.sepConj_assoc) a1 a2 frameR
    let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) (mkSepConj a1 (mkSepConj a2 frameR))
      pullRes.eqProof assoc
    let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P (mkSepConj a1 (mkSepConj a2 frameR)) eqFull
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v2)
      (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.i64) v1) env)
    let newP := mkSepConj a1 (mkSepConj a2 frameR)
    commit newEnv newP fun nextMVar =>
      mkAppN (mkConst ``VDec.IR.wpOps_loadPair64_pair)
        #[callees, ab, addrIdx, rest, env, P, frameR, c1, c2, dq1, v1, v2, k, h1, h2, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off
      | throwError "vdec_w64_step: no `ptsToU64` (1/2) for loadQ at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8)
      | throwError "vdec_w64_step: no `ptsToU64` (2/2) for loadQ at `{root} + {off + 8}`"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let pair := mkSepConj a1 a2
    let pullRes ← Carbon.pullAtomsToFront P pair (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let assoc := mkApp3 (mkConst ``Carbon.sepConj_assoc) a1 a2 frameR
    let eqFull := mkEqTrans sepPropTy P (mkSepConj pair frameR) (mkSepConj a1 (mkSepConj a2 frameR))
      pullRes.eqProof assoc
    let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P (mkSepConj a1 (mkSepConj a2 frameR)) eqFull
    let v128 ← mkAppM ``HAppend.hAppend #[v2, v1]
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) v128) env
    let newP := mkSepConj a1 (mkSepConj a2 frameR)
    commit newEnv newP fun nextMVar =>
      mkAppN (mkConst ``wpOps_loadQ_u64)
        #[callees, ab, addrIdx, rest, env, P, frameR, c1, c2, dq1, v1, v2, k, h1, h2, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let (root, off, _, _) ← canonizeAddrExpr targetAddr
    let some (a1, c1, dq1, v1) ← findU64Cell atoms root off
      | throwError "vdec_w64_step: no `ptsToU64` (1/4) for loadPairQ at `{targetAddr}`"
    let some (a2, c2, _, v2) ← findU64Cell atoms root (off + 8)
      | throwError "vdec_w64_step: no `ptsToU64` (2/4) for loadPairQ at `{root} + {off + 8}`"
    let some (a3, c3, _, v3) ← findU64Cell atoms root (off + 16)
      | throwError "vdec_w64_step: no `ptsToU64` (3/4) for loadPairQ at `{root} + {off + 16}`"
    let some (a4, c4, _, v4) ← findU64Cell atoms root (off + 24)
      | throwError "vdec_w64_step: no `ptsToU64` (4/4) for loadPairQ at `{root} + {off + 24}`"
    let h1 ← proveBv64Eq targetAddr c1
    let h2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let h3 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 16]) c3
    let h4 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 24]) c4
    let quad := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 a4))
    let pullRes ← Carbon.pullAtomsToFront P quad (dupPersistent := false)
    let frameR := pullRes.frameExpr
    let rhs := mkSepConj a1 (mkSepConj a2 (mkSepConj a3 (mkSepConj a4 frameR)))
    let assoc1 := mkApp3 (mkConst ``Carbon.sepConj_assoc) a1 (mkSepConj a2 (mkSepConj a3 a4)) frameR
    let assoc2 := mkApp3 (mkConst ``Carbon.sepConj_assoc) a2 (mkSepConj a3 a4) frameR
    let assoc3 := mkApp3 (mkConst ``Carbon.sepConj_assoc) a3 a4 frameR
    let eq23 ← mkCongrArg (mkApp (mkConst ``Carbon.sepConj) a2) assoc3
    let eq2 ← Lean.Meta.mkEqTrans assoc2 eq23
    let eq12 ← mkCongrArg (mkApp (mkConst ``Carbon.sepConj) a1) eq2
    let eqAssoc ← Lean.Meta.mkEqTrans assoc1 eq12
    let eqFull ← Lean.Meta.mkEqTrans pullRes.eqProof eqAssoc
    let hent := mkApp3 (mkConst ``Carbon.Entails.of_eq) P rhs eqFull
    let q1 ← mkAppM ``HAppend.hAppend #[v2, v1]
    let q2 ← mkAppM ``HAppend.hAppend #[v4, v3]
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) q2)
      (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp (mkConst ``VDec.IR.Val.v128) q1) env)
    commit newEnv rhs fun nextMVar =>
      mkAppN (mkConst ``wpOps_loadPairQ_u64)
        #[callees, ab, addrIdx, rest, env, P, frameR, c1, c2, c3, c4, dq1, v1, v2, v3, v4, k,
          h1, h2, h3, h4, hent, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations
    if w.isConstOf ``Arm64.MemWidth.X64 then
      let addrIdx := op.getArg! 1
      let valIdx := op.getArg! 2
      let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
      let newV ← extractEnvVal env valIdx ``VDec.IR.Val.as64
      let (root, off, canonAddr, haddr) ← canonizeAddrExpr targetAddr
      let (frameR, hcarve) ← carveUninitCore P root off 8
      let newP := mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) canonAddr fullC newV) frameR
      commit env newP fun nextMVar =>
        mkAppN (mkConst ``wpOps_store64_bupd)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, canonAddr, newV, k,
            haddr, mkEqRefl bv64Ty newV, hcarve, nextMVar]
      return
    throwError "vdec_w64_step: unsupported store `{op}`"
  if op.isAppOfArity ``VDec.IR.Op.storePair64 3 then
    let addrIdx := op.getArg! 0
    let v1Idx := op.getArg! 1
    let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let new1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as64
    let new2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as64
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let (frameR, hcarve) ← carveUninitCore P root off 16
    let newP := mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c1 fullC new1)
      (mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c2 fullC new2) frameR)
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``wpOps_storePair64_bupd)
        #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, c1, c2, new1, new2, k,
          haddr, ha2, mkEqRefl bv64Ty new1, mkEqRefl bv64Ty new2, hcarve, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
    let addrIdx := op.getArg! 0
    let valIdx := op.getArg! 1
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let val128 ← extractEnvVal env valIdx ``VDec.IR.Val.as128
    let (lo, hi, hv) ← splitV128 val128
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let (frameR, hcarve) ← carveUninitCore P root off 16
    let newP := mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c1 fullC lo)
      (mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c2 fullC hi) frameR)
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``wpOps_storeQ_bupd)
        #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, c1, c2, lo, hi, k,
          haddr, ha2, hv, hcarve, nextMVar]
    return
  if op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
    let addrIdx := op.getArg! 0
    let v1Idx := op.getArg! 1
    let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvVal env addrIdx ``VDec.IR.Val.as64
    let val1 ← extractEnvVal env v1Idx ``VDec.IR.Val.as128
    let val2 ← extractEnvVal env v2Idx ``VDec.IR.Val.as128
    let (lo1, hi1, hv1) ← splitV128 val1
    let (lo2, hi2, hv2) ← splitV128 val2
    let (root, off, c1, haddr) ← canonizeAddrExpr targetAddr
    let c2 ← mkBv64Canon root (off + 8)
    let c3 ← mkBv64Canon root (off + 16)
    let c4 ← mkBv64Canon root (off + 24)
    let ha2 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 8]) c2
    let ha3 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 16]) c3
    let ha4 ← proveBv64Eq (← mkAppM ``HAdd.hAdd #[c1, mkBv64OfNat 24]) c4
    let (frameR, hcarve) ← carveUninitCore P root off 32
    let newP := mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c1 fullC lo1)
      (mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c2 fullC hi1)
        (mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c3 fullC lo2)
          (mkSepConj (mkApp3 (mkConst ``Carbon.ptsToU64) c4 fullC hi2) frameR)))
    commit env newP fun nextMVar =>
      mkAppN (mkConst ``wpOps_storePairQ_bupd)
        #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR,
          c1, c2, c3, c4, lo1, hi1, lo2, hi2, k,
          haddr, ha2, ha3, ha4, hv1, hv2, hcarve, nextMVar]
    return
  throwError "vdec_w64_step: stopping at `{op}`"

syntax (name := vdecW64StepTac) "vdec_w64_step" : tactic
@[tactic vdecW64StepTac]
meta def evalVdecW64Step : Tactic := fun _ => withMainContext stepW64Core

macro "vdec_w64_ops" : tactic =>
  `(tactic| (
    try dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append]
    repeat vdec_w64_step))

macro "vdec_w64_steps" : tactic =>
  `(tactic| (
    vdec_w64_ops
    try (
      (first
        | apply VDec.IR.wpOps_nil_jump_intro
        | apply VDec.IR.wpOps_nil_condBr_intro
        | apply VDec.IR.wpOps_nil_ret_intro
        | apply VDec.IR.wpOps.nil)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

syntax (name := vdecCarveUninitTac) "vdec_carve_uninit" term:max term:max term:max : tactic
@[tactic vdecCarveUninitTac]
meta def evalVdecCarveUninit : Tactic := fun stx => withMainContext do
  let rootE ← elabTerm stx[1] (some bv64Ty)
  let offE ← elabTerm stx[2] (some (mkConst ``Nat))
  let lenE ← elabTerm stx[3] (some (mkConst ``Nat))
  let some off := getNatLit? (← whnf offE) | throwError "vdec_carve_uninit: offset must be a Nat literal"
  let some len := getNatLit? (← whnf lenE) | throwError "vdec_carve_uninit: length must be a Nat literal"
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  if tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    let callees := tgt.getArg! 0; let ab := tgt.getArg! 1; let ops := tgt.getArg! 2
    let env := tgt.getArg! 3; let P := tgt.getArg! 4; let k := tgt.getArg! 5
    let (R, hcarve) ← carveUninitCore P rootE off len
    let targetAddr ← mkBv64Canon rootE off
    let newP := mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) targetAddr (mkNatLit len)) R
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
    mvarId.assign (mkAppN (mkConst ``wpOps_bupd_conseq)
      #[callees, ab, ops, env, P, newP, k, hcarve, nextMVar])
    setGoals [nextMVar.mvarId!]
  else if tgt.isAppOfArity ``VDec.IR.IRReaches 8 then
    let fn := tgt.getArg! 0; let callees := tgt.getArg! 1; let ab := tgt.getArg! 2
    let post := tgt.getArg! 3; let bid := tgt.getArg! 4; let args := tgt.getArg! 5
    let P := tgt.getArg! 6; let tailPost := tgt.getArg! 7
    let (R, hcarve) ← carveUninitCore P rootE off len
    let targetAddr ← mkBv64Canon rootE off
    let newP := mkSepConj (mkApp2 (mkConst ``Carbon.ptsToUninit) targetAddr (mkNatLit len)) R
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp8 (mkConst ``VDec.IR.IRReaches) fn callees ab post bid args newP tailPost)
    mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.bupd)
      #[fn, callees, ab, post, tailPost, bid, args, P, newP, hcarve, nextMVar])
    setGoals [nextMVar.mvarId!]
  else
    throwError "vdec_carve_uninit: goal must be `wpOps` or `IRReaches`"

end

end LibsignalBinary.Proofs.Spqr.StatesIntoPbBranchHelpers
