/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7g
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `PublicKey::deserialize` Dispatch (`CodecsWireMsg7h`)

Proves `OptVecHeapOwn` / `CurvePubKeyResultOwn` decomposition helpers, `sm_tryFrom_of_valid_ver`,
and `sm_post_rk_some_at_4a4` (`+0x4a4..+0x50c`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add Reaches
  sepConj_assoc sepConj_mono_left
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  PublicKey ProtoSignalMessage SignalMessage SignalProtocolError
  preKyberVersion currentVersion macLength
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx ProtocolAllocDropCtx
  ProtocolRatchetPqxdhCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord SignalProtocolErrorValOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  drop_glue_spe_val_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smPostPhys smPostSlots
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  OptVecHeapOwn reaches_optVecHeap_to_cleanup
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq
  reaches_merge_uninit reaches_forget_u64 reaches_forget_u32
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d (sm_curve_err_at_4dc)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7g (pack_spe_copy2_at sm_pk_copy_at_510)

attribute [local simp]
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-! ## 1. `OptVecHeapOwn` Slice Extraction for `PublicKey::deserialize` -/

theorem optVecHeap_none_or_cap (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢
      ⌜capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap⌝ ∗
      OptVecHeapOwn block capW ptrW opt := by
  cases opt with
  | none =>
    dsimp only [OptVecHeapOwn]
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left (Or.inl h) (pure_sepConj_intro_left h Entails.rfl)
  | some bs =>
    dsimp only [OptVecHeapOwn]
    refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
    refine pure_sepConj_intro_left (Or.inr ⟨cap, hc63, hcw⟩) ?_
    let H : Nat → SepProp := fun c =>
      ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧
        ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
      (if c = 0 then emp
       else ptsTo ptrW .full bs ∗
         ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗
         block ptrW c)
    exact Entails.trans (pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd⟩ Entails.rfl)
      (sepExists_intro H cap)

@[expose] def RkTailOwn (block : BitVec 64 → Nat → SepProp)
    (ptrW : BitVec 64) (cap : Nat) (rkBs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (cap - rkBs.length) ∗ block ptrW cap

private theorem optVecHeap_rk_split (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (rkBs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some rkBs) ⊢
      ∃ₛ cap : Nat,
        ⌜capW = BitVec.ofNat 64 cap ∧ rkBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  let F : Nat → SepProp := fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptrW .full rkBs ∗
    (if c = 0 then emp
     else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)
  refine Entails.trans ?_ (sepExists_intro F cap)
  dsimp only [F]
  have hp : capW = BitVec.ofNat 64 cap ∧ rkBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64 :=
    ⟨hcw, hle, hc63, hnz, hbnd, by omega⟩
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]; sep_frame
  · simp only [hc0, ↓reduceIte]; sep_frame

private theorem optVecHeap_rk_rejoin (block : BitVec 64 → Nat → SepProp)
    {ptrW : BitVec 64} {cap : Nat} {rkBs : List (BitVec 8)}
    (hle : rkBs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs) ⊢
      OptVecHeapOwn block (BitVec.ofNat 64 cap) ptrW (some rkBs) := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  let H : Nat → SepProp := fun c =>
    ⌜BitVec.ofNat 64 cap = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
    (if c = 0 then emp
     else ptsTo ptrW .full rkBs ∗
       ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)
  refine Entails.trans ?_ (sepExists_intro H cap)
  dsimp only [H]
  have hp : BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧ rkBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 := ⟨rfl, hle, hc63, hnz, hbnd⟩
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]; sep_frame
  · simp only [hc0, ↓reduceIte]; sep_frame

private theorem curveOk_head_zero (ptr : BitVec 64) (pk : PublicKey) :
    CurvePubKeyResultOwn ptr .full (.ok pk) ⊢
      ∃ₛ rest39 : List (BitVec 8),
        ⌜rest39.length = 39 ∧
          (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
            CurvePubKeyResultOwn ptr .full (.ok pk))⌝ ∗
        ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full rest39 := by
  dsimp only [CurvePubKeyResultOwn, DefsLayout.PublicKeyAt]
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hb40, hp7⟩ => ?_
  have hpk_bd : (ptr + 1#64).toNat + 32 ≤ 2 ^ 64 := add_off_bd (off := 1) (by omega)
  let r39 := pk.bytes.toList ++ pad7
  have hr39 : r39.length = 39 := by simp [r39, pk.bytes.toList_length, hp7]
  have hsplit : ptsTo (ptr + 1#64) .full r39 =
      (ptsTo (ptr + 1#64) .full pk.bytes.toList ∗ ptsTo (ptr + 33#64) .full pad7) := by
    dsimp only [r39]
    rw [ptsTo_append (by rw [pk.bytes.toList_length, hp7]; omega),
        pk.bytes.toList_length, show (ptr + 1#64) + 32#64 = ptr + 33#64 by bv_omega]
  have hback : ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full r39 ⊢
      CurvePubKeyResultOwn ptr .full (.ok pk) := by
    dsimp only [CurvePubKeyResultOwn, DefsLayout.PublicKeyAt]
    rw [hsplit]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    have hp1 : ptr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 := ⟨hb40, hp7⟩
    have hp2 := hpk_bd
    sep_frame
  let G : List (BitVec 8) → SepProp := fun l =>
    ⌜l.length = 39 ∧
      (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full l ⊢
        CurvePubKeyResultOwn ptr .full (.ok pk))⌝ ∗
    ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full l
  refine Entails.trans ?_ (sepExists_intro G r39)
  dsimp only [G]
  refine pure_sepConj_intro_left ⟨hr39, hback⟩ ?_
  rw [hsplit]; sep_frame

private theorem curveErr_head_one (ptr : BitVec 64) {rkBs : List (BitVec 8)}
    {err : SignalProtocolError} (herr : PublicKey.deserialize rkBs = .error err) :
    CurvePubKeyResultOwn ptr .full (.error err) ⊢
      ∃ₛ rest39 : List (BitVec 8),
        ⌜rest39.length = 39 ∧
          (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
            CurvePubKeyResultOwn ptr .full (.error err))⌝ ∗
        ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full rest39 := by
  rcases CodecsWireMsg7d.deserialize_err_cases herr with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
  · dsimp only [CurvePubKeyResultOwn]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail24 =>
      pure_sepConj_elim_left fun ⟨hb40, hp7, ht24⟩ => ?_
    let r39 := pad7 ++ (leBytes64 0#64 ++ tail24)
    have hr39 : r39.length = 39 := by simp [r39, hp7, ht24, leBytes64]
    have hsplit : ptsTo (ptr + 1#64) .full r39 =
        (ptsTo (ptr + 1#64) .full pad7 ∗ ptsToU64 (ptr + 8#64) .full 0#64 ∗
          ptsTo (ptr + 16#64) .full tail24) := by
      dsimp only [r39, ptsToU64]
      rw [ptsTo_append (by simp [hp7, ht24, leBytes64]),
          hp7, show (ptr + 1#64) + 7#64 = ptr + 8#64 by bv_omega,
          ptsTo_append (by simp [ht24, leBytes64]),
          show (leBytes64 0#64).length = 8 from rfl,
          show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega]
    have hback : ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full r39 ⊢
        CurvePubKeyResultOwn ptr .full (.error .noKeyTypeIdentifier) := by
      dsimp only [CurvePubKeyResultOwn]
      rw [hsplit]
      refine Entails.trans ?_ (sepExists_intro _ pad7)
      refine Entails.trans ?_ (sepExists_intro _ tail24)
      have hp : ptr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24 := ⟨hb40, hp7, ht24⟩
      sep_frame
    let G : List (BitVec 8) → SepProp := fun l =>
      ⌜l.length = 39 ∧ (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l ⊢
        CurvePubKeyResultOwn ptr .full (.error .noKeyTypeIdentifier))⌝ ∗
      ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l
    refine Entails.trans ?_ (sepExists_intro G r39)
    dsimp only [G]
    refine pure_sepConj_intro_left ⟨hr39, hback⟩ ?_
    rw [hsplit]; sep_frame
  · dsimp only [CurvePubKeyResultOwn]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail30 =>
      pure_sepConj_elim_left fun ⟨hb40, hp7, ht30⟩ => ?_
    let r39 := pad7 ++ ([1#8, t] ++ tail30)
    have hr39 : r39.length = 39 := by simp [r39, hp7, ht30]
    have hsplit : ptsTo (ptr + 1#64) .full r39 =
        (ptsTo (ptr + 1#64) .full pad7 ∗ ptsTo (ptr + 8#64) .full [1#8, t] ∗
          ptsTo (ptr + 10#64) .full tail30) := by
      dsimp only [r39]
      rw [ptsTo_append (by simp [hp7, ht30]),
          hp7, show (ptr + 1#64) + 7#64 = ptr + 8#64 by bv_omega,
          ptsTo_append (by simp [ht30]),
          show ([1#8, t] : List (BitVec 8)).length = 2 from rfl,
          show (ptr + 8#64) + 2#64 = ptr + 10#64 by bv_omega]
    have hback : ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full r39 ⊢
        CurvePubKeyResultOwn ptr .full (.error (.badKeyType t)) := by
      dsimp only [CurvePubKeyResultOwn]
      rw [hsplit]
      refine Entails.trans ?_ (sepExists_intro _ pad7)
      refine Entails.trans ?_ (sepExists_intro _ tail30)
      have hp : ptr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30 := ⟨hb40, hp7, ht30⟩
      sep_frame
    let G : List (BitVec 8) → SepProp := fun l =>
      ⌜l.length = 39 ∧ (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l ⊢
        CurvePubKeyResultOwn ptr .full (.error (.badKeyType t)))⌝ ∗
      ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l
    refine Entails.trans ?_ (sepExists_intro G r39)
    dsimp only [G]
    refine pure_sepConj_intro_left ⟨hr39, hback⟩ ?_
    rw [hsplit]; sep_frame
  · dsimp only [CurvePubKeyResultOwn]
    refine sepExists_elim fun pad7 => sepExists_elim fun tail16 =>
      pure_sepConj_elim_left fun ⟨hb40, hp7, ht16⟩ => ?_
    let r39 := pad7 ++ (leBytes64 2#64 ++ (leBytes64 (BitVec.ofNat 64 n) ++ tail16))
    have hr39 : r39.length = 39 := by simp [r39, hp7, ht16, leBytes64]
    have hsplit : ptsTo (ptr + 1#64) .full r39 =
        (ptsTo (ptr + 1#64) .full pad7 ∗ ptsToU64 (ptr + 8#64) .full 2#64 ∗
          ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ptr + 24#64) .full tail16) := by
      dsimp only [r39, ptsToU64]
      rw [ptsTo_append (by simp [hp7, ht16, leBytes64]),
          hp7, show (ptr + 1#64) + 7#64 = ptr + 8#64 by bv_omega,
          ptsTo_append (by simp [ht16, leBytes64]),
          show (leBytes64 2#64).length = 8 from rfl,
          show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega,
          ptsTo_append (by simp [ht16, leBytes64]),
          show (leBytes64 (BitVec.ofNat 64 n)).length = 8 from rfl,
          show (ptr + 16#64) + 8#64 = ptr + 24#64 by bv_omega]
    have hback : ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full r39 ⊢
        CurvePubKeyResultOwn ptr .full (.error (.badKeyLength n)) := by
      dsimp only [CurvePubKeyResultOwn]
      rw [hsplit]
      refine Entails.trans ?_ (sepExists_intro _ pad7)
      refine Entails.trans ?_ (sepExists_intro _ tail16)
      have hp : ptr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16 := ⟨hb40, hp7, ht16⟩
      sep_frame
    let G : List (BitVec 8) → SepProp := fun l =>
      ⌜l.length = 39 ∧ (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l ⊢
        CurvePubKeyResultOwn ptr .full (.error (.badKeyLength n)))⌝ ∗
      ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full l
    refine Entails.trans ?_ (sepExists_intro G r39)
    dsimp only [G]
    refine pure_sepConj_intro_left ⟨hr39, hback⟩ ?_
    rw [hsplit]; sep_frame

theorem reaches_optVecHeap_rk_split {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (rkBs : List (BitVec 8))
    (hperm : P ⊢ OptVecHeapOwn block capW ptrW (some rkBs) ∗ R)
    (hk : ∀ rkCap : Nat,
      capW = BitVec.ofNat 64 rkCap → rkBs.length ≤ rkCap → rkCap < 2 ^ 63 →
      ptrW ≠ 0#64 → ptrW.toNat + rkCap ≤ 2 ^ 64 → ptrW.toNat + rkBs.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW rkCap rkBs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (optVecHeap_rk_split block capW ptrW rkBs))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rkCap => ?_
  exact reaches_sep_pure
    (capW = BitVec.ofNat 64 rkCap ∧ rkBs.length ≤ rkCap ∧ rkCap < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + rkCap ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl)
    fun ⟨hcw, hle, hc63, hnz, hbnd, hslice_bd⟩ =>
      Reaches.mono_pre (by sep_frame) (hk rkCap hcw hle hc63 hnz hbnd hslice_bd)

private theorem reaches_curveErr_peek {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (herr : PublicKey.deserialize rkBs = .error err)
    (hperm : P ⊢ CurvePubKeyResultOwn ptr .full (.error err) ∗ R)
    (hk : ∀ rest39 : List (BitVec 8),
      rest39.length = 39 →
      (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
        CurvePubKeyResultOwn ptr .full (.error err)) →
      Reaches onExit pc (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full rest39 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (curveErr_head_one ptr herr))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rest39 => ?_
  exact reaches_sep_pure
    (rest39.length = 39 ∧
      (ptsToU8 ptr .full 1#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
        CurvePubKeyResultOwn ptr .full (.error err)))
    (by sep_frame; exact Entails.rfl) fun ⟨hlen, hback⟩ =>
    Reaches.mono_pre (by sep_frame) (hk rest39 hlen hback)

private theorem reaches_curveOk_peek {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) (pk : PublicKey)
    (hperm : P ⊢ CurvePubKeyResultOwn ptr .full (.ok pk) ∗ R)
    (hk : ∀ rest39 : List (BitVec 8),
      rest39.length = 39 →
      (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
        CurvePubKeyResultOwn ptr .full (.ok pk)) →
      Reaches onExit pc (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full rest39 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (curveOk_head_zero ptr pk))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rest39 => ?_
  exact reaches_sep_pure
    (rest39.length = 39 ∧
      (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full rest39 ⊢
        CurvePubKeyResultOwn ptr .full (.ok pk)))
    (by sep_frame; exact Entails.rfl) fun ⟨hlen, hback⟩ =>
    Reaches.mono_pre (by sep_frame) (hk rest39 hlen hback)

/-! ## 2. `SmTryFromResOwn` & Post-Loop `Ok` Validation (`+0x3b8..+0x50c`) -/

/-- Unified `sretPtr` ownership for `SignalMessage::try_from` (`sm.addresses` on `.ok sm`). -/
@[expose] def SmTryFromResOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (res : Except SignalProtocolError SignalMessage) : SepProp :=
  match res with
  | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
  | .error err => SignalMessageResultOwn block sretPtr .full (.error err)

theorem sm_tryFrom_of_valid_ver {bs : List (BitVec 8)} {verByte : BitVec 8}
    (hbs9 : 9 ≤ bs.length) (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4)) :
    SignalMessage.tryFrom protoSignalCodec bs =
      match protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) with
      | none => .error .invalidProtobufEncoding
      | some p =>
        match p.ratchetKey with
        | none => .error .invalidProtobufEncoding
        | some rk =>
          match PublicKey.deserialize rk with
          | .error err => .error err
          | .ok pk =>
            match p.counter with
            | none => .error .invalidProtobufEncoding
            | some cnt =>
              match p.ciphertext with
              | none => .error .invalidProtobufEncoding
              | some ct =>
                .ok { messageVersion := verByte >>> 4
                      senderRatchetKey := pk
                      counter := cnt
                      previousCounter := p.previousCounter.getD 0
                      ciphertext := ct
                      pqRatchet := p.pqRatchet.getD []
                      addresses := p.addresses
                      serialized := bs } := by
  have hnot_lt9 : ¬ (bs.length < macLength + 1) := by unfold macLength; omega
  unfold SignalMessage.tryFrom
  rw [← hver]
  simp only [hnot_lt9, hv3, hv4, ↓reduceIte]
  dsimp only [macLength]
  cases protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) with
  | none => rfl
  | some p =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases p.ratchetKey with
    | none => rfl
    | some rk =>
      dsimp only
      cases PublicKey.deserialize rk with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases p.counter with
        | none => rfl
        | some _ =>
          dsimp only
          cases p.ciphertext <;> rfl

private theorem split_sp64 (spF : BitVec 64) :
    ptsToUninit spF 64 =
      (ptsToUninit spF 8 ∗
        ptsToUninit (spF + 0x08#64) 8 ∗
        ptsToUninit (spF + 0x10#64) 4 ∗
        ptsToUninit (spF + 0x14#64) 4 ∗
        ptsToUninit (spF + 0x18#64) 16 ∗
        ptsToUninit (spF + 0x28#64) 4 ∗
        ptsToUninit (spF + 0x2c#64) 8 ∗
        ptsToUninit (spF + 0x34#64) 4 ∗
        ptsToUninit (spF + 0x38#64) 8) := by
  rw [ptsToUninit_add (addr := spF) (m := 8) (n := 56) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64) (m := 4) (n := 44) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64 + 4#64) (m := 4) (n := 40) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64 + 4#64 + 4#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64 + 4#64 + 4#64 + 16#64) (m := 4) (n := 20) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64 + 4#64 + 4#64 + 16#64 + 4#64) (m := 8) (n := 12) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64 + 8#64 + 4#64 + 4#64 + 16#64 + 4#64 + 8#64) (m := 4) (n := 8) (by decide)]
  simp only [BitVec.add_assoc]
  rfl

set_option maxHeartbeats 400000 in
theorem sm_post_rk_some_at_4a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa sa physOut slotsOut : Nat)
    (verByte : BitVec 8) (cntValW prevValW : BitVec 32)
    (rkBs : List (BitVec 8)) (pOut : ProtoSignalMessage) (bs : List (BitVec 8))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hver : verByte = bs.headD 0)
    (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pOut)
    (hrk : pOut.ratchetKey = some rkBs)
    (hle : rkBs.length ≤ rkCap) (hrk63 : rkCap < 2 ^ 63)
    (hnz : rkPtrW ≠ 0#64) (hbnd : rkPtrW.toNat + rkCap ≤ 2 ^ 64)
    (hrk_slice_bd : rkPtrW.toNat + rkBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bs.length pOut)
    (hcnt_inv : ∀ v, pOut.counter = some v → cntValW = v)
    (hprev_inv : ∀ v, pOut.previousCounter = some v → prevValW = v)
    (hct_len : ∀ l, pOut.ciphertext = some l → ctLenW = BitVec.ofNat 64 l.length)
    (hpq_len : ∀ l, pOut.pqRatchet = some l → pqLenW = BitVec.ofNat 64 l.length)
    (haddr_len : ∀ l, pOut.addresses = some l → addrLenW = BitVec.ofNat 64 l.length)
    (hpa : smPostPhys bs.length + physOut ≤ pa)
    (hsa : smPostSlots + slotsOut ≤ sa)
    (hr_sp : r.sp = spF) (hx1 : r.x1 = BitVec.ofNat 64 rkCap)
    (hx8 : r.x8 = cntValW.zeroExtend 64) (hx9 : r.x9 = addrLenW)
    (hx10 : r.x10 = pqLenW) (hx12 : r.x12 = ctLenW)
    (hx13 : r.x13 = prevValW.zeroExtend 64)
    (hx14 : r.x14 = (optU32Tag pOut.previousCounter).zeroExtend 64)
    (hx15 : r.x15 = (optU32Tag pOut.counter).zeroExtend 64)
    (hx19 : r.x19 = sretPtr) (hx20 : r.x20 = BitVec.ofNat 64 bs.length)
    (hx21 : r.x21 = slicePtr) (hx22 : r.x22 = addrCapW)
    (hx23 : r.x23 = rkPtrW) (hx24 : r.x24 = BitVec.ofNat 64 rkBs.length)
    (hx25 : r.x25 = pqCapW) (hx26 : r.x26 = verByte.zeroExtend 64)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : ∀ paOut saOut : Nat, physOut ≤ paOut → slotsOut ≤ saOut →
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap paOut saOut ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x4a4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 72 ∗
        ptsTo (spF + 0x98#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit (spF + 0xa0#64) 40 ∗
        ptsToUninit (spF + 0xc8#64) 120 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo rkPtrW .full rkBs ∗ RkTailOwn m.Block rkPtrW rkCap rkBs ∗
        OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
        OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
        OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven4c0 := hpl.no_veneers smTryFromAtom.id 0x4c0
  have hven4d0 := hpl.no_veneers smTryFromAtom.id 0x4d0
  have hsb_spe := (sm_post_stack_bounds m).2.1
  have hsb_pk : 0 ≤ smSubStackNeed m := Nat.zero_le _
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have h98_bd48 : (spF + 0x98#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x98) (by omega)
  have h98_bd40 : (spF + 0x98#64).toNat + 40 ≤ 2 ^ 64 := by omega
  have hrk_lt63 : rkBs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hle hrk63
  have hr_eq : r =
      { r with sp := spF, x1 := BitVec.ofNat 64 rkCap, x8 := cntValW.zeroExtend 64,
               x9 := addrLenW, x10 := pqLenW, x12 := ctLenW,
               x13 := prevValW.zeroExtend 64,
               x14 := (optU32Tag pOut.previousCounter).zeroExtend 64,
               x15 := (optU32Tag pOut.counter).zeroExtend 64,
               x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
               x22 := addrCapW, x23 := rkPtrW, x24 := BitVec.ofNat 64 rkBs.length,
               x25 := pqCapW, x26 := verByte.zeroExtend 64,
               x27 := ctCapW, x28 := ctPtrW } := by
    cases r
    dsimp at hr_sp hx1 hx8 hx9 hx10 hx12 hx13 hx14 hx15 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    subst hr_sp hx1 hx8 hx9 hx10 hx12 hx13 hx14 hx15 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    rfl
  rw [split_sp64 spF]
  refine reaches_materialize_any (spF + 0xa0#64) 40 (by sep_frame; exact Entails.rfl)
    fun padSpe0 hpadSpe0 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x1 := BitVec.ofNat 64 rkCap, x8 := cntValW.zeroExtend 64,
                       x9 := addrLenW, x10 := pqLenW, x12 := ctLenW,
                       x13 := prevValW.zeroExtend 64,
                       x14 := (optU32Tag pOut.previousCounter).zeroExtend 64,
                       x15 := (optU32Tag pOut.counter).zeroExtend 64,
                       x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
                       x22 := addrCapW, x23 := rkPtrW, x24 := BitVec.ofNat 64 rkBs.length,
                       x25 := pqCapW, x26 := verByte.zeroExtend 64,
                       x27 := ctCapW, x28 := ctPtrW } ∗
      ptsToUninit (spF + 0x2c#64) 8 ∗ ptsToUninit (spF + 0x28#64) 4 ∗
      ptsToUninit (spF + 0x18#64) 16 ∗ ptsToUninit (spF + 0x08#64) 8 ∗
      ptsToUninit (spF + 0x14#64) 4 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 0x8000000000000002#64) ∗
      ptsTo (spF + 0xa0#64) .full padSpe0 ∗
      StackBelow spF (smSubStackNeed m) ∗ m.Heap pa sa ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x10#64) 4 ∗
      ptsToUninit (spF + 0x34#64) 4 ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x50#64) 72 ∗ ptsToUninit (spF + 0xc8#64) 120 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      ptsTo rkPtrW .full rkBs ∗ RkTailOwn m.Block rkPtrW rkCap rkBs ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x4c0
  have h98_spe0 : (ptsTo (spF + 0x98#64) .full (leBytes64 0x8000000000000002#64) ∗
      ptsTo (spF + 0xa0#64) .full padSpe0) ⊢
      SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe0) := by
    rw [show spF + 0xa0#64 = (spF + 0x98#64) + 8#64 by bv_omega]
    exact pack_spe_copy2_at m.Block h98_bd48 hpadSpe0
  have h18_split : ptsTo (spF + 0x18#64) .full (leBytes64 ctLenW ++ leBytes64 pqLenW) =
      (ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW) := by
    rw [ptsTo_append (by dsimp [leBytes64]; omega),
      show (leBytes64 ctLenW).length = 8 from rfl,
      show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by bv_omega]; rfl
  have h2c_split :
      ptsTo (spF + 0x2c#64) .full
        (leBytes32 prevValW ++ leBytes32 (optU32Tag pOut.counter)) =
      (ptsToU32 (spF + 0x2c#64) .full prevValW ∗
        ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.counter)) := by
    rw [ptsTo_append (by dsimp [leBytes32]; omega),
      show (leBytes32 prevValW).length = 4 from rfl,
      show (spF + 0x2c#64) + 4#64 = spF + 0x30#64 by bv_omega]; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
      SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe0) ∗
      m.Heap pa sa ∗
      SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x08#64) .full addrLenW ∗
      ptsToUninit (spF + 0x10#64) 4 ∗ ptsToU32 (spF + 0x14#64) .full cntValW ∗
      ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToU32 (spF + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
      ptsToU32 (spF + 0x2c#64) .full prevValW ∗
      ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.counter) ∗
      ptsToUninit (spF + 0x34#64) 4 ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x50#64) 72 ∗ ptsToUninit (spF + 0xc8#64) 120 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      ptsTo rkPtrW .full rkBs ∗ RkTailOwn m.Block rkPtrW rkCap rkBs ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
      rw [h18_split, h2c_split]
      sep_rw [h98_spe0]; dsimp [ptsToU64, ptsToU32]; sep_frame) ?_
  have hpure_spe0 : spF + 0x98#64 = spF + 0x98#64 := rfl
  sym_call (drop_glue_spe_val_atom_ok m (spF + 0x98#64) (.copy 2 padSpe0) pa sa hpl hadrop hrt hm)
  have hcs_s0 : CalleeSavedPreserved _ _ := ‹_›
  have h98_split40 : ptsToUninit (spF + 0x98#64) 48 =
      (ptsToUninit (spF + 0x98#64) 40 ∗ ptsToUninit (spF + 0xc0#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x98#64) (m := 40) (n := 8) (by decide),
      show (spF + 0x98#64) + 40#64 = spF + 0xc0#64 by bv_omega]
  rw [h98_split40]
  refine reaches_merge_uninit (spF + 0xc0#64) 8 120 (by decide)
    (by rw [show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x4d0
  have hpure_pk : spF + 0x98#64 = spF + 0x98#64 ∧ rkPtrW = rkPtrW ∧
      BitVec.ofNat 64 rkBs.length = BitVec.ofNat 64 rkBs.length ∧
      rkBs.length < 2 ^ 63 ∧ (spF + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧
      rkPtrW.toNat + rkBs.length ≤ 2 ^ 64 :=
    ⟨rfl, rfl, rfl, hrk_lt63, h98_bd40, hrk_slice_bd⟩
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
      ptsToUninit (spF + 0x98#64) 40 ∗ ptsTo rkPtrW .full rkBs ∗
      RkTailOwn m.Block rkPtrW rkCap rkBs ∗
      SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x08#64) .full addrLenW ∗
      ptsToUninit (spF + 0x10#64) 4 ∗ ptsToU32 (spF + 0x14#64) .full cntValW ∗
      ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToU32 (spF + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
      ptsToU32 (spF + 0x2c#64) .full prevValW ∗
      ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.counter) ∗
      ptsToUninit (spF + 0x34#64) 4 ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x50#64) 72 ∗ ptsToUninit (spF + 0xc0#64) 128 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest by
      sep_frame) ?_
  sym_call (public_key_deserialize_sym_ok (spF + 0x98#64) rkPtrW .full rkBs
    hpl hcore hlog hlog_align hlog_bnd)
  have hcs_pk : CalleeSavedPreserved _ _ := ‹_›
  have hrk_rejoin := optVecHeap_rk_rejoin m.Block hle hrk63 hnz hbnd
  refine reaches_optVecHeap_to_cleanup m.Block (BitVec.ofNat 64 rkCap) rkPtrW (some rkBs)
    (by sep_rw [hrk_rejoin]; sep_frame; exact Entails.rfl) ?_
  have hsimd_pk : Simd9To15Eq rb0 _ :=
    simd9To15_after_sym_call
      (simd9To15_after_sym_call hsimd hcs_s0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      hcs_pk ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hdeser : PublicKey.deserialize rkBs with
  | error curveErr =>
    refine reaches_curveErr_peek (spF + 0x98#64) hdeser (by sep_frame; exact Entails.rfl)
      fun rest39 _hrest39 hback => ?_
    sym_steps to 0x4dc
    refine reaches_with_regs fun r4dc hr4dc => ?_
    sep_rw [hback]
    refine reaches_optVecHeap_to_cleanup m.Block ctCapW ctPtrW pOut.ciphertext
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block pqCapW pqPtrW pOut.pqRatchet
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block addrCapW addrPtrW pOut.addresses
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x08#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x14#64) cntValW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x18#64) ctLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x20#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x28#64) (optU32Tag pOut.previousCounter)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x2c#64) prevValW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x30#64) (optU32Tag pOut.counter)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 16 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 20 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 40 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 48 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 52 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have htry : SignalMessage.tryFrom protoSignalCodec bs = .error curveErr := by
      simp only [sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4, hdec, hrk, hdeser]
    have hpost_ce : SignalMessageResultOwn m.Block sretPtr .full (.error curveErr) ∗
        m.Heap pa sa ∗ (ptsTo slicePtr dqSlice bs ∗ Rest) ⊢ Post := by
      refine Entails.trans ?_ (hpost pa sa (by omega) (by omega))
      rw [htry]; dsimp only [SmTryFromResOwn]; sep_frame
    refine Reaches.mono_pre ?_
      (sm_curve_err_at_4dc m rb0 r4dc spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
        addrCapW addrPtrW rkCap pa sa rkBs curveErr (ptsTo slicePtr dqSlice bs ∗ Rest) Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hspF hsret hrk63 hdeser
        (by rw [hr4dc]) (by rw [hr4dc]) (by rw [hr4dc]) (by rw [hr4dc]) (by rw [hr4dc])
        (by rw [hr4dc]) (by rw [hr4dc])
        (simd9To15_of_eq hsimd_pk (by rw [hr4dc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        hpost_ce)
    sep_frame
  | ok pk =>
    refine reaches_curveOk_peek (spF + 0x98#64) pk (by sep_frame; exact Entails.rfl)
      fun rest39 _hrest39 hback => ?_
    sym_steps to 0x510
    refine reaches_with_regs fun r510 hr510 => ?_
    sep_rw [hback]
    refine Reaches.mono_pre ?_
      (sm_pk_copy_at_510 m rb0 r510 spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW
        pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW dqSlice rkCap pa sa physOut slotsOut
        verByte cntValW prevValW pk pOut bs Rest Post
        hpl hcodecs hadrop hratchet hrt hm hshrink hsp0 h432_le hspF_def hspF hsret
        hbs9 hbs32 hslice_bd hrk63 hp_bnd hcnt_inv hprev_inv hct_len hpq_len haddr_len
        hpa hsa
        (by rw [hr510]) (by rw [hr510]) (by rw [hr510]) (by rw [hr510]) (by rw [hr510])
        (by rw [hr510]) (by rw [hr510]) (by rw [hr510]) (by rw [hr510]) (by rw [hr510])
        (simd9To15_of_eq hsimd_pk (by rw [hr510]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (fun hcc => by
          have htry : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
            simp only [sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4, hdec, hrk, hdeser]
            rcases hcc with hcnt | hct
            · simp only [hcnt]
            · cases pOut.counter <;> simp only [hct]
          refine Entails.trans ?_ (hpost pa sa (by omega) (by omega))
          rw [htry]; dsimp only [SmTryFromResOwn]; sep_frame)
        (fun cnt ctBs pa3 sa3 hcnt hct hpa3 hsa3 => by
          have htry : SignalMessage.tryFrom protoSignalCodec bs =
              .ok { messageVersion := verByte >>> 4
                    senderRatchetKey := pk
                    counter := cnt
                    previousCounter := pOut.previousCounter.getD 0
                    ciphertext := ctBs
                    pqRatchet := pOut.pqRatchet.getD []
                    addresses := pOut.addresses
                    serialized := bs } := by
            simp only [sm_tryFrom_of_valid_ver hbs9 hver hv3 hv4, hdec, hrk, hdeser, hcnt, hct]
          refine Entails.trans ?_ (hpost pa3 sa3 hpa3 hsa3)
          rw [htry]; dsimp only [SmTryFromResOwn]; sep_frame))
    sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h
