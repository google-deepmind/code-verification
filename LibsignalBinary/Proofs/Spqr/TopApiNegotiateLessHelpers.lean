/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase

/-!
# SPQR v1.6.0 `spqr::recv` `Ordering::Less` Helpers (`TopApiNegotiateLessHelpers`)

Fractional `OptVnWordOwn` borrow/rejoin helpers, signed-`< 1` `OptVnWordOwn` uninit drop, pure
`Ordering::Less` (`msg.version = 0`) equations, and shared `+0x338 .. +0x360` empty-state writer
for **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Qp SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  emp_sepConj sepConj_emp ptsTo_append ptsTo_split_own ptsTo_agree
  ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_sepConj
)
open Carbon.Pure (word64OfBytesLE_leBytes64)
open Carbon.ObjLink (LinkPlacement roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Epoch EpochSecret ChainParamsPB ChainPB Chain
  VersionNegotiationPB PqRatchetState V1State States Message
  MsgPreamble PqRatchetStatePB SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  msgPreamble stateVersion decodeState initInner chainFrom recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptChainPBOwn
  OptChainParamsPBOwn VersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn reaches_materialize_4th)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq)
open LibsignalBinary.Proofs.Spqr.InitApiInner (split_uninit_zero split_uninit_off)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn OptVnRefOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvV1CoreCost recvBranchCost recvPhysNeed recvSlotsNeed
  cst16_offb0_w128_eq pack_recvResult_ok_empty
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv OptVnWordOwn PreSlotOwn RecvAt364
)
open LibsignalBinary.Proofs.Spqr.TopApiNegotiateBase (
  bring_to_front reaches_forget_front reaches_materialize_front
  reaches_spF_props reaches_with_pers_3rd reaches_drop_3rd
)
open LibsignalBinary.Generated.Spqr (cst16_offb0Atom)

attribute [local irreducible] recvStackNeed RecvFrameSavedOwn PreSlotOwn

/-! ## 1. Fractional `OptVnWordOwn` Borrow/Rejoin & Signed-`< 1` Uninit Drop -/

/-- Half fractional permission `1/2` (`Qp.full.div2`). -/
abbrev halfQp : Qp := Qp.full.div2

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

private theorem ptsTo_split_halves (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own halfQp) bs ∗ ptsTo addr (.own halfQp) bs) := by
  have hsplit : halfQp + halfQp = Qp.full := Qp.split_eq Qp.full
  change ptsTo addr (.own Qp.full) bs = _
  rw [← hsplit, ptsTo_split_own]

private theorem ptsTo_join_halves (addr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo addr (.own halfQp) bs ∗ ptsTo addr (.own halfQp) bs) = ptsTo addr .full bs :=
  (ptsTo_split_halves addr bs).symm

private theorem agree_and_join {addr : BitVec 64} {b1 b2 : List (BitVec 8)} {R Q : SepProp}
    (hlen : b1.length = b2.length)
    (hk : b1 = b2 → (ptsTo addr .full b1 ∗ R) ⊢ Q) :
    ((ptsTo addr (.own halfQp) b1 ∗ ptsTo addr (.own halfQp) b2) ∗ R) ⊢ Q := by
  by_cases heq : b1 = b2
  · subst heq; rw [ptsTo_join_halves]; exact hk rfl
  · refine Entails.trans (sepConj_mono (ptsTo_agree hlen) Entails.rfl) ?_
    exact pure_sepConj_elim_left fun h => False.elim (heq h)

private theorem half_not_full : (Dfrac.own halfQp : Dfrac) ≠ Dfrac.full := by
  intro h
  have hv : halfQp.val = Qp.full.val := congrArg Qp.val (Dfrac.own.inj h)
  have h0 : halfQp = Qp.full.div2 := rfl
  rw [h0] at hv
  dsimp only [Qp.div2, Qp.full] at hv
  grind

private theorem leBytes64_inj {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  have hx := word64OfBytesLE_leBytes64 x
  have hy := word64OfBytesLE_leBytes64 y
  rw [h] at hx; exact hx.symm.trans hy

/-- Complementary half-ownership of `OptVnWordOwn ... (some vn)` retained across `chain_from`. -/
def OptVnSomeHalfOwn (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (vn : VersionNegotiationPB) : SepProp :=
  let hq : Dfrac := .own halfQp
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (pad : List (BitVec 8)),
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
      vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) hq bufPtr ∗
    ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr hq vn.authKey ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
       block bufPtr cap) ∗
    OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
    ptsToU32 (ptr + 36#64) hq vn.direction ∗
    ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
    ptsTo (ptr + 44#64) hq pad

private theorem optChainParams_halve (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢
      OptChainParamsPBOwn ptr (.own halfQp) opt ∗ OptChainParamsPBOwn ptr (.own halfQp) opt := by
  unfold OptChainParamsPBOwn
  cases opt with
  | none =>
    simp only []; apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨hb, ht⟩
    change (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) ⊢ _
    rw [ptsTo_split_halves ptr (leBytes32 0#32), ptsTo_split_halves (ptr + 4#64) tail]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 ptr (.own halfQp) 0#32 ∗ ptsTo (ptr + 4#64) (.own halfQp) tail) ∗
      (ptsToU32 ptr (.own halfQp) 0#32 ∗ ptsTo (ptr + 4#64) (.own halfQp) tail)) ?_
    have hex : (ptsToU32 ptr (.own halfQp) 0#32 ∗ ptsTo (ptr + 4#64) (.own halfQp) tail) ⊢
        ∃ₛ t : List (BitVec 8), ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 ptr (.own halfQp) 0#32 ∗ ptsTo (ptr + 4#64) (.own halfQp) t :=
      Entails.trans (pure_sepConj_intro_left (And.intro hb ht) Entails.rfl)
        (sepExists_intro (fun t => ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t.length = 8⌝ ∗
          ptsToU32 ptr (.own halfQp) 0#32 ∗ ptsTo (ptr + 4#64) (.own halfQp) t) tail)
    exact sepConj_mono hex hex
  | some p =>
    simp only []; apply pure_sepConj_elim_left; intro hb
    change (ptsTo ptr .full (leBytes32 1#32) ∗
      ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
      ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) ⊢ _
    rw [ptsTo_split_halves ptr, ptsTo_split_halves (ptr + 4#64), ptsTo_split_halves (ptr + 8#64)]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 ptr (.own halfQp) 1#32 ∗
        ptsToU32 (ptr + 4#64) (.own halfQp) p.maxJump ∗
        ptsToU32 (ptr + 8#64) (.own halfQp) p.maxOooKeys) ∗
      (ptsToU32 ptr (.own halfQp) 1#32 ∗
        ptsToU32 (ptr + 4#64) (.own halfQp) p.maxJump ∗
        ptsToU32 (ptr + 8#64) (.own halfQp) p.maxOooKeys)) ?_
    exact sepConj_mono (pure_intro_left hb) (pure_intro_left hb)

private theorem optChainParams_rejoin (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    (OptChainParamsPBOwn ptr (.own halfQp) opt ∗
      OptChainParamsPBOwn ptr (.own halfQp) opt) ⊢ OptChainParamsPBOwn ptr .full opt := by
  unfold OptChainParamsPBOwn
  cases opt with
  | none =>
    simp only []
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro t1
    rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro t2
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t1.length = 8⌝ ∗
      ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ t2.length = 8⌝ ∗
      ((ptsTo (ptr + 4#64) (.own halfQp) t1 ∗ ptsTo (ptr + 4#64) (.own halfQp) t2) ∗
       (ptsTo ptr (.own halfQp) (leBytes32 0#32) ∗ ptsTo ptr (.own halfQp) (leBytes32 0#32)))) ?_
    apply pure_sepConj_elim_left; rintro ⟨hb, ht1⟩
    apply pure_sepConj_elim_left; rintro ⟨_, ht2⟩
    refine agree_and_join (ht1.trans ht2.symm) fun _ => ?_
    rw [ptsTo_join_halves ptr (leBytes32 0#32), sepConj_comm]
    exact Entails.trans (pure_sepConj_intro_left (And.intro hb ht1) Entails.rfl)
      (sepExists_intro (fun tail => ⌜ptr.toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
        ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full tail) t1)
  | some p =>
    simp only []
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptr.toNat + 12 ≤ 2 ^ 64⌝ ∗ ⌜ptr.toNat + 12 ≤ 2 ^ 64⌝ ∗
      (ptsTo ptr (.own halfQp) (leBytes32 1#32) ∗ ptsTo ptr (.own halfQp) (leBytes32 1#32)) ∗
      (ptsTo (ptr + 4#64) (.own halfQp) (leBytes32 p.maxJump) ∗
       ptsTo (ptr + 4#64) (.own halfQp) (leBytes32 p.maxJump)) ∗
      (ptsTo (ptr + 8#64) (.own halfQp) (leBytes32 p.maxOooKeys) ∗
       ptsTo (ptr + 8#64) (.own halfQp) (leBytes32 p.maxOooKeys))) ?_
    apply pure_sepConj_elim_left; intro hb; apply pure_sepConj_elim_left; intro _
    rw [ptsTo_join_halves, ptsTo_join_halves, ptsTo_join_halves]
    exact pure_intro_left hb

theorem optVnSome_split_half (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (vn : VersionNegotiationPB)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 8 = 0) :
    OptVnWordOwn block ptr vnWord (some vn) ⊢
      OptVnRefOwn block ptr (.own halfQp) (some vn) ∗
      OptVnSomeHalfOwn block ptr vnWord vn := by
  unfold OptVnWordOwn OptVnSomeHalfOwn; simp only []
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr; apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩
  let hq : Dfrac := .own halfQp
  change (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
    ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
    ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
    _ ∗ OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
    ptsTo (ptr + 36#64) .full (leBytes32 vn.direction) ∗
    ptsTo (ptr + 40#64) .full (leBytes32 vn.minVersion) ∗
    ptsTo (ptr + 44#64) .full pad) ⊢ _
  rw [ptsTo_split_halves ptr, ptsTo_split_halves (ptr + 8#64), ptsTo_split_halves (ptr + 16#64),
      ptsTo_split_halves (ptr + 36#64), ptsTo_split_halves (ptr + 40#64),
      ptsTo_split_halves (ptr + 44#64)]
  let bHalf1 := if cap = 0 then emp else ptsTo bufPtr hq vn.authKey ∗
    (if hq = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
       block bufPtr cap
     else emp)
  let bHalf2 := if cap = 0 then emp else ptsTo bufPtr hq vn.authKey ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
    block bufPtr cap
  have hbuf_split :
      (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap) ⊢ bHalf1 ∗ bHalf2 := by
    dsimp only [bHalf1, bHalf2]; by_cases hc0 : cap = 0
    · simp only [hc0, ↓reduceIte, emp_sepConj]; exact Entails.rfl
    · dsimp only [hq]; simp only [hc0, ↓reduceIte, half_not_full, sepConj_emp]
      rw [ptsTo_split_halves bufPtr vn.authKey]; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
      block bufPtr cap) ∗
    OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
    ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗ ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) hq bufPtr ∗ ptsToU64 (ptr + 8#64) hq bufPtr ∗
    ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
    ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
    ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 36#64) hq vn.direction ∗
    ptsToU32 (ptr + 40#64) hq vn.minVersion ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
    ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq pad) ?_
  refine Entails.trans (sepConj_mono hbuf_split
    (sepConj_mono (optChainParams_halve (ptr + 24#64) vn.chainParams) Entails.rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) hq bufPtr ∗
      ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗ bHalf1) ∗
     OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
     ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
     ptsTo (ptr + 44#64) hq pad) ∗
    (ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) hq bufPtr ∗
     ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗ bHalf2 ∗
     OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
     ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
     ptsTo (ptr + 44#64) hq pad)) ?_
  refine sepConj_mono ?_ ?_
  · dsimp only [OptVnRefOwn, VersionNegotiationPBOwn, SpqrByteVecOwn]
    refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al⟩ (Entails.trans ?_ (sepExists_intro _ pad))
    refine pure_sepConj_intro_left ⟨hb, hpad⟩ (sepConj_mono ?_ Entails.rfl)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨by omega, hle, hcap, hbnz, hbbnd⟩ Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩ Entails.rfl

theorem optVnSome_rejoin_half (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (vn : VersionNegotiationPB) :
    (OptVnRefOwn block ptr (.own halfQp) (some vn) ∗
      OptVnSomeHalfOwn block ptr vnWord vn) ⊢
    OptVnWordOwn block ptr vnWord (some vn) := by
  let hq : Dfrac := .own halfQp
  unfold OptVnRefOwn OptVnSomeHalfOwn OptVnWordOwn
  simp only [VersionNegotiationPBOwn, SpqrByteVecOwn]
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro pad
  let rPure := ptr.toNat + 48 ≤ 2 ^ 64 ∧ pad.length = 4 ∧ vnWord = BitVec.ofNat 64 cap ∧
    vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
  let rBody := ptsToU64 ptr hq (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) hq bufPtr ∗
    ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr hq vn.authKey ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
      block bufPtr cap) ∗
    OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
    ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
    ptsTo (ptr + 44#64) hq pad
  let lRef := ∃ₛ p2 : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗
    (∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
        b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr hq (BitVec.ofNat 64 c2) ∗ ptsToU64 (ptr + 8#64) hq b2 ∗
      ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
      (if c2 = 0 then emp else ptsTo b2 hq vn.authKey ∗
        (if hq = .full then
           ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
           block b2 c2
         else emp))) ∗
    OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
    ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
    ptsTo (ptr + 44#64) hq p2
  refine Entails.trans (by sep_perm :
    ((⌜rPure⌝ ∗ rBody) ∗ (⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0⌝ ∗ lRef)) ⊢
    ⌜rPure⌝ ∗ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0⌝ ∗ (lRef ∗ rBody)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩
  apply pure_sepConj_elim_left; intro _
  dsimp only [lRef]; rw [sepExists_sepConj_left]; apply sepExists_elim; intro p2
  let p2Rest := (∃ₛ c2 : Nat, ∃ₛ b2 : BitVec 64,
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
        b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr hq (BitVec.ofNat 64 c2) ∗ ptsToU64 (ptr + 8#64) hq b2 ∗
      ptsToU64 (ptr + 16#64) hq (BitVec.ofNat 64 vn.authKey.length) ∗
      (if c2 = 0 then emp else ptsTo b2 hq vn.authKey ∗
        (if hq = .full then
           ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
           block b2 c2
         else emp))) ∗
    OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
    ptsToU32 (ptr + 36#64) hq vn.direction ∗ ptsToU32 (ptr + 40#64) hq vn.minVersion ∗
    ptsTo (ptr + 44#64) hq p2
  refine Entails.trans (by sep_perm :
    ((⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗ p2Rest) ∗ rBody) ⊢
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ p2.length = 4⌝ ∗ (p2Rest ∗ rBody)) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, hp2⟩
  dsimp only [p2Rest, rBody]; simp only [sepConj_assoc]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro c2
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro b2
  let c2Pure := ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c2 ∧ c2 < 2 ^ 63 ∧
    b2 ≠ 0#64 ∧ b2.toNat + c2 ≤ 2 ^ 64
  let bHalf1 := if c2 = 0 then emp else ptsTo b2 hq vn.authKey ∗
    (if hq = .full then
       ptsToUninit (b2 + BitVec.ofNat 64 vn.authKey.length) (c2 - vn.authKey.length) ∗
       block b2 c2
     else emp)
  let bHalf2 := if cap = 0 then emp else ptsTo bufPtr hq vn.authKey ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
    block bufPtr cap
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜c2Pure⌝ ∗
    ((ptsTo ptr hq (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo ptr hq (leBytes64 (BitVec.ofNat 64 c2))) ∗
     (ptsTo (ptr + 8#64) hq (leBytes64 bufPtr) ∗ ptsTo (ptr + 8#64) hq (leBytes64 b2)) ∗
     (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
     (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
      ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
     (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
     (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
      ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
     (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
      ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
     bHalf1 ∗ bHalf2)) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, _, hc2_lt, _, _⟩
  refine agree_and_join (by simp [leBytes64]) fun hcap_b => ?_
  have hc_eq : cap = c2 := by
    have hv := congrArg BitVec.toNat (leBytes64_inj hcap_b)
    simp only [BitVec.toNat_ofNat] at hv; omega
  subst hc_eq
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ptr + 8#64) hq (leBytes64 bufPtr) ∗ ptsTo (ptr + 8#64) hq (leBytes64 b2)) ∗
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
     (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
      ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
     (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
     (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
      ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
     (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
      ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
     bHalf1 ∗ bHalf2)) ?_
  refine agree_and_join (by simp [leBytes64]) fun hbuf_b => ?_
  have hb_eq : bufPtr = b2 := leBytes64_inj hbuf_b; subst hb_eq
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ptr + 44#64) hq pad ∗ ptsTo (ptr + 44#64) hq p2) ∗
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
     (ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length)) ∗
      ptsTo (ptr + 16#64) hq (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) ∗
     (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
      OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
     (ptsTo (ptr + 36#64) hq (leBytes32 vn.direction) ∗
      ptsTo (ptr + 36#64) hq (leBytes32 vn.direction)) ∗
     (ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion) ∗
      ptsTo (ptr + 40#64) hq (leBytes32 vn.minVersion)) ∗
     (bHalf1 ∗ bHalf2))) ?_
  refine agree_and_join (hpad.trans hp2.symm) fun _ => ?_
  rw [ptsTo_join_halves (ptr + 16#64), ptsTo_join_halves (ptr + 36#64),
      ptsTo_join_halves (ptr + 40#64)]
  have hbuf_join :
      (bHalf1 ∗ bHalf2) ⊢
      (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap) := by
    dsimp only [bHalf1, bHalf2]; by_cases hc0 : cap = 0
    · simp only [hc0, ↓reduceIte, emp_sepConj]; exact Entails.rfl
    · dsimp only [hq]; simp only [hc0, ↓reduceIte, half_not_full, sepConj_emp]
      rw [← sepConj_assoc, ptsTo_join_halves]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams ∗
     OptChainParamsPBOwn (ptr + 24#64) hq vn.chainParams) ∗
    (bHalf1 ∗ bHalf2) ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
    ptsToU32 (ptr + 36#64) .full vn.direction ∗ ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
    ptsTo (ptr + 44#64) .full pad) ?_
  refine Entails.trans (sepConj_mono (optChainParams_rejoin (ptr + 24#64) vn.chainParams)
    (sepConj_mono hbuf_join Entails.rfl)) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb, hpad, hw, hle, hcap, hbnz, hbbnd⟩ ?_
  sep_perm

private theorem ptsTo_to_uninit_eq {ptr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo ptr .full bs ⊢ |==> ptsToUninit ptr n := by
  subst h; exact ptsTo_uninit_of_full ptr bs

private theorem optChainParams_to_uninit (ptr : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn ptr .full opt ⊢ |==> ptsToUninit ptr 12 := by
  unfold OptChainParamsPBOwn; cases opt with
  | none =>
    simp only []; apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨_, ht⟩
    change (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) ⊢ _
    have h4 : (leBytes32 0#32).length = 4 := rfl
    have hj : (ptsTo ptr .full (leBytes32 0#32) ∗ ptsTo (ptr + 4#64) .full tail) =
        ptsTo ptr .full (leBytes32 0#32 ++ tail) := by
      symm; rw [ptsTo_append (by simp [h4, ht])]; rfl
    rw [hj]; exact ptsTo_to_uninit_eq (by simp [h4, ht])
  | some p =>
    simp only []; apply pure_sepConj_elim_left; intro _
    change (ptsTo ptr .full (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
      ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) ⊢ _
    have ha8 : (ptr + 4#64) + 4#64 = ptr + 8#64 := by rw [BitVec.add_assoc]; rfl
    have hj : (ptsTo ptr .full (leBytes32 1#32) ∗ ptsTo (ptr + 4#64) .full (leBytes32 p.maxJump) ∗
        ptsTo (ptr + 8#64) .full (leBytes32 p.maxOooKeys)) =
        ptsTo ptr .full (leBytes32 1#32 ++ (leBytes32 p.maxJump ++ leBytes32 p.maxOooKeys)) := by
      symm
      rw [ptsTo_append (by simp [leBytes32]), ptsTo_append (by simp [leBytes32])]
      dsimp only [leBytes32, List.length_cons, List.length_nil]
      rw [ha8]
    rw [hj]; exact ptsTo_to_uninit_eq (by simp [leBytes32])

private theorem vnTail24_to_uninit (ptr : BitVec 64) (vn : VersionNegotiationPB)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
      ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗
      ptsTo (ptr + 44#64) .full pad) ⊢ |==> ptsToUninit (ptr + 24#64) 24 := by
  have ha40 : (ptr + 36#64) + 4#64 = ptr + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha44 : (ptr + 40#64) + 4#64 = ptr + 44#64 := by rw [BitVec.add_assoc]; rfl
  have h12_eq : (ptsToU32 (ptr + 36#64) .full vn.direction ∗
      ptsToU32 (ptr + 40#64) .full vn.minVersion ∗ ptsTo (ptr + 44#64) .full pad) =
      ptsTo (ptr + 36#64) .full (leBytes32 vn.direction ++ (leBytes32 vn.minVersion ++ pad)) := by
    change (ptsTo (ptr + 36#64) .full (leBytes32 vn.direction) ∗
      ptsTo (ptr + 40#64) .full (leBytes32 vn.minVersion) ∗ ptsTo (ptr + 44#64) .full pad) = _
    symm
    rw [ptsTo_append (by simp [leBytes32, hpad]), ptsTo_append (by simp [leBytes32, hpad])]
    dsimp only [leBytes32, List.length_cons, List.length_nil]
    rw [ha40, ha44]
  rw [h12_eq]
  refine Entails.trans (sepConj_mono (optChainParams_to_uninit (ptr + 24#64) vn.chainParams)
    (ptsTo_to_uninit_eq (n := 12) (by simp [leBytes32, hpad]))) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  have ha36 : (ptr + 24#64) + 12#64 = ptr + 36#64 := by rw [BitVec.add_assoc]; rfl
  rw [← ha36, ← ptsToUninit_add (by decide : 12 + 12 ≤ 2 ^ 64)]; exact Entails.rfl

private theorem toInt_ofNat64_of_lt {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
  unfold BitVec.toInt
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn]; split <;> omega

theorem optVnWordOwn_drop_lt1 (block : BitVec 64 → Nat → SepProp)
    (ptr vnWord : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hlt : BitVec.slt vnWord 1#64 = true) :
    OptVnWordOwn block ptr vnWord optVn ⊢ |==> ptsToUninit ptr 0x30 := by
  unfold OptVnWordOwn; cases optVn with
  | none =>
    simp only []; apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; rintro ⟨_, ht, _⟩
    have hj : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) =
        ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail) := by
      change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) = _
      symm; rw [ptsTo_append (by simp [leBytes64, ht])]; rfl
    rw [hj]; exact ptsTo_to_uninit_eq (by simp [leBytes64, ht])
  | some vn =>
    simp only []; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    apply sepExists_elim; intro pad; apply pure_sepConj_elim_left
    rintro ⟨_, hpad, hw, _, hcap, _, _⟩
    have hc0 : cap = 0 := by
      subst hw; rw [BitVec.slt_iff_toInt_lt] at hlt
      have hi := toInt_ofNat64_of_lt hcap
      have h1i : (1#64 : BitVec 64).toInt = 1 := rfl; omega
    subst hc0; simp only [↓reduceIte, sepConj_comm emp, sepConj_emp]
    have ha16 : (ptr + 8#64) + 8#64 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have h24 : (ptsToU64 ptr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) =
        ptsTo ptr .full (leBytes64 0#64 ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length))) := by
      change (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vn.authKey.length))) = _
      symm
      rw [ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64])]
      dsimp only [leBytes64, List.length_cons, List.length_nil]
      rw [ha16]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) ∗
      (OptChainParamsPBOwn (ptr + 24#64) .full vn.chainParams ∗
        ptsToU32 (ptr + 36#64) .full vn.direction ∗
        ptsToU32 (ptr + 40#64) .full vn.minVersion ∗ ptsTo (ptr + 44#64) .full pad)) ?_
    rw [h24]
    refine Entails.trans (sepConj_mono (ptsTo_to_uninit_eq (n := 24) (by simp [leBytes64]))
      (vnTail24_to_uninit ptr vn pad hpad)) ?_
    refine Entails.trans (bupd_sepConj _ _) ?_
    rw [← ptsToUninit_add (by decide : 24 + 24 ≤ 2 ^ 64)]; exact Entails.rfl

/-! ## 2. Pure `Ordering::Less` Equations & Shared `+0x338` Empty-State Writer -/

theorem recv_eq_less (F : ShaCompress) (K : MlKem)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn)
    (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8))
    (hv0 : mp.version = 0#8) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      match Direction.fromI32? vn.direction with
      | none => .error (.err .stateDecode)
      | some _ =>
        match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
        | .error err => .error (.err err)
        | .ok _ => .ok { state := [], key := none } := by
  unfold recv
  rw [hmp, hdec]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, stateVersion]
  rw [hinner, hvn, hv0]
  have hmin0 : ¬ (0#8 < vn.minVersion.truncate 8) := by rw [← hv0]; exact hmin
  have h1 : (0#8 < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin0
  have hfv : Version.fromU8? 0#8 = some .v0 := rfl
  simp only [Version.toU8, h1, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    show (1#8 == 0#8) = false from rfl, show ¬(1#8 < 0#8) by decide,
    show (0#8 == 1#8) = false from rfl, show (1#8 > 0#8) ↔ True by decide, decide_true,
    Bool.true_and, hfv, Pure.pure, Except.pure]
  cases Direction.fromI32? vn.direction with
  | none => rfl
  | some dir =>
    dsimp only [initInner, SpqrApiResult.ofPanic]
    cases chainFrom (spqrHkdfWith F) pre.chain (some vn) <;> rfl

theorem recvBranchCost_eq_less (F : ShaCompress) (K : MlKem)
    (decodeCost : List (BitVec 8) → Nat) (encCost : PqRatchetState → Nat)
    (initInnerCost : Version → Direction → List (BitVec 8) → Nat)
    (msgDeserCost : Epoch → List (BitVec 8) → Nat) (statesFromPbCost : V1State → Nat)
    (statesRecvCost : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (statesIntoPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chainFromPbCost : ChainPB → Nat)
    (chainNewCost : List (BitVec 8) → Direction → ChainParamsPB → Nat)
    (chainFromCost : Option ChainPB → Option VersionNegotiationPB → Nat)
    (chainIntoPbCost : Chain → Nat) (chainAddEpochCost : Chain → EpochSecret → Nat)
    (chainRecvKeyCost : Chain → Epoch → BitVec 32 → Nat)
    {stateBs msgBs : List (BitVec 8)} {mp : MsgPreamble}
    {pre : PqRatchetStatePB V1State} {vn : VersionNegotiationPB} {pb : V1State}
    (hmp : msgPreamble msgBs = .ok mp) (hdec : decodeState (spqrDeps F K) stateBs = .ok pre)
    (hvn : pre.versionNegotiation = some vn) (hinner : pre.inner = some pb)
    (hmin : ¬ (mp.version < vn.minVersion.truncate 8)) (hv0 : mp.version = 0#8) :
    recvBranchCost F K decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
      statesRecvCost statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
      chainIntoPbCost chainAddEpochCost chainRecvKeyCost stateBs msgBs =
    decodeCost stateBs +
      match Direction.fromI32? vn.direction with
      | none => 0
      | some dir =>
        initInnerCost .v0 dir vn.authKey + chainFromCost pre.chain (some vn) +
        match chainFrom (spqrHkdfWith F) pre.chain (some vn) with
        | .error _ => 0
        | .ok ch' => chainIntoPbCost ch' := by
  unfold recvBranchCost
  rw [hmp, hdec]
  dsimp only [stateVersion]
  rw [hinner, hvn, hv0]
  have hmin0 : ¬ (0#8 < vn.minVersion.truncate 8) := by rw [← hv0]; exact hmin
  have h1 : (0#8 < vn.minVersion.truncate 8) ↔ False := iff_false_intro hmin0
  have hfv : Version.fromU8? 0#8 = some .v0 := rfl
  simp only [Version.toU8, h1, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    show (1#8 == 0#8) = false from rfl, show ¬(1#8 < 0#8) by decide,
    show (0#8 == 1#8) = false from rfl, hfv]
  cases Direction.fromI32? vn.direction with
  | none => rfl
  | some dir =>
    dsimp only [initInner]
    cases chainFrom (spqrHkdfWith F) pre.chain (some vn) with
    | error _ => simp
    | ok ch' => dsimp only [recvV1CoreCost]; simp [Nat.add_assoc]

theorem reaches_drop_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S R : SepProp} (P : SepProp) {post : BitVec 64 → SepProp}
    (hperm : S ⊢ P ∗ R) (hk : Reaches onExit pc R post) :
    Reaches onExit pc S post :=
  Reaches.mono_pre (Entails.trans hperm (by sep_cancel)) hk

theorem reaches_materialize_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Tail R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : Tail ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (A ∗ B ∗ ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ Tail) post :=
  Reaches.mono_pre
    (by rw [← sepConj_assoc]; exact sepConj_mono_right _ hperm)
    (by
      have h1 := reaches_materialize_4th (onExit := onExit) (pc := pc) (post := post)
        (A := emp) (B := A) (C := B) (rest := R)
        addr len (fun bs hbs => by simpa only [emp_sepConj, sepConj_assoc] using hk bs hbs)
      simpa only [emp_sepConj, sepConj_assoc] using h1)

set_option maxHeartbeats 400000 in
theorem recv_at_338_empty {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (h364 : ∀ cur dropPre preVn preInner stChain pa sa,
      RecvAt364 e cur dropPre preVn preInner stChain pa sa)
    (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stChain : Option ChainPB) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hx19 : cur.x19 = e.sretPtr)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64))
    (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
      .ok { state := [], key := none })
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x338#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
        ptsToU64 (e.spF + 0x160#64) .full vecNoneNicheWord ∗
        ptsToUninit (e.spF + 0x168#64) 40 ∗
        OptChainPBOwn m.Block (e.spF + 0x190#64) .full stChain ∗
        ptsToUninit (e.spF + 0x1e0#64) (0x1320 - 0x1e0) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode; have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  refine reaches_spF_props e fun _ hal _ => ?_
  refine reaches_with_pers_3rd
    (Entails.trans e.hro_b0 (roDataAtomLoaded_bounds cst16_offb0Atom pl)) ?_
  sep_rw [bring_to_front ⌜(pl.atomAddr cst16_offb0Atom.id).toNat % (cst16_offb0Atom.align.max 1) = 0 ∧
    (pl.atomAddr cst16_offb0Atom.id).toNat + cst16_offb0Atom.size ≤ 2 ^ 48⌝]
  refine Reaches.pure_left fun ⟨hro_al_raw, hro_bnd48⟩ => ?_
  have hro_al : (pl.atomAddr cst16_offb0Atom.id).toNat % 16 = 0 := hro_al_raw
  have hro_bnd : (pl.atomAddr cst16_offb0Atom.id).toNat + 16 ≤ 2 ^ 64 := by
    have : cst16_offb0Atom.size = 16 := rfl; omega
  rw [split_uninit_zero e.sretPtr 0x10#64 16 32 0x30,
      split_uninit_off e.sretPtr 0x10#64 0x20#64 16 16 32]
  refine reaches_materialize_3rd (e.sretPtr + 0x20#64) 16
    (by sep_frame; exact Entails.rfl) fun keyTail hkeyTail => ?_
  refine reaches_with_pers_3rd
    (Entails.trans e.hro_b0 (roDataAtomLoaded_noRelocs (atom := cst16_offb0Atom) (pl := pl))) ?_
  have hcur_rw : cur = { cur with sp := e.spF, x19 := e.sretPtr,
                                   x26 := if dropPre then 1#64 else 0#64 } := by
    cases cur; dsimp only at hsp hx19 hx26; subst hsp hx19 hx26; rfl
  conv in regsOwn _ => rw [hcur_rw]
  unfold ptsToU64 vecNoneNicheWord
  dsimp only [RecvEnv.spF] at hal ⊢
  try simp only [sepConj_assoc]
  sym_steps to 0x364
  refine reaches_drop_any
    (ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded cst16_offb0Atom.bytes)
    (by sep_frame; exact Entails.rfl) ?_
  try rw [cst16_offb0_w128_eq]
  have hb0_eq : cst16_offb0Atom.bytes = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by decide
  try rw [hb0_eq]
  have hz1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  try rw [hz1]
  have hpack := pack_recvResult_ok_empty m.Block e.sretPtr keyTail e.hsret_bnd hkeyTail
  rw [← hrecv_eq] at hpack
  sep_rw [hpack]
  sep_rw [bring_to_front (ptsTo ((e.rb.sp - 0x1380#64) + 0x160#64) .full (leBytes64 (-1#64)))]
  refine reaches_forget_front ?_
  have m160 := (split_uninit_off (e.rb.sp - 0x1380#64) 0x160#64 0x168#64 8 40 0x30).symm
  sep_rw [Entails.of_eq m160]
  sym_bind_regs rbCur
  have hs_cur : SimdD8To15Eq e.rb rbCur :=
    ⟨hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
     hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  exact Reaches.mono_pre (by dsimp only [RecvEnv.spF]; sep_perm)
    (h364 rbCur dropPre preVn preInner stChain pa sa rfl hs_cur rfl hpa hsa)

end LibsignalBinary.Proofs.Spqr.TopApiNegotiateLessHelpers
