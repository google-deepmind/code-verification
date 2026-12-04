/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 Helpers & `Ct1Sent` PB Relocation (`StatesFromPbArm9a`)

Pointer-independent byte relocation for `UnchunkedCt1SentPBOwn` (`0x80` B, shared by Arms `7` and
`9`) plus Arm `9` (`Ct1Acknowledged`) error-cleanup routines (`0x1438..0x1488`, `0x1ab0..0x1b4c`,
and `0x2050..0x20b8`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error ProtoAuthenticator V1State States
  spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  leBytes64_length ptsTo_leBytes64_pair forget_vec_hdr24 add_ofNat_bound
  ofNat64_eq_iff_of_lt ofNat64_eq_zero_iff_of_lt
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  open_dropVecSlot_in forget_u64 cbz_zero_of_lt cbz_ne_zero jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_after_call spqrErrWitness_stateDecode
  mul24_shift_eq byteVecSlice_cons_to_dropSlot
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (exec_err_20b8)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem pure_sep_eq (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) :=
  Entails.antisymm
    (pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h)
    (sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl)

/-! ## 1. Pointer-Independent `UnchunkedCt1SentPBOwn` (`0x80` B) Byte Relocation -/

@[expose] def ByteVecHeap (block : BitVec 64 → Nat → SepProp)
    (bs hdr24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdr24 = leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap)

private theorem unpack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ hdr16 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ hdr16.length = 16⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 8#64) .full hdr16 ∗
        ByteVecHeap block bs (leBytes64 (BitVec.ofNat 64 cap) ++ hdr16) := by
  unfold SpqrByteVecOwn ByteVecHeap
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hle, hc63, hne, hbnd⟩
  set hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
  have h16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo (ptr + 8#64) .full hdr16 := by
    dsimp only [hdr16]
    rw [ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ hdr16)
  refine pure_sepConj_intro_left ⟨hc63, by simp [hdr16]⟩ ?_
  rw [← sepConj_assoc (ptsToU64 (ptr + 8#64) .full bufPtr), h16]
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨rfl, hle, hc63, hne, hbnd⟩ Entails.rfl

private theorem unpack_byteVecOwn24 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ hdr24 : List (BitVec 8),
        ⌜hdr24.length = 24⌝ ∗ ptsTo ptr .full hdr24 ∗ ByteVecHeap block bs hdr24 := by
  sep_rw [unpack_byteVecOwn block ptr bs]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro hdr16
  apply pure_sepConj_elim_left; intro ⟨_, h16⟩
  set hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ hdr16
  have hm : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full hdr16) =
      ptsTo ptr .full hdr24 := by
    dsimp only [hdr24]; rw [ptsTo_append (by simp [h16]), leBytes64_length]; rfl
  refine Entails.trans ?_ (sepExists_intro _ hdr24)
  refine pure_sepConj_intro_left (by simp [hdr24, h16]) ?_
  rw [← sepConj_assoc, hm]
  exact Entails.rfl

private theorem repack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (bs hdr24 : List (BitVec 8)) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdr24 ∗ ByteVecHeap block bs hdr24) ⊢
      SpqrByteVecOwn block dst .full bs := by
  unfold ByteVecHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply sepExists_elim; intro ⟨hhdr, hle, hc63, hne, hbnd⟩
  subst hhdr; unfold SpqrByteVecOwn
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
    show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hdst, hle, hc63, hne, hbnd⟩ (by sep_perm)

@[expose] def OptProtoAuthHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail40 : List (BitVec 8),
      ⌜tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40⌝
  | some a =>
    ∃ₛ rk24 mk24 : List (BitVec 8),
      ⌜rk24.length = 24 ∧ mk24.length = 24 ∧ bs48 = rk24 ++ mk24⌝ ∗
      ByteVecHeap block a.rootKey rk24 ∗
      ByteVecHeap block a.macKey mk24

private theorem unpack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48⌝ ∗ ptsTo ptr .full bs48 ∗ OptProtoAuthHeap block opt bs48 := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply sepExists_elim; intro tail40
    apply pure_sepConj_elim_left; intro ⟨_, ht40⟩
    set bs48 := leBytes64 vecNoneNicheWord ++ tail40
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail40) =
        ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by simp [ht40]), leBytes64_length]; rfl
    rw [hm]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, ht40]) ?_
    refine Entails.trans (Entails.of_eq (Carbon.sepConj_emp _).symm) (sepConj_mono_right _ ?_)
    exact Entails.trans
      (Carbon.pure_intro (φ := tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40) (P := emp) ⟨ht40, rfl⟩)
      (sepExists_intro (fun t => ⌜t.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ t⌝) tail40)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans
      (sepConj_mono_left _ (unpack_byteVecOwn24 block ptr a.rootKey) |>.trans
        (sepConj_mono_right _ (unpack_byteVecOwn24 block (ptr + 24#64) a.macKey))) ?_
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro mk24; apply sepExists_elim; intro hmk24
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro hrk24
    set bs48 := rk24 ++ mk24
    have hm : (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) =
        ptsTo ptr .full bs48 := by
      dsimp only [bs48]; rw [ptsTo_append (by omega), hrk24]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left (by simp [bs48, hrk24, hmk24]) ?_
    refine Entails.trans (show _ ⊢ (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) ∗
      (ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    rw [hm]
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ rk24)
    refine Entails.trans ?_ (sepExists_intro _ mk24)
    exact pure_sepConj_intro_left ⟨hrk24, hmk24, rfl⟩ Entails.rfl

private theorem repack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8))
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo dst .full bs48 ∗ OptProtoAuthHeap block opt bs48) ⊢
      OptProtoAuthenticatorOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro tail40
    rw [Carbon.sepConj_comm]; apply pure_sepConj_elim_left; intro ⟨ht40, hbs⟩
    subst hbs; rw [ptsTo_append (by simp [ht40]), leBytes64_length]
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    exact pure_sepConj_intro_left ⟨hdst, ht40⟩ Entails.rfl
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
    apply sepExists_elim; intro rk24; apply sepExists_elim; intro mk24
    apply sepExists_elim; intro ⟨hrk24, hmk24, hbs⟩
    subst hbs
    rw [ptsTo_append (by omega), hrk24]
    refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans (show _ ⊢ (ptsTo dst .full rk24 ∗ ByteVecHeap block a.rootKey rk24) ∗
      (ptsTo (dst + 24#64) .full mk24 ∗ ByteVecHeap block a.macKey mk24) by sep_perm) ?_
    exact sepConj_mono_left _ (repack_byteVecOwn block dst a.rootKey rk24 (by omega)) |>.trans
      (sepConj_mono_right _ (repack_byteVecOwn block (dst + 24#64) a.macKey mk24
        (add_ofNat_bound hdst (by decide))))

@[expose] def Ct1SentPBHeap (block : BitVec 64 → Nat → SepProp)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8)) : SepProp :=
  ∃ₛ hdr16 es24 ct1_24 auth48 : List (BitVec 8),
    ⌜capHdr < 2 ^ 63 ∧ hdr16.length = 16 ∧ es24.length = 24 ∧
      ct1_24.length = 24 ∧ auth48.length = 48 ∧
      mid120 = hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))⌝ ∗
    ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
    ByteVecHeap block u.es es24 ∗
    ByteVecHeap block u.ct1 ct1_24 ∗
    OptProtoAuthHeap block u.auth auth48

theorem unpack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block src .full u ⊢
      ∃ₛ capHdr : Nat, ∃ₛ mid120 : List (BitVec 8),
        ⌜src.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdr < 2 ^ 63 ∧ mid120.length = 120⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (src + 8#64) .full mid120 ∗
        Ct1SentPBHeap block u capHdr mid120 := by
  unfold UnchunkedCt1SentPBOwn Ct1SentPBHeap
  apply pure_sepConj_elim_left; intro hsrc
  sep_rw [unpack_byteVecOwn block src u.hdr]
  sep_rw [unpack_byteVecOwn24 block (src + 0x18#64) u.es]
  sep_rw [unpack_byteVecOwn24 block (src + 0x30#64) u.ct1]
  sep_rw [unpack_optProtoAuth block (src + 0x48#64) u.auth]
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro capHdr; apply sepExists_elim; intro hdr16
  apply sepExists_elim; intro ⟨hc63, hhdr16⟩
  apply sepExists_elim; intro es24; apply sepExists_elim; intro hes24
  apply sepExists_elim; intro ct1_24; apply sepExists_elim; intro hct1_24
  apply sepExists_elim; intro auth48; apply sepExists_elim; intro hauth48
  set mid120 := hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))
  have hmid : ptsTo (src + 8#64) .full mid120 =
      (ptsTo (src + 8#64) .full hdr16 ∗
        ptsTo (src + 0x18#64) .full es24 ∗
        ptsTo (src + 0x30#64) .full ct1_24 ∗
        ptsTo (src + 0x48#64) .full auth48 ∗
        ptsToU64 (src + 0x78#64) .full u.epoch) := by
    dsimp only [mid120]
    rw [ptsTo_append (by simp [hhdr16, hes24, hct1_24, hauth48]), hhdr16,
      ptsTo_append (by simp [hes24, hct1_24, hauth48]), hes24,
      ptsTo_append (by simp [hct1_24, hauth48]), hct1_24,
      ptsTo_append (by simp [hauth48]), hauth48]
    simp only [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ capHdr)
  refine Entails.trans ?_ (sepExists_intro _ mid120)
  refine pure_sepConj_intro_left ⟨hsrc, hc63, by simp [mid120, hhdr16, hes24, hct1_24, hauth48]⟩ ?_
  rw [hmid]
  refine Entails.trans (show _ ⊢ ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
    (ptsTo (src + 8#64) .full hdr16 ∗ ptsTo (src + 0x18#64) .full es24 ∗
      ptsTo (src + 0x30#64) .full ct1_24 ∗ ptsTo (src + 0x48#64) .full auth48 ∗
      ptsToU64 (src + 0x78#64) .full u.epoch) ∗
    (ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
      ByteVecHeap block u.es es24 ∗ ByteVecHeap block u.ct1 ct1_24 ∗
      OptProtoAuthHeap block u.auth auth48) by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ hdr16)
  refine Entails.trans ?_ (sepExists_intro _ es24)
  refine Entails.trans ?_ (sepExists_intro _ ct1_24)
  refine Entails.trans ?_ (sepExists_intro _ auth48)
  exact pure_sepConj_intro_left ⟨hc63, hhdr16, hes24, hct1_24, hauth48, rfl⟩ Entails.rfl

theorem repack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (hdst : dst.toNat + 0x80 ≤ 2 ^ 64) :
    (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗
      ptsTo (dst + 8#64) .full mid120 ∗
      Ct1SentPBHeap block u capHdr mid120) ⊢
      UnchunkedCt1SentPBOwn block dst .full u := by
  unfold Ct1SentPBHeap UnchunkedCt1SentPBOwn
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro hdr16; apply sepExists_elim; intro es24
  apply sepExists_elim; intro ct1_24; apply sepExists_elim; intro auth48
  apply sepExists_elim; intro ⟨_, hhdr16, hes24, hct1_24, hauth48, hmid⟩
  subst hmid
  have hm0 : (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) := by
    rw [ptsTo_append (by simp [hhdr16]), leBytes64_length]; rfl
  rw [ptsTo_append (by simp [hhdr16, hes24, hct1_24, hauth48]), hhdr16,
    ptsTo_append (by simp [hes24, hct1_24, hauth48]), hes24,
    ptsTo_append (by simp [hct1_24, hauth48]), hct1_24,
    ptsTo_append (by simp [hauth48]), hauth48]
  simp only [BitVec.add_assoc]
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (show _ ⊢
    ((ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) ∗
      ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16)) ∗
    (ptsTo (dst + 24#64) .full es24 ∗ ByteVecHeap block u.es es24) ∗
    (ptsTo (dst + 48#64) .full ct1_24 ∗ ByteVecHeap block u.ct1 ct1_24) ∗
    (ptsTo (dst + 72#64) .full auth48 ∗ OptProtoAuthHeap block u.auth auth48) ∗
    ptsToU64 (dst + 120#64) .full u.epoch by sep_perm) ?_
  rw [hm0]
  refine sepConj_mono_left _ (repack_byteVecOwn block dst u.hdr _ (by omega)) |>.trans
    (sepConj_mono_right _ ?_)
  refine sepConj_mono_left _ (repack_byteVecOwn block (dst + 0x18#64) u.es es24
    (add_ofNat_bound hdst (by decide))) |>.trans (sepConj_mono_right _ ?_)
  refine sepConj_mono_left _ (repack_byteVecOwn block (dst + 0x30#64) u.ct1 ct1_24
    (add_ofNat_bound hdst (by decide))) |>.trans (sepConj_mono_right _ ?_)
  exact sepConj_mono_left _ (repack_optProtoAuth block (dst + 0x48#64) u.auth auth48
    (add_ofNat_bound hdst (by decide)))

/-! ## 2. Arm 9 Nested-`Vec` Error Drop (`0x1440..0x1488 -> 0x20b8`) -/

private theorem exec_drop_nested_body_1458 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1468 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (_hcur_al : curPtr.toNat % 8 = 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx23 : rb.x23 = curPtr + 8#64) (hx22 : rb.x22 = BitVec.ofNat 64 (v :: vs).length)
    (h144c : ∀ rb1 : MachineRegs,
      CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x22 = BitVec.ofNat 64 (v :: vs).length → rb1.x23 = curPtr + 8#64 →
      rb1.x24 = rb.x24 → rb1.x26 = rb.x26 → rb1.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x144c#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr 24 ∗ SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full vs ∗
          m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1458#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr v vs)
    (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl)
    fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x22 := BitVec.ofNat 64 (v :: vs).length,
        x23 := curPtr + 8#64 } := by
    cases rb; subst hsp hx22 hx23; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x145c
  sym_branch hbr_ic
  · have hic0 : ic = 0 := cbz_zero_of_lt hic63 hbr_ic
    subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h144c _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_step hcsF _
  · have hic_ne : ic ≠ 0 := cbz_ne_zero hbr_ic
    simp only [hic_ne, ↓reduceIte]
    sym_steps to 0x1468
    sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x144c
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (h144c _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    exact csStatesFrame_after_call hcsF hcs_d

private theorem exec_drop_nested_loop_1458 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (subSN pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x1468 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsub : deps.deallocSN ≤ subSN)
    (v : List (BitVec 8)) (vs : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp)
    (hcur_al : curPtr.toNat % 8 = 0)
    (hcur_bnd : curPtr.toNat + (v :: vs).length * 24 ≤ 2 ^ 64)
    (hlen24 : (v :: vs).length * 24 < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx23 : rb.x23 = curPtr + 8#64) (hx22 : rb.x22 = BitVec.ofNat 64 (v :: vs).length)
    (hk : ∀ rbEnd : MachineRegs,
      CsStatesFrame rb0 rbEnd → rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x20 = rb.x20 → rbEnd.x21 = rb.x21 →
      rbEnd.x24 = rb.x24 → rbEnd.x26 = rb.x26 → rbEnd.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1470#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit curPtr ((v :: vs).length * 24) ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1458#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (v :: vs) ∗ m.Heap pa sa ∗ R_loop) post := by
  induction vs generalizing v curPtr rb R_loop with
  | nil =>
    refine exec_drop_nested_body_1458 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v [] curPtr rb R_loop hcur_al hcsF hsp hx23 hx22 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx26_1 hx27_1
    have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x22 := 1#64, x23 := curPtr + 8#64 } := by
      change rb1.x22 = 1#64 at hx22_1; cases rb1; subst hsp1 hx22_1 hx23_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x1454
    sym_branch _hbr_eq
    dsimp only [SpqrByteVecSliceOwn]
    refine jump_join (hk _ ?_ rfl hx19_1 hx20_1 hx21_1 hx24_1 hx26_1 hx27_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
    exact csStatesFrame_step hcs1 _
  | cons v2 vs2 ih =>
    have hlen_c : (v :: v2 :: vs2).length = (v2 :: vs2).length + 1 := rfl
    have hc2 : (v2 :: vs2).length = vs2.length + 1 := rfl
    refine exec_drop_nested_body_1458 deps rb0 subSN pa sa hcode hven hsp0_16 hsub
      v (v2 :: vs2) curPtr rb R_loop hcur_al hcsF hsp hx23 hx22 ?_
    intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx26_1 hx27_1
    have hrb1 : rb1 =
        { rb1 with
          sp := rb0.sp - 0x980#64, x22 := BitVec.ofNat 64 ((v2 :: vs2).length + 1),
          x23 := curPtr + 8#64 } := by
      cases rb1; rw [hlen_c] at hx22_1; subst hsp1 hx22_1 hx23_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((v2 :: vs2).length + 1) - 1#64 = BitVec.ofNat 64 (v2 :: vs2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x1454
    rw [hlen_c] at hlen24 hcur_bnd
    sym_branch hbr_eq
    · exfalso
      rw [hc2] at hlen24
      have heq1 : vs2.length + 1 + 1 = 1 :=
        (ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq)
      omega
    · have hnext_al : (curPtr + 24#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add_of_lt (by rw [hc2] at hcur_bnd; change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change (curPtr.toNat + 24) % 8 = 0; omega
      have hnext_bnd : (curPtr + 24#64).toNat + (v2 :: vs2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢
        rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (vs2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx23_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by bv_omega
      refine jump_join
        (ih v2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop)
          hnext_al hnext_bnd (by omega) ?_ rfl hx23_next hsub1
          fun rbEnd hcsE hspE hx19E hx20E hx21E hx24E hx26E hx27E => ?_)
        (by sep_perm)
      · exact csStatesFrame_step hcs1 _
      · have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((v2 :: vs2).length * 24)) =
            ptsToUninit curPtr ((v :: v2 :: vs2).length * 24) := by
          rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]
          congr 1; rw [hc2, hlen_c]; omega
        refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx20E.trans hx20_1) (hx21E.trans hx21_1)
            (hx24E.trans hx24_1) (hx26E.trans hx26_1) (hx27E.trans hx27_1))
          (by sep_perm)

/-- `0x1440..0x1488 -> 0x20b8`: drops `receivingEk.pts` (`x21 = cap`, `x20 = buf`, `x22 = len`)
and exits via `exec_err_20b8`. -/
theorem arm9_drop_dec_pts_1440 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPtr : BitVec 64)
    (cap : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hle : vecs.length ≤ cap) (hcap24 : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 cap) (hx22 : rb.x22 = BitVec.ofNat 64 vecs.length)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1440#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
        (if cap = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
           m.Block bufPtr (cap * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hven68 := hpl.ven_states_from_pb 0x1468 (by decide)
  have _hven84 := hpl.ven_states_from_pb 0x1484 (by decide)
  suffices h1470 : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x20 = bufPtr → rbM.x21 = BitVec.ofNat 64 cap →
      rbM.x24 = rb.x24 → rbM.x26 = rb.x26 → rbM.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1470#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
          x21 := BitVec.ofNat 64 cap, x22 := BitVec.ofNat 64 vecs.length } := by
      cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x1440
    sym_branch hbr_len
    · have hv0 : vecs.length = 0 := cbz_zero_of_lt (by omega) hbr_len
      have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero hv0
      subst hvnil; simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      by_cases hc0 : cap = 0
      · subst hc0
        refine jump_join (h1470 _ ?_ rfl rfl rfl rfl rfl rfl rfl) (by simp only [↓reduceIte]; sep_perm)
        exact csStatesFrame_step hcsF _
      · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
        refine jump_join (h1470 _ ?_ rfl rfl rfl rfl rfl rfl rfl)
          (by simp only [hc0, ↓reduceIte]; sep_perm)
        exact csStatesFrame_step hcsF _
    · have hv_ne : vecs.length ≠ 0 := cbz_ne_zero hbr_len
      have hc_ne : cap ≠ 0 := by omega
      cases vecs with
      | nil => exact absurd rfl hv_ne
      | cons v vs =>
        simp only [hc_ne, ↓reduceIte]
        sym_steps to 0x1458
        refine jump_join
          (exec_drop_nested_loop_1458 deps rb0 subSN pa sa hcode hven68 hsp0_16 hsub
            v vs bufPtr _
            (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
              StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
              SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24))
                ((cap - (v :: vs).length) * 24) ∗
              m.Block bufPtr (cap * 24) ∗ ptsToUninit pbPtr 0xe0)
            hbuf_al (by omega) (by omega) ?_ rfl rfl rfl
            fun rbE hcsE hspE hx19E hx20E hx21E hx24E hx26E hx27E => ?_)
          (by sep_perm)
        · exact csStatesFrame_step hcsF _
        · have hm : (ptsToUninit bufPtr ((v :: vs).length * 24) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((v :: vs).length * 24))
                ((cap - (v :: vs).length) * 24)) =
              ptsToUninit bufPtr (cap * 24) := by
            rw [← ptsToUninit_add (by omega)]
            congr 1; omega
          refine reaches_rw_in (Entails.of_eq hm) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join
            (h1470 rbE hcsE hspE hx19E hx20E hx21E hx24E hx26E hx27E)
            (by simp only [hc_ne, ↓reduceIte]; sep_perm)
  intro rbM hcsM hspM hx19M hx20M hx21M hx24M hx26M hx27M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
        x21 := BitVec.ofNat 64 cap, x24 := rb.x24, x26 := rb.x26, x27 := rb.x27 } := by
    cases rbM; subst hspM hx19M hx20M hx21M hx24M hx26M hx27M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x1470
  sym_branch hbr_cap
  · have hc0 : cap = 0 :=
      (ofNat64_eq_zero_iff_of_lt (by omega)).mp (beq_iff_eq.mp hbr_cap)
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    refine jump_join
      (exec_err_20b8 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsM _
  · have hc_ne : cap ≠ 0 := cbz_ne_zero hbr_cap
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x1484
    rw [mul24_shift_eq hcap24]
    sym_call (dealloc_no_refund_ok deps bufPtr (cap * 24) pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x20b8
    refine jump_join
      (exec_err_20b8 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_after_call hcsM hcs_d


end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a
