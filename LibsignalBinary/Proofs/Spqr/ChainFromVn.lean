/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainFromPbAfter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainCodec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Spqr.ChainNewPure

/-!
# SPQR v1.6.0 `chain_from_version_negotiation` (`LibsignalBinary.Proofs.Spqr.ChainFromVn`)

Proves `0-sorry` `AbiCallOk` contracts for:
1. **EXPORT** `spqrChainFromVnSym` (`chain_from_version_negotiation(vn @ x0, sret @ x8)` ->
   `ChainResultOwn` of `chainFromVersionNegotiation (spqrHkdfWith F) vn`),
2. `chainFromAtom` (`spqr::chain_from(sret @ x0, optChainPb @ x1, optVn @ x2)` ->
   `ChainResultOwn` of `chainFrom (spqrHkdfWith F) optPb optVn`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainFromVn

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepConj_mono sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_frame_l
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_nil
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec
  rustReallocSym rdlReallocGrowSpec rustDeallocSym
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveSpec)
open CryptoGames.HMAC (ShaState)
open CryptoVerification.LibsignalSpqrV1 (
  Direction Error ChainParamsPB ChainPB VersionNegotiationPB
  Chain chainFromVersionNegotiation chainFrom spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrChainFromVnSym spqrChainFromPbSym vecNoneNicheWord
  SpqrByteVecOwn VecDequeChainEpochOwn OptChainParamsPBOwn
  ChainOwn OptChainPBOwn VersionNegotiationPBOwn
  spqrErrorTag SpqrErrorBytesMatch SpqrErrorOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainFromVnAtom chainFromAtom hkdfToSliceAtom cst32Off0Atom
  SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_ptsTo relocatable_ptsToU32
  relocatable_ptsToU64 relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit reaches_join_ptsTo reaches_split_ptsTo
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  leBytes128_w128_slice leBytes64_w64_slice
)
open LibsignalBinary.Proofs.Spqr.ChainFromPbPure (fromI32_of_lt_two)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (
  chainNewPhysCost chainNewSlotsCost chain_new_atom_ok
)

/-! ## 1. Error Envelope, `VersionNegotiationPB`, & `ChainOwn` Relocation Helpers -/

theorem ofNat64_add_one_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + BitVec.zeroExtend 64 1#12 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq
  have h2 := congrArg BitVec.toNat (eq_of_beq heq)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (BitVec.zeroExtend 64 1#12).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at h2
  omega

theorem fromI32_none_of_ge_two {d : BitVec 32} (h : decide (2#32 ≤ d) = true) :
    Direction.fromI32? d = none := by
  have hge : 2 ≤ d.toNat := by
    have hd := of_decide_eq_true h
    rwa [BitVec.le_def, show (2#32 : BitVec 32).toNat = 2 from rfl] at hd
  unfold Direction.fromI32?
  have h0 : d ≠ 0#32 := fun heq => by subst heq; simp at hge
  have h1 : d ≠ 1#32 := fun heq => by subst heq; simp at hge
  simp [h0, h1]

theorem fromPb_err_eq_stateDecode {pb : ChainPB} {err : Error}
    (h : Chain.fromPb pb = .error err) : err = .stateDecode := by
  unfold Chain.fromPb at h
  cases hd_dir : Direction.fromI32? pb.direction with
  | none => simp [hd_dir, Bind.bind, Except.bind] at h; exact h.symm
  | some d =>
    cases hlinks : Chain.linksFromPb pb.links with
    | error el =>
      simp [hd_dir, hlinks, Bind.bind, Except.bind] at h
      subst h
      exact ChainFromPbAfterBase.linksFromPb_err_eq_stateDecode hlinks
    | ok ls =>
      cases hp : pb.params with
      | none => simp [hd_dir, hlinks, hp, Bind.bind, Except.bind] at h; exact h.symm
      | some _ => simp [hd_dir, hlinks, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- Packs `[sretPtr] = -1`, `[sretPtr + 8] = tag`, and `79` uninit bytes at `sretPtr + 9` into
`ChainResultOwn block sretPtr .full (.error err)` for unit error variants (`.stateDecode` /
`.chainNotAvailable`). -/
theorem reaches_pack_simple_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (err : Error)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (herr_unit : err = .stateDecode ∨ err = .chainNotAvailable)
    (hp : P ⊢
      (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (sretPtr + 8#64) .full [spqrErrorTag err] ∗
        ptsToUninit (sretPtr + 9#64) 79) ∗ R)
    (hk : Reaches onExit pc (ChainResultOwn block sretPtr .full (.error err) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [show (79 : Nat) = 23 + 56 from rfl]
  refine reaches_split_uninit (sretPtr + 9#64) 23 56 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show sretPtr + 9#64 + BitVec.ofNat 64 23 = sretPtr + 0x20#64 from addr_add_nat_add sretPtr 9 23]
  refine reaches_materialize_uninit (sretPtr + 9#64) 23
    (by sep_frame; exact Entails.rfl) fun errTail herrT => ?_
  refine reaches_materialize_uninit (sretPtr + 0x20#64) 56
    (by sep_frame; exact Entails.rfl) fun resTail hresT => ?_
  refine reaches_join_ptsTo (sretPtr + 8#64) [spqrErrorTag err] errTail (by simp [herrT])
    (by
      rw [show sretPtr + 8#64 + BitVec.ofNat 64 ([spqrErrorTag err]).length = sretPtr + 9#64 from
        addr_add_nat_add sretPtr 8 1]
      sep_frame; exact Entails.rfl) ?_
  have herr_bnd : (sretPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have hmatch : SpqrErrorBytesMatch ([spqrErrorTag err] ++ errTail) err := by
    rcases herr_unit with rfl | rfl <;> exact ⟨by simp [herrT], rfl, trivial⟩
  have herr_own : ptsTo (sretPtr + 8#64) .full ([spqrErrorTag err] ++ errTail) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full err := by
    unfold SpqrErrorOwn
    apply Entails.trans _ (sepExists_intro _ ([spqrErrorTag err] ++ errTail))
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨herr_bnd, hmatch⟩ Entails.rfl)
    rcases herr_unit with rfl | rfl <;> (dsimp only; sep_cancel)
  have hpack :
      (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (sretPtr + 8#64) .full ([spqrErrorTag err] ++ errTail) ∗
        ptsTo (sretPtr + 0x20#64) .full resTail) ⊢
      ChainResultOwn block sretPtr .full (.error err) := by
    unfold ChainResultOwn
    apply Entails.trans _ (sepExists_intro _ resTail)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hsret_bnd, hresT⟩ Entails.rfl)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ herr_own)); sep_cancel
  exact Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_left R hpack)) hk

/-- Splits `VersionNegotiationPBOwn` when `vn.chainParams = some p` into the concrete header fields
read by `chain_from_version_negotiation` / `chain_from`, `ptsTo bufPtr dq vn.authKey`, and a
recombinable frame `Hvn`. -/
theorem vnOwn_split_some (block : BitVec 64 → Nat → SepProp)
    (vnPtr : BitVec 64) (dq : Dfrac) (vn : VersionNegotiationPB) (p : ChainParamsPB)
    (hp : vn.chainParams = some p) :
    VersionNegotiationPBOwn block vnPtr dq vn ⊢
      ∃ₛ (bufPtr : BitVec 64) (Hvn : SepProp),
        ⌜vnPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ bufPtr.toNat + vn.authKey.length ≤ 2 ^ 64 ∧
          ((ptsToU64 (vnPtr + 8#64) dq bufPtr ∗
              ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
              ptsToU32 (vnPtr + 0x18#64) dq 1#32 ∗
              ptsToU32 (vnPtr + 0x1c#64) dq p.maxJump ∗
              ptsToU32 (vnPtr + 0x20#64) dq p.maxOooKeys ∗
              ptsToU32 (vnPtr + 0x24#64) dq vn.direction ∗
              ptsTo bufPtr dq vn.authKey ∗ Hvn) ⊢
            VersionNegotiationPBOwn block vnPtr dq vn)⌝ ∗
        ptsToU64 (vnPtr + 8#64) dq bufPtr ∗
        ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
        ptsToU32 (vnPtr + 0x18#64) dq 1#32 ∗
        ptsToU32 (vnPtr + 0x1c#64) dq p.maxJump ∗
        ptsToU32 (vnPtr + 0x20#64) dq p.maxOooKeys ∗
        ptsToU32 (vnPtr + 0x24#64) dq vn.direction ∗
        ptsTo bufPtr dq vn.authKey ∗ Hvn := by
  conv_lhs => unfold VersionNegotiationPBOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hvn_bnd, hpad⟩
  unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  let Htail : SepProp :=
    if dq = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
        block bufPtr cap
    else emp
  have h1c : vnPtr + 0x18#64 + 4#64 = vnPtr + 0x1c#64 := addr_add_nat_add vnPtr 24 4
  have h20 : vnPtr + 0x18#64 + 8#64 = vnPtr + 0x20#64 := addr_add_nat_add vnPtr 24 8
  rw [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hvec_bnd, hlen_le, hcap_lt, hbuf_ne, hbuf_bnd⟩
  unfold OptChainParamsPBOwn; rw [hp, h1c, h20]; dsimp only
  have hopt_bnd : (vnPtr + 0x18#64).toNat + 12 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 12) (by omega)
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl))) ?_
  have hkey_bnd : bufPtr.toNat + vn.authKey.length ≤ 2 ^ 64 := by omega
  have hbuf_eq :
      (if cap = 0 then emp else ptsTo bufPtr dq vn.authKey ∗ Htail) =
      (ptsTo bufPtr dq vn.authKey ∗ if cap = 0 then emp else Htail) := by
    by_cases hc0 : cap = 0
    · subst hc0
      rw [List.eq_nil_of_length_eq_zero (l := vn.authKey) (by omega), ptsTo_nil]
      simp only [eq_self, ite_true, Carbon.sepConj_emp]
    · simp only [hc0, ite_false]
  let Hvn : SepProp :=
    ptsToU64 vnPtr dq (BitVec.ofNat 64 cap) ∗
    (if cap = 0 then emp else Htail) ∗
    ptsToU32 (vnPtr + 0x28#64) dq vn.minVersion ∗
    ptsTo (vnPtr + 0x2c#64) dq pad
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  apply Entails.trans _ (sepExists_intro _ Hvn)
  have hrec :
      (ptsToU64 (vnPtr + 8#64) dq bufPtr ∗
        ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
        ptsToU32 (vnPtr + 0x18#64) dq 1#32 ∗
        ptsToU32 (vnPtr + 0x1c#64) dq p.maxJump ∗
        ptsToU32 (vnPtr + 0x20#64) dq p.maxOooKeys ∗
        ptsToU32 (vnPtr + 0x24#64) dq vn.direction ∗
        ptsTo bufPtr dq vn.authKey ∗ Hvn) ⊢
      VersionNegotiationPBOwn block vnPtr dq vn := by
    unfold VersionNegotiationPBOwn OptChainParamsPBOwn SpqrByteVecOwn
    rw [hp, h1c, h20]; dsimp only
    apply Entails.trans _ (sepExists_intro _ pad)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hvn_bnd, hpad⟩ Entails.rfl)
    have hv_pack :
        (ptsToU64 vnPtr dq (BitVec.ofNat 64 cap) ∗
          ptsToU64 (vnPtr + 8#64) dq bufPtr ∗
          ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
          ptsTo bufPtr dq vn.authKey ∗ (if cap = 0 then emp else Htail)) ⊢
        ∃ₛ c : Nat, ∃ₛ b : BitVec 64,
          ⌜vnPtr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ c ∧ c < 2 ^ 63 ∧
            b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗
          ptsToU64 vnPtr dq (BitVec.ofNat 64 c) ∗
          ptsToU64 (vnPtr + 8#64) dq b ∗
          ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
          (if c = 0 then emp else ptsTo b dq vn.authKey ∗
            (if dq = .full then
               ptsToUninit (b + BitVec.ofNat 64 vn.authKey.length) (c - vn.authKey.length) ∗
               block b c
             else emp)) := by
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_
        (pure_sepConj_intro_left ⟨hvec_bnd, hlen_le, hcap_lt, hbuf_ne, hbuf_bnd⟩ Entails.rfl)
      change _ ⊢ _ ∗ _ ∗ _ ∗ (if cap = 0 then emp else ptsTo bufPtr dq vn.authKey ∗ Htail)
      rw [hbuf_eq]; sep_perm
    have ho_pack :
        (ptsToU32 (vnPtr + 0x18#64) dq 1#32 ∗ ptsToU32 (vnPtr + 0x1c#64) dq p.maxJump ∗
          ptsToU32 (vnPtr + 0x20#64) dq p.maxOooKeys) ⊢
        ⌜(vnPtr + 0x18#64).toNat + 12 ≤ 2 ^ 64⌝ ∗
          (ptsToU32 (vnPtr + 0x18#64) dq 1#32 ∗ ptsToU32 (vnPtr + 0x1c#64) dq p.maxJump ∗
            ptsToU32 (vnPtr + 0x20#64) dq p.maxOooKeys) :=
      pure_sepConj_intro_left hopt_bnd Entails.rfl
    dsimp only [Hvn]
    refine Entails.trans ?_ (sepConj_mono_left _ hv_pack)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ ho_pack))
    sep_perm
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hvn_bnd, hkey_bnd, hrec⟩ Entails.rfl)
  dsimp only [Hvn]
  change (ptsToU64 vnPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (vnPtr + 8#64) dq bufPtr ∗
      ptsToU64 (vnPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr dq vn.authKey ∗ Htail)) ∗ _ ⊢ _
  rw [hbuf_eq]; sep_perm

/-- Decomposes `ChainOwn block srcPtr .full ch` (`88` B) into `cap < 2 ^ 63` at `+0x00` plus an
`80`-byte tail `bs80` at `+0x08..+0x58` and heap ownership `Hch` that reassembles `ChainOwn` at any
valid `dstPtr`. -/
theorem detach_chainOwn_88 (block : BitVec 64 → Nat → SepProp)
    (srcPtr : BitVec 64) (ch : Chain) (_hsrc : srcPtr.toNat + 0x58 ≤ 2 ^ 64) :
    ChainOwn block srcPtr .full ch ⊢
      ∃ₛ (cap : Nat) (bs80 : List (BitVec 8)) (Hch : SepProp),
        ⌜cap < 2 ^ 63 ∧ bs80.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
              ptsTo (dst + 8#64) .full bs80 ∗ Hch) ⊢
              ChainOwn block dst .full ch)⌝ ∗
        ptsToU64 srcPtr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (srcPtr + 8#64) .full bs80 ∗ Hch := by
  unfold ChainOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨_, hpad⟩
  unfold VecDequeChainEpochOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  let Rvd : SepProp :=
    if cap = 0 then emp
    else if head + ch.links.length ≤ cap then
      Defs.ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
      (if Dfrac.full = .full then
         ptsToUninit bufPtr (head * 112) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
           ((cap - (head + ch.links.length)) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
    else
      let firstLen := cap - head
      let wrapLen := ch.links.length - firstLen
      Defs.ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
        (ch.links.take firstLen) ∗
      Defs.ChainEpochSliceOwn block bufPtr .full (ch.links.drop firstLen) ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
  rw [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨_, hln_le, hcap112, hhd0, hhd_lt, hbuf_ne, hbuf_al, hbuf_bnd⟩
  have hcap63 : cap < 2 ^ 63 := by omega
  have hrel80 :=
    (relocatable_ptsToU64 bufPtr).seq <|
      (relocatable_ptsToU64 (BitVec.ofNat 64 head)).seq <|
        (relocatable_ptsToU64 (BitVec.ofNat 64 ch.links.length)).seq <|
          (relocatable_spqrByteVecOwn block ch.nextRoot).seq <|
            (relocatable_ptsToU64 ch.currentEpoch).seq <|
              (relocatable_ptsToU64 ch.sendEpoch).seq <|
                (relocatable_ptsToU32 ch.params.maxJump).seq <|
                  (relocatable_ptsToU32 ch.params.maxOooKeys).seq <|
                    (relocatable_ptsToU32 ch.dir.toI32).seq
                      (relocatable_ptsTo pad hpad)
  simp only [BitVec.add_assoc] at hrel80
  have hsrc8_bnd : (srcPtr + 8#64).toNat + 80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 80) (by omega)
  have happ80 := hrel80 (srcPtr + 8#64) hsrc8_bnd
  dsimp only at happ80
  simp only [BitVec.add_assoc] at happ80
  refine Entails.trans (by dsimp only [Rvd]; sep_perm)
    (Entails.trans (sepConj_mono_left (ptsToU64 srcPtr .full (BitVec.ofNat 64 cap) ∗ Rvd) happ80) ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs80
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H80
  rw [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hbs80, hrec80⟩
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bs80)
  apply Entails.trans _ (sepExists_intro _ (H80 ∗ Rvd))
  have hrec_all : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full bs80 ∗ (H80 ∗ Rvd)) ⊢
        ChainOwn block dst .full ch := by
    intro dst hdst
    have hd80 := hrec80 (dst + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 80) hdst)
    simp only [BitVec.add_assoc] at hd80
    refine Entails.trans
      (by sep_perm : _ ⊢ (ptsTo (dst + 8#64) .full bs80 ∗ H80) ∗ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ Rvd))
      (Entails.trans (sepConj_mono_left _ hd80) ?_)
    unfold ChainOwn
    apply Entails.trans _ (sepExists_intro _ pad)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hdst, hpad⟩ Entails.rfl)
    have hvd_pack :
        (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 0x10#64) .full (BitVec.ofNat 64 head) ∗
          ptsToU64 (dst + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Rvd) ⊢
        VecDequeChainEpochOwn block dst .full ch.links := by
      unfold VecDequeChainEpochOwn
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ head)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      refine Entails.trans ?_
        (pure_sepConj_intro_left ⟨by omega, hln_le, hcap112, hhd0, hhd_lt,
          hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl)
      dsimp only [Rvd]; sep_perm
    refine Entails.trans ?_ (sepConj_mono_left _ hvd_pack)
    sep_perm
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hcap63, hbs80, hrec_all⟩ Entails.rfl)
  sep_perm

/-! ## 2. **EXPORT** `spqrChainFromVnSym` (`chain_from_version_negotiation`) -/

/-- Physical heap budget required by `chain_from_version_negotiation`. -/
@[expose] def chainFromVnPhysCost (vn : VersionNegotiationPB) : Nat :=
  if (Direction.fromI32? vn.direction).isSome && vn.chainParams.isSome then chainNewPhysCost else 0

/-- Slot heap budget required by `chain_from_version_negotiation`. -/
@[expose] def chainFromVnSlotsCost (vn : VersionNegotiationPB) : Nat :=
  if (Direction.fromI32? vn.direction).isSome && vn.chainParams.isSome then chainNewSlotsCost else 0

/-- AAPCS64 contract for `spqrChainFromVnSym`
(`chain_from_version_negotiation(vn @ x0, sret @ x8)`). -/
@[expose] def chainFromVnSpec (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64) (vn : VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 368 + hkdfStackNeed + allocStackNeed + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vnPtr ∧
      rb.x8 = sretPtr ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      vn.authKey.length < 2 ^ 60 ∧
      chainFromVnPhysCost vn ≤ physAvail ∧
      chainFromVnSlotsCost vn ≤ slotsAvail⌝ ∗
    VersionNegotiationPBOwn block vnPtr dqVn vn ∗
    ptsToUninit sretPtr 0x58 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ChainResultOwn block sretPtr .full
      (chainFromVersionNegotiation (spqrHkdfWith F) vn) ∗
    VersionNegotiationPBOwn block vnPtr dqVn vn ∗
    heap (physAvail - chainFromVnPhysCost vn) (slotsAvail - chainFromVnSlotsCost vn)

theorem chainFromVnSpec_frameX16 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64) (vn : VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) :
    (chainFromVnSpec F heap block dqVn vnPtr sretPtr vn
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainFromVnSpec_frameX30 (F : ShaState → List (BitVec 8) → ShaState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64) (vn : VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat) :
    (chainFromVnSpec F heap block dqVn vnPtr sretPtr vn
      physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

section ChainFromVnProof
attribute [local irreducible] spqrHkdfWith

/-- Verified `AbiCallOk` contract for `spqrChainFromVnSym` (`chain_from_version_negotiation`). -/
theorem chain_from_vn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaState → List (BitVec 8) → ShaState)
    (m : MallocngIface onExit pl)
    (dqVn : Dfrac) (vnPtr sretPtr : BitVec 64) (vn : VersionNegotiationPB)
    (physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
    (hhkdf : ∀ (pa sa : Nat) (dqS dqK dqI : Dfrac) (sPtr kPtr iPtr oPtr : BitVec 64)
        (salt ikm info : List (BitVec 8)) (okmLen : Nat),
      AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
        (hkdfToSliceCallSpec F (m.Heap pa sa) dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hkdfStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block pa sa allocStackNeed))
    (hrealloc : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa reallocStackNeed))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr spqrChainFromVnSym) ctx
      (chainFromVnSpec F m.Heap m.Block dqVn vnPtr sretPtr vn
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed) := by
  rw [hpl.sym_chain_from_vn]
  have hcode : ctx ⊢ CodeAtomLoaded chainFromVnAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_new := hpl.ven_from_vn_new
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainFromVnSpec]
  sym_open_inv as ⟨hx0, hx8, hsret_bnd, hkey_lt60, hphys, hslots⟩
  subst hx0 hx8
  by_cases hdir_ge2 : decide (2#32 ≤ vn.direction) = true
  · have hhi8 : decide (BitVec.truncate 32 1#64 < vn.direction) = true := by
      rw [decide_eq_true_iff] at hdir_ge2 ⊢; bv_omega
    have hdir_none := fromI32_none_of_ge_two hdir_ge2
    have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn = .error .stateDecode := by
      simp [chainFromVersionNegotiation, hdir_none, Bind.bind, Except.bind]
    have hcp : chainFromVnPhysCost vn = 0 := by simp [chainFromVnPhysCost, hdir_none]
    have hcs : chainFromVnSlotsCost vn = 0 := by simp [chainFromVnSlotsCost, hdir_none]
    sym_open_inv [VersionNegotiationPBOwn] as ⟨pad, hvn_bnd, hpad⟩
    sym_steps to 0x34
    refine reaches_pack_simple_err m.Block rb0.x8 .stateDecode hsret_bnd (Or.inl rfl)
      (by sep_frame; exact Entails.rfl) ?_
    rw [hvn_res, hcp, hcs, Nat.sub_zero, Nat.sub_zero]
    sym_pack_post unfold [VersionNegotiationPBOwn] [pad]
  · have hdir_lt2 : decide (2#32 ≤ vn.direction) = false := Bool.eq_false_iff.mpr hdir_ge2
    have hhi8 : decide (BitVec.truncate 32 1#64 < vn.direction) = false := by
      rw [decide_eq_false_iff_not] at hdir_lt2 ⊢; bv_omega
    obtain ⟨dir, hdir_some, hdir_i32⟩ := fromI32_of_lt_two hdir_lt2
    cases hparams : vn.chainParams with
    | none =>
      have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn =
          .error .chainNotAvailable := by
        simp [chainFromVersionNegotiation, hdir_some, hparams, Bind.bind, Except.bind]
      have hcp : chainFromVnPhysCost vn = 0 := by simp [chainFromVnPhysCost, hparams]
      have hcs : chainFromVnSlotsCost vn = 0 := by simp [chainFromVnSlotsCost, hparams]
      sym_open_inv [VersionNegotiationPBOwn] as ⟨pad, hvn_bnd, hpad⟩
      rw [hparams]
      dsimp only [OptChainParamsPBOwn]
      sym_open_inv as ⟨pTail, hp_bnd, hpTail⟩
      sym_steps to 0x24
      refine reaches_pack_simple_err m.Block rb0.x8 .chainNotAvailable hsret_bnd (Or.inr rfl)
        (by sep_frame; exact Entails.rfl) ?_
      rw [hvn_res, hcp, hcs, Nat.sub_zero, Nat.sub_zero]
      conv in VersionNegotiationPBOwn _ _ _ _ =>
        unfold VersionNegotiationPBOwn
        rw [hparams]
        dsimp only [OptChainParamsPBOwn]
      sym_pack_post [pad, pTail]
    | some p =>
      have hvn_res : chainFromVersionNegotiation (spqrHkdfWith F) vn =
          Chain.new (spqrHkdfWith F) vn.authKey dir p := by
        simp [chainFromVersionNegotiation, hdir_some, hparams, Bind.bind, Except.bind]
      have hcp : chainFromVnPhysCost vn = chainNewPhysCost := by
        simp [chainFromVnPhysCost, hdir_some, hparams]
      have hcs : chainFromVnSlotsCost vn = chainNewSlotsCost := by
        simp [chainFromVnSlotsCost, hdir_some, hparams]
      rw [hcp] at hphys
      rw [hcs] at hslots
      have hvn_sp := vnOwn_split_some m.Block rb0.x0 dqVn vn p hparams
      sep_rw [hvn_sp]
      sym_open_inv as ⟨bufPtr, Hvn, hvn_bnd, hkey_bnd, hrec_vn⟩
      sym_steps to 0x44
      rw [hvn_res, hcp, hcs]
      refine Reaches.mono_post (fun pc' =>
        sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_left _ hrec_vn)))))) ?_
      have hnew := chain_new_atom_ok F m dqVn rb0.x8 bufPtr vn.authKey dir p
        physAvail slotsAvail hkdfStackNeed allocStackNeed reallocStackNeed
        hpl hctx hro_cst32 hhkdf hshim halloc hrealloc hmemcpy hmemmove
      sym_call hnew

end ChainFromVnProof


end LibsignalBinary.Proofs.Spqr.ChainFromVn
