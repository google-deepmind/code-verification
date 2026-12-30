/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresStoreSessPollDecomp

/-!
# `SessionRecordRawOwn` Relocation, Poll Helpers, & `store_session::{closure#0}` (`Cli.StoresSessionPreKey2`)

Proves `SessionRecordRawOwn` relocation, shared word-chunk / `AbiCallOk` helpers, and the `0-sorry`
`AbiCallOk` contract for `SessionFiles::store_session::{closure#0}` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right bupd_intro)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag
  SignalProtocolErrorOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  ResultNeg2AnyErrOwn RustVecU8Own RustVecVecU8Own RustVecU8SliceOwn
  ProtoChainData ProtoSessionData
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn VecProtoChainOwn VecProtoMessageKeyOwn
  OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn OptSessionStructureOwn
  SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  decimalBytes_length_pos addressTextBytes CliAddressRef
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirOwn freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS dirUpsert
  PollReadyUnitResultOwn BoxedFuture32Ptr3Own
  addressTextSpec dirPutStringSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  sessionRecordSerializeSpec
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  pers_pair storeSessionPollAtom
  reaches_materialize_uninit leBytes64_word64_exact leBytes128_word128_exact
  ptsToU128_pair64 split_ptsTo_word64 split_ptsTo_word128
  pure_intro_left Relocatable HeadRelocatable
  relocatable_ptsTo relocatable_ptsToU8 relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_vecHdr_gen relocatable_rustVecU8Own cap_ne_neg1
  headRelocatable_speAnyOwn
)

/-! ## 1. `AbiCallOk` Consequence, `.rodata` Slice, & `SessionRecordRawOwn` Relocation Helpers -/

theorem abiCallOk_conseq_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec spec' : AbiSpec}
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, ctx ∗ spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx spec' := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hok rb cap hsp (Nat.le_trans hneed hcap)))
  · refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl Entails.rfl)) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec'.pre rb)) ?_
    have hp := hpre rb; sep_rw [hp]; sep_cancel
  · intro pc'; apply pure_sepConj_elim_left; intro hpc
    apply sepExists_elim; intro rb'; apply pure_sepConj_elim_left; intro hcs
    refine (pure_intro_left hpc).trans
      (Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ rb')))
    have hq := hpost rb rb'; sep_rw [hq]
    exact (pure_intro_left hcs).trans (by sep_perm)

theorem rodata_dir_ptsTo (atom : ObjDataAtom) (pl : LinkPlacement)
    (dirBytes : List (BitVec 8))
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (heq : atom.bytes = dirBytes := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + dirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded dirBytes := by
  have h1 : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + dirBytes.length ≤ 2 ^ 64⌝ := by
    refine Entails.trans (by sep_perm : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ emp) ?_
    refine (sepConj_mono_left _ (roDataAtomLoaded_bounds atom pl)).trans ?_
    apply pure_sepConj_elim_left; rintro ⟨_, hb⟩
    have hok : (pl.atomAddr atom.id).toNat + dirBytes.length ≤ 2 ^ 64 := by
      rw [← heq, hlen]; omega
    exact (pure_intro_left (P := emp) hok).trans (by sep_cancel)
  have h2 : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded dirBytes :=
    heq ▸ roDataAtomLoaded_noRelocs hnorel hlen
  exact pers_pair h1 h2

theorem relocatable_rustVecVecU8Own (block : BitVec 64 → Nat → SepProp) (vs : List (List (BitVec 8))) :
    Relocatable 24 (fun p => RustVecVecU8Own block p .full vs) :=
  Relocatable.sepExists fun _ => Relocatable.sepExists fun _ => relocatable_vecHdr_gen _ _ _ _ _

theorem relocatable_vecProtoMessageKeyOwn (block : BitVec 64 → Nat → SepProp) (mks : List _) :
    Relocatable 24 (fun p => VecProtoMessageKeyOwn block p .full mks) :=
  Relocatable.sepExists fun _ => Relocatable.sepExists fun _ => relocatable_vecHdr_gen _ _ _ _ _

theorem relocatable_vecProtoChainOwn (block : BitVec 64 → Nat → SepProp) (chs : List ProtoChainData) :
    Relocatable 24 (fun p => VecProtoChainOwn block p .full chs) :=
  Relocatable.sepExists fun _ => Relocatable.sepExists fun _ => relocatable_vecHdr_gen _ _ _ _ _

private theorem relocatable_niche_tail (sz : Nat) (w0 : BitVec 64) (tail : List (BitVec 8))
    (hsz : 8 + (sz - 8) = sz := by omega) :
    Relocatable sz (fun p =>
      ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = sz - 8⌝ ∗
      ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) := by
  refine hsz ▸ Relocatable.congr (fun p _ => ?_)
    (Relocatable.bound_pure_left (tail.length = sz - 8) fun hlen =>
      (relocatable_ptsToU64 w0).seq (relocatable_ptsTo tail hlen))
  rw [show 8 + (sz - 8) - 8 = sz - 8 by omega]; exact ⟨Entails.rfl, Entails.rfl⟩

private theorem relocatable_vec_u32_pad4 (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (v : BitVec 32) :
    Relocatable 32 (fun p =>
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block p .full bs ∗ ptsToU32 (p + 24#64) .full v ∗ ptsTo (p + 28#64) .full pad) := by
  refine Relocatable.sepExists fun pad => Relocatable.congr (fun p _ => ?_)
    (Relocatable.bound_pure_left (pad.length = 4) fun hlen =>
      (relocatable_rustVecU8Own block bs).seq ((relocatable_ptsToU32 v).seq (relocatable_ptsTo pad hlen)))
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 4 = 4#64 from rfl,
    show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩

theorem relocatable_optProtoChainKeyOwn (block : BitVec 64 → Nat → SepProp) (opt : Option _) :
    Relocatable 32 (fun p => OptProtoChainKeyOwn block p .full opt) := by
  cases opt with
  | none => exact Relocatable.sepExists fun tail => relocatable_niche_tail 32 vecNoneNicheWord tail
  | some ck => exact relocatable_vec_u32_pad4 block ck.key ck.index

theorem relocatable_optPendingKyberOwn (block : BitVec 64 → Nat → SepProp) (opt : Option _) :
    Relocatable 32 (fun p => OptPendingKyberOwn block p .full opt) := by
  cases opt with
  | none => exact Relocatable.sepExists fun tail => relocatable_niche_tail 32 vecNoneNicheWord tail
  | some ky => exact relocatable_vec_u32_pad4 block ky.ciphertext ky.preKeyId

theorem relocatable_protoChainOwn (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    Relocatable 104 (fun p => ProtoChainOwn block p .full ch) := by
  unfold ProtoChainOwn; refine Relocatable.bound_left (Relocatable.congr (fun p _ => ?_)
    ((relocatable_rustVecU8Own block ch.senderRatchetKey).seq
      ((relocatable_rustVecU8Own block ch.senderRatchetKeyPrivate).seq
        ((relocatable_vecProtoMessageKeyOwn block ch.messageKeys).seq
          (relocatable_optProtoChainKeyOwn block ch.chainKey)))))
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show (p + 24#64) + 24#64 = p + 48#64 by bv_omega,
    show (p + 48#64) + 24#64 = p + 72#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩

theorem relocatable_optProtoChainOwn (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainData) :
    Relocatable 104 (fun p => OptProtoChainOwn block p .full opt) := by
  cases opt with
  | none => exact Relocatable.sepExists fun tail => relocatable_niche_tail 104 vecNoneNicheWord tail
  | some ch => exact relocatable_protoChainOwn block ch

private theorem relocatable_opt_u32 (opt : Option (BitVec 32)) :
    Relocatable 8 (fun p =>
      match opt with
      | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full padId
      | some id => ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full id) := by
  cases opt with
  | none =>
    refine Relocatable.sepExists fun padId => Relocatable.congr (fun p hp => ?_)
      (Relocatable.bound_pure_left (padId.length = 4) fun hlen =>
        (relocatable_ptsToU32 0#32).seq (relocatable_ptsTo padId hlen))
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl]
    exact ⟨pure_sepConj_elim_left fun ⟨_, h⟩ => pure_sepConj_intro_left h Entails.rfl,
      pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨hp, h⟩ Entails.rfl⟩
  | some id =>
    refine Relocatable.congr (fun p _ => ?_) ((relocatable_ptsToU32 1#32).seq (relocatable_ptsToU32 id))
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl]; exact ⟨Entails.rfl, Entails.rfl⟩

theorem relocatable_optPendingPreKeyOwn (block : BitVec 64 → Nat → SepProp) (opt : Option _) :
    Relocatable 48 (fun p => OptPendingPreKeyOwn block p .full opt) := by
  cases opt with
  | none => exact Relocatable.sepExists fun tail => relocatable_niche_tail 48 vecNoneNicheWord tail
  | some pk =>
    dsimp only [OptPendingPreKeyOwn]
    refine Relocatable.sepExists fun padEnd => Relocatable.congr (fun p _ => ?_)
      (Relocatable.bound_pure_left (padEnd.length = 4) fun hle =>
        (relocatable_rustVecU8Own block pk.baseKey).seq ((relocatable_opt_u32 pk.preKeyId).seq
          ((relocatable_ptsToU64 pk.timestamp).seq
            ((relocatable_ptsToU32 pk.signedPreKeyId).seq (relocatable_ptsTo padEnd hle)))))
    cases pk.preKeyId <;>
      (dsimp only; rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl,
        show BitVec.ofNat 64 4 = 4#64 from rfl, show (p + 24#64) + 4#64 = p + 28#64 by bv_omega,
        show (p + 24#64) + 8#64 = p + 32#64 by bv_omega, show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
        show (p + 40#64) + 4#64 = p + 44#64 by bv_omega]; exact ⟨by sep_perm, by sep_perm⟩)

theorem relocatable_sessionStructureOwn (block : BitVec 64 → Nat → SepProp) (sd : ProtoSessionData) :
    Relocatable 344 (fun p => SessionStructureOwn block p .full sd) := by
  unfold SessionStructureOwn; refine Relocatable.bound_left (Relocatable.congr (fun p _ => ?_)
    ((relocatable_rustVecU8Own block sd.localIdentityPublic).seq
      ((relocatable_rustVecU8Own block sd.remoteIdentityPublic).seq
        ((relocatable_rustVecU8Own block sd.rootKey).seq
          ((relocatable_vecProtoChainOwn block sd.receiverChains).seq
            ((relocatable_rustVecU8Own block sd.aliceBaseKey).seq
              ((relocatable_rustVecU8Own block sd.pqRatchetState).seq
                ((relocatable_optProtoChainOwn block sd.senderChain).seq
                  ((relocatable_optPendingPreKeyOwn block sd.pendingPreKey).seq
                    ((relocatable_optPendingKyberOwn block sd.pendingKyberPreKey).seq
                      ((relocatable_ptsToU32 sd.sessionVersion).seq
                        ((relocatable_ptsToU32 sd.previousCounter).seq
                          ((relocatable_ptsToU32 sd.remoteRegistrationId).seq
                            (relocatable_ptsToU32 sd.localRegistrationId))))))))))))))
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 104 = 104#64 from rfl,
    show BitVec.ofNat 64 48 = 48#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
    show BitVec.ofNat 64 4 = 4#64 from rfl,
    show (p + 24#64) + 24#64 = p + 0x30#64 by bv_omega, show (p + 0x30#64) + 24#64 = p + 0x48#64 by bv_omega,
    show (p + 0x48#64) + 24#64 = p + 0x60#64 by bv_omega, show (p + 0x60#64) + 24#64 = p + 0x78#64 by bv_omega,
    show (p + 0x78#64) + 24#64 = p + 0x90#64 by bv_omega, show (p + 0x90#64) + 104#64 = p + 0xf8#64 by bv_omega,
    show (p + 0xf8#64) + 48#64 = p + 0x128#64 by bv_omega, show (p + 0x128#64) + 32#64 = p + 0x148#64 by bv_omega,
    show (p + 0x148#64) + 4#64 = p + 0x14c#64 by bv_omega, show (p + 0x14c#64) + 4#64 = p + 0x150#64 by bv_omega,
    show (p + 0x150#64) + 4#64 = p + 0x154#64 by bv_omega, show p + 24#64 = p + 0x18#64 from rfl]
  exact ⟨by sep_perm, by sep_perm⟩

theorem relocatable_optSessionStructureOwn (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoSessionData) :
    Relocatable 344 (fun p => OptSessionStructureOwn block p .full opt) := by
  cases opt with
  | none => exact Relocatable.sepExists fun tail => relocatable_niche_tail 344 vecNoneNicheWord tail
  | some sd => exact relocatable_sessionStructureOwn block sd

theorem headRelocatable_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    HeadRelocatable 368 (· ≠ vecNoneNicheWord)
      (fun p => SessionRecordRawOwn block p .full prev curr) := by
  intro ptr hptr; unfold SessionRecordRawOwn; apply pure_sepConj_elim_left; intro _
  unfold RustVecVecU8Own
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle, h63, h24c, hne0, hal, hbuf⟩
  let R : SepProp :=
    if cap = 0 then emp
    else RustVecU8SliceOwn block bufPtr .full prev ∗
      if (Dfrac.full : Dfrac) = Dfrac.full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
          block bufPtr (24 * cap)
      else emp
  let Psub : BitVec 64 → SepProp := fun p =>
    ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
    (ptsToU64 (p + 8#64) .full bufPtr ∗
      (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ R) ∗
      OptSessionStructureOwn block (p + 0x18#64) .full curr)
  have hsub : HeadRelocatable 368 (· ≠ vecNoneNicheWord) Psub := by
    refine HeadRelocatable.of_word_tail (nTail := 360) (· ≠ vecNoneNicheWord) Psub
      (cap_ne_neg1 h63)
      (((relocatable_ptsToU64 bufPtr).seq
          ((relocatable_ptsToU64 (BitVec.ofNat 64 prev.length)).frame_const R)).seq
        (relocatable_optSessionStructureOwn block curr)) (fun p _ => ?_)
    dsimp only [Psub]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega, show (p + 8#64) + 16#64 = p + 0x18#64 by bv_omega]
    exact ⟨by sep_perm, by sep_perm⟩
  refine Entails.trans (by dsimp only [Psub, R]; sep_perm : _ ⊢ Psub ptr)
    (Entails.trans (hsub ptr hptr) ?_)
  apply sepExists_elim; intro w0; apply sepExists_elim; intro bs; apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hok, hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0); apply Entails.trans _ (sepExists_intro _ bs)
  apply Entails.trans _ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hok, hlen, fun dst hdst => Entails.trans (hrec dst hdst) ?_⟩ Entails.rfl
  dsimp only [Psub, R]
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
  have hvb : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  refine Entails.trans (by dsimp only [R]; sep_perm :
    ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      (ptsToU64 (dst + 8#64) .full bufPtr ∗
        (ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ R) ∗
        OptSessionStructureOwn block (dst + 0x18#64) .full curr) ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 prev.length) ∗ R) ∗
    OptSessionStructureOwn block (dst + 0x18#64) .full curr) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hvb, hle, h63, h24c, hne0, hal, hbuf⟩ Entails.rfl)

theorem ptsTo_split40 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) h, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU128
  rw [leBytes128_word128_exact (xs := bs.drop 24) (by simp [h]),
    show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
    show (p + 16#64) + 8#64 = p + 24#64 by bv_omega]

theorem ptsTo_split40_qwq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word128 p (n := 24) h, split_ptsTo_word64 (p + 16#64) (n := 16) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU128
  rw [leBytes128_word128_exact (xs := bs.drop 24) (by simp [h]),
    show (p + 16#64) + 8#64 = p + 24#64 by bv_omega]

theorem ptsTo_split40_qqw (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 24) h, split_ptsTo_word128 (p + 16#64) (n := 8) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU64
  rw [leBytes64_word64_exact (xs := bs.drop 32) (by simp [h]),
    show (p + 16#64) + 16#64 = p + 32#64 by bv_omega]

theorem ptsTo_split48 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 40) h, ptsTo_split40 (p + 8#64) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
    show (p + 8#64) + 16#64 = p + 24#64 by bv_omega, show (p + 8#64) + 24#64 = p + 32#64 by bv_omega]

theorem ptsTo_split80 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE (bs.drop 48) 0) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE (bs.drop 64) 0)) := by
  rw [split_ptsTo_word64 p (n := 72) h, split_ptsTo_word64 (p + 8#64) (n := 64) (by simp [h]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 56) (by simp [h]),
    split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 48) (by simp [h]),
    split_ptsTo_word128 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 32) (by simp [h]),
    split_ptsTo_word128 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) (n := 16) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd]; unfold ptsToU128
  rw [leBytes128_word128_exact (xs := bs.drop 64) (by simp [h]),
    show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
    show (p + 16#64) + 8#64 = p + 24#64 by bv_omega, show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
    show (p + 32#64) + 16#64 = p + 48#64 by bv_omega, show (p + 48#64) + 16#64 = p + 64#64 by bv_omega]

theorem speOwn_to_any {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {err : _} :
    SignalProtocolErrorOwn block ptr .full err ⊢ SignalProtocolErrorAnyOwn block ptr .full := by
  unfold SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  apply sepExists_elim; intro rv; apply pure_sepConj_elim_left; intro _
  exact sepExists_intro _ rv

theorem spe_copy_tag_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat)
    {bs : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true)
    (hlen : bs.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs) ⊢
      SignalProtocolErrorAnyOwn block p .full := by
  unfold SignalProtocolErrorAnyOwn
  apply Entails.trans _ (sepExists_intro _ (.copy tag bs))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left ⟨hp, htag, hlen⟩ (by sep_perm)

theorem empty_vec_hdr_to_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := by
  unfold RustVecU8Own
  apply Entails.trans _ (sepExists_intro _ 0); apply Entails.trans _ (sepExists_intro _ 1#64)
  exact pure_sepConj_intro_left ⟨hp, Nat.le_refl 0, by decide, by decide, by decide⟩ (by simp only [↓reduceIte]; sep_cancel)

theorem addressTextBytes_length_pos (nm : List (BitVec 8)) (dev : BitVec 8) :
    1 ≤ (addressTextBytes nm dev).length := by
  have := decimalBytes_length_pos dev.toNat; simp [addressTextBytes]; omega

theorem reaches_init_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (hperm : P ⊢ ptsToUninit p 8 ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ v : BitVec 64, Reaches onExit pc (ptsToU64 p .full v ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_materialize_uninit p 8 hperm fun bs hbs => by
    rw [show ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) by
      unfold ptsToU64; rw [leBytes64_word64_exact hbs]]
    exact hk _

theorem reaches_init_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (hperm : P ⊢ ptsToUninit p 16 ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ v : BitVec 128, Reaches onExit pc (ptsToU128 p .full v ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_materialize_uninit p 16 hperm fun bs hbs => by
    rw [show ptsTo p .full bs = ptsToU128 p .full (word128OfBytesLE bs 0) by
      unfold ptsToU128; rw [leBytes128_word128_exact hbs]]
    exact hk _

theorem reaches_reset_dir_get_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (extra : Nat)
    (hpad : pad16.length = 16) (hextra : 48 + extra ≤ 2 ^ 64 := by omega)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3 ∗
      ptsTo (p + 32#64) .full pad16 ∗ ptsToUninit (p + 48#64) extra) ∗ R)
    {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p (48 + extra) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_ptsTo p 8 (by unfold ptsToU64; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_vecHdr24 (p + 8#64) w1 w2 w3 (by
    rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
      show (p + 8#64) + 16#64 = p + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (p + 32#64) 16 (by sep_frame; exact Entails.rfl) hpad ?_
  refine Reaches.mono_pre (by
    have hm1 := ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide)
    have hm2 := ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide)
    have hm3 := ptsToUninit_add (addr := p) (m := 48) (n := extra) hextra
    rw [show (8 : Nat) + 24 = 32 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl] at hm1
    rw [show (32 : Nat) + 16 = 48 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl] at hm2
    rw [show BitVec.ofNat 64 48 = 48#64 from rfl] at hm3
    rw [hm3, hm2, hm1]; sep_perm) hk

theorem cmn_neg2_ne {w0 : BitVec 64} (hne : w0 ≠ resultOkNeg2Word) :
    w0 + 2#64 ≠ 0#64 := by intro heq; apply hne; change w0 = 0xfffffffffffffffe#64; bv_omega

theorem cmn_neg1_ne {w0 : BitVec 64} (hne : w0 ≠ vecNoneNicheWord) :
    w0 + 1#64 ≠ 0#64 := by intro heq; apply hne; change w0 = 0xffffffffffffffff#64; bv_omega

scoped macro "prove_cs_full" : tactic => `(tactic|
  (repeat cases ‹CalleeSavedPreserved _ _›
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first | rfl | assumption | simp))

/-! ## 2. `SessionFiles::store_session::{closure#0}` -/

@[expose] def storeSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64)
    (pathLen : Nat) (dqAddr dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32976 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧ growReq ≤ MAX_MALLOC_REQ ∧ sessSerBounded prev curr ∧
      ADDR_TEXT_PHYS + codecPhys + Nat.max (mallocPhysCost 192) (reallocPhysCost growReq) ≤ physAvail ∧
      ADDR_TEXT_SLOTS + codecSlots + Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq) ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    BoxedFuture32Ptr3Own m.Block pinBoxPtr selfPtr addrPtr recPtr 0#8 ∗
    DirOwn m.Block selfPtr pathPtr pathLen .full changed ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let addrTxt := addressTextBytes nameBytes devId
    (match sessEnc prev curr with
     | some serBytes =>
       PollReadyUnitResultOwn m.Block sretPtr true ∗
       DirOwn m.Block selfPtr pathPtr pathLen .full (dirUpsert changed addrTxt serBytes)
     | none =>
       PollReadyUnitResultOwn m.Block sretPtr false ∗
       DirOwn m.Block selfPtr pathPtr pathLen .full changed) ∗
    BoxedFuture32Ptr3Own m.Block pinBoxPtr selfPtr addrPtr recPtr 1#8 ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap (physAvail - (ADDR_TEXT_PHYS + codecPhys + putPhys))
      (slotsAvail - (ADDR_TEXT_SLOTS + codecSlots + putSlots))

#derive_abi_frames storeSessionPollSpec

section StoreSessPollV5

open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch aapcs64CallConv aapcs64Sret FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret mkV4SretSpec)
open GeneratedLean.VDec.CliV5StoresStoreSessPollDecomp (cliStoresStoreSessPoll_l2 cliStoresStoreSessPoll_cc
  cliStoresStoreSessPoll_ccTable cliStoresStoreSessPoll_hints cliStoresStoreSessPoll_lowerSoundWith)

private abbrev storeSessPollSym : SymId := 6

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement)
    (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => entry

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) (regsOfGprList rs))

private abbrev abiToV4Sret (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun sret xs => abi.pre { regsOfGprList xs with x8 := sret })
    (fun sret xs => abi.post { regsOfGprList xs with x8 := sret } default)

private def storeSessPollProg : MidProg :=
  MidProg.empty.add storeSessPollSym
    { fn := cliStoresStoreSessPoll_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresStoreSessPoll_hints.frameSize cliStoresStoreSessPoll_hints.chunks }

private def storeSessPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def storeSessPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => storeSessPollMaxCalleeStack m
  | 1 => storeSessPollMaxCalleeStack m
  | 2 => storeSessPollMaxCalleeStack m
  | 3 => m.freeStackNeed
  | 6 => 208 + storeSessPollMaxCalleeStack m
  | _ => 0

private def storeSessPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sessCodecPhys sessCodecSlots : Nat) : arm64V4Arch.EnvCtx where
  symAddr := symAddrOfHints cliStoresStoreSessPoll_hints pl (pl.atomAddr storeSessionPollAtom.id)
  callConvs := cliStoresStoreSessPoll_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ sretPtr addrPtr dqAddr nm dev pa sa,
      sp = abiToV4Gpr 1 2 0 (addressTextSpec m sretPtr addrPtr dqAddr nm dev pa sa)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ sretPtr recPtr dqRec prev curr pa sa,
      sp = abiToV4Sret 2 1 (sessionRecordSerializeSpec m sessEnc sessSerBounded sretPtr recPtr dqRec prev curr pa sa sessCodecPhys sessCodecSlots)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ dirPtr pathPtr keyPtr valPtr pathLen ch nm v pa sa,
      sp = abiToV4Gpr 3 3 0 (dirPutStringSpec m dirPtr pathPtr keyPtr valPtr pathLen ch nm v pa sa)) ∨
    (s = 3 ∧ cId = 3 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))

private theorem ptsToUninit_160_split (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 48 ∗
       ptsToUninit (p + 112#64) 40 ∗ ptsToUninit (p + 152#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 152) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 24) (n := 128) (by decide)
  have h3 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 112) (by decide)
  have h4 := ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 104) (by decide)
  have h5 := ptsToUninit_add (addr := p + 56#64) (m := 8) (n := 96) (by decide)
  have h6 := ptsToUninit_add (addr := p + 64#64) (m := 48) (n := 48) (by decide)
  have h7 := ptsToUninit_add (addr := p + 112#64) (m := 40) (n := 8) (by decide)
  change ptsToUninit p (8 + 152) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (152 : Nat) = 24 + 128 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 24 = p + 32#64 by bv_omega, show (128 : Nat) = 16 + 112 from rfl, h3,
    show (p + 32#64) + BitVec.ofNat 64 16 = p + 48#64 by bv_omega, show (112 : Nat) = 8 + 104 from rfl, h4,
    show (p + 48#64) + BitVec.ofNat 64 8 = p + 56#64 by bv_omega, show (104 : Nat) = 8 + 96 from rfl, h5,
    show (p + 56#64) + BitVec.ofNat 64 8 = p + 64#64 by bv_omega, show (96 : Nat) = 48 + 48 from rfl, h6,
    show (p + 64#64) + BitVec.ofNat 64 48 = p + 112#64 by bv_omega, show (48 : Nat) = 40 + 8 from rfl, h7,
    show (p + 112#64) + BitVec.ofNat 64 40 = p + 152#64 by bv_omega]

private theorem ptsToUninit_48_sret_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 16) (n := 24) (by decide)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 16) (n := 8) (by decide)
  change ptsToUninit p (8 + 40) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (40 : Nat) = 16 + 24 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by bv_omega, show (24 : Nat) = 16 + 8 from rfl, h3,
    show (p + 24#64) + BitVec.ofNat 64 16 = p + 40#64 by bv_omega]

private theorem ptsToUninit_40_qwq_split (p : BitVec 64) :
    ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 24) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 16) (by decide)
  change ptsToUninit p (16 + 24) = _
  rw [h1, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, show (24 : Nat) = 8 + 16 from rfl, h2,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]

private theorem bupd_forget_vec_data
    (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap :=
  AtomSep.IPM.ptsTo_reclaim_vec_prefix hle hbnd

private theorem vec_open_128 {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap buf, ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU128 p .full (buf ++ BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo buf .full bs ∗
          (ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap)) := by
  unfold RustVecU8Own; simp only [↓reduceIte]
  apply sepExists_elim; intro c; apply sepExists_elim; intro b; apply pure_sepConj_elim_left; intro hp
  apply Entails.trans _ (sepExists_intro _ c); apply Entails.trans _ (sepExists_intro _ b)
  rw [ptsToU128_pair64]; exact pure_sepConj_intro_left hp (by sep_perm)

private theorem vec_close_128 {block : BitVec 64 → Nat → SepProp} {p buf : BitVec 64} {cap : Nat}
    {bs : List (BitVec 8)}
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : buf ≠ 0#64) (hbuf : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU128 p .full (buf ++ BitVec.ofNat 64 cap) ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp else ptsTo buf .full bs ∗
        (ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap))) ⊢
    RustVecU8Own block p .full bs := by
  unfold RustVecU8Own; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ cap); apply Entails.trans _ (sepExists_intro _ buf)
  rw [ptsToU128_pair64]; exact pure_sepConj_intro_left ⟨hp, hle, h63, hne, hbuf⟩ (by sep_perm)

set_option maxHeartbeats 600000 in
public theorem session_files_store_session_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqAddr dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr storeSessionPollAtom.id) ctx
      (storeSessionPollSpec m sessEnc sessSerBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr pathLen
        dqAddr dqRec changed nameBytes devId prev curr physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  let ext := storeSessPollExt m sessEnc sessSerBounded sessCodecPhys sessCodecSlots
  have hcode : ctx ⊢ CodeAtomLoaded storeSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded storeSessionPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers storeSessionPollAtom.id))
  have hdropPl : StoresDrop1.CliStoresDropPlacement pl :=
    { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExt : Arm64ExtSound onExit ctx ext (storeSessPollStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, sr, ap, dqa, nm, dv, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, rp, dqr, pr, cu, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dp, pp, kp, vp, plen, ch, nm, v, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hlu : cliStoresStoreSessPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 (storeSessPollStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : ext.symAddr 0 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [addressTextSpec, storeSessPollStackOf, storeSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.address_text_ok sr ap dqa nm dv pa sa)
    · have hlu : cliStoresStoreSessPoll_ccTable.lookup 2 = some (aapcs64Sret 1) := by decide
      have hc : c = aapcs64Sret 1 := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 1 (storeSessPollStackOf m 1) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hs
      have haddr : ext.symAddr 1 = pl.symAddr LibsignalBinary.Proofs.Cli.StoresSpecs.sessionRecordSerializeSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_sret (by simp [sessionRecordSerializeSpec, storeSessPollStackOf, storeSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hext.session_record_serialize_ok sr rp dqr pr cu pa sa)
    · have hlu : cliStoresStoreSessPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (storeSessPollStackOf m 2) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : ext.symAddr 2 = pl.atomAddr LibsignalBinary.Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirPutStringSpec, storeSessPollStackOf, storeSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_put_string_ok trivial dp pp kp vp plen ch nm v pa sa)
    · have hlu : cliStoresStoreSessPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (storeSessPollStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : ext.symAddr 3 = pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [freeBlockNoRefundSpec, storeSessPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  have hLinked : Arm64ProgLinked onExit ctx storeSessPollProg ext (storeSessPollStackOf m) .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliStoresStoreSessPoll_cc)
      (show cliStoresStoreSessPoll_ccTable.lookup 0 = some cliStoresStoreSessPoll_cc by decide) ?_
    intro envCtx hSym _ _ hCalls
    refine cliStoresStoreSessPoll_lowerSoundWith onExit pl ctx envCtx (storeSessPollMaxCalleeStack m)
      (fun d => storeSessPollStackOf m d.sym) hcode hven ?_ ?_ ?_
    · intro d hd
      simp [cliStoresStoreSessPoll_hints] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
      · exact Nat.zero_le _
    · intro desc calleeCc sig spec hmem hcc hsig hcall
      simp [cliStoresStoreSessPoll_hints] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
    · intro desc hmem
      simp [cliStoresStoreSessPoll_hints] at hmem
      rcases hmem with rfl; rw [hSym]; rfl
  let spec := storeSessionPollSpec m sessEnc sessSerBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr pathLen
    dqAddr dqRec changed nameBytes devId prev curr physAvail slotsAvail sessCodecPhys sessCodecSlots
  refine abiCallOk_of_wpProgCall_sret_first (P := storeSessPollProg) (ext := ext) (tp := 0#64)
    (stackOf := storeSessPollStackOf m) (flavor := .sysv) (sym := storeSessPollSym) (ccId := 0)
    (cc := cliStoresStoreSessPoll_cc) (nArgs := 1) hLinked
    (show cliStoresStoreSessPoll_ccTable.lookup 0 = some cliStoresStoreSessPoll_cc by decide)
    (by simp [storeSessionPollSpec, storeSessPollStackOf, storeSessPollMaxCalleeStack]; omega)
    (fun sr xs => spec.pre { regsOfGprList xs with x8 := sr })
    (fun sr xs => spec.post { regsOfGprList xs with x8 := sr } default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  dsimp only [spec, storeSessionPollSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hsret, hnm, hgrow, hssb, hphys, hslots⟩
  unfold BoxedFuture32Ptr3Own
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hfut_ne, hfut_al, hfut_bnd⟩
  prog_inline; intro ab _
  sep_rw [Entails.of_eq ((ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliStoresStoreSessPoll_l2.allocas ab).trans (ProofLib.Arm64.V4.allocaRes_singleton _ ab))]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hab8 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 8 < _; omega)]; change (ab 0).toNat + 8 + 24 ≤ _; omega
  have hab32 : (ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 32 < _; omega)]; change (ab 0).toNat + 32 + 24 ≤ _; omega
  have hab64 : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 64 < _; omega)]; change (ab 0).toNat + 64 + 48 ≤ _; omega
  sep_rw [Entails.of_eq (ptsToUninit_160_split (ab 0))]
  sep_rw [Entails.of_eq (ptsToUninit_48_sret_split sr)]
  wp_erased_enter_l2; prog_steps_block
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 8#64, addrPtr, dqAddr, nameBytes, devId, physAvail, slotsAvail, rfl⟩ :
    ext.calls 0 1 (abiToV4Gpr 1 2 0 (addressTextSpec m (ab 0 + 8#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail))) => _
  · refine ⟨rfl, rfl, hab8, hnm, by omega, by omega⟩
  prog_steps_block
  let p1 := physAvail - ADDR_TEXT_PHYS; let s1 := slotsAvail - ADDR_TEXT_SLOTS
  let Fser : SepProp :=
    RustVecU8Own m.Block (ab 0 + 8#64) .full (addressTextBytes nameBytes devId) ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 16 ∗ ptsToUninit (sr + 24#64) 16 ∗ ptsToUninit (sr + 40#64) 8 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 40 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
    ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full recPtr ∗
    ptsToU8 (x0 + 24#64) .full 0#8 ∗ ptsToUninit (x0 + 25#64) 7 ∗ m.Block x0 32 ∗
    DirOwn m.Block selfPtr pathPtr pathLen .full changed ∗ ctx
  refine ProofLib.Arm64.V5.arm64WpProgOps_call_ext (P := storeSessPollProg) (ext := ext) (sym := 1) (cc := 2)
    (F := Fser) rfl (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 64#64, recPtr, dqRec, prev, curr, p1, s1, rfl⟩) ?_ ?_
  · dsimp only [abiToV4Sret, mkV4SretSpec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      sessionRecordSerializeSpec, regsOfGprList, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD,
      List.map, List.reverse, List.reverseAux, Fser]
    refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, hab64, hssb, by omega, by omega⟩ Entails.rfl) Entails.rfl)
    sep_cancel
  · intro rets
    cases rets with
    | cons _ _ =>
      change (⌜False⌝ ∗ Fser) ⊢ _; exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ paS saS, ⌜p1 - sessCodecPhys ≤ paS ∧ s1 - sessCodecSlots ≤ saS⌝ ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (ab 0 + 64#64) .full (sessEnc prev curr) ∗
        SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ m.Heap paS saS) ∗ Fser) ⊢ _
      dsimp only [Fser, List.reverse_nil, List.nil_append]
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro paS
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro saS
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨hpaS, hsaS⟩
      let p2 := p1 - sessCodecPhys; let s2 := s1 - sessCodecSlots
      sep_rw [m.Heap_mono (phys' := p2) (slots' := s2) hpaS hsaS]
      let growReq := 48 * rawVecGrowOneCap changed.length
      let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
      let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
      cases henc : sessEnc prev curr with
      | some serBytes =>
        dsimp only [ResultNeg2AnyErrOwn]
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16, ⌜(ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
          ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ∗ RustVecU8Own m.Block ((ab 0 + 64#64) + 8#64) .full serBytes ∗
          ptsTo ((ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro pad16
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
        conv_lhs => rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega, show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 96#64 by bv_omega]
        sep_rw [vec_open_128 (ab 0 + 72#64) serBytes]
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capS bufS,
          ⌜(ab 0 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ serBytes.length ≤ capS ∧ capS < 2 ^ 63 ∧ bufS ≠ 0#64 ∧ bufS.toNat + capS ≤ 2 ^ 64⌝ ∗
          ptsToU128 (ab 0 + 72#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
          ptsToU64 ((ab 0 + 72#64) + 16#64) .full (BitVec.ofNat 64 serBytes.length) ∗
          (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
            (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗ m.Block bufS capS))) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro capS
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro bufS
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨_, hleS, h63S, hneS, hbufS⟩
        conv_lhs => rw [show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 by bv_omega]
        prog_steps_block
        prog_branch_false
        wp_erased_enter_l2; prog_steps_block
        have hfoldS : (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (bufS ++ BitVec.ofNat 64 capS))) ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 serBytes.length))) ∗
            (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
              (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗ m.Block bufS capS))) ⊢
            RustVecU8Own m.Block (ab 0 + 32#64) .full serBytes := by
          have h1 := vec_close_128 (block := m.Block) (p := ab 0 + 32#64) hab32 hleS h63S hneS hbufS
          rw [show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by bv_omega] at h1; exact h1
        sep_rw [hfoldS]
        prog_ext_call! (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, selfPtr, pathPtr, ab 0 + 8#64, ab 0 + 32#64, pathLen,
          changed, addressTextBytes nameBytes devId, serBytes, p2, s2, rfl⟩ :
          ext.calls 2 3 (abiToV4Gpr 3 3 0 (dirPutStringSpec m selfPtr pathPtr (ab 0 + 8#64) (ab 0 + 32#64) pathLen
            changed (addressTextBytes nameBytes devId) serBytes p2 s2))) => _
        · refine ⟨rfl, rfl, rfl, hgrow, by dsimp only [p2, p1]; omega, by dsimp only [s2, s1]; omega⟩
        prog_steps_block
        conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_steps_block
        prog_reclaim
        rename_i bs16a hbs16a bs16b hbs16b bs8 hbs8
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        have hdec128 : ∀ (xs : List (BitVec 8)), xs.length = 16 → Val.encodeLE .w128 (Val.decodeLE .w128 xs) = xs := fun xs hx => by
          simpa [Val.encodeLE, Val.decodeLE] using leBytes128_word128_exact hx
        have hdec64 : ∀ (xs : List (BitVec 8)), xs.length = 8 → Val.encodeLE .w64 (Val.decodeLE .w64 xs) = xs := fun xs hx => by
          simpa [Val.encodeLE, Val.decodeLE] using leBytes64_word64_exact hx
        have hunit : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
            ptsTo (sr + 8#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16a)) ∗
            ptsTo (sr + 24#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16b)) ∗
            ptsTo (sr + 40#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 bs8))) ⊢
            PollReadyUnitResultOwn m.Block sr true := by
          rw [hdec128 bs16a hbs16a, hdec128 bs16b hbs16b, hdec64 bs8 hbs8]
          have ha1 := (ptsTo_append (addr := sr + 8#64) (dq := .full) (bs1 := bs16a) (bs2 := bs16b) (by omega)).symm
          rw [hbs16a, show (sr + 8#64) + BitVec.ofNat 64 16 = sr + 24#64 by bv_omega] at ha1
          have ha2 := (ptsTo_append (addr := sr + 8#64) (dq := .full) (bs1 := bs16a ++ bs16b) (bs2 := bs8) (by simp [hbs16a, hbs16b, hbs8])).symm
          rw [show (bs16a ++ bs16b).length = 32 by simp [hbs16a, hbs16b], show (sr + 8#64) + BitVec.ofNat 64 32 = sr + 40#64 by bv_omega] at ha2
          sep_rw [ha1]; sep_rw [ha2]
          unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
          apply Entails.trans _ (sepExists_intro _ ((bs16a ++ bs16b) ++ bs8))
          exact pure_sepConj_intro_left ⟨hsret, by simp [hbs16a, hbs16b, hbs8]⟩ (by sep_perm)
        have hp_eq : p2 - putPhys = physAvail - (ADDR_TEXT_PHYS + sessCodecPhys + putPhys) := by dsimp only [p2, p1, putPhys]; omega
        have hs_eq : s2 - putSlots = slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots + putSlots) := by dsimp only [s2, s1, putSlots]; omega
        rw [show p2 - Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) =
          physAvail - (ADDR_TEXT_PHYS + sessCodecPhys + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length))) from hp_eq,
          show s2 - Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) =
          slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length))) from hs_eq]
        sep_rw [hunit]
        refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
        sep_cancel
      | none =>
        dsimp only [ResultNeg2AnyErrOwn]
        sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 64#64) hab64]
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
          ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
            (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
          ptsToU64 (ab 0 + 64#64) .full w0 ∗ ptsTo ((ab 0 + 64#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro w0
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro bsTail
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro Hspe
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spe⟩
        conv_lhs => rw [ptsTo_split40_qwq ((ab 0 + 64#64) + 8#64) htail_len,
          show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
          show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 by bv_omega,
          show (ab 0 + 72#64) + 24#64 = ab 0 + 96#64 by bv_omega]
        prog_steps_block
        have hcmn_true : (w0 + 2#64 != 0#64) = true := by simp [cmn_neg2_ne hw0_ne]
        conv_rhs => simp only [hcmn_true, ↓reduceIte]
        have h112 := ptsToUninit_40_qwq_split (ab 0 + 112#64)
        rw [show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl] at h112
        sep_rw [Entails.of_eq h112]
        unfold RustVecU8Own
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capA bufA,
          ⌜(ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ (addressTextBytes nameBytes devId).length ≤ capA ∧ capA < 2 ^ 63 ∧ bufA ≠ 0#64 ∧ bufA.toNat + capA ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 ((ab 0 + 8#64) + 8#64) .full bufA ∗
          ptsToU64 ((ab 0 + 8#64) + 16#64) .full (BitVec.ofNat 64 (addressTextBytes nameBytes devId).length) ∗
          (if capA = 0 then emp else ptsTo bufA .full (addressTextBytes nameBytes devId) ∗
            (if Dfrac.full = Dfrac.full then ptsToUninit (bufA + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length) (capA - (addressTextBytes nameBytes devId).length) ∗ m.Block bufA capA else emp))) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro capA
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro bufA
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨_, hleA, h63A, hneA, hbufA⟩
        have hcapA_ne : capA ≠ 0 := by have := addressTextBytes_length_pos nameBytes devId; omega
        conv_lhs => simp only [hcapA_ne, ↓reduceIte]
        conv_lhs => rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega, show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
        wp_erased_enter_l2; prog_steps_block
        have hcapA_bv_ne : (BitVec.ofNat 64 capA == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
        prog_branch_false
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := storeSessPollProg) (ext := ext) (sym := 3) (cc := 3)
          (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE bsTail 0))) ∗
            ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
            ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (ab 0 + 16#64) .full bufA ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (addressTextBytes nameBytes devId).length) ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE bsTail 0))) ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
            ptsToU64 (ab 0 + 64#64) .full w0 ∗ ptsToU128 (ab 0 + 72#64) .full (word128OfBytesLE bsTail 0) ∗
            ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
            ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 16 ∗ ptsToUninit (sr + 24#64) 16 ∗ ptsToUninit (sr + 40#64) 8 ∗
            ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full recPtr ∗
            ptsToU8 (x0 + 24#64) .full 0#8 ∗ ptsToUninit (x0 + 25#64) 7 ∗ m.Block x0 32 ∗
            Hspe ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗ CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
            DirOwn m.Block selfPtr pathPtr pathLen .full changed ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufA .full (addressTextBytes nameBytes devId) ∗
              ptsToUninit (bufA + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length) (capA - (addressTextBytes nameBytes devId).length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA _ hleA (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
          refine AtomSep.bupd_mono ?_
          refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
          sep_perm
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          have hqwq : (ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE bsTail 0))) ∗
              ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
              ptsTo (ab 0 + 136#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0)))) =
              ptsTo (ab 0 + 112#64) .full bsTail := by
            have h := (ptsTo_split40_qwq (ab 0 + 112#64) htail_len).symm
            rw [show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by bv_omega, show (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 by bv_omega] at h
            exact h
          sep_rw [Entails.of_eq hqwq]
          conv_lhs => rw [ptsTo_split40_qqw (ab 0 + 112#64) htail_len,
            show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by bv_omega,
            show (ab 0 + 112#64) + 32#64 = ab 0 + 144#64 by bv_omega]
          prog_steps_block
          prog_reclaim
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          have hunit : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
              ptsTo (sr + 8#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE bsTail 0))) ∗
              ptsTo (sr + 24#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 16) 0))) ∗
              ptsTo (sr + 40#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 32) 0))) ∗ Hspe) ⊢
              PollReadyUnitResultOwn m.Block sr false := by
            have hqqw := (ptsTo_split40_qqw (sr + 8#64) htail_len).symm
            rw [show (sr + 8#64) + 16#64 = sr + 24#64 by bv_omega, show (sr + 8#64) + 32#64 = sr + 40#64 by bv_omega] at hqqw
            unfold ptsToU128 ptsToU64 at hqqw
            change (ptsToU64 sr .full w0 ∗ ptsTo (sr + 8#64) .full _ ∗ ptsTo (sr + 24#64) .full _ ∗ ptsTo (sr + 40#64) .full _ ∗ Hspe) ⊢ _
            sep_rw [hqqw]; unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hrec_spe sr hsret)
          have hmono := m.Heap_mono (phys := p2) (slots := s2)
            (phys' := physAvail - (ADDR_TEXT_PHYS + sessCodecPhys + putPhys))
            (slots' := slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots + putSlots))
            (by dsimp only [p2, p1, putPhys]; omega) (by dsimp only [s2, s1, putSlots]; omega)
          sep_rw [hunit]; sep_rw [hmono]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel

end StoreSessPollV5

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
