/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import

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
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right bupd_intro)
open Carbon.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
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
  DirOwn freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS dirUpsert
  PollReadyUnitResultOwn BoxedFuture32Ptr3Own
  addressTextSpec addressTextSpec_frameX16 addressTextSpec_frameX30
  dirPutStringSpec dirPutStringSpec_frameX16 dirPutStringSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  sessionRecordSerializeSpec sessionRecordSerializeSpec_frameX16
  sessionRecordSerializeSpec_frameX30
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

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  addressTextSpec_frameX16 addressTextSpec_frameX30
  dirPutStringSpec_frameX16 dirPutStringSpec_frameX30
  sessionRecordSerializeSpec_frameX16 sessionRecordSerializeSpec_frameX30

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
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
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

set_option hygiene false in
scoped macro "free_empty_vec_cbz" atom:ident offJoin:num spE:term stCap:term
    capV:ident bufV:ident paV:term saV:term : tactic => `(tactic|
  refine reaches_bind_framed
    (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $offJoin)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE $stCap ∗
      (if $capV = 0 then emp else ptsTo $bufV .full ([] : List (BitVec 8)) ∗
        (if (Dfrac.full : Dfrac) = Dfrac.full then
          ptsToUninit ($bufV + BitVec.ofNat 64 0) ($capV - 0) ∗ m.Block $bufV $capV else emp)) ∗
      m.Heap $paV $saV)
    (Q := ∃ₛ r : MachineRegs, ⌜CalleeSavedPreserved _ r⌝ ∗
      regsOwn r ∗ StackBelow $spE $stCap ∗ m.Heap $paV $saV)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : $capV = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        simp only [hc0, ↓reduceIte]; sym_bind_regs rbC; sym_pack_post [rbC]; prove_cs_full
      · have hc_ne : $capV ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data $bufV $capV [] (by omega) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        have hfr := dealloc_no_refund_in_runtime_ctx m $bufV $capV $paV $saV
          hdropPl hext.runtimeCtx hext.mallocCtx
        sym_call hfr; try sym_steps to $offJoin
        sym_bind_regs rbC; sym_pack_post [rbC]; prove_cs_full)
    ?_)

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

theorem storeSessionPollSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (ssb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqAddr dqRec : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dev : BitVec 8) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa cp cs : Nat) :
    (storeSessionPollSpec m sessEnc ssb sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr pathLen
      dqAddr dqRec ch nm dev prev curr pa sa cp cs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem storeSessionPollSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (ssb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqAddr dqRec : Dfrac) (ch : List (List (BitVec 8) × List (BitVec 8)))
    (nm : List (BitVec 8)) (dev : BitVec 8) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (pa sa cp cs : Nat) :
    (storeSessionPollSpec m sessEnc ssb sretPtr pinBoxPtr selfPtr pathPtr addrPtr recPtr pathLen
      dqAddr dqRec ch nm dev prev curr pa sa cp cs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
theorem session_files_store_session_poll_atom_ok {onExit : ProcessOutcome → Prop}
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
  have hcode : ctx ⊢ CodeAtomLoaded storeSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven2c := hpl.no_veneers storeSessionPollAtom.id 0x2c
  have hven38 := hpl.no_veneers storeSessionPollAtom.id 0x38
  have hven64 := hpl.no_veneers storeSessionPollAtom.id 0x64
  have hven94 := hpl.no_veneers storeSessionPollAtom.id 0x94
  have hdropPl : StoresDrop1.CliStoresDropPlacement pl :=
    { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [storeSessionPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hnm, hgrow, hssb, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture32Ptr3Own; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 208; sym_steps
  have hspF_bnd : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 208 + 208 ≤ _; omega
  have hat_pre : (rb.sp - 208#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      ADDR_TEXT_PHYS ≤ physAvail ∧ ADDR_TEXT_SLOTS ≤ slotsAvail := by
    refine ⟨?_, hnm, by omega, by omega⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 8 < _; omega)]
    change (rb.sp - 208#64).toNat + 8 + 24 ≤ _; omega
  sym_call (hintra.address_text_ok (rb.sp - 208#64 + 8#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail)
  sym_steps
  let p1 := physAvail - ADDR_TEXT_PHYS; let s1 := slotsAvail - ADDR_TEXT_SLOTS
  have hser_pre : (rb.sp - 208#64 + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ sessSerBounded prev curr ∧ sessCodecPhys ≤ p1 ∧ sessCodecSlots ≤ s1 := by
    refine ⟨?_, hssb, by omega, by omega⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 64 < _; omega)]
    change (rb.sp - 208#64).toNat + 64 + 48 ≤ _; omega
  sym_call (hext.session_record_serialize_ok (rb.sp - 208#64 + 64#64) recPtr dqRec prev curr p1 s1)
  sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  let p2 := p1 - sessCodecPhys; let s2 := s1 - sessCodecSlots
  refine Reaches.mono_pre (by
    sep_rw [m.Heap_mono (phys' := p2) (slots' := s2) hpaS hsaS]; exact Entails.rfl) ?_
  let growReq := 48 * rawVecGrowOneCap changed.length
  let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
  let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
  cases henc : sessEnc prev curr with
  | some serBytes =>
    dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, hpad16⟩
    rw [show rb.sp - 208#64 + 64#64 + 8#64 = rb.sp - 208#64 + 72#64 by bv_omega]
    refine Reaches.mono_pre (by
      have hv : RustVecU8Own m.Block (rb.sp - 208#64 + 72#64) .full serBytes ⊢
          ∃ₛ capS bufS, ⌜(rb.sp - 208#64 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ serBytes.length ≤ capS ∧
            capS < 2 ^ 63 ∧ bufS ≠ 0#64 ∧ bufS.toNat + capS ≤ 2 ^ 64⌝ ∗
          ptsToU128 (rb.sp - 208#64 + 72#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
          ptsToU64 (rb.sp - 208#64 + 88#64) .full (BitVec.ofNat 64 serBytes.length) ∗
          (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
            (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗
              m.Block bufS capS)) := by
        unfold RustVecU8Own; simp only [↓reduceIte]; apply sepExists_elim; intro c; apply sepExists_elim; intro b
        apply pure_sepConj_elim_left; intro hp
        apply Entails.trans _ (sepExists_intro _ c); apply Entails.trans _ (sepExists_intro _ b)
        rw [ptsToU128_pair64, show (rb.sp - 208#64 + 72#64) + 8#64 = rb.sp - 208#64 + 80#64 by bv_omega,
          show (rb.sp - 208#64 + 72#64) + 16#64 = rb.sp - 208#64 + 88#64 by bv_omega]
        exact pure_sepConj_intro_left hp (by sep_perm)
      sep_rw [hv]; exact Entails.rfl) ?_
    sym_open_inv as ⟨capS, bufS, _, hleS, h63S, hneS, hbufS⟩; sym_steps
    refine Reaches.mono_pre (by
      have hv2 : (ptsToU128 (rb.sp - 208#64 + 32#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
          ptsToU64 (rb.sp - 208#64 + 48#64) .full (BitVec.ofNat 64 serBytes.length) ∗
          (if capS = 0 then emp else ptsTo bufS .full serBytes ∗
            (ptsToUninit (bufS + BitVec.ofNat 64 serBytes.length) (capS - serBytes.length) ∗
              m.Block bufS capS))) ⊢ RustVecU8Own m.Block (rb.sp - 208#64 + 32#64) .full serBytes := by
        unfold RustVecU8Own; simp only [↓reduceIte]
        apply Entails.trans _ (sepExists_intro _ capS); apply Entails.trans _ (sepExists_intro _ bufS)
        have hb32 : (rb.sp - 208#64 + 32#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 208#64).toNat + 32 < _; omega)]
          change (rb.sp - 208#64).toNat + 32 + 24 ≤ _; omega
        rw [ptsToU128_pair64, show (rb.sp - 208#64 + 32#64) + 8#64 = rb.sp - 208#64 + 40#64 by bv_omega,
          show (rb.sp - 208#64 + 32#64) + 16#64 = rb.sp - 208#64 + 48#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hb32, hleS, h63S, hneS, hbufS⟩ (by sep_perm)
      sep_rw [hv2]; exact Entails.rfl) ?_
    have hput_pre : growReq ≤ MAX_MALLOC_REQ ∧ putPhys ≤ p2 ∧ putSlots ≤ s2 := by
      dsimp only [p2, p1, putPhys, putSlots, growReq]; exact ⟨hgrow, by omega, by omega⟩
    sym_call (hintra.dir_put_string_ok selfPtr pathPtr (rb.sp - 208#64 + 8#64) (rb.sp - 208#64 + 32#64) pathLen
      changed (addressTextBytes nameBytes devId) serBytes p2 s2)
    sym_steps
    refine reaches_materialize_uninit (rb.sp - 208#64 + 112#64) 40 (by sep_frame; exact Entails.rfl) fun t40 ht40 => ?_
    rw [ptsTo_split40_qqw (rb.sp - 208#64 + 112#64) ht40,
      show (rb.sp - 208#64 + 112#64) + 16#64 = rb.sp - 208#64 + 128#64 by bv_omega,
      show (rb.sp - 208#64 + 112#64) + 32#64 = rb.sp - 208#64 + 144#64 by bv_omega]
    sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      have hunit : (ptsTo rb.x8 .full (leBytes64 resultOkNeg2Word) ∗
          ptsTo (rb.x8 + 8#64) .full (leBytes128 (word128OfBytesLE t40 0)) ∗
          ptsTo (rb.x8 + 8#64 + 16#64) .full (leBytes128 (word128OfBytesLE (t40.drop 16) 0)) ∗
          ptsTo (rb.x8 + 40#64) .full (leBytes64 (word64OfBytesLE (t40.drop 32) 0))) ⊢
          PollReadyUnitResultOwn m.Block rb.x8 true := by
        rw [show rb.x8 + 40#64 = (rb.x8 + 8#64) + 32#64 by bv_omega]
        have hqqw := (ptsTo_split40_qqw (rb.x8 + 8#64) ht40).symm
        unfold ptsToU128 ptsToU64 at hqqw; sep_rw [hqqw]
        unfold PollReadyUnitResultOwn; simp only [↓reduceIte]; unfold ptsToU64
        apply Entails.trans _ (sepExists_intro _ t40)
        exact pure_sepConj_intro_left ⟨hsret, ht40⟩ (by sep_perm)
      have hp_eq : p2 - (mallocPhysCost 192).max (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) =
          physAvail - (ADDR_TEXT_PHYS + sessCodecPhys +
            (mallocPhysCost 192).max (reallocPhysCost (48 * rawVecGrowOneCap changed.length))) := by
        dsimp only [p2, p1]; omega
      have hs_eq : s2 - (mallocSlotsCost 192).max (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) =
          slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots +
            (mallocSlotsCost 192).max (reallocSlotsCost (48 * rawVecGrowOneCap changed.length))) := by
        dsimp only [s2, s1]; omega
      rw [hp_eq, hs_eq]; sep_rw [hunit]; exact Entails.rfl) ?_
    sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (rb.sp - 208#64 + 64#64) hser_pre.1]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
    rw [ptsTo_split40_qwq (rb.sp - 208#64 + 64#64 + 8#64) htail_len,
      show rb.sp - 208#64 + 64#64 + 8#64 = rb.sp - 208#64 + 72#64 by bv_omega,
      show (rb.sp - 208#64 + 72#64) + 16#64 = rb.sp - 208#64 + 88#64 by bv_omega,
      show (rb.sp - 208#64 + 72#64) + 24#64 = rb.sp - 208#64 + 96#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn
    · dsimp only [RustVecU8Own]; sym_open_inv as ⟨capA, bufA, _, hleA, h63A, hneA, hbufA⟩
      have hcapA_ne : capA ≠ 0 := by have := addressTextBytes_length_pos nameBytes devId; omega
      simp only [hcapA_ne, ↓reduceIte]; sym_steps
      rw [show rb.sp - 208#64 + 136#64 = (rb.sp - 208#64 + 112#64) + 24#64 by bv_omega]
      have hqwq := (ptsTo_split40_qwq (rb.sp - 208#64 + 112#64) htail_len).symm
      unfold ptsToU128 ptsToU64 at hqwq; sep_rw [hqwq]
      rw [ptsTo_split40_qqw (rb.sp - 208#64 + 112#64) htail_len,
        show (rb.sp - 208#64 + 112#64) + 16#64 = rb.sp - 208#64 + 128#64 by bv_omega,
        show (rb.sp - 208#64 + 112#64) + 32#64 = rb.sp - 208#64 + 144#64 by bv_omega]
      sym_branch hbr_capA
      · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp hbr_capA)
      · refine reaches_forget_vec_data bufA capA _ hleA (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        have hpure_free : bufA ≠ 0#64 := hneA
        sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          have hunit : (ptsTo rb.x8 .full (leBytes64 w0) ∗
              ptsTo (rb.x8 + 8#64) .full (leBytes128 (word128OfBytesLE bsTail 0)) ∗
              ptsTo (rb.x8 + 8#64 + 16#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 16) 0)) ∗
              ptsTo (rb.x8 + 40#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 32) 0)) ∗ Hspe) ⊢
              PollReadyUnitResultOwn m.Block rb.x8 false := by
            rw [show rb.x8 + 40#64 = (rb.x8 + 8#64) + 32#64 by bv_omega]
            have hqqw := (ptsTo_split40_qqw (rb.x8 + 8#64) htail_len).symm
            unfold ptsToU128 ptsToU64 at hqqw; sep_rw [hqqw]
            have hw0_fold : ptsTo rb.x8 .full (leBytes64 w0) = ptsToU64 rb.x8 .full w0 := rfl
            rw [hw0_fold]; unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]
            exact Entails.trans (by sep_perm) (hrec_spe rb.x8 hsret)
          have hmono := m.Heap_mono (phys := p2) (slots := s2)
            (phys' := physAvail - (ADDR_TEXT_PHYS + sessCodecPhys +
              (mallocPhysCost 192).max (reallocPhysCost (48 * rawVecGrowOneCap changed.length))))
            (slots' := slotsAvail - (ADDR_TEXT_SLOTS + sessCodecSlots +
              (mallocSlotsCost 192).max (reallocSlotsCost (48 * rawVecGrowOneCap changed.length))))
            (by dsimp only [p2, p1]; omega) (by dsimp only [s2, s1]; omega)
          sep_rw [hunit]; sep_rw [hmono]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
    · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
