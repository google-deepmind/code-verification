/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
meta import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness

/-!
# Direct-ELF 2-Call CLI Implementation Trace Builder for `UnackPrekeyOmittedCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at `CliSetupMatchesPinned Witnesses.UnackPrekeyOmittedCli.setup`
on any `H : Arm64.Process.ElfImage` to two `cliRunElf H addrs` call outcomes (`uoInp0`, `uoInp1` →
`uoOut0`, `uoOut1`) validated by `ValidUoCall0Files`.

Because the mutant `process_prekey_bundle` omits `set_unacknowledged_pre_key_message` (tag 9,
`pending_pre_key`) while leaving `pending_kyber_pre_key` (tag 14) populated, Call 0's session record
satisfies `sessionTagFlags rec = some (false, true)`. By contrast, `encodeRecordUnderExtras` emits
tag 14 only when `st.pendingPreKey = true` (in which case tag 9 is also emitted), so **no**
`PqParty` state under any `PEParams` can encode `uoInp1 files0`. Thus `RealHooksAgreeOnInput` holds
vacuously on Call 1 without touching `CompHooks0RealGuard`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.ImplTrace

open CryptoGames.LibsignalSession (GhostState ReceiverChain SessionState)
open CryptoVerification.E2E
  (PEParams RecordExtras bytesField encPendingKyberX encPendingPreKeyX encReceiverChain
   encSenderChain encStateUnderExtras encodeRecordUnderExtras lenField msgField uint32Field)
open CryptoVerification.LibsignalProtoCodec
  (WireType encodeVarint mergeBytes mergeBytes_encode mergeUint32 mergeUint32_encode)
open CryptoVerification.RecordCodecs (decodeFieldsLoop loopsTo_field loopsTo_nil)
open CryptoVerification.SignalSession
  (CliElfAddrs CliHooks Inputs Outcome PqParty baseKeysFile cliRunElf coinsFile encodeDir filesOf
   lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile pqInputs signedPreKeyFile
   stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
   InputsEquiv InputsFor PreKeyNoMatch RealHooksAgreeOnInput StdinBounded ValidCall aliceUuid
   bobUuid bundleBlob initDirs runEventOf runInput scrub)
open DY.Libsignal.Composed.Refinement.Cli.SDet
  (RegularFileList mem_of_filesOf_eq_some normalizePath_dir_nat_suf regularFileList_coins
   regularFileList_encodeDir)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeElf)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (CliSetupMatchesPinned compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_cryptoEquationsHold)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (aliceSessPath bobFiles_eq_ssBobBaseFiles cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins
   cliSetupMatchesPinned_compI0_of_plausible commonFiles_alice_eq_ssAliceBaseFiles
   compRecordsI0_wf_of_plausible hbInp0 honestPublicBundle_eq_ssBundle invertsGuarded_of_noInverts
   mkInp mkTurn ptB_eq_ssC1Pt scrubList scrub_filesOf_eq_filesOf_scrubList sessionFile_bobUuid_eq
   ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Pt ssCall0 ssCall1 ssInp0
   ssInp1 ssOut0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0)
open Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Defs
  (evInit evSend uoEvents uoEvents_eq uoSendOut)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bundleFiles_cliFilePath cliEvalAt cliFilesOf_eq_evalAt cliStepAt
   commonFiles_alice_bounded commonFiles_alice_cliFilePath filesBounded_of_cliFilePaths
   honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest initDirs_alice_no_session
   inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)

/-! ## Minimal Protobuf Tag Scanner (`tag 9` vs `tag 14`) -/

def mergeTagFlags (acc : Bool × Bool) (tag : Nat) (wt : WireType) (bs : HwBytes) :
    Option ((Bool × Bool) × HwBytes) :=
  match tag with
  | 1 | 5 | 10 | 11 => (mergeUint32 wt bs).map fun (_, r) => (acc, r)
  | 2 | 3 | 4 | 6 | 7 | 13 | 15 => (mergeBytes wt bs).map fun (_, r) => (acc, r)
  | 9 => (mergeBytes wt bs).map fun (_, r) => ((true, acc.2), r)
  | 14 => (mergeBytes wt bs).map fun (_, r) => ((acc.1, true), r)
  | _ => none

def mergeOuterTagFlags (acc : Option (Bool × Bool)) (tag : Nat) (wt : WireType)
    (bs : HwBytes) : Option (Option (Bool × Bool) × HwBytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).bind fun (sessBytes, rest) =>
      (decodeFieldsLoop mergeTagFlags sessBytes.length (acc.getD (false, false)) sessBytes).map
        fun flags => (some flags, rest)
  | _ => none

/-- Scans a `RecordStructure` byte encoding for presence of `pending_pre_key` (tag 9) and
`pending_kyber_pre_key` (tag 14) in its `current_session` (`SessionStructure`, tag 1). -/
def sessionTagFlags (bs : HwBytes) : Option (Bool × Bool) :=
  (decodeFieldsLoop mergeOuterTagFlags bs.length none bs).join

private theorem option_map_eq_some {α β : Type} {x : Option α} {f : α → β} {a : α} {b : β}
    (hx : x = some a) (hf : f a = b) : x.map f = some b := by
  rw [hx, Option.map_some, hf]

private theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {a : α} {b : β}
    (hx : x = some a) (hf : f a = some b) : x.bind f = some b := by
  rw [hx]; exact hf

private theorem lenField_length_ge (tag : Nat) (b : HwBytes) :
    b.length ≤ (lenField tag b).length := by
  unfold lenField
  simp only [List.length_append]
  omega

private theorem bytesField_val_lt {tag : Nat} {b : HwBytes} {B : Nat}
    (h : (bytesField tag b).length < B) (hB : 0 < B) : b.length < B := by
  unfold bytesField at h
  split_ifs at h with hb
  · subst hb; simpa using hB
  · exact Nat.lt_of_le_of_lt (lenField_length_ge tag b) h

private theorem mem_flatten_length_le {α : Type} (f : α → HwBytes) {x : α} {xs : List α}
    (hx : x ∈ xs) : (f x).length ≤ ((xs.map f).flatten).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem loopsTo_lenField {M : Type}
    {mf : M → Nat → WireType → HwBytes → Option (M × HwBytes)}
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {m m' r : M} {v rest : HwBytes}
    (hmerge : mf m t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) =
      some (m', rest))
    (h : CryptoVerification.RecordCodecs.LoopsTo mf m' rest r) :
    CryptoVerification.RecordCodecs.LoopsTo mf m (lenField t v ++ rest) r := by
  have hf := loopsTo_field mf t .lengthDelimited h1 h2 m m' r
    (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest
    (by simpa only [List.append_assoc] using hmerge) h
  simpa only [lenField, List.append_assoc] using hf

private theorem loopsTo_uint32Field_id
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {acc r : Bool × Bool} {x : BitVec 32} {rest : HwBytes}
    (hmerge : mergeTagFlags acc t .varint (encodeVarint (x.setWidth 64) ++ rest) = some (acc, rest))
    (h : CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc rest r) :
    CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc (uint32Field t x ++ rest) r := by
  unfold uint32Field; split_ifs with hx
  · simpa only [List.nil_append] using h
  · rw [List.append_assoc]
    exact loopsTo_field mergeTagFlags t .varint h1 h2 acc acc r (encodeVarint (x.setWidth 64)) rest hmerge h

private theorem loopsTo_bytesField_id
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {acc r : Bool × Bool} {v rest : HwBytes}
    (hmerge : v ≠ [] →
      mergeTagFlags acc t .lengthDelimited
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = some (acc, rest))
    (h : CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc rest r) :
    CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc (bytesField t v ++ rest) r := by
  unfold bytesField; split_ifs with hv
  · simpa only [List.nil_append] using h
  · exact loopsTo_lenField t h1 h2 (hmerge hv) h

private theorem loopsTo_msgField_step
    (t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {m m' r : Bool × Bool} {ov : Option HwBytes} {rest : HwBytes}
    (hmerge : ∀ v, ov = some v →
      mergeTagFlags m t .lengthDelimited
        (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = some (m', rest))
    (hdef : ov = none → m' = m)
    (h : CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags m' rest r) :
    CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags m (msgField t ov ++ rest) r := by
  rcases ov with _ | v
  · rw [hdef rfl] at h; simpa only [msgField, List.nil_append] using h
  · simpa only [msgField] using loopsTo_lenField t h1 h2 (hmerge v rfl) h

private theorem loopsTo_receiverChains_id (rcs : List ReceiverChain) {acc r : Bool × Bool}
    {rest : HwBytes}
    (hlt : ∀ rc ∈ rcs, (encReceiverChain rc).length < 2 ^ 64)
    (h : CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc rest r) :
    CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags acc
      ((rcs.map fun c => lenField 7 (encReceiverChain c)).flatten ++ rest) r := by
  induction rcs with
  | nil => simpa using h
  | cons rc tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    refine loopsTo_lenField 7 (by decide) (by decide) ?_
      (ih (fun c hc => hlt c (List.mem_cons_of_mem _ hc)))
    simp only [mergeTagFlags]
    exact option_map_eq_some
      (mergeBytes_encode (encReceiverChain rc) _ (hlt rc (List.mem_cons.mpr (Or.inl rfl)))) rfl

/-- On any `encodeRecordUnderExtras` output shorter than `2^64`, `sessionTagFlags` returns
`some (pendingPreKey, pendingPreKey && kyber.isSome)`. -/
theorem sessionTagFlags_encodeRecordUnderExtras (x : RecordExtras) (g : GhostState HwBytes)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 64) :
    sessionTagFlags (encodeRecordUnderExtras (fun _ => x) g) =
      some (g.session.pendingPreKey, g.session.pendingPreKey && x.kyber.isSome) := by
  rcases g with ⟨pty, st, ep, chs⟩
  unfold encodeRecordUnderExtras at hlen ⊢
  dsimp only at hlen ⊢
  have hsess_lt : (encStateUnderExtras x st).length < 2 ^ 64 := by
    have hge := lenField_length_ge 1 (encStateUnderExtras x st)
    unfold msgField at hlen
    exact Nat.lt_of_le_of_lt hge hlen
  have h64_pos : 0 < 2 ^ 64 := by decide
  have hrparts :
      (bytesField 2 st.localIdentity.serialize).length ≤ (encStateUnderExtras x st).length ∧
      (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD [])).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 4 (CryptoGames.HMAC.keyToBytes32 st.rootKey)).length ≤ (encStateUnderExtras x st).length ∧
      (msgField 6 (st.senderChain.map encSenderChain)).length ≤ (encStateUnderExtras x st).length ∧
      ((st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten).length ≤
        (encStateUnderExtras x st).length ∧
      (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none)).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 13 x.aliceBaseKey).length ≤ (encStateUnderExtras x st).length ∧
      (msgField 14 (if st.pendingPreKey then x.kyber.map encPendingKyberX else none)).length ≤
        (encStateUnderExtras x st).length ∧
      (bytesField 15 st.pqRatchetState).length ≤ (encStateUnderExtras x st).length := by
    unfold encStateUnderExtras
    simp only [List.length_append]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h2_lt : st.localIdentity.serialize.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.1 hsess_lt) h64_pos
  have h3_lt : ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []).length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.1 hsess_lt) h64_pos
  have h4_lt : (CryptoGames.HMAC.keyToBytes32 st.rootKey).length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.1 hsess_lt) h64_pos
  have h13_lt : x.aliceBaseKey.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.2.2.2.2.1 hsess_lt) h64_pos
  have h15_lt : st.pqRatchetState.length < 2 ^ 64 :=
    bytesField_val_lt (Nat.lt_of_le_of_lt hrparts.2.2.2.2.2.2.2.2 hsess_lt) h64_pos
  have h6_lt : ∀ v, st.senderChain.map encSenderChain = some v → v.length < 2 ^ 64 := by
    intro v hv
    have h6 := hrparts.2.2.2.1
    simp only [hv, msgField] at h6
    have hge := lenField_length_ge 6 v
    omega
  have h7_lt : ∀ rc ∈ st.receiverChains, (encReceiverChain rc).length < 2 ^ 64 := by
    intro rc hrc
    have h1 := lenField_length_ge 7 (encReceiverChain rc)
    have h2 := mem_flatten_length_le (fun c => lenField 7 (encReceiverChain c)) hrc
    have h7 := hrparts.2.2.2.2.1
    omega
  have h9_lt : st.pendingPreKey = true → (encPendingPreKeyX x.pending).length < 2 ^ 64 := by
    intro hppk
    have h9 := hrparts.2.2.2.2.2.1
    simp only [hppk, ↓reduceIte, msgField] at h9
    have hge := lenField_length_ge 9 (encPendingPreKeyX x.pending)
    omega
  have h14_lt : st.pendingPreKey = true → ∀ v, x.kyber.map encPendingKyberX = some v → v.length < 2 ^ 64 := by
    intro hppk v hv
    have h14 := hrparts.2.2.2.2.2.2.2.1
    simp only [hppk, ↓reduceIte, hv, msgField] at h14
    have hge := lenField_length_ge 14 v
    omega
  unfold sessionTagFlags
  have hjoin : ∀ {α : Type} {o : Option (Option α)} {a : α},
      o = some (some a) → o.join = some a := fun ho => by rw [ho]; rfl
  refine hjoin ?_
  have hencRec : msgField 1 (some (encStateUnderExtras x st)) =
      lenField 1 (encStateUnderExtras x st) ++ [] := by simp [msgField]
  rw [hencRec]
  refine (loopsTo_lenField 1 (by decide) (by decide) ?_ (loopsTo_nil _ _)) _ (Nat.le_refl _)
  simp only [mergeOuterTagFlags, Option.getD_none]
  refine option_bind_eq_some (mergeBytes_encode (encStateUnderExtras x st) [] hsess_lt) ?_
  dsimp only
  refine option_map_eq_some ?_ rfl
  have hencSt : encStateUnderExtras x st =
      uint32Field 1 st.sessionVersion ++
      (bytesField 2 st.localIdentity.serialize ++
      (bytesField 3 ((st.remoteIdentity.map CryptoGames.LibsignalSession.IdentityKey.serialize).getD []) ++
      (bytesField 4 (CryptoGames.HMAC.keyToBytes32 st.rootKey) ++
      (uint32Field 5 st.previousCounter ++
      (msgField 6 (st.senderChain.map encSenderChain) ++
      ((st.receiverChains.map fun c => lenField 7 (encReceiverChain c)).flatten ++
      (msgField 9 (if st.pendingPreKey then some (encPendingPreKeyX x.pending) else none) ++
      (uint32Field 10 x.remoteRegistrationId ++
      (uint32Field 11 x.localRegistrationId ++
      (bytesField 13 x.aliceBaseKey ++
      (msgField 14 (if st.pendingPreKey then x.kyber.map encPendingKyberX else none) ++
      (bytesField 15 st.pqRatchetState ++ [])))))))))))) := by
    simp only [encStateUnderExtras, List.append_assoc, List.append_nil]
  rw [hencSt]
  refine (?_ : CryptoVerification.RecordCodecs.LoopsTo mergeTagFlags (false, false) _
      (st.pendingPreKey, st.pendingPreKey && x.kyber.isSome)) _ (Nat.le_refl _)
  refine loopsTo_uint32Field_id 1 (by decide) (by decide)
    (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
  refine loopsTo_bytesField_id 2 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h2_lt) rfl) ?_
  refine loopsTo_bytesField_id 3 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h3_lt) rfl) ?_
  refine loopsTo_bytesField_id 4 (by decide) (by decide)
    (fun _ => option_map_eq_some (mergeBytes_encode _ _ h4_lt) rfl) ?_
  refine loopsTo_uint32Field_id 5 (by decide) (by decide)
    (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
  refine loopsTo_msgField_step 6 (by decide) (by decide)
    (m' := (false, false))
    (fun v hv => option_map_eq_some (mergeBytes_encode _ _ (h6_lt v hv)) rfl)
    (fun _ => rfl) ?_
  refine loopsTo_receiverChains_id st.receiverChains h7_lt ?_
  cases hppk : st.pendingPreKey
  · simp only [Bool.false_eq_true, ↓reduceIte, msgField, List.nil_append, Bool.false_and]
    refine loopsTo_uint32Field_id 10 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_uint32Field_id 11 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_bytesField_id 13 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ _ h13_lt) rfl) ?_
    refine loopsTo_bytesField_id 15 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ [] h15_lt) rfl)
      (loopsTo_nil _ _)
  · simp only [↓reduceIte, msgField, Bool.true_and]
    refine loopsTo_lenField (m' := (true, false)) 9 (by decide) (by decide)
      (option_map_eq_some (mergeBytes_encode _ _ (h9_lt hppk)) rfl) ?_
    refine loopsTo_uint32Field_id 10 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_uint32Field_id 11 (by decide) (by decide)
      (option_map_eq_some (mergeUint32_encode _ _) rfl) ?_
    refine loopsTo_bytesField_id 13 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ _ h13_lt) rfl) ?_
    refine loopsTo_msgField_step 14 (by decide) (by decide)
      (m' := (true, x.kyber.isSome))
      (fun v hv => by
        cases hky : x.kyber with
        | none => simp [hky] at hv
        | some kp =>
          simp only [mergeTagFlags, Option.isSome_some]
          exact option_map_eq_some (mergeBytes_encode _ _ (h14_lt hppk v hv)) rfl)
      (fun hnone => by
        cases hky : x.kyber with
        | none => rfl
        | some kp => simp [hky] at hnone) ?_
    refine loopsTo_bytesField_id 15 (by decide) (by decide)
      (fun _ => option_map_eq_some (mergeBytes_encode _ [] h15_lt) rfl)
      (loopsTo_nil _ _)

/-- No `encodeRecordUnderExtras` output can have tag 9 (`pending_pre_key`) absent and tag 14
(`pending_kyber_pre_key`) present. -/
theorem encodeRecordUnderExtras_ne_of_sessionTagFlags
    {bs : HwBytes} (hlen : bs.length < 2 ^ 64)
    (hflags : sessionTagFlags bs = some (false, true))
    (x : RecordExtras) (g : GhostState HwBytes) :
    encodeRecordUnderExtras (fun _ => x) g ≠ bs := by
  intro heq
  have h1 := sessionTagFlags_encodeRecordUnderExtras x g (heq ▸ hlen)
  rw [heq, hflags] at h1
  cases hp : g.session.pendingPreKey <;> simp [hp] at h1

/-! ## Concrete 2-Call Inputs, Outcomes, and `ValidUoCall0Files` -/

/-- Call 1 stdout on the real 0-hook witness (`0x02`-tagged `SignalMessage`, ending in `00524f80f9a98221`). -/
def uoC1Out : HwBytes := uoSendOut

def uoInp0 : Inputs := ssInp0 Witnesses.UnackPrekeyOmittedCli.setup
def uoInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0

def uoOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def uoOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 uoC1Out (filesOf files1)

/-- Checks that `files0` uses valid `CliFilePath`s, remains `< 2^31` bytes per file after
scrubbing, and leaves a non-empty mutant session record at `aliceSessPath` whose protobuf fields
omit tag 9 (`pending_pre_key`) while carrying tag 14 (`pending_kyber_pre_key`). -/
def ValidUoCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) with
  | some rec_ =>
    !rec_.isEmpty && decide (rec_.length < 2 ^ 64) && (sessionTagFlags rec_ == some (false, true))
  | none => false

theorem validUoCall0Files_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true) : ∀ x ∈ files0, CliFilePath x.1 := by
  unfold ValidUoCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

theorem validUoCall0Files_scrub_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true) : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
  fun x hx => validUoCall0Files_cliFilePath h x (List.mem_of_mem_filter hx)

theorem validUoCall0Files_scrub_bounded {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true) : FilesBounded (filesOf (scrubList files0)) := by
  apply filesBounded_of_cliFilePaths (validUoCall0Files_scrub_cliFilePath h)
  unfold ValidUoCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validUoCall0Files_session_eval {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true) :
    ∃ rec_,
      cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) = some rec_ ∧
      rec_ ≠ [] ∧ rec_.length < 2 ^ 64 ∧ sessionTagFlags rec_ = some (false, true) := by
  unfold ValidUoCall0Files at h
  simp only [Bool.and_eq_true] at h
  have hrec := h.2
  cases hev : cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, beq_iff_eq] at hrec
    exact ⟨rec_, rfl, hrec.1.1, hrec.1.2, hrec.2⟩

private theorem filesOf_uoInp1_aliceSessPath {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true) :
    ∃ rec_,
      filesOf (uoInp1 files0).files aliceSessPath = some rec_ ∧
      rec_.length < 2 ^ 64 ∧ sessionTagFlags rec_ = some (false, true) := by
  obtain ⟨rec_, hev, _, hlen, hflags⟩ := validUoCall0Files_session_eval h
  have hExtra : ssCall1.extra = [(coinsFile, ssC1Coins)] := rfl
  have hfp : ∀ x ∈ scrubList files0 ++ [(coinsFile, ssC1Coins)], CliFilePath x.1 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact validUoCall0Files_scrub_cliFilePath h x h1
    · rw [List.mem_singleton] at h2; subst h2; decide +kernel
  have hnot_stdio : Arm64.normalizePath aliceSessPath ∉ stdioPaths.map Arm64.normalizePath := by
    decide +kernel
  have hnot_empty : (Arm64.normalizePath aliceSessPath).isEmpty = false := by
    decide +kernel
  have hne_coins : Arm64.normalizePath aliceSessPath ≠ Arm64.normalizePath coinsFile := by
    decide +kernel
  refine ⟨rec_, ?_, hlen, hflags⟩
  change filesOf (scrubList files0 ++ ssCall1.extra) aliceSessPath = some rec_
  rw [hExtra, cliFilesOf_eq_evalAt hfp]
  simp only [hnot_stdio, ↓reduceIte, hnot_empty, Bool.false_eq_true]
  unfold cliEvalAt
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  change cliStepAt (Arm64.normalizePath aliceSessPath)
      (cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0))
      (coinsFile, ssC1Coins) = some rec_
  rw [hev]
  unfold cliStepAt
  simp [hne_coins]

private theorem not_filesOf_pqSend_eq_some_of_tagFlags (P : PEParams) (st : PqParty)
    (coins : HwBytes) {rec_ : HwBytes}
    (hlen : rec_.length < 2 ^ 64) (hflags : sessionTagFlags rec_ = some (false, true))
    (hf : filesOf (encodeDir P st ++ [] ++ [(coinsFile, coins)]) aliceSessPath = some rec_) :
    False := by
  have hreg : RegularFileList (encodeDir P st ++ [] ++ [(coinsFile, coins)]) :=
    ((regularFileList_encodeDir P st).append RegularFileList.nil).append
      (regularFileList_coins coins)
  obtain ⟨f, hmem, hnorm, hval⟩ := mem_of_filesOf_eq_some hreg hf
  have hnormSess : Arm64.normalizePath aliceSessPath =
      ["sessions", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] := by decide
  rw [hnormSess] at hnorm
  simp only [List.append_nil, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hdir | rfl
  · unfold encodeDir at hdir
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hdir
    rcases hdir with rfl | rfl | rfl | h | h | h | h | h | h
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · dsimp only at hnorm; exact absurd (congrArg List.head? hnorm) (by decide)
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some k =>
        simp only [hp, List.mem_singleton] at h; subst h; dsimp only at hnorm
        cases hp2 : st.party <;> (rw [hp2] at hnorm; exact absurd (congrArg List.head? hnorm) (by decide))
    · cases hs : st.session with
      | none => simp [hs] at h
      | some xg =>
        rcases xg with ⟨x, g⟩
        simp only [hs, List.mem_singleton] at h; subst h; dsimp only at hval
        exact encodeRecordUnderExtras_ne_of_sessionTagFlags hlen hflags x g hval
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
        simpa [signedPreKeyFile] using
          normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (oneTimePreKeyFile i) =
          ["one-time-pre-keys", toString i.toNat] := by
        simpa [oneTimePreKeyFile] using
          normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hn : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [oneTimeKyberPreKeyFile] using
          normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only at hnorm; rw [hn] at hnorm
      exact absurd (List.cons.inj hnorm).1 (by decide)
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hn : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [lastResortKyberPreKeyFile] using
            normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        dsimp only at hnorm; rw [hn] at hnorm
        exact absurd (List.cons.inj hnorm).1 (by decide)
      · have hn : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using
            normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        dsimp only at hnorm; rw [hn] at hnorm
        exact absurd (List.cons.inj hnorm).1 (by decide)
  · dsimp only at hnorm
    exact absurd (congrArg List.head? hnorm) (by decide)

/-! ## `RealHooksAgreeOnInput` Guards -/

private theorem uoInp0_eq_hbInp0 : uoInp0 = hbInp0 := by rfl_kernel

/-- Call 0 (`init`) agrees with `realCliHooks`: its input is identical to `hbInp0`. -/
theorem realHooksAgreeOnInput_uoInp0 : RealHooksAgreeOnInput compHooks0 uoInp0 :=
  uoInp0_eq_hbInp0 ▸ realHooksAgreeOnInput_hbInp0

/-- Call 1 (`send`) vacuously agrees with `realCliHooks` under any `W : CliHooks`, because the
mutant session file in `files0` omits tag 9 (`pending_pre_key`) while carrying tag 14
(`pending_kyber_pre_key`), which no `encodeRecordUnderExtras` output can produce. -/
theorem realHooksAgreeOnInput_uoInp1 (W : CliHooks) {files0 : List (String × HwBytes)}
    (hValid0 : ValidUoCall0Files files0 = true) :
    RealHooksAgreeOnInput W (uoInp1 files0) := by
  obtain ⟨rec_, hfRec, hlen, hflags⟩ := filesOf_uoInp1_aliceSessPath hValid0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st cmd extra coins stdin _ hcmd heq
    cases cmd with
    | init _ _ =>
      have h0 : (some "send" : Option String) = some "init" := congrArg List.head? heq.1
      nomatch h0
    | recv _ =>
      have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? heq.1
      nomatch h0
    | keygen _ _ =>
      have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? heq.1
      nomatch h0
    | send _ =>
      subst hcmd
      exact False.elim (not_filesOf_pqSend_eq_some_of_tagFlags ⟨W.C, W.Q⟩ st coins hlen hflags
        ((heq.2.2.2 aliceSessPath).symm.trans hfRec))
  · intro _ _ _ _ _ _ _ _ heq
    have h0 : (some "send" : Option String) = some "init" := congrArg List.head? heq.1
    nomatch h0
  · intro st m coins _ _ heq
    exact False.elim (not_filesOf_pqSend_eq_some_of_tagFlags ⟨W.C, W.Q⟩ st coins.toList hlen hflags
      ((heq.2.2.2 aliceSessPath).symm.trans hfRec))
  · intro _ _ _ _ _ heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? heq.1
    nomatch h0
  · intro _ _ _ _ _ _ _ _ heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? heq.1
    nomatch h0
  · intro _ _ _ _ _ _ _ _ _ _ _ heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? heq.1
    nomatch h0

/-! ## Turn-Transition Helpers & 2-Call `ImplHalf` Assembly -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem ssInp0_eq_mkInp (w : PQXDHSpqrSetup) :
    ssInp0 w = mkInp (ssCall0 w) (ssAliceBaseFiles w) := by
  simp [ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_eq_mkTurn (w : PQXDHSpqrSetup)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) :
    CliTurn.init (initDirs compI0 (compRecordsI0 w)) =
      mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsI0 w).alice = "alice" from rfl,
    show (compRecordsI0 w).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa
    simp [commonFiles_alice_eq_ssAliceBaseFiles w]
  · by_cases hpb : p = "bob"
    · subst hpb
      simp [hpa, bobFiles_eq_ssBobBaseFiles w hSpk hKpk]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {w : PQXDHSpqrSetup} {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (compRecordsI0 w) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with
          | .send _ => (DY.Libsignal.Composed.Refinement.sentBody out).toList
          | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

private theorem validUoCall0Files_alice_records_ne_none {files0 : List (String × HwBytes)}
    (h : ValidUoCall0Files files0 = true)
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    ({ dirs := fun q => if q = "alice" then filesOf (scrubList files0)
                        else if q = "bob" then bDir else fun _ => none
       sent, bobOff } : CliTurn).records r "alice" ≠ none := by
  have hsp : DY.Libsignal.Composed.Refinement.Cli.sessionPathOf r "alice" = aliceSessPath := by
    simp [DY.Libsignal.Composed.Refinement.Cli.sessionPathOf,
      DY.Libsignal.Composed.Refinement.Cli.peerOf,
      DY.Libsignal.Composed.Refinement.Cli.peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : Arm64.normalizePath aliceSessPath ∉ stdioPaths.map Arm64.normalizePath := by
    decide +kernel
  have hnot_empty : (Arm64.normalizePath aliceSessPath).isEmpty = false := by
    decide +kernel
  have hf : filesOf (scrubList files0) aliceSessPath =
      cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) := by
    rw [cliFilesOf_eq_evalAt (validUoCall0Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  obtain ⟨rec_, hev, hne, _, _⟩ := validUoCall0Files_session_eval h
  unfold CliTurn.records
  simp only [↓reduceIte, hsp, hf, hev]
  simpa using hne

private theorem uoBundle_blob_eq :
    bundleBlob (ssBundle Witnesses.UnackPrekeyOmittedCli.setup) = bundleFast := by
  decide +kernel

/-- Direct-ELF pinned `ImplHalf` for `UnackPrekeyOmittedCli` from two concrete CLI runs (`init`
followed by `send`). -/
theorem impl_half_pinned_of_two_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidUoCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs uoInp0 = some (uoOut0 files0))
    (hRun1 : cliRunElf H addrs (uoInp1 files0) = some (uoOut1 files1)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Witnesses.UnackPrekeyOmittedCli.setup)
      H Witnesses.UnackPrekeyOmittedCli.trace := by
  let w := Witnesses.UnackPrekeyOmittedCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hTor : Symbolic.BugInjection.TorsionShiftsRecorded compI0 w.torsionShifts :=
    fun _ h => nomatch h
  have hSpkId : w.spkId = 7 := rfl
  have hKpkId : w.kpkId = 9 := rfl
  have hFits := cliSetupMatchesPinned_compI0_of_plausible w hPlaus hTor rfl
  have hwf := compRecordsI0_wf_of_plausible w hPlaus rfl
  refine ⟨(compI0, compHooks0), compRecordsI0 w, hFits, ⟨hFits.2.1, hFits.2.2, rfl, rfl⟩, ?_, ?_⟩
  · rw [← uoEvents_eq]
    have hHonBun : HonestBundleDir compI0 (compRecordsI0 w) (ssBundle w) := by
      rw [← honestPublicBundle_eq_ssBundle w]
      exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold hwf
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact commonFiles_alice_cliFilePath compI0 (compRecordsI0 w)
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath compI0 (compRecordsI0 w))
        (commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_eq_mkTurn w hSpkId hKpkId]
    have hVal0 : ValidCall compI0 (compRecordsI0 w) t0 (ssCall0 w) := by
      have hNoSess0 : t0.records (compRecordsI0 w) "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_eq_mkTurn w hSpkId hKpkId]
        exact initDirs_alice_no_session compI0 (compRecordsI0 w)
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") uoInp0 := by
      change InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w)
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
            exact commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, uoBundle_blob_eq, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after (compRecordsI0 w) (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn (w := w) rfl,
        scrub_filesOf_eq_filesOf_scrubList (validUoCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall compI0 (compRecordsI0 w) t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen,
        validUoCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validUoCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (uoInp1 files0) := by
      change InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0)
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validUoCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidUoCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, uoC1Out)) = evSend uoSendOut := by
      unfold runEventOf runInput ssCall1 evSend uoC1Out
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins]
      rfl
    unfold uoEvents
    rw [← hEv0, ← hEv1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0
      ⟨hRun0, realHooksAgreeOnInput_uoInp0⟩ ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1
      ⟨hRun1, realHooksAgreeOnInput_uoInp1 compHooks0 hValid0⟩ ?_
    exact CliTraces.done _
  · rw [← uoEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.ImplTrace
