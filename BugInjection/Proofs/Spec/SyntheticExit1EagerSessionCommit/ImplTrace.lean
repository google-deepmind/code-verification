/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import LibsignalBinary.Specifications.RecordCodecs.Proto
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Direct-ELF 4-Call CLI Implementation Trace Builder for `Exit1EagerSessionCommitCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesReal Witnesses.Exit1EagerSessionCommitCli.setup` on any
`H : Arm64.Process.ElfImage` under `elfRel` (with zero `RealHooksAgreeOnInput` obligations)
to four `cliRunElf H addrs` call outcomes (`eescInp0`, `eescInp1`, `eescInp2`, `eescInp3` →
`eescOut0`, `eescOut1`, `eescOut2` with `exit = 1`, `eescOut3`), validated by `ValidCall0Files`,
`ValidCall1Files`, and `ValidCall2Files`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace

open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes protoSignalCodec)
open CryptoVerification.RecordCodecs (decodeFieldsLoop)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome cliRunElf filesOf partyDirs stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest ProtocolSetup parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
   InputsFor PreKeyNoMatch ValidCall aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles
   elfRel initDirs peerNameOf peerOf realCliHooks runEventOf runInput scrub sessionPathOf)
open Symbolic.BugInjection (CliSetupMatchesReal cliCompShapeReal hexBytes)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (RealPubKeysMatchTable after_alice_mkTurn_real bobFiles_real_eq cliSetupMatchesReal_of_plausible
   commonFiles_alice_real_eq compRecordsReal compRecordsReal_wf_of_plausible
   honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn realAliceBaseFiles_eq_ssAliceBaseFiles
   realBobBaseFiles_eq_ssBobBaseFiles realBundle_eq_ssBundle realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (bundleFast sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evSend nil_eq_hexBytes rngMsg39)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files canonicalPreKey_head_ne_whisper canonicalPreKey_of_check
   checkCanonicalPreKey checkRecvStdinBounded cliCoins0_eq_ssC0Coins hbBundle_blob_eq
   invertsGuarded_of_noInverts mkInp mkTurn ptB_eq_ssC1Pt cB_eq_ssC1Coins rngMsg39_eq_ssC2Coins
   scrubList scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out
   ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins
   ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 stdinBounded_recv_of_check
   validCall0Files_alice_records_ne_none validCall0Files_cliFilePath validCall0Files_scrub_bounded
   validCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept (hexDigit hexBytes_ofList)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit
  (ev0 ev1 ev2Rej ev3BobSend trace_eq_evs)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   cliEvalAt cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
   commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
   honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
   initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)

/-! ## Fast Pre-Elaborated Witness Byte Slices (`eescC2Msg`, `eescC3Coins`, `eescC3Out`) -/

section FastWitnessBytes

attribute [local irreducible] Symbolic.BugInjection.hexBytes

def rawC2Msg : HwBytes := ev2Rej.input
def rawC3Coins : HwBytes := ev3BobSend.coins
def rawC3Out : HwBytes :=
  match ev3BobSend.exit with
  | some (_, out) => out
  | none => []

local elab "eesc_chars_of_hex_def" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "expected hexBytes <strVal>, got {sLit}"

local elab "eesc_str_of_hex_def" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def eescC2Chars : List Char := eesc_chars_of_hex_def rawC2Msg
private theorem rawC2Msg_eq_hex : rawC2Msg = hexBytes (eesc_str_of_hex_def rawC2Msg) := rfl
private theorem rawC2Msg_str_eq : (eesc_str_of_hex_def rawC2Msg) = String.ofList eescC2Chars := rfl
def eescC2Msg : HwBytes := hexBytes.go hexDigit eescC2Chars

private theorem rawC2Msg_eq_fast : rawC2Msg = eescC2Msg := by
  change rawC2Msg = hexBytes.go hexDigit eescC2Chars
  rw [rawC2Msg_eq_hex, rawC2Msg_str_eq, hexBytes_ofList]

def eescC3CoinsChars : List Char := eesc_chars_of_hex_def rawC3Coins
private theorem rawC3Coins_eq_hex : rawC3Coins = hexBytes (eesc_str_of_hex_def rawC3Coins) := rfl
private theorem rawC3Coins_str_eq :
    (eesc_str_of_hex_def rawC3Coins) = String.ofList eescC3CoinsChars := rfl
def eescC3Coins : HwBytes := hexBytes.go hexDigit eescC3CoinsChars

private theorem rawC3Coins_eq_fast : rawC3Coins = eescC3Coins := by
  change rawC3Coins = hexBytes.go hexDigit eescC3CoinsChars
  rw [rawC3Coins_eq_hex, rawC3Coins_str_eq, hexBytes_ofList]

def eescC3OutChars : List Char := eesc_chars_of_hex_def rawC3Out
private theorem rawC3Out_eq_hex : rawC3Out = hexBytes (eesc_str_of_hex_def rawC3Out) := rfl
private theorem rawC3Out_str_eq :
    (eesc_str_of_hex_def rawC3Out) = String.ofList eescC3OutChars := rfl
def eescC3Out : HwBytes := hexBytes.go hexDigit eescC3OutChars

private theorem rawC3Out_eq_fast : rawC3Out = eescC3Out := by
  change rawC3Out = hexBytes.go hexDigit eescC3OutChars
  rw [rawC3Out_eq_hex, rawC3Out_str_eq, hexBytes_ofList]

end FastWitnessBytes

/-! ## Concrete 4-Call Inputs and Outcomes -/

/-- Bob's session path written without `toString` so `Arm64.normalizePath` reduces in the kernel. -/
def bobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

def eescCall3 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := ssC1Pt
  coins := eescC3Coins

def eescInp0 : Inputs := ssInp0 Witnesses.Exit1EagerSessionCommitCli.setup
def eescInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
def eescInp2 : Inputs := ssInp2 Witnesses.Exit1EagerSessionCommitCli.setup eescC2Msg ssC2Coins
def eescInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ eescCall3.extra
  stdin := ssC1Pt

def eescOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def eescOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
/-- Call 2 exits with status `1`, empty stdout, and eagerly persisted files `files2`. -/
def eescOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 1 [] (filesOf files2)
def eescOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 eescC3Out (filesOf files3)

/-! ## Protobuf Tag-7 (`receiver_chains`) Wire Scanner & `ValidCall2Files` -/

/-- Scans `SessionStructure` protobuf fields, returning `true` iff any tag-`7` (`receiver_chains`)
field occurs. -/
def mergeHasTag7 (acc : Bool) (tag : Nat) (wt : WireType) (bs : HwBytes) :
    Option (Bool × HwBytes) :=
  match wt with
  | .varint => (decodeVarint bs).map fun (_, r) => (acc || (tag == 7), r)
  | .lengthDelimited => (mergeBytes wt bs).map fun (_, r) => (acc || (tag == 7), r)
  | _ => none

/-- Outer `RecordStructure` decoder extracting field `1` (`current_session`) and running
`mergeHasTag7`. -/
def mergeOuterTag7 (_acc : Option Bool) (tag : Nat) (wt : WireType) (bs : HwBytes) :
    Option (Option Bool × HwBytes) :=
  match tag with
  | 1 => (mergeBytes wt bs).bind fun (inner, rest) =>
      (decodeFieldsLoop mergeHasTag7 inner.length false inner).map fun b => (some b, rest)
  | _ => none

/-- Returns `some b` where `b = true` iff the encoded `RecordStructure`'s `current_session` contains
at least one tag-`7` (`receiver_chains`) field. -/
def sessionHasTag7 (bs : HwBytes) : Option Bool :=
  (decodeFieldsLoop mergeOuterTag7 bs.length none bs).join

/-- Decidable check on Bob's post-Call-2 directory snapshot (`files2`):
1. Every entry uses a valid `CliFilePath`.
2. Every scrubbed entry is `< 2^31` bytes.
3. `bobSessPath` is present and non-empty (retaining `sessionHasTag7 rec_ == some false` so
   `Files.eescFiles2_valid` remains definitionally identical). -/
def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) with
  | some rec_ => !rec_.isEmpty && (sessionHasTag7 rec_ == some false)
  | none => false

/-! ## `ValidCall2Files` Unpacking & Call 2 `PqFromHonest` Guard -/

private theorem validCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidCall2Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) := by
  apply filesBounded_of_cliFilePaths (validCall2Files_scrub_cliFilePath h)
  unfold ValidCall2Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall2Files_session_props {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) :
    ∃ rec_, cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) = some rec_ ∧
      rec_ ≠ [] ∧ sessionHasTag7 rec_ = some false := by
  unfold ValidCall2Files at h
  simp only [Bool.and_eq_true] at h
  have hrec := h.2
  cases hev : cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at hrec
    exact ⟨rec_, rfl, hrec.1, hrec.2⟩

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem sessionFile_aliceUuid_eq :
    CryptoVerification.SignalSession.sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [CryptoVerification.SignalSession.sessionFile, CryptoVerification.SignalSession.Address.text,
    aliceUuid, bobSessPath, nat_repr_one]

private theorem validCall2Files_bob_records_ne_none {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (scrubList files2)) sent bobOff).records r "bob" ≠ none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hnot_stdio : Arm64.normalizePath bobSessPath ∉ stdioPaths.map Arm64.normalizePath := by
    decide +kernel
  have hnot_empty : (Arm64.normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files2) bobSessPath =
      cliEvalAt (Arm64.normalizePath bobSessPath) none (scrubList files2) := by
    rw [cliFilesOf_eq_evalAt (validCall2Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  obtain ⟨rec_, hrec_eq, hne, _⟩ := validCall2Files_session_props h
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hrec_eq, hne, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem eescBundle_blob_eq :
    bundleBlob (ssBundle Witnesses.Exit1EagerSessionCommitCli.setup) = bundleFast :=
  hbBundle_blob_eq

private def eescPqRatchetMatches : Bool :=
  match sentBody sentWireFast, parsePreKeyWire eescC2Msg with
  | some b0, some q =>
    match SignalMessage.tryFrom protoSignalCodec b0,
          SignalMessage.tryFrom protoSignalCodec q.message with
    | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
    | _, _ => false
  | _, _ => false

private theorem eescPqRatchetMatches_ok : eescPqRatchetMatches = true := by
  decide +kernel

private theorem eesc_pqFromHonest :
    ∀ q, parsePreKeyWire eescC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message := by
  intro q hq
  have hok := eescPqRatchetMatches_ok
  unfold eescPqRatchetMatches at hok
  rw [hq] at hok
  cases hsb : sentBody sentWireFast with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok
    dsimp only at hok
    cases hm0 : SignalMessage.tryFrom protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : SignalMessage.tryFrom protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm
        injection hm with hm_eq
        subst hm_eq
        refine ⟨b0, ?_, m0, hm0, hpq⟩
        rw [sentWireBytes_eq]
        change b0 ∈ (sentBody sentWireFast).toList
        rw [hsb]
        exact List.mem_singleton_self b0

/-! ## Turn Transition and Event Equality Helpers -/

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem ssInp0_eq_mkInp (w : Symbolic.BugInjection.PQXDHSpqrSetup) :
    ssInp0 w = mkInp (ssCall0 w) (ssAliceBaseFiles w) := by
  simp [ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp2_eq_mkInp (w : Symbolic.BugInjection.PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem eescInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    eescInp3 files2 = mkInp eescCall3 (scrubList files2) := by
  simp [eescInp3, mkInp, eescCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

open Classical in
private theorem after_bob_exit1_mkTurn_real {r : ProtocolSetup}
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    (hp : c.party = "bob") :
    (mkTurn aDir bDir sent false).after r c 1 out outDir =
      mkTurn aDir (scrub outDir) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (1 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :=
    fun ⟨h10, _⟩ => by cases h10
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (1 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

private theorem evInit_eq_ev0 : evInit = ev0 := by
  unfold evInit ev0 Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli.trace
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex, nil_eq_hexBytes]
  rfl

private theorem evSend_eq_ev1 : evSend = ev1 := by
  unfold evSend ev1 Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli.trace
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.ptB_eq_hex,
      Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.cB_eq_hex,
      Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.sentWireBytes_eq_hex]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem eesc_ev2_eq :
    runEventOf (ssCall2 eescC2Msg ssC2Coins) (some (1, [])) = ev2Rej := by
  unfold runEventOf runInput ssCall2
  change { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, input := eescC2Msg, coins := ssC2Coins,
           exit := some (1, []) } = ev2Rej
  rw [← rawC2Msg_eq_fast, ← rngMsg39_eq_ssC2Coins, nil_eq_hexBytes]
  rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem eesc_ev3_eq :
    runEventOf eescCall3 (some (0, eescC3Out)) = ev3BobSend := by
  unfold runEventOf runInput eescCall3
  change { party := "bob", cmd := .send ⟨aliceUuid, 1⟩, input := ssC1Pt, coins := eescC3Coins,
           exit := some (0, eescC3Out) } = ev3BobSend
  rw [← ptB_eq_ssC1Pt, Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.ptB_eq_hex,
      ← rawC3Coins_eq_fast, ← rawC3Out_eq_fast]
  rfl

/-! ## Top-Level Real-Primitive Direct-ELF 4-Call `ImplHalf` Builder -/

/-- Real-primitive direct-ELF `ImplHalf` for `Exit1EagerSessionCommitCli` under `elfRel` from
four concrete CLI runs (`alice init`, `alice send`, `bob recv` exiting `1` with eagerly persisted
session `files2`, and `bob send` on `files2` exiting `0`). -/
theorem impl_half_real_of_four_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs eescInp0 = some (eescOut0 files0))
    (hRun1 : cliRunElf H addrs (eescInp1 files0) = some (eescOut1 files1))
    (hRun2 : cliRunElf H addrs eescInp2 = some (eescOut2 files2))
    (hRun3 : cliRunElf H addrs (eescInp3 files2) = some (eescOut3 files3)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal Witnesses.Exit1EagerSessionCommitCli.setup)
      H Witnesses.Exit1EagerSessionCommitCli.trace := by
  let w := Witnesses.Exit1EagerSessionCommitCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable w := realPubKeysMatchTable_hb
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hFits := cliSetupMatchesReal_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles w :=
      (bobFiles_real_eq hPlaus hReal rfl rfl rfl).trans (realBobBaseFiles_eq_ssBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← hBobEq]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf rfl x h2
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
    -- Call 0: alice init
    have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, DY.Libsignal.Composed.Refinement.Cli.StdinBounded, BobCallAllowed,
        ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") eescInp0 := by
      change InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w)
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      rw [← evInit_eq_ev0]
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, eescBundle_blob_eq, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
      rfl
    -- Call 1: alice send
    have hVal1 : ValidCall interp r t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, DY.Libsignal.Composed.Refinement.Cli.StdinBounded, BobCallAllowed,
        ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (eescInp1 files0) := by
      change InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0)
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = ev1 := by
      rw [← evSend_eq_ev1]
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles w))
      (sentBody ssC1Out).toList false
    have hAfter1 : t1.after r ssCall1 0 ssC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real rfl rfl
    -- Call 2: bob recv (exit 1)
    have hCanon : checkCanonicalPreKey eescC2Msg = true := by decide +kernel
    have hStdin2 : checkRecvStdinBounded eescC2Msg = true := by decide +kernel
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 (ssCall2 eescC2Msg ssC2Coins) := by
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hHeadNe := canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, ?_⟩⟩
      intro q hq
      have hPq2' := eesc_pqFromHonest q hq
      rw [sentWireSS_eq_ssC1Out] at hPq2'
      exact hPq2'
    have hInp2 : InputsFor (ssCall2 eescC2Msg ssC2Coins) (t2.dirs "bob") eescInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      change InputsFor (ssCall2 eescC2Msg ssC2Coins) (filesOf (ssBobBaseFiles w))
        (ssInp2 w eescC2Msg ssC2Coins)
      rw [ssInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall2 eescC2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    let t3 := mkTurn (scrub (filesOf files1)) (filesOf (scrubList files2))
      (sentBody ssC1Out).toList false
    have hAfter2 : t2.after r (ssCall2 eescC2Msg ssC2Coins) 1 [] (filesOf files2) = t3 := by
      rw [after_bob_exit1_mkTurn_real rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall2Files_cliFilePath hValid2)]
    -- Call 3: bob send (exit 0) on eagerly persisted files2
    have hVal3 : ValidCall interp r t3 eescCall3 := by
      have hc3Len : eescC3Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      have hsentLen : (sentBody ssC1Out).toList.length < 2 ^ 32 - 1 := by
        cases sentBody ssC1Out <;> simp
      have hpeerB : peerOf r "bob" = ⟨aliceUuid, 1⟩ := by
        simp [peerOf, peerNameOf, show r.alice = "alice" from rfl, hba]
      dsimp only [ValidCall, DY.Libsignal.Composed.Refinement.Cli.StdinBounded, BobCallAllowed,
        eescCall3, t3]
      exact ⟨hc3Len, hptLen, by simpa [mkTurn, hba] using validCall2Files_scrub_bounded hValid2,
        (fun h => nomatch h), Or.inr rfl, hpeerB.symm, rfl, hsentLen,
        validCall2Files_bob_records_ne_none hValid2 rfl (scrub (filesOf files1))
          (sentBody ssC1Out).toList false⟩
    have hInp3 : InputsFor eescCall3 (t3.dirs "bob") (eescInp3 files2) := by
      dsimp only [t3, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [eescInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths eescCall3 (scrubList files2)
        (validCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid2; unfold ValidCall2Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change eescC3Coins.length < 2 ^ 31; decide +kernel)
    change CliTraces (elfRel H)
      interp r t0 Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.trace
    rw [trace_eq_evs, ← hEv0, ← hEv1, ← eesc_ev2_eq, ← eesc_ev3_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    rw [hAfter2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 ?_
    exact CliTraces.done _
  · exact invertsGuarded_of_noInverts rfl

end Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace
