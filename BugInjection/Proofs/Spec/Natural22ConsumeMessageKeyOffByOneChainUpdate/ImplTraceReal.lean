/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof -- proof-setup: allow-public-import
import Symbolic.Specifications.Concrete.SessionRecord
import Symbolic.Specifications.Concrete.SessionRecordDecidable
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Direct-ELF 4-Call + 2-Leak CLI Implementation Trace Builder for `N22`

Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace` on any
`H : Arm64.Process.ElfImage` to four `cliRunElf H addrs` outcomes (`n22Inp0`, `n22Inp1 files0`,
`n22Inp2`, `n22Inp3 files2` -> `n22Out0..3`) validated by `ValidRealCall0Files` and
`ValidRealCall2Files`, with zero `RealHooksAgreeOnInput` or `sameCliEval` obligations.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.ImplTraceReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (normalizePath)
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome cliRunElf filesOf partyDirs sessionFile stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Rust (recordBytes)
open DY.Libsignal.Rust.DecodeRecord (decodeRecordRaw)
open DY.Libsignal.Composed.Refinement
  (PqFromHonest ProtocolSetup parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
   InputsFor LeaksFrom PreKeyNoMatch StdinBounded ValidCall aliceUuid bobPreKeyFiles bundleBlob
   commonFiles initDirs peerNameOf peerOf realCliHooks runEventOf runInput scrub sessionPathOf)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files after_alice_mkTurn_real bobFiles_real_eq
   cliSetupMatchesRealPinned_of_plausible commonFiles_alice_real_eq compRecordsReal
   compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn
   realAliceBaseFiles_eq_ssAliceBaseFiles realBobBaseFiles_eq_ssBobBaseFiles realBundle_eq_ssBundle
   realPubKeysMatchTable_hb ssInp0_eq_mkInp ssInp1_eq_mkInp ssInp2_eq_mkInp
   validRealCall0Files_alice_records_ne_none validRealCall0Files_cliFilePath
   validRealCall0Files_of_validCall0Files validRealCall0Files_scrub_bounded
   validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins checkRecvStdinBounded
   cliCoins0_eq_ssC0Coins hbBundle_blob_eq invertsGuarded_of_noInverts mkInp mkTurn ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins scrubList scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out
   ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins ssC2Out
   ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real (hbSetup)
open Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
  (n22LeakKey1 n22LeakKey1Fast n22LeakKey1_eq_fast n22LeakSpqr n22LeakSpqrFast
   n22LeakSpqr_eq_fast n22PrefixEvents n22Setup n22StopCoinsFast n22StopCoins_eq_fast n22StopEv
   n22SuffixEvents n22Trace n22Trace_eq)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath cliEvalAt
   cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
   commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
   honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
   initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)

/-- Session path of Bob's peer (Alice) inside Bob's CLI directory. -/
@[expose] def bobSessPath : String :=
  "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

@[expose] def n22Call3 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := []
  coins := n22StopCoinsFast

@[expose] def n22Inp0 : Inputs := ssInp0 n22Setup
@[expose] def n22Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n22Inp2 : Inputs := ssInp2 n22Setup sentWireFast ssC2Coins

@[expose] def n22Inp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ n22Call3.extra
  stdin := []

@[expose] def n22Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n22Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n22Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2
@[expose] def n22Out3 (files3 : List (String × HwBytes)) : Outcome := .exited 1 [] (filesOf files3)

/-- Validates Bob's mutated Call 2 output files (`files2`) under `elfRel`: valid paths,
`< 2^31` scrubbed file bounds, and canonical `recordBytes` decoding containing both
`n22LeakKey1Fast` in `receiverChains[*].chainKey` and `n22LeakSpqrFast` in `pqRatchetState`. -/
@[expose] def ValidRealCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
   | some rec_ =>
     let rr := decodeRecordRaw rec_
     !rec_.isEmpty &&
     (rec_ == recordBytes rr) &&
     rr.current.receiverChains.any (fun rc =>
       match rc.chainKey with
       | some ck => ck.2 == n22LeakKey1Fast
       | none => false) &&
     (n22LeakSpqrFast == rr.current.pqRatchetState)
   | none => false)

@[expose] def ValidRealCall3Files (_files3 : List (String × HwBytes)) : Bool := true

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_eq_hb : CliSetupMatchesRealPinned n22Setup = CliSetupMatchesRealPinned hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n22Inp0_eq_hb : n22Inp0 = ssInp0 hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n22Inp2_eq_hb : n22Inp2 = ssInp2 hbSetup sentWireFast ssC2Coins := rfl

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem sessionFile_aliceUuid_eq : sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, aliceUuid, bobSessPath,
    nat_repr_one]

private theorem validRealCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidRealCall2Files at h
  simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validRealCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validRealCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validRealCall2Files_scrub_len {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : ∀ x ∈ scrubList files2, x.2.length < 2 ^ 31 := by
  unfold ValidRealCall2Files at h
  simp only [Bool.and_eq_true] at h
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validRealCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) :=
  filesBounded_of_cliFilePaths
    (validRealCall2Files_scrub_cliFilePath h)
    (validRealCall2Files_scrub_len h)

private theorem validRealCall2Files_leaksFrom {r : ProtocolSetup}
    (ha : r.alice = "alice") {files2 : List (String × HwBytes)}
    (h : ValidRealCall2Files files2 = true) (aDir : DirectorySnapshot) (sent : List HwBytes) :
    LeaksFrom r (mkTurn aDir (filesOf (scrubList files2)) sent false)
      [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)] := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hnot_stdio : normalizePath bobSessPath ∉ List.map normalizePath stdioPaths := by
    decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files2) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (scrubList files2) := by
    rw [cliFilesOf_eq_evalAt (validRealCall2Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  have hval := h
  unfold ValidRealCall2Files at hval
  simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true] at hrec
    obtain ⟨⟨⟨hne, hcanon⟩, hany⟩, hspqr⟩ := hrec
    have hne' : rec_ ≠ [] := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
      exact hne
    have hcanon' : rec_ = recordBytes (decodeRecordRaw rec_) := beq_iff_eq.mp hcanon
    have hspqr' : n22LeakSpqr = (decodeRecordRaw rec_).current.pqRatchetState :=
      n22LeakSpqr_eq_fast.trans (beq_iff_eq.mp hspqr)
    obtain ⟨rc, hrc_mem, hrc_ok⟩ := List.any_eq_true.mp hany
    rcases hck : rc.chainKey with _ | ck
    · simp [hck] at hrc_ok
    · simp only [hck, beq_iff_eq] at hrc_ok
      have hck_eq : n22LeakKey1 = ck.2 := n22LeakKey1_eq_fast.trans hrc_ok.symm
      have hrecord_eq :
          (mkTurn aDir (filesOf (scrubList files2)) sent false).records r "bob" =
            some (recordBytes (decodeRecordRaw rec_)) := by
        unfold CliTurn.records mkTurn
        simp only [hba, ↓reduceIte, hsp, hf, hev]
        split
        · exact absurd ‹_› hne'
        · exact congrArg some hcanon'
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨"bob", n22LeakKey1, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq, ?_⟩), rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨rc, hrc_mem, Or.inr (Or.inl ⟨ck, hck, hck_eq⟩)⟩))
      · refine ⟨"bob", n22LeakSpqr, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq, ?_⟩), rfl⟩
        exact Or.inr (Or.inr (Or.inr hspqr'))

private theorem hbBobBaseFiles_no_session {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (ssBobBaseFiles hbSetup)) sent bobOff).records r "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hfp : ∀ x ∈ ssBobBaseFiles hbSetup, CliFilePath x.1 := by
    have hall : ((ssBobBaseFiles hbSetup).all fun f => decide (CliFilePath f.1)) = true := by
      decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hnot_stdio : normalizePath bobSessPath ∉ List.map normalizePath stdioPaths := by
    decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (ssBobBaseFiles hbSetup) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (ssBobBaseFiles hbSetup) := by
    rw [cliFilesOf_eq_evalAt hfp]
    simp [hnot_stdio, hnot_empty]
  have hev : cliEvalAt (normalizePath bobSessPath) none (ssBobBaseFiles hbSetup) = none := by
    decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hev]

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

open Classical in
private theorem after_bob_mkTurn_real {r : ProtocolSetup}
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    (hp : c.party = "bob")
    (hno : ¬ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :
    (mkTurn aDir bDir sent false).after r c 0 out outDir =
      mkTurn aDir (scrub outDir)
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :=
    fun ⟨_, h⟩ => hno h
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  have hba : ("bob" : String) ≠ "alice" := by decide
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqb : q = "bob"
  · subst hqb; simp [hba]
  · by_cases hqa : q = "alice" <;> simp [hqb, hqa]

private theorem n22Inp3_eq_mkInp (files2 : List (String × HwBytes)) :
    n22Inp3 files2 = mkInp n22Call3 (scrubList files2) := by
  simp [n22Inp3, mkInp, n22Call3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem sentWireFast_head_ne_whisper : sentWireFast.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem sentWireFast_pqFromHonest :
    ∀ q, parsePreKeyWire sentWireFast = some q →
      PqFromHonest (sentBody ssC1Out).toList q.message := by
  intro q hq m hm
  have hout_eq : ssC1Out = sentWireFast := by
    rw [← sentWirePlant_eq_ssC1Out, sentWireBytes_eq]; rfl
  have hsb : sentBody ssC1Out = some q.message := by
    rw [hout_eq]
    cases hout : sentWireFast with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne : t ≠ wireWhisperTag := by
        have h := sentWireFast_head_ne_whisper
        rw [hout] at h
        intro he; exact h (congrArg some he)
      unfold sentBody
      simp only [hne, ↓reduceIte]
      change (parsePreKeyWire (t :: body)).map (·.message) = some q.message
      rw [← hout, hq]
      rfl
  refine ⟨q.message, ?_, m, hm, rfl⟩
  rw [hsb]
  exact List.mem_singleton_self q.message

set_option maxHeartbeats 800000 in
/-- Real-primitive direct-ELF `ImplHalf` for `N22ConsumeMessageKeyOffByOneChainUpdateCli` from
`ValidRealCall0Files`, `ValidRealCall2Files`, and four concrete CLI runs. -/
theorem impl_half_real_of_four_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hValid2 : ValidRealCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs n22Inp0 = some (n22Out0 files0))
    (hRun1 : cliRunElf H addrs (n22Inp1 files0) = some (n22Out1 files1))
    (hRun2 : cliRunElf H addrs n22Inp2 = some (n22Out2 files2))
    (hRun3 : cliRunElf H addrs (n22Inp3 files2) = some (n22Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace := by
  rw [fits_eq_hb]
  rw [n22Inp0_eq_hb] at hRun0
  rw [n22Inp2_eq_hb] at hRun2
  have hPlaus : hbSetup.Plausible := by decide +kernel
  have hPub := realPubKeysMatchTable_hb
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp hbSetup
  have hFits := cliSetupMatchesRealPinned_of_plausible hbSetup hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp hbSetup hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [n22Trace_eq]
    unfold n22PrefixEvents n22SuffixEvents
    dsimp only [List.cons_append, List.nil_append]
    have hHonBun : HonestBundleDir interp r (ssBundle hbSetup) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles hbSetup :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles hbSetup :=
      (bobFiles_real_eq hPlaus hReal rfl rfl rfl).trans (realBobBaseFiles_eq_ssBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles hbSetup, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles hbSetup, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles hbSetup)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles hbSetup)) := by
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
    let t0 := mkTurn (filesOf (ssAliceBaseFiles hbSetup)) (filesOf (ssBobBaseFiles hbSetup)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
    -- Call 0: alice init
    have hVal0 : ValidCall interp r t0 (ssCall0 hbSetup) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 hbSetup) (t0.dirs "alice") (ssInp0 hbSetup) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 hbSetup) (ssAliceBaseFiles hbSetup) hAliceFp
        (bundleFiles_cliFilePath (ssBundle hbSetup))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 hbSetup) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      have hBunBlob : bundleBlob (ssBundle hbSetup) = bundleFast := hbBundle_blob_eq
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, hBunBlob, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles hbSetup)) [] false
    have hAfter0 : t0.after r (ssCall0 hbSetup) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]
      rfl
    -- Call 1: alice send
    have hVal1 : ValidCall interp r t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, validRealCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles hbSetup))
          [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (n22Inp1 files0) := by
      change InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0)
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles hbSetup))
      (sentBody ssC1Out).toList false
    have hAfter1 : t1.after r ssCall1 0 ssC1Out (filesOf files1) = t2 := by
      rw [after_alice_mkTurn_real rfl rfl]
      rfl
    -- Call 2: bob recv prekey
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 (ssCall2 sentWireFast ssC2Coins) := by
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hStdin2 : checkRecvStdinBounded sentWireFast = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl sentWireFast_head_ne_whisper, sentWireFast_pqFromHonest⟩⟩
    have hInp2 : InputsFor (ssCall2 sentWireFast ssC2Coins) (t2.dirs "bob")
        (ssInp2 hbSetup sentWireFast ssC2Coins) := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [ssInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall2 sentWireFast ssC2Coins) (ssBobBaseFiles hbSetup)
        hBobFp (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    have hEv2 : runEventOf (ssCall2 sentWireFast ssC2Coins) (some (0, ssC2Out)) =
        evRecv sentWireBytes := by
      unfold runEventOf runInput ssCall2 evRecv
      dsimp only [aliceUuid]
      have hw : sentWireFast = sentWireBytes := by rw [sentWireBytes_eq]; rfl
      rw [hw, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
    have hNoMatch2 : ¬ PreKeyNoMatch r t2 (ssCall2 sentWireFast ssC2Coins) := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      have hnone := hbBobBaseFiles_no_session (r := r) rfl (scrub (filesOf files1))
        (sentBody ssC1Out).toList false
      nomatch (hnone.symm.trans hrec)
    let t3 := mkTurn (scrub (filesOf files1)) (filesOf (scrubList files2))
      (sentBody ssC1Out).toList false
    have hAfter2 :
        t2.after r (ssCall2 sentWireFast ssC2Coins) 0 ssC2Out (filesOf files2) = t3 := by
      rw [after_bob_mkTurn_real rfl hNoMatch2,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall2Files_cliFilePath hValid2)]
      simp [t3, ssCall2]
    -- Leaks at t3: [n22LeakKey1, n22LeakSpqr]
    have hLeaks3 : LeaksFrom r t3
        [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)] :=
      validRealCall2Files_leaksFrom rfl hValid2 (scrub (filesOf files1))
        (sentBody ssC1Out).toList
    -- Call 3: bob recv "" (exit = 1)
    have hVal3 : ValidCall interp r t3 n22Call3 := by
      have hc3Len : n22StopCoinsFast.length = 32 := by decide +kernel
      have hStdin3 : checkRecvStdinBounded [] = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, n22Call3, t3]
      exact ⟨hc3Len, stdinBounded_recv_of_check hStdin3,
        by simpa [mkTurn, hba] using validRealCall2Files_scrub_bounded hValid2,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl (by decide), fun q hq => by simp [parsePreKeyWire] at hq⟩⟩
    have hInp3 : InputsFor n22Call3 (t3.dirs "bob") (n22Inp3 files2) := by
      dsimp only [t3, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [n22Inp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths n22Call3 (scrubList files2)
        (validRealCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (validRealCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
        (by change n22StopCoinsFast.length < 2 ^ 31; decide +kernel)
    have hEv3 : runEventOf n22Call3 (some (1, [])) = n22StopEv := by
      unfold runEventOf runInput n22Call3 n22StopEv
      rw [n22StopCoins_eq_fast]
      rfl
    -- Assemble 4-step CliTraces derivation (with 2 Bob leaks before Call 3)
    rw [← hEv0, ← hEv1, ← hEv2, ← hEv3]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    rw [hAfter2]
    refine CliTraces.step
      (leaks := [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr)])
      hLeaks3 hVal3 hInp3 hRun3 ?_
    exact CliTraces.done _
  · rw [n22Trace_eq]
    exact invertsGuarded_of_noInverts rfl

/-- Drop-in real-primitive direct-ELF `ImplHalf` accepting `ValidCall0Files`, `ValidCall1Files`,
`ValidRealCall2Files`, and `ValidRealCall3Files`. -/
theorem impl_half_real_of_four_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidRealCall2Files files2 = true)
    (_hValid3 : ValidRealCall3Files files3 = true)
    (hRun0 : cliRunElf H addrs n22Inp0 = some (n22Out0 files0))
    (hRun1 : cliRunElf H addrs (n22Inp1 files0) = some (n22Out1 files1))
    (hRun2 : cliRunElf H addrs n22Inp2 = some (n22Out2 files2))
    (hRun3 : cliRunElf H addrs (n22Inp3 files2) = some (n22Out3 files3)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned n22Setup) H n22Trace :=
  impl_half_real_of_four_calls_validReal H addrs files0 files1 files2 files3
    (validRealCall0Files_of_validCall0Files hValid0) hValid2 hRun0 hRun1 hRun2 hRun3

end Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.ImplTraceReal
