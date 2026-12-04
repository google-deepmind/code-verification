/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.RealPrims.CryptoEval

/-!
# Real-Primitive Direct-ELF 6-Call CLI Implementation Trace Builder for `SkippedKeyReplayCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned Witnesses.SkippedKeyReplayCli.setup`
on any `H : Arm64.Process.ElfImage` to the six direct-ELF `cliRunElf H addrs` call outcomes
(`skrInp0`..`skrInp5` → `skrOut0`..`skrOut5`) validated by `ValidStepFiles`, with zero
`RealHooksAgreeOnInput` obligations (`elfRel`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ImplTraceReal

open Arm64 (FsPath normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession
  (Address CliElfAddrs Cmd Inputs Outcome PublicBundle baseKeysFile bundleDir cliRunElf
   filesOf lastResortKyberPreKeyFile signedPreKeyFile stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (EligibleForSessionPromotion PqFromHonest ProtocolSetup ecKey kyberKey parsePreKeyWire
   preKeyWire pubBytes recordBytes secretBytes sentBody setupPublic slice)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed BundleFilesFlat CliCall CliTraces CliTurn DirectorySnapshot
   ExternContractsHoldCli FilesBounded HonestBundleFiles InputsFor PreKeyNoMatch RealPrimsMatch
   StdinBounded ValidCall addrOf aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles
   elfRel idSecret initDirs nameOf parseBundleFiles peerIdSecret peerNameOf peerOf
   realCliHooks regIdOf runEventOf runInput scrub sessionPathOf textBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal fillFresh hexBytes)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_of_plausible)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace
  (FileList c0InFast c1Out c2Out c3In cliDirPaths coins0 coins1 coins2 coins3 evalFileList
   filesOf_eq_evalFileList foldStep hasNonEmptySession invertsGuarded_of_noInverts isCliFilePath
   mkInpArgv mkTurn pt1 pt2 pt3Out rawExitOutAt rawRun0_coins_eq rawRun0_in_eq rawRun0_out_eq
   rawRun1_coins_eq rawRun1_in_eq rawRun1_out_eq rawRun2_coins_eq rawRun2_in_eq rawRun2_out_eq
   rawRun3_coins_eq rawRun3_in_eq rawRun3_out_eq rawRunAt s1 s2 sameEvalFileList scrubList
   scrubPred textBytesFast validFileList wsAliceBaseList wsAliceSessPath wsBobBaseList
   wsBobSessPath wsBundle wsCall0 wsCall1 wsCall2 wsCall3 wsInp0 wsInp1 wsInp2 wsInp3 wsPub
   wsSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (cliSetupMatchesReal_of_plausible cliSetupMatchesReal_satisfiable compRecordsReal
   compRecordsReal_opaque compRecordsReal_randomsAt compRecordsReal_secrets)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (interp_x25519Pub_real x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ImplTrace
  (ValidStepFiles sameStepDirs skrBob3Files skrC1Out skrC2Out skrCall0 skrCall1 skrCall2
   skrCall3 skrCall4 skrCall5 skrCoins4 skrCoins5 skrInp0 skrInp1 skrInp2 skrInp3 skrInp4
   skrInp5 skrOut0 skrOut1 skrOut2 skrOut3 skrOut4 skrOut5 skrPt3Out skrPt4Out skrPt5Out
   skrSetup skrTrace)

private theorem foldStep_eq_none_of_not_match {l : FileList} {np : FsPath}
    (h : ∀ x ∈ l, (np == normalizePath x.1) = false) : l.foldl (foldStep np) none = none := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]; unfold foldStep; rw [h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem evalFileList_eq_of_sameEvalFileList {l1 l2 : FileList}
    (hsame : sameEvalFileList l1 l2 = true) (p : String) :
    evalFileList l1 p = evalFileList l2 p := by
  unfold sameEvalFileList at hsame
  obtain ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hsame
  by_cases hm1 : ∃ x ∈ l1, normalizePath x.1 = normalizePath p
  · obtain ⟨x, hx, hnx⟩ := hm1
    have hev := beq_iff_eq.mp (List.all_eq_true.mp ha1 x hx)
    unfold evalFileList at hev ⊢
    rwa [← hnx]
  · by_cases hm2 : ∃ x ∈ l2, normalizePath x.1 = normalizePath p
    · obtain ⟨x, hx, hnx⟩ := hm2
      have hev := beq_iff_eq.mp (List.all_eq_true.mp ha2 x hx)
      unfold evalFileList at hev ⊢
      rwa [← hnx]
    · unfold evalFileList
      rw [foldStep_eq_none_of_not_match (fun x hx => beq_eq_false_iff_ne.mpr fun h => hm1 ⟨x, hx, h.symm⟩),
          foldStep_eq_none_of_not_match (fun x hx => beq_eq_false_iff_ne.mpr fun h => hm2 ⟨x, hx, h.symm⟩)]

private theorem validFileList_paths {l : FileList} (h : validFileList l = true) :
    l.all (fun x => isCliFilePath x.1) = true :=
  List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

private theorem validFileList_filter {l : FileList} (pred : (String × HwBytes) → Bool)
    (h : validFileList l = true) : validFileList (l.filter pred) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

private theorem skrSetup_plausible : skrSetup.Plausible := by decide +kernel

private theorem skrTrace_invertsGuarded (interp : ExternInterpretation) (r : ProtocolSetup) :
    DY.Libsignal.Composed.Refinement.Cli.InvertsGuarded interp r skrTrace :=
  invertsGuarded_of_noInverts (by decide +kernel)

private theorem isCliFilePath_props {p : String} (h : isCliFilePath p = true) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath ∧
    normalizePath p ∉ cliDirPaths ∧
    (∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, pref ∈ cliDirPaths) ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  unfold isCliFilePath at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(fun hemp => by rw [hemp] at h; cases h.1.1.1.1.1), h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem foldStep_init (np : FsPath) (l : FileList) (init : Option HwBytes) :
    l.foldl (foldStep np) init = (l.foldl (foldStep np) none).or init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]; rw [ih (foldStep np init x), ih (foldStep np none x), Option.or_assoc]
    congr 1; unfold foldStep; split <;> rfl

private theorem evalFileList_append (l1 l2 : FileList) (p : String) :
    evalFileList (l1 ++ l2) p = (evalFileList l2 p).or (evalFileList l1 p) := by
  unfold evalFileList; rw [List.foldl_append, foldStep_init]

private theorem foldStep_mem {np : FsPath} {l : FileList} {init : Option HwBytes} {b : HwBytes}
    (h : l.foldl (foldStep np) init = some b) : init = some b ∨ ∃ q, (q, b) ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl h
  | cons x rest ih =>
    rw [List.foldl_cons] at h; rcases ih h with hinit | ⟨q, hq⟩
    · unfold foldStep at hinit; split at hinit
      · injection hinit with hb; exact Or.inr ⟨x.1, hb ▸ List.mem_cons_self ..⟩
      · exact Or.inl hinit
    · exact Or.inr ⟨q, List.mem_cons_of_mem x hq⟩

private theorem filesBounded_of_validFileList {l : FileList} (h : validFileList l = true) :
    FilesBounded (filesOf l) := by
  intro path b hb; rw [filesOf_eq_evalFileList (validFileList_paths h), evalFileList] at hb
  rcases foldStep_mem hb with hnone | ⟨q, hq⟩
  · cases hnone
  · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h (q, b) hq)).2

private theorem foldStep_filter_neg (pred : FsPath → Bool) (np : FsPath)
    (hpred : pred np = false) (l : FileList) (init : Option HwBytes) :
    (l.filter (fun x => !pred (normalizePath x.1))).foldl (foldStep np) init = l.foldl (foldStep np) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.foldl_cons]; cases hx : pred (normalizePath x.1)
    · simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]; exact ih (foldStep np init x)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : (np == normalizePath x.1) = false :=
        beq_eq_false_iff_ne.mpr fun heq => by rw [heq, hx] at hpred; cases hpred
      rw [show foldStep np init x = init by simp [foldStep, hne]]; exact ih init

private theorem evalFileList_filterOutPath (pred : FsPath → Bool) (l : FileList) (p : String) :
    evalFileList (l.filter (fun x => !pred (normalizePath x.1))) p =
      if pred (normalizePath p) then none else evalFileList l p := by
  unfold evalFileList; cases hpred : pred (normalizePath p)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact foldStep_filter_neg pred (normalizePath p) hpred l none
  · simp only [↓reduceIte]; refine foldStep_eq_none_of_not_match fun x hx => beq_eq_false_iff_ne.mpr fun heq => ?_
    have hx' : (!pred (normalizePath x.1)) = true := (List.mem_filter.mp hx).2
    rw [← heq, hpred] at hx'; cases hx'

private theorem scrubList_valid {l : FileList} (h : validFileList l = true) :
    validFileList (scrubList l) = true :=
  validFileList_filter (fun x => !scrubPred (normalizePath x.1)) h

private theorem scrub_filesOf_eq_scrubList {l : FileList} (hl : validFileList l = true) :
    scrub (filesOf l) = filesOf (scrubList l) := by
  have hp_orig := validFileList_paths hl; have hp_scr := validFileList_paths (scrubList_valid hl)
  funext p; rw [filesOf_eq_evalFileList hp_scr, scrubList, evalFileList_filterOutPath]
  unfold scrub DY.Libsignal.Composed.Refinement.Cli.SamePath scrubPred
  rw [filesOf_eq_evalFileList hp_orig]

private theorem extra_paths_valid (c : CliCall) (hb : c.bundle.all (fun x => isCliFilePath x.1) = true) :
    c.extra.all (fun x => isCliFilePath x.1) = true := by
  unfold CliCall.extra; rw [List.all_append, hb, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only; decide

private theorem inputsFor_mkInpArgv (argv : List String) (c : CliCall) (base : FileList)
    (hargv : argv = c.cmd.argv)
    (hbase : validFileList base = true)
    (hbundle : c.bundle.all (fun x => isCliFilePath x.1) = true)
    (hbundle_len : c.bundle.all (fun x => decide (x.2.length < 2 ^ 31)) = true)
    (hcoins_len : c.coins.length < 2 ^ 31) :
    InputsFor c (filesOf base) (mkInpArgv argv c base) := by
  have hbp := validFileList_paths hbase; have hexp := extra_paths_valid c hbundle
  have hall : (base ++ c.extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hbp, hexp]; rfl
  refine ⟨hargv, rfl, rfl, fun p _ => ?_, fun f hf => ?_⟩
  · show filesOf (base ++ c.extra) p = (filesOf c.extra p).or (filesOf base p)
    rw [filesOf_eq_evalFileList hall, evalFileList_append,
        filesOf_eq_evalFileList hexp, filesOf_eq_evalFileList hbp]
  · obtain ⟨hne, hstd, _, _, hsl, hdd⟩ := isCliFilePath_props (List.all_eq_true.mp hall f hf)
    have hlt : f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hb | hex
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hbase f hb)).2
      · simp only [CliCall.extra, List.mem_append, List.mem_singleton] at hex
        rcases hex with hbun | rfl
        · exact of_decide_eq_true (List.all_eq_true.mp hbundle_len f hbun)
        · exact hcoins_len
    exact ⟨hne, hstd, hsl, hdd, Nat.le_trans (Nat.le_of_lt hlt) (by decide)⟩

private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i r = r.reverse ++ arr.toList.drop i := by
  unfold ByteArray.toList.loop; split
  · next h =>
    have hi : i < arr.size := h; have his : i < arr.toList.length := by simpa using hi
    have hget : (ByteArray.mk arr).get! i = arr.toList[i]'his := by simp [ByteArray.get!, getElem!_pos arr i hi]
    rw [byteArray_loop_eq arr (i + 1) ((ByteArray.mk arr).get! i :: r), hget,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons his]
  · next h =>
    have hi : arr.toList.length ≤ i := by have : ¬ i < arr.size := h; simp at *; omega
    rw [List.drop_eq_nil_of_le hi, List.append_nil]
termination_by arr.size - i
decreasing_by have : i < arr.size := ‹_›; omega

private theorem textBytes_eq_fast (s : String) : textBytes s = textBytesFast s := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  unfold textBytes textBytesFast
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have hba : ∀ l : List UInt8, l.toByteArray.toList = l := fun l => by
    have h1 : l.toByteArray = ⟨l.toArray⟩ := by ext1; exact List.data_toByteArray
    rw [ByteArray.toList.eq_1, h1, byteArray_loop_eq]; simp
  rw [hba]

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl
private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem wsAliceBaseList_valid : validFileList wsAliceBaseList = true := by decide +kernel
private theorem wsBobBaseList_valid : validFileList wsBobBaseList = true := by decide +kernel
private theorem wsBundle_paths_valid : (wsBundle.files bundleDir).all (fun x => isCliFilePath x.1) = true := by
  decide +kernel
private theorem wsAliceBaseList_no_sess : evalFileList wsAliceBaseList wsAliceSessPath = none := by
  decide +kernel
private theorem wsBobBaseList_no_sess : evalFileList wsBobBaseList wsBobSessPath = none := by
  decide +kernel

private theorem parseBundleFiles_congr {d1 d2 : DirectorySnapshot} (h : ∀ p, d1 p = d2 p) :
    parseBundleFiles d1 = parseBundleFiles d2 := by have hd : d1 = d2 := funext h; subst hd; rfl

private def publicBundleEq (a b : PublicBundle) : Bool :=
  a.identityKey == b.identityKey && a.registrationId == b.registrationId &&
  a.signedId == b.signedId && a.signedKey == b.signedKey && a.signedSig == b.signedSig &&
  a.kyberId == b.kyberId && a.kyberKey == b.kyberKey && a.kyberSig == b.kyberSig && a.oneTime == b.oneTime

private theorem parseBundle_wsBundle_eval :
    parseBundleFiles (evalFileList (wsBundle.files bundleDir)) = some wsBundle := by
  have h : (match parseBundleFiles (evalFileList (wsBundle.files bundleDir)) with
      | some b => publicBundleEq b wsBundle | none => false) = true := by decide +kernel
  cases hp : parseBundleFiles (evalFileList (wsBundle.files bundleDir)) <;> rw [hp] at h
  · cases h
  · rename_i b; cases b; unfold publicBundleEq at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

private theorem parseBundle_wsBundle :
    parseBundleFiles (filesOf (wsBundle.files bundleDir)) = some wsBundle := by
  rw [parseBundleFiles_congr (filesOf_eq_evalFileList wsBundle_paths_valid)]
  exact parseBundle_wsBundle_eval

private theorem bundleBlob_wsBundle_eq_c0In : bundleBlob wsBundle = c0InFast := by decide +kernel

private theorem wsBundle_flat : BundleFilesFlat (wsBundle.files bundleDir) := by
  have hdec : (wsBundle.files bundleDir).all (fun f =>
      (match normalizePath f.1 with | [d, _] => d == bundleDir | _ => false) &&
      decide (f.2.length < 2 ^ 31)) = true := by decide +kernel
  intro f hf; have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdec f hf)
  refine ⟨?_, of_decide_eq_true h.2⟩
  rcases hnp : normalizePath f.1 with _ | ⟨d, _ | ⟨name, _ | _⟩⟩ <;> rw [hnp] at h
  · cases h.1
  · cases h.1
  · exact ⟨name, congrArg (· :: [name]) (beq_iff_eq.mp h.1)⟩
  · cases h.1

private theorem pubBytes_real {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {sk : HwBytes} (hsk : sk.length = 32) :
    pubBytes interp sk = x25519PubBytesFast sk := by
  unfold pubBytes
  exact interp_x25519Pub_real hReal hsk

private theorem x25519PubBytesFast_wsAlice :
    x25519PubBytesFast wsSetup.aliceId = wsPub wsSetup.aliceId := by decide +kernel
private theorem x25519PubBytesFast_wsBob :
    x25519PubBytesFast wsSetup.bobId = wsPub wsSetup.bobId := by decide +kernel
private theorem x25519PubBytesFast_wsSpk :
    x25519PubBytesFast wsSetup.spk = wsPub wsSetup.spk := by decide +kernel

private theorem wsBundle_honest_slices :
    slice (bundleBlob wsBundle) 46 33 = ecKey (wsPub wsSetup.spk) ∧
    slice (bundleBlob wsBundle) 79 64 = wsSetup.spkSig ∧
    slice (bundleBlob wsBundle) 147 1569 = kyberKey wsSetup.kyberPk ∧
    slice (bundleBlob wsBundle) 1716 64 = wsSetup.kyberPkSig ∧
    slice (bundleBlob wsBundle) 1780 33 = ecKey (wsPub wsSetup.bobId) := by decide +kernel

private theorem skrSetup_fields_eq :
    skrSetup.aliceId = wsSetup.aliceId ∧ skrSetup.bobId = wsSetup.bobId ∧
    skrSetup.spk = wsSetup.spk ∧ skrSetup.spkSig = wsSetup.spkSig ∧
    skrSetup.kyberPk = wsSetup.kyberPk ∧ skrSetup.kyberPkSig = wsSetup.kyberPkSig ∧
    skrSetup.kyberSec = wsSetup.kyberSec ∧ skrSetup.regIdA = wsSetup.regIdA ∧
    skrSetup.regIdB = wsSetup.regIdB ∧ skrSetup.spkId = wsSetup.spkId ∧
    skrSetup.kpkId = wsSetup.kpkId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wsBundle_honestFiles_real {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    HonestBundleFiles interp (compRecordsReal interp skrSetup) (wsBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_wsBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, hs1, hs2⟩ := compRecordsReal_secrets interp skrSetup
  obtain ⟨ho5, ho6, ho7⟩ := compRecordsReal_opaque interp skrSetup
  rcases skrSetup_fields_eq with ⟨_, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig, _, _, _, _, _⟩
  dsimp only [ProtocolSetup.spkSecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm, ProtocolSetup.pqpkSigTerm]
  rw [hs1, hs2, ho5, ho6, ho7, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig,
      pubBytes_real hReal (by decide), pubBytes_real hReal (by decide),
      x25519PubBytesFast_wsSpk, x25519PubBytesFast_wsBob]
  exact wsBundle_honest_slices

private theorem initDirs_real_eq_wsBase {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    initDirs interp (compRecordsReal interp skrSetup) =
      (fun q => if q = "alice" then filesOf wsAliceBaseList
        else if q = "bob" then filesOf wsBobBaseList else fun _ => none) := by
  obtain ⟨hs0, hs1, hs2⟩ := compRecordsReal_secrets interp skrSetup
  obtain ⟨ho5, ho6, ho7⟩ := compRecordsReal_opaque interp skrSetup
  set r := compRecordsReal interp skrSetup with hr_def
  rcases skrSetup_fields_eq with
    ⟨haliceId, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig, hkyberSec, hregA', hregB', hspkId', hkpkId'⟩
  have halice : r.alice = "alice" := rfl
  have hbob : r.bob = "bob" := rfl
  have hopk : r.withOpk = false := rfl
  have hregA : r.regIdA = wsSetup.regIdA := by rw [hr_def]; exact hregA'
  have hregB : r.regIdB = wsSetup.regIdB := by rw [hr_def]; exact hregB'
  have hspkId : r.spkId = wsSetup.spkId := by rw [hr_def]; exact hspkId'
  have hkpkId : r.kpkId = wsSetup.kpkId := by rw [hr_def]; exact hkpkId'
  have hsec : r.kyberSecB = wsSetup.kyberSec := by rw [hr_def]; exact hkyberSec
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    unfold signedPreKeyFile; rw [show r.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    unfold lastResortKyberPreKeyFile; rw [show r.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    unfold baseKeysFile; rw [show r.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  funext q; unfold initDirs
  rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles wsAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    have hpA : pubBytes interp wsSetup.aliceId = wsPub wsSetup.aliceId :=
      (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsAlice
    have hpB : pubBytes interp wsSetup.bobId = wsPub wsSetup.bobId :=
      (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsBob
    simp [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
      regIdOf, peerNameOf, halice, hs0, hs1, haliceId, hbobId, hpA, hpB, hregA]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles wsBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF]
      have hpA : pubBytes interp wsSetup.aliceId = wsPub wsSetup.aliceId :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsAlice
      have hpB : pubBytes interp wsSetup.bobId = wsPub wsSetup.bobId :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsBob
      have hpS : pubBytes interp wsSetup.spk = wsPub wsSetup.spk :=
        (pubBytes_real hReal (by decide)).trans x25519PubBytesFast_wsSpk
      simp [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
        ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
        ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf, halice, hba, hopk,
        hs0, hs1, hs2, ho5, ho6, ho7, haliceId, hbobId, hspk, hspkSig, hkyberPk, hkyberPkSig,
        hpA, hpB, hpS, hregB, hspkId, hkpkId, hsec]
    · simp [hqa, hqb]

private theorem sentBody_c1Out : sentBody c1Out = some s1 := by decide +kernel
private theorem sentBody_c2Out : sentBody c2Out = some s2 := by decide +kernel
private theorem coins0_len : coins0.length = 192 := by decide +kernel
private theorem coins1_len : coins1.length = 64 := by decide +kernel
private theorem coins2_len : coins2.length = 64 := by decide +kernel
private theorem coins3_len : coins3.length = 32 := by decide +kernel
private theorem skrCoins4_len : skrCoins4.length = 32 := by decide +kernel
private theorem skrCoins5_len : skrCoins5.length = 32 := by decide +kernel
private theorem pt1_len_lt : pt1.length < 2 ^ 32 := by decide +kernel
private theorem pt2_len_lt : pt2.length < 2 ^ 32 := by decide +kernel
private theorem c3In_head_ne_whisper : c3In.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c1Out_head_ne_whisper : c1Out.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c3In_len_short : c3In.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c1Out_len_short : c1Out.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c3In_parsed_ok : ((parsePreKeyWire c3In).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by
  decide +kernel
private theorem c1Out_parsed_ok : ((parsePreKeyWire c1Out).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by
  decide +kernel

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

private theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body := fun m hm => ⟨body, hmem, m, hm, rfl⟩

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot} {s1' s2' : List HwBytes}
    {b1 b2 : Bool} (hd : d1 = d2) (hs : s1' = s2') (hb : b1 = b2) :
    CliTurn.mk d1 s1' b1 = CliTurn.mk d2 s2' b2 := by
  subst hd hs hb; rfl

private theorem sessPath_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = wsAliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, CryptoVerification.SignalSession.sessionFile,
    Address.text, bobUuid, wsAliceSessPath, nat_repr_one]

private theorem sessPath_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "bob" = wsBobSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice"),
    CryptoVerification.SignalSession.sessionFile, Address.text, aliceUuid, wsBobSessPath, nat_repr_one]

private theorem peerOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "alice" = ⟨bobUuid, 1⟩ := by simp [peerOf, peerNameOf, ha]

private theorem peerOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "bob" = ⟨aliceUuid, 1⟩ := by
  simp [peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice")]

private theorem records_alice_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l wsAliceSessPath = none)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" = none := by
  unfold CliTurn.records mkTurn
  simp only [↓reduceIte, sessPath_alice_eq ha, filesOf_eq_evalFileList (validFileList_paths hl), hnone]

private theorem records_bob_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l wsBobSessPath = none)
    (aDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn aDir (filesOf l) sent off).records r "bob" = none := by
  unfold CliTurn.records mkTurn
  simp only [(by decide : ("bob" : String) ≠ "alice"), ↓reduceIte, sessPath_bob_eq ha,
    filesOf_eq_evalFileList (validFileList_paths hl), hnone]

private theorem records_alice_ne_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hsess : hasNonEmptySession l wsAliceSessPath = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" ≠ none := by
  unfold hasNonEmptySession at hsess; cases hev : evalFileList l wsAliceSessPath <;> rw [hev] at hsess
  · cases hsess
  · rename_i bs; have hne : bs ≠ [] := fun h => by rw [h] at hsess; cases hsess
    unfold CliTurn.records mkTurn
    simp only [↓reduceIte, sessPath_alice_eq ha, filesOf_eq_evalFileList (validFileList_paths hl), hev, hne]
    intro h; cases h

private def skrBob3Sess : HwBytes := (evalFileList skrBob3Files wsBobSessPath).getD []

private theorem eval_skrBob3Files_sess :
    evalFileList skrBob3Files wsBobSessPath = some skrBob3Sess := by decide +kernel

private theorem skrBob3Sess_eligible_c1Out : EligibleForSessionPromotion skrBob3Sess c1Out := by
  let rr := DY.Libsignal.Rust.DecodeRecord.decodeRecordRaw skrBob3Sess
  have hchk : ((skrBob3Sess == recordBytes rr) && rr.previous.isEmpty &&
      (match parsePreKeyWire c1Out with
       | some p => rr.current.aliceBaseKey == p.baseKey.take 33
       | none => false)) = true := by decide +kernel
  obtain ⟨hrec_prev, hmatch⟩ := (Bool.and_eq_true _ _).mp hchk
  obtain ⟨hrec, hprev⟩ := (Bool.and_eq_true _ _).mp hrec_prev
  cases hp : parsePreKeyWire c1Out with
  | none => rw [hp] at hmatch; cases hmatch
  | some p =>
    rw [hp] at hmatch
    exact ⟨rr, p, beq_iff_eq.mp hrec, List.isEmpty_iff.mp hprev, hp, beq_iff_eq.mp hmatch⟩

open Classical in
private theorem after_alice_mkTurn {r : ProtocolSetup} (hb : r.bob = "bob")
    {aDir bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    {files : FileList} (hp : c.party = "alice") (hv : validFileList files = true) :
    (mkTurn aDir bDir sent false).after r c 0 out (filesOf files) =
      mkTurn (filesOf (scrubList files)) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) := fun ⟨_, hbob, _⟩ =>
    absurd (hp.symm.trans (hbob.trans hb)) (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, scrub_filesOf_eq_scrubList hv]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

open Classical in
private theorem after_bob_call3 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files3 : FileList} (hv3 : validFileList files3 = true) :
    (mkTurn aDir (filesOf wsBobBaseList) sent false).after r skrCall3 0 skrPt3Out (filesOf files3) =
      mkTurn aDir (filesOf (scrubList files3)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf wsBobBaseList) sent false) skrCall3) := by
    rintro ⟨_, _, _, _, rec_, hrec, _⟩
    rw [hb, records_bob_of_eval_none ha wsBobBaseList_valid wsBobBaseList_no_sess] at hrec; cases hrec
  have hbob : ((mkTurn aDir (filesOf wsBobBaseList) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf wsBobBaseList) sent false) skrCall3)) = false := by
    rw [show (mkTurn aDir (filesOf wsBobBaseList) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show skrCall3.party = "bob" from rfl, show skrCall3.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv3, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

open Classical in
private theorem after_bob_call4 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files3 files4 : FileList}
    (hv3 : validFileList files3 = true) (hsame3 : sameEvalFileList (scrubList files3) skrBob3Files = true)
    (hv4 : validFileList files4 = true) :
    (mkTurn aDir (filesOf (scrubList files3)) sent false).after r skrCall4 0 skrPt4Out (filesOf files4) =
      mkTurn aDir (filesOf (scrubList files4)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hv3s := scrubList_valid hv3
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf (scrubList files3)) sent false) skrCall4) := by
    rintro ⟨_, _, _, _, rec_, hrec, hnelig⟩
    rw [hb] at hrec
    unfold CliTurn.records mkTurn at hrec
    simp only [hba, ↓reduceIte] at hrec
    rw [sessPath_bob_eq ha,
        filesOf_eq_evalFileList (validFileList_paths hv3s),
        evalFileList_eq_of_sameEvalFileList hsame3 wsBobSessPath,
        eval_skrBob3Files_sess] at hrec
    dsimp only at hrec
    split at hrec
    · cases hrec
    · injection hrec with hrec_eq
      subst hrec_eq
      exact hnelig skrBob3Sess_eligible_c1Out
  have hbob : ((mkTurn aDir (filesOf (scrubList files3)) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf (scrubList files3)) sent false) skrCall4)) = false := by
    rw [show (mkTurn aDir (filesOf (scrubList files3)) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show skrCall4.party = "bob" from rfl, show skrCall4.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv4, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

private theorem validCall_init_real {interp : ExternInterpretation} (hReal : RealPrimsMatch interp)
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_nosess : evalFileList aList wsAliceSessPath = none)
    {bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall}
    (hc : c = { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
                bundle := wsBundle.files bundleDir, stdin := [], coins := c.coins })
    (hcoins : c.coins.length = 192) :
    ValidCall interp (compRecordsReal interp skrSetup)
      (mkTurn (filesOf aList) bDir sent false) c := by
  let r := compRecordsReal interp skrSetup
  have ha : r.alice = "alice" := rfl
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed,
    DY.Libsignal.Composed.Refinement.Cli.coinsLen]
  refine ⟨hcoins, trivial, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
    (by rw [ha]; exact records_alice_of_eval_none ha ha_valid ha_nosess bDir sent false),
    wsBundle_flat, wsBundle_honestFiles_real hReal⟩

private theorem validCall_send {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList wsAliceSessPath = true)
    {bDir : DirectorySnapshot} {sent : List HwBytes} (hsent : sent.length < 2 ^ 32 - 1) {c : CliCall}
    (hc : c = { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := c.stdin, coins := c.coins })
    (hcoins : c.coins.length = 64) (hstdin : c.stdin.length < 2 ^ 32) :
    ValidCall interp r (mkTurn (filesOf aList) bDir sent false) c := by
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed,
    DY.Libsignal.Composed.Refinement.Cli.coinsLen]
  refine ⟨hcoins, hstdin, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), Or.inl ha.symm, (peerOf_alice_eq ha).symm, rfl, hsent,
    records_alice_ne_none ha ha_valid ha_sess bDir sent false⟩

private theorem stdinBounded_recv {c : CliCall} {peer : Address} (hcmd : c.cmd = .recv peer)
    (hshort : c.stdin.length + 2048 < 2 ^ 32)
    (hparsed : ∀ q, parsePreKeyWire c.stdin = some q → q.message.length + 2048 < 2 ^ 32) :
    StdinBounded c := by
  unfold StdinBounded; rw [hcmd]
  refine ⟨fun body h => ?_, fun _ => by omega, hparsed,
    fun preKeyId spkId kpkId regId ik ek ct msg _ _ _ hst => ?_⟩
  · rw [h] at hshort; simp only [List.length_cons] at hshort; omega
  · have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg; rw [← hst] at hle; omega

private theorem validCall3 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf wsBobBaseList) [s1, s2] false) skrCall3 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c3In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c3In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins3_len, stdinBounded_recv rfl c3In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, skrCall3, wsCall3, hba] using filesBounded_of_validFileList wsBobBaseList_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c3In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

private theorem validCall_bob_c1 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true) (aDir : DirectorySnapshot)
    {coins : HwBytes} (hcoins : coins.length = 32) :
    ValidCall interp r (mkTurn aDir (filesOf bList) [s1, s2] false)
      { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c1Out, coins := coins } := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c1Out = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c1Out_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨hcoins, stdinBounded_recv rfl c1Out_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c1Out_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

private def skrRawRunAt (k : Nat) : RunEvent := match skrTrace[k]? with
  | some (.run ev) => ev | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private theorem runEvent_eq_mk {e1 e2 : RunEvent} (hp : e1.party = e2.party) (hc : e1.cmd = e2.cmd)
    (hi : e1.input = e2.input) (hco : e1.coins = e2.coins) (hex : e1.exit = e2.exit) : e1 = e2 := by
  cases e1; cases e2; dsimp only at hp hc hi hco hex; subst hp hc hi hco hex; rfl

private theorem rawExit_eq {k : Nat} (hk : ∃ out, (rawRunAt k).exit = some (0, out)) :
    (rawRunAt k).exit = some (0, rawExitOutAt k) := by obtain ⟨out, hout⟩ := hk; simp [rawExitOutAt, hout]

private theorem rawExitOutAt_of_some {k : Nat} {c : Nat} {out : HwBytes}
    (h : (rawRunAt k).exit = some (c, out)) : rawExitOutAt k = out := by
  unfold rawExitOutAt; rw [h]

private theorem skrCoins4_hex_eq :
    hexBytes "1296715b07f2295cb62053e3bf6dee627f02179ee7f00e5c99fdfd9602e6627f" = skrCoins4 := by
  decide +kernel

private theorem skrCoins5_hex_eq :
    hexBytes "875c643f976e46bd0352b10ccc9f5a8794c795e846b51ea20213b4dbc9346496" = skrCoins5 := by
  decide +kernel

private theorem pt1_hex_eq : pt1 = hexBytes "6669727374" := by decide +kernel

private theorem skrRawRunAt0_eq : skrRawRunAt 0 = rawRunAt 0 := rfl
private theorem skrRawRunAt1_eq : skrRawRunAt 1 = rawRunAt 1 := rfl
private theorem skrRawRunAt2_eq : skrRawRunAt 2 = rawRunAt 2 := rfl
private theorem skrRawRunAt3_eq : skrRawRunAt 3 = rawRunAt 3 := rfl

private theorem skrRawRunAt4_wit : ∃ bs, (rawRunAt 1).exit = some (0, bs) ∧
    skrRawRunAt 4 = {
      party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
      input := bs,
      coins := hexBytes "1296715b07f2295cb62053e3bf6dee627f02179ee7f00e5c99fdfd9602e6627f",
      exit := some (0, hexBytes "6669727374") } := ⟨_, rfl, rfl⟩

private theorem skrRawRunAt5_wit : ∃ bs, (rawRunAt 1).exit = some (0, bs) ∧
    skrRawRunAt 5 = {
      party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
      input := bs,
      coins := hexBytes "875c643f976e46bd0352b10ccc9f5a8794c795e846b51ea20213b4dbc9346496",
      exit := some (0, hexBytes "6669727374") } := ⟨_, rfl, rfl⟩

private theorem skrTrace_decomp :
    skrTrace = [.run (skrRawRunAt 0), .run (skrRawRunAt 1), .run (skrRawRunAt 2),
                .run (skrRawRunAt 3), .run (skrRawRunAt 4), .run (skrRawRunAt 5)] := rfl

private theorem skrTrace_ev0 : runEventOf skrCall0 (some (0, [])) = skrRawRunAt 0 := by
  rw [skrRawRunAt0_eq]
  change runEventOf wsCall0 (some (0, [])) = rawRunAt 0
  exact runEvent_eq_mk rfl rfl
    (by dsimp only [runEventOf, runInput, wsCall0]; rw [parseBundle_wsBundle]
        dsimp only [Option.map, Option.getD]; rw [bundleBlob_wsBundle_eq_c0In, rawRun0_in_eq])
    rawRun0_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun0_out_eq]; rfl)

private theorem skrTrace_ev1 : runEventOf skrCall1 (some (0, skrC1Out)) = skrRawRunAt 1 := by
  rw [skrRawRunAt1_eq]
  change runEventOf wsCall1 (some (0, c1Out)) = rawRunAt 1
  exact runEvent_eq_mk rfl rfl rawRun1_in_eq.symm rawRun1_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun1_out_eq])

private theorem skrTrace_ev2 : runEventOf skrCall2 (some (0, skrC2Out)) = skrRawRunAt 2 := by
  rw [skrRawRunAt2_eq]
  change runEventOf wsCall2 (some (0, c2Out)) = rawRunAt 2
  exact runEvent_eq_mk rfl rfl rawRun2_in_eq.symm rawRun2_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun2_out_eq])

private theorem skrTrace_ev3 : runEventOf skrCall3 (some (0, skrPt3Out)) = skrRawRunAt 3 := by
  rw [skrRawRunAt3_eq]
  change runEventOf wsCall3 (some (0, pt3Out)) = rawRunAt 3
  exact runEvent_eq_mk rfl rfl rawRun3_in_eq.symm rawRun3_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun3_out_eq])

private theorem skrTrace_ev4 : runEventOf skrCall4 (some (0, skrPt4Out)) = skrRawRunAt 4 := by
  obtain ⟨bs4, h14, h4eq⟩ := skrRawRunAt4_wit
  have hbs4 : c1Out = bs4 := rawRun1_out_eq.symm.trans (rawExitOutAt_of_some h14)
  rw [h4eq]
  exact runEvent_eq_mk rfl rfl hbs4 skrCoins4_hex_eq.symm (congrArg (fun x => some (0, x)) pt1_hex_eq)

private theorem skrTrace_ev5 : runEventOf skrCall5 (some (0, skrPt5Out)) = skrRawRunAt 5 := by
  obtain ⟨bs5, h15, h5eq⟩ := skrRawRunAt5_wit
  have hbs5 : c1Out = bs5 := rawRun1_out_eq.symm.trans (rawExitOutAt_of_some h15)
  rw [h5eq]
  exact runEvent_eq_mk rfl rfl hbs5 skrCoins5_hex_eq.symm (congrArg (fun x => some (0, x)) pt1_hex_eq)

private theorem skrTrace_events_eq :
    [.run (runEventOf skrCall0 (some (0, []))), .run (runEventOf skrCall1 (some (0, skrC1Out))),
     .run (runEventOf skrCall2 (some (0, skrC2Out))), .run (runEventOf skrCall3 (some (0, skrPt3Out))),
     .run (runEventOf skrCall4 (some (0, skrPt4Out))), .run (runEventOf skrCall5 (some (0, skrPt5Out)))] =
      skrTrace := by
  rw [skrTrace_decomp, skrTrace_ev0, skrTrace_ev1, skrTrace_ev2, skrTrace_ev3, skrTrace_ev4, skrTrace_ev5]

private theorem argv_init_bob : ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] =
    (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
private theorem argv_send_bob : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
    (Cmd.send ⟨bobUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
private theorem argv_recv_alice : ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] =
    (Cmd.recv ⟨aliceUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, aliceUuid, nat_repr_one]

/-- Reduces `(cliCompShapeReal addrs).ImplHalf` at `CliSetupMatchesRealPinned setup` on `H` to the
six direct-ELF `cliRunElf H addrs` runs and `ValidStepFiles` (0 `RealHooksAgreeOnInput` guards). -/
theorem impl_half_real_of_six_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 files5 = true)
    (hRun0 : cliRunElf H addrs skrInp0 = some (skrOut0 files0))
    (hRun1 : cliRunElf H addrs (skrInp1 files0) = some (skrOut1 files1))
    (hRun2 : cliRunElf H addrs (skrInp2 files1) = some (skrOut2 files2))
    (hRun3 : cliRunElf H addrs skrInp3 = some (skrOut3 files3))
    (hRun4 : cliRunElf H addrs (skrInp4 files3) = some (skrOut4 files4))
    (hRun5 : cliRunElf H addrs (skrInp5 files4) = some (skrOut5 files5)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.trace := by
  unfold ValidStepFiles sameStepDirs at hValid
  simp only [Bool.and_eq_true] at hValid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, _hv5⟩, hs0⟩, hs1⟩, ⟨⟨⟨_hsame0, _hsame1⟩, hsame3⟩, _hsame4⟩⟩ := hValid
  obtain ⟨iw0, _, _, hc, hReal⟩ := cliSetupMatchesReal_satisfiable skrSetup skrSetup_plausible
  let interp := iw0.1
  let r := compRecordsReal interp skrSetup
  have ha : r.alice = "alice" := rfl
  have hb : r.bob = "bob" := rfl
  have hFits : CliSetupMatchesRealPinned skrSetup (interp, realCliHooks) r :=
    Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_of_plausible
      skrSetup skrSetup_plausible hc hReal
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, skrTrace_invertsGuarded interp r⟩
  have hba : ("bob" : String) ≠ "alice" := by decide
  let a0 := wsAliceBaseList; let b0 := wsBobBaseList
  let a1 := scrubList files0; let a2 := scrubList files1; let a3 := scrubList files2
  let b3 := scrubList files3; let b4 := scrubList files4
  have hv_a1 := scrubList_valid hv0; have hv_a2 := scrubList_valid hv1
  have hv_b3 := scrubList_valid hv3; have hv_b4 := scrubList_valid hv4
  let t0 := mkTurn (filesOf a0) (filesOf b0) [] false
  let t1 := mkTurn (filesOf a1) (filesOf b0) [] false
  let t2 := mkTurn (filesOf a2) (filesOf b0) [s1] false
  let t3 := mkTurn (filesOf a3) (filesOf b0) [s1, s2] false
  let t4 := mkTurn (filesOf a3) (filesOf b3) [s1, s2] false
  let t5 := mkTurn (filesOf a3) (filesOf b4) [s1, s2] false
  have hinit : CliTurn.init (initDirs interp r) = t0 := by
    unfold CliTurn.init t0 mkTurn; rw [initDirs_real_eq_wsBase hReal]
  change CliTraces (elfRel H) interp r (CliTurn.init (initDirs interp r)) skrTrace
  rw [hinit, ← skrTrace_events_eq]
  have ht01 : t0.after r skrCall0 0 [] (filesOf files0) = t1 := by
    simpa [t0, t1, a1, show skrCall0.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a0) (bDir := filesOf b0) (sent := []) (c := skrCall0) (out := []) rfl hv0
  have ht12 : t1.after r skrCall1 0 skrC1Out (filesOf files1) = t2 := by
    simpa [t1, t2, a2, show skrCall1.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c1Out] using
      after_alice_mkTurn hb (aDir := filesOf a1) (bDir := filesOf b0) (sent := []) (c := skrCall1) (out := skrC1Out) rfl hv1
  have ht23 : t2.after r skrCall2 0 skrC2Out (filesOf files2) = t3 := by
    simpa [t2, t3, a3, show skrCall2.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c2Out] using
      after_alice_mkTurn hb (aDir := filesOf a2) (bDir := filesOf b0) (sent := [s1]) (c := skrCall2) (out := skrC2Out) rfl hv2
  have ht34 : t3.after r skrCall3 0 skrPt3Out (filesOf files3) = t4 := after_bob_call3 ha hb hv3
  have ht45 : t4.after r skrCall4 0 skrPt4Out (filesOf files4) = t5 := after_bob_call4 ha hb hv3 hsame3 hv4
  have hwsBundle_len : (wsBundle.files bundleDir).all (fun x => decide (x.2.length < 2 ^ 31)) = true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true (wsBundle_flat x hx).2
  let Rel := elfRel H
  have hs5 : CliTraces Rel interp r t5 _ :=
    CliTraces.step (leaks := []) (i := skrInp5 files4) (fun _ h => nomatch h)
      (validCall_bob_c1 ha hb hv_b4 (filesOf a3) skrCoins5_len)
      (by simp only [t5, mkTurn, hba, ↓reduceIte, b4, skrInp5]
          exact inputsFor_mkInpArgv _ skrCall5 b4 argv_recv_alice hv_b4 rfl rfl
            (by have := skrCoins5_len; dsimp only [skrCall5]; omega))
      hRun5 (CliTraces.done _)
  have hs4 : CliTraces Rel interp r t4 _ :=
    CliTraces.step (leaks := []) (i := skrInp4 files3) (fun _ h => nomatch h)
      (validCall_bob_c1 ha hb hv_b3 (filesOf a3) skrCoins4_len)
      (by simp only [t4, mkTurn, hba, ↓reduceIte, b3, skrInp4]
          exact inputsFor_mkInpArgv _ skrCall4 b3 argv_recv_alice hv_b3 rfl rfl
            (by have := skrCoins4_len; dsimp only [skrCall4]; omega))
      hRun4 (ht45.symm ▸ hs5)
  have hs3 : CliTraces Rel interp r t3 _ :=
    CliTraces.step (leaks := []) (i := skrInp3) (fun _ h => nomatch h)
      (validCall3 ha hb (filesOf a3))
      (by simp only [t3, mkTurn, show skrCall3.party = "bob" from rfl, hba, ↓reduceIte, b0, skrInp3, wsInp3]
          exact inputsFor_mkInpArgv _ skrCall3 b0 argv_recv_alice wsBobBaseList_valid rfl rfl
            (by have := coins3_len; dsimp only [skrCall3, wsCall3]; omega))
      hRun3 (ht34.symm ▸ hs4)
  have hs2 : CliTraces Rel interp r t2 _ :=
    CliTraces.step (leaks := []) (i := skrInp2 files1) (fun _ h => nomatch h)
      (validCall_send ha hv_a2 hs1 (by decide) rfl coins2_len pt2_len_lt)
      (by simp only [t2, mkTurn, show skrCall2.party = "alice" from rfl, ↓reduceIte, a2, skrInp2, wsInp2]
          exact inputsFor_mkInpArgv _ skrCall2 a2 argv_send_bob hv_a2 rfl rfl
            (by have := coins2_len; dsimp only [skrCall2, wsCall2]; omega))
      hRun2 (ht23.symm ▸ hs3)
  have hs1_tr : CliTraces Rel interp r t1 _ :=
    CliTraces.step (leaks := []) (i := skrInp1 files0) (fun _ h => nomatch h)
      (validCall_send ha hv_a1 hs0 (by decide) rfl coins1_len pt1_len_lt)
      (by simp only [t1, mkTurn, show skrCall1.party = "alice" from rfl, ↓reduceIte, a1, skrInp1, wsInp1]
          exact inputsFor_mkInpArgv _ skrCall1 a1 argv_send_bob hv_a1 rfl rfl
            (by have := coins1_len; dsimp only [skrCall1, wsCall1]; omega))
      hRun1 (ht12.symm ▸ hs2)
  exact CliTraces.step (leaks := []) (i := skrInp0) (fun _ h => nomatch h)
    (validCall_init_real hReal wsAliceBaseList_valid wsAliceBaseList_no_sess rfl coins0_len)
    (by simp only [t0, mkTurn, show skrCall0.party = "alice" from rfl, ↓reduceIte, a0, skrInp0, wsInp0]
        exact inputsFor_mkInpArgv _ skrCall0 a0 argv_init_bob wsAliceBaseList_valid wsBundle_paths_valid hwsBundle_len
          (by have := coins0_len; dsimp only [skrCall0, wsCall0]; omega))
    hRun0 (ht01.symm ▸ hs1_tr)

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ImplTraceReal
