/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.RealPub

/-!
# CLI Execution Trace Prefix `Calls 0..2` (`N33PrekeyOmittedOtpkRemovalCli`, Session 1)

Proves Session 1 CLI step inversions (`Call 0`: `alice init A1`, `Call 1`: `alice send m1`,
`Call 2`: `bob recv m1` on `koBobBaseList` with `withOpk = true` and `opkId = 3`) on `keepOpkI0`,
stepping `CliTurn.init (initDirs keepOpkI0 r)` over `N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail` from the
Session 1 exit continuation turn (`calls0to2_traces`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Calls0to2

open Arm64 (FsPath FsEntry FsState normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup HonestBundle ecKey kyberKey pubBytes clamp secretBytes setupPublic
   parsePreKeyWire preKeyWire sentBody PqFromHonest slice)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn CliTraces DirectorySnapshot InputsFor FilesBounded StdinBounded BobCallAllowed
   ValidCall PreKeyNoMatch coinsLen SamePath scrub parseBundleFiles bundleBlob BundleFilesFlat
   HonestBundleFiles RealPrimsMatch aliceUuid bobUuid addrOf nameOf peerNameOf peerOf sessionPathOf
   textBytes idSecret peerIdSecret regIdOf commonFiles bobPreKeyFiles initDirs runInput runEventOf)
open CryptoVerification.RecordCodecs
  (IdentityKeyPairStructure SignedPreKeyRecordStructure PreKeyRecordStructure)
open CryptoVerification.SignalSession
  (Inputs Outcome Cmd PublicBundle Address filesOf fsView stdioPaths partyDirs bundleDir coinsFile
   addressFile identityKeyPairFile registrationIdFile identityFile sessionFile signedPreKeyFile
   oneTimePreKeyFile lastResortKyberPreKeyFile baseKeysFile le32)
open Symbolic.BugInjection (PQXDHSpqrSetup hexBytes SetupMatches)
open Symbolic.BugInjection.NaturalMutants.Witnesses
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0 (keepOpkI0 keepOpkLookupPub)

abbrev FileList : Type := List (String × HwBytes)
abbrev koSetup : PQXDHSpqrSetup := N33PrekeyOmittedOtpkRemovalCli.setup
abbrev koTrace : List CliEvent := N33PrekeyOmittedOtpkRemovalCli.trace

def rawRunAt (k : Nat) : RunEvent := match koTrace[k]? with
  | some (.run ev) => ev
  | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

def rawExitOutAt (k : Nat) : HwBytes :=
  match (rawRunAt k).exit with | some (_, out) => out | none => []

private theorem rawExitOutAt_of_some {k : Nat} {c : Nat} {out : HwBytes}
    (h : (rawRunAt k).exit = some (c, out)) : rawExitOutAt k = out := by
  unfold rawExitOutAt; rw [h]

/-! ## Fast Pre-Elaborated Witness Byte Payloads (`Calls 0..2`) -/

def hexBytesChars (cs : List Char) : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) cs

theorem hexBytes_eq_hexBytesChars (s : String) : hexBytes s = hexBytesChars s.toList := rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem hexBytes_of_ofList (s : String) (cs : List Char) (bs : HwBytes)
    (hs : s = String.ofList cs) (hb : hexBytesChars cs = bs) : hexBytes s = bs := by
  rw [hexBytes_eq_hexBytesChars, hs, String.toList_ofList, hb]

section FastHex
open Lean Meta Elab Command

private meta def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private meta def parseHexStr (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigitVal a + hexDigitVal b) :: go rest
    | _ => []
  go s.toList

private meta def buildByteListExpr (s : String) : Expr := Id.run do
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut bsExpr := mkApp (mkConst ``List.nil [0]) bv8Ty
  for b in (parseHexStr s).reverse do
    bsExpr := mkApp3 (mkConst ``List.cons [0]) bv8Ty
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b.toNat)) bsExpr
  return bsExpr

private meta def buildCharListExpr (s : String) : Expr := Id.run do
  let charTy := mkConst ``Char
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do
    csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
  return csExpr

local elab "fast_hex_bytes " rhs:term : term => do
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
  let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
  return buildByteListExpr s

local elab "def_fast_hex_eq " thmId:ident " : " rhs:term " := " defId:ident : command => do
  liftTermElabM do
    let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let listCharTy := mkApp (mkConst ``List [0]) (mkConst ``Char)
    let strTy := mkConst ``String
    let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
    let defConst := mkConst (← realizeGlobalConstNoOverloadWithInfo defId)
    let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
    let sLit := mkStrLit s
    let hexStrExpr := mkApp (mkConst ``Symbolic.BugInjection.hexBytes) sLit
    let eqEv ← if rhsExpr.isAppOfArity ``rawExitOutAt 1 then
        let kExpr := rhsExpr.getAppArgs[0]!
        let hExit ← mkEqRefl (mkProj ``RunEvent 4 (mkApp (mkConst ``rawRunAt) kExpr))
        pure <| mkApp4 (mkConst ``rawExitOutAt_of_some) kExpr (mkNatLit 0) hexStrExpr hExit
      else pure <| mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty rhsExpr
    let csExpr ← if s.length > 512 then
        let csName := (← getCurrNamespace) ++ Name.mkSimple s!"_cs_{thmId.getId}"
        addDecl <| .defnDecl {
          name := csName, levelParams := [], type := listCharTy,
          value := buildCharListExpr s, hints := .regular 0, safety := .safe
        }
        pure (mkConst csName)
      else pure (buildCharListExpr s)
    let hsPrf := mkApp2 (mkConst ``Eq.refl [1]) strTy sLit
    let hbPrf := mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty defConst
    let eqHexGo := mkApp5 (mkConst ``hexBytes_of_ofList) sLit csExpr defConst hsPrf hbPrf
    let fullPrf := mkAppN (mkConst ``Eq.trans [1]) #[listBv8Ty, rhsExpr, hexStrExpr, defConst, eqEv, eqHexGo]
    let declName := (← getCurrNamespace) ++ thmId.getId
    let fullTy := mkApp3 (mkConst ``Eq [1]) listBv8Ty rhsExpr defConst
    addDecl <| .thmDecl { name := declName, levelParams := [], type := fullTy, value := fullPrf }

def c0InFast : HwBytes := fast_hex_bytes (rawRunAt 0).input
def nilBytes : HwBytes := []
def koCoins0 : HwBytes := fast_hex_bytes (rawRunAt 0).coins
def koPt1 : HwBytes := fast_hex_bytes (rawRunAt 1).input
def koCoins1 : HwBytes := fast_hex_bytes (rawRunAt 1).coins
def koOutBytes1 : HwBytes := fast_hex_bytes (rawExitOutAt 1)
def koCoins2 : HwBytes := fast_hex_bytes (rawRunAt 2).coins
def koOutBytes2 : HwBytes := fast_hex_bytes (rawExitOutAt 2)

def_fast_hex_eq rawRun0_in_eq : (rawRunAt 0).input := c0InFast
def_fast_hex_eq rawRun0_coins_eq : (rawRunAt 0).coins := koCoins0
def_fast_hex_eq rawRun0_out_eq : rawExitOutAt 0 := nilBytes
def_fast_hex_eq rawRun1_in_eq : (rawRunAt 1).input := koPt1
def_fast_hex_eq rawRun1_coins_eq : (rawRunAt 1).coins := koCoins1
def_fast_hex_eq rawRun1_out_eq : rawExitOutAt 1 := koOutBytes1
def_fast_hex_eq rawRun2_in_eq : (rawRunAt 2).input := koOutBytes1
def_fast_hex_eq rawRun2_coins_eq : (rawRunAt 2).coins := koCoins2
def_fast_hex_eq rawRun2_out_eq : rawExitOutAt 2 := koOutBytes2
end FastHex

/-! ## Pure `FileList` Evaluation & Scrubbing Algebra -/

def cliDirPaths : List FsPath := partyDirs.map normalizePath ++ [[bundleDir]]
def isCliFilePath (p : String) : Bool :=
  let np := normalizePath p
  !np.isEmpty && !(stdioPaths.map normalizePath).contains np && !cliDirPaths.contains np &&
    ((FsPath.nonEmptyPrefixes np).dropLast).all (fun pref => cliDirPaths.contains pref) &&
    !Arm64.hasLeadingSlash p && !Arm64.hasDotDot p
def validFileList (l : FileList) : Bool := l.all (fun x => isCliFilePath x.1 && decide (x.2.length < 2 ^ 31))
def foldStep (np : FsPath) (acc : Option HwBytes) (x : String × HwBytes) : Option HwBytes :=
  if np == normalizePath x.1 then some x.2 else acc
def evalFileList (l : FileList) (p : String) : Option HwBytes := l.foldl (foldStep (normalizePath p)) none

private def entryFileBytes : Option FsEntry → Option HwBytes
  | some (.file bs) => some bs
  | _ => none

private def fsStepFile (fs : FsState) (x : String × HwBytes) : FsState :=
  (((FsPath.nonEmptyPrefixes (normalizePath x.1)).dropLast).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile x.1 (some (.file x.2))

private theorem setDir_foldl_nonFile {ancs : List FsPath} {np : FsPath} (fs : FsState)
    (h0 : entryFileBytes (fs.entries np) = none) :
    entryFileBytes ((ancs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries np) = none := by
  induction ancs generalizing fs with
  | nil => exact h0
  | cons a rest ih => apply ih; unfold FsState.setEntry; dsimp only; split <;> [rfl; exact h0]

private theorem setDir_foldl_outside {ancs : List FsPath} {np : FsPath} (fs : FsState)
    (hancs : ∀ pref ∈ ancs, pref ∈ cliDirPaths) (hnp : np ∉ cliDirPaths) :
    (ancs.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries np = fs.entries np := by
  induction ancs generalizing fs with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ∈ cliDirPaths := hancs a (List.mem_cons_self ..)
    have hne : (np == a) = false := beq_eq_false_iff_ne.mpr (fun h => hnp (h ▸ ha))
    have hstep : (fs.setEntry a (some .dir)).entries np = fs.entries np := by
      unfold FsState.setEntry; dsimp only; rw [hne]; rfl
    rw [List.foldl_cons, ih _ (fun p hp => hancs p (List.mem_cons_of_mem a hp)), hstep]

private theorem isCliFilePath_props {p : String} (h : isCliFilePath p = true) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath ∧
    normalizePath p ∉ cliDirPaths ∧
    (∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast, pref ∈ cliDirPaths) ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  unfold isCliFilePath at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(fun hemp => by rw [hemp] at h; cases h.1.1.1.1.1), h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem foldl_fsStepFile_nonFile {l : FileList} {np : FsPath} (fs : FsState)
    (hl : ∀ x ∈ l, isCliFilePath x.1 = true) (hnp : np = [] ∨ np ∈ cliDirPaths)
    (h0 : entryFileBytes (fs.entries np) = none) :
    entryFileBytes ((l.foldl fsStepFile fs).entries np) = none := by
  induction l generalizing fs with
  | nil => exact h0
  | cons x rest ih =>
    obtain ⟨hne_nil, _, hnot_dir, _⟩ := isCliFilePath_props (hl x (List.mem_cons_self ..))
    have hne : (np == normalizePath x.1) = false := beq_eq_false_iff_ne.mpr fun heq =>
      hnp.elim (fun h => hne_nil (heq.symm.trans h)) (fun hdir => hnot_dir (heq ▸ hdir))
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
    unfold fsStepFile FsState.setFile; rw [FsState.setEntry]; dsimp only; rw [hne]
    exact setDir_foldl_nonFile fs h0

private theorem foldl_fsStepFile_file {l : FileList} {np : FsPath} (fs : FsState) (acc : Option HwBytes)
    (hl : ∀ x ∈ l, isCliFilePath x.1 = true) (hnot_dir : np ∉ cliDirPaths)
    (h0 : entryFileBytes (fs.entries np) = acc) :
    entryFileBytes ((l.foldl fsStepFile fs).entries np) = l.foldl (foldStep np) acc := by
  induction l generalizing fs acc with
  | nil => exact h0
  | cons x rest ih =>
    have hanc_eq := setDir_foldl_outside fs (isCliFilePath_props (hl x (List.mem_cons_self ..))).2.2.2.1 hnot_dir
    have hstep : entryFileBytes ((fsStepFile fs x).entries np) = foldStep np acc x := by
      unfold fsStepFile FsState.setFile; rw [FsState.setEntry]; dsimp only; unfold foldStep
      split <;> [rfl; rw [hanc_eq, h0]]
    exact ih (fsStepFile fs x) _ (fun y hy => hl y (List.mem_cons_of_mem x hy)) hstep

private theorem foldStep_eq_none_of_not_match {l : FileList} {np : FsPath}
    (h : ∀ x ∈ l, (np == normalizePath x.1) = false) : l.foldl (foldStep np) none = none := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]; unfold foldStep; rw [h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem filesOf_eq_evalFileList {l : FileList}
    (hl : l.all (fun x => isCliFilePath x.1) = true) (p : String) : filesOf l p = evalFileList l p := by
  have hall : ∀ x ∈ l, isCliFilePath x.1 = true := fun x hx => List.all_eq_true.mp hl x hx
  unfold filesOf fsView Arm64.Process.initFsState evalFileList
  dsimp only [FsState.files, FsState.getEntry, FsState.setFd]
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp only [hstd, ↓reduceIte]; exact (foldStep_eq_none_of_not_match fun x hx =>
      beq_eq_false_iff_ne.mpr fun heq => (isCliFilePath_props (hall x hx)).2.1 (heq ▸ hstd)).symm
  · simp only [hstd, ↓reduceIte]; by_cases hemp : (normalizePath p).isEmpty = true
    · simp only [hemp, ↓reduceIte]; have hnil : normalizePath p = [] := List.isEmpty_iff.mp hemp
      exact (foldStep_eq_none_of_not_match fun x hx =>
        beq_eq_false_iff_ne.mpr fun heq => (isCliFilePath_props (hall x hx)).1 (heq.symm.trans hnil)).symm
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hempty_init : entryFileBytes (({} : FsState).entries (normalizePath p)) = none := by
        show entryFileBytes (if (normalizePath p).isEmpty then some .dir else none) = none
        simp [hemp, entryFileBytes]
      by_cases hdir : normalizePath p ∈ cliDirPaths
      · have lhs_none := foldl_fsStepFile_nonFile ({} : FsState) hall (Or.inr hdir) hempty_init
        have rhs_none := foldStep_eq_none_of_not_match fun x hx =>
          beq_eq_false_iff_ne.mpr fun heq => (isCliFilePath_props (hall x hx)).2.2.1 (heq ▸ hdir)
        change entryFileBytes ((l.foldl fsStepFile ({} : FsState)).entries (normalizePath p)) = _
        rw [lhs_none, rhs_none]
      · change entryFileBytes ((l.foldl fsStepFile ({} : FsState)).entries (normalizePath p)) = _
        exact foldl_fsStepFile_file ({} : FsState) none hall hdir hempty_init

theorem validFileList_paths {l : FileList} (h : validFileList l = true) :
    l.all (fun x => isCliFilePath x.1) = true :=
  List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

theorem validFileList_filter {l : FileList} (pred : (String × HwBytes) → Bool)
    (h : validFileList l = true) : validFileList (l.filter pred) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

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

def sameEval (l1 l2 : FileList) : Bool :=
  l1.all (fun x => evalFileList l1 x.1 == evalFileList l2 x.1) &&
  l2.all (fun x => evalFileList l1 x.1 == evalFileList l2 x.1)

private theorem evalFileList_eq_of_norm_eq {l : FileList} {p q : String}
    (h : normalizePath p = normalizePath q) : evalFileList l p = evalFileList l q := by
  unfold evalFileList; rw [h]

theorem evalFileList_eq_of_sameEval {l1 l2 : FileList} (hs : sameEval l1 l2 = true) (p : String) :
    evalFileList l1 p = evalFileList l2 p := by
  unfold sameEval at hs
  obtain ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hs
  by_cases hm1 : ∃ x ∈ l1, normalizePath x.1 = normalizePath p
  · obtain ⟨x, hx, hnx⟩ := hm1
    rw [evalFileList_eq_of_norm_eq (l := l1) hnx.symm, evalFileList_eq_of_norm_eq (l := l2) hnx.symm]
    exact beq_iff_eq.mp (List.all_eq_true.mp ha1 x hx)
  · by_cases hm2 : ∃ x ∈ l2, normalizePath x.1 = normalizePath p
    · obtain ⟨x, hx, hnx⟩ := hm2
      rw [evalFileList_eq_of_norm_eq (l := l1) hnx.symm, evalFileList_eq_of_norm_eq (l := l2) hnx.symm]
      exact beq_iff_eq.mp (List.all_eq_true.mp ha2 x hx)
    · have h1 : evalFileList l1 p = none :=
        foldStep_eq_none_of_not_match fun x hx =>
          beq_eq_false_iff_ne.mpr fun h => hm1 ⟨x, hx, h.symm⟩
      have h2 : evalFileList l2 p = none :=
        foldStep_eq_none_of_not_match fun x hx =>
          beq_eq_false_iff_ne.mpr fun h => hm2 ⟨x, hx, h.symm⟩
      rw [h1, h2]

theorem filesOf_append_eq_of_sameEval {l1 l2 extra : FileList}
    (hl1 : l1.all (fun x => isCliFilePath x.1) = true)
    (hl2 : l2.all (fun x => isCliFilePath x.1) = true)
    (hex : extra.all (fun x => isCliFilePath x.1) = true)
    (hs : sameEval l1 l2 = true) (p : String) :
    filesOf (l1 ++ extra) p = filesOf (l2 ++ extra) p := by
  have h1 : (l1 ++ extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hl1, hex]; rfl
  have h2 : (l2 ++ extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hl2, hex]; rfl
  rw [filesOf_eq_evalFileList h1, filesOf_eq_evalFileList h2,
      evalFileList_append, evalFileList_append, evalFileList_eq_of_sameEval hs p]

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

theorem filesBounded_of_validFileList {l : FileList} (h : validFileList l = true) :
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

def scrubPred (np : FsPath) : Bool := (np == normalizePath coinsFile) || (np.head? == some bundleDir)
def scrubList (l : FileList) : FileList := l.filter (fun x => !scrubPred (normalizePath x.1))
theorem scrubList_valid {l : FileList} (h : validFileList l = true) :
    validFileList (scrubList l) = true := validFileList_filter (fun x => !scrubPred (normalizePath x.1)) h

theorem scrub_filesOf_eq_scrubList {l : FileList} (hl : validFileList l = true) :
    scrub (filesOf l) = filesOf (scrubList l) := by
  have hp_orig := validFileList_paths hl; have hp_scr := validFileList_paths (scrubList_valid hl)
  funext p; rw [filesOf_eq_evalFileList hp_scr, scrubList, evalFileList_filterOutPath]
  unfold scrub SamePath scrubPred; rw [filesOf_eq_evalFileList hp_orig]

def clearSessionList (sessPath : String) (l : FileList) : FileList :=
  l.filter (fun x => !(normalizePath x.1 == normalizePath sessPath))

theorem clearSessionList_valid {sessPath : String} {l : FileList} (h : validFileList l = true) :
    validFileList (clearSessionList sessPath l) = true :=
  validFileList_filter (fun x => !(normalizePath x.1 == normalizePath sessPath)) h

theorem clearSession_filesOf_eq_clearSessionList {sessPath : String} {l : FileList}
    (hl : validFileList l = true) :
    (fun path => if SamePath path sessPath then none else filesOf l path) =
      filesOf (clearSessionList sessPath l) := by
  have hp_orig := validFileList_paths hl
  have hp_clr := validFileList_paths (clearSessionList_valid (sessPath := sessPath) hl)
  funext p
  rw [filesOf_eq_evalFileList hp_clr, clearSessionList,
      evalFileList_filterOutPath (fun np => np == normalizePath sessPath) l p]
  unfold SamePath
  rw [filesOf_eq_evalFileList hp_orig]

def mkInpArgv (argv : List String) (c : CliCall) (base : FileList) : Inputs :=
  { argv, dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => []),
    files := base ++ c.extra, stdin := c.stdin }

private theorem extra_paths_valid (c : CliCall) (hb : c.bundle.all (fun x => isCliFilePath x.1) = true) :
    c.extra.all (fun x => isCliFilePath x.1) = true := by
  unfold CliCall.extra; rw [List.all_append, hb, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only; decide

theorem inputsFor_mkInpArgv (argv : List String) (c : CliCall) (base : FileList)
    (hargv : argv = c.cmd.argv)
    (hbase : validFileList base = true) (hbundle : c.bundle.all (fun x => isCliFilePath x.1) = true)
    (hbundle_len : c.bundle.all (fun x => decide (x.2.length < 2 ^ 31)) = true := by decide +kernel)
    (hcoins_len : c.coins.length < 2 ^ 31 := by decide +kernel) :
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

def hasNonEmptySession (l : FileList) (sessPath : String) : Bool :=
  match evalFileList l sessPath with | some b => !b.isEmpty | none => false

/-! ## Setup Bundle, Initial Directories (`withOpk = true`, `opkId = 3`), and Session 1 Calls -/

def koAliceSessPath : String := "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"
def koBobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
def koPub (sk : HwBytes) : HwBytes := keepOpkLookupPub (clamp sk)
def textBytesFast (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map fun b => BitVec.ofNat 8 b.toNat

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

theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem toString_three : toString (3 : Nat) = "3" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_three.mpr rfl]; rfl
private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl
private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

def koBundle : PublicBundle :=
  { identityKey := ecKey (koPub koSetup.bobId), registrationId := koSetup.regIdB
    signedId := koSetup.spkId, signedKey := ecKey (koPub koSetup.spk), signedSig := koSetup.spkSig
    kyberId := koSetup.kpkId, kyberKey := kyberKey koSetup.kyberPk, kyberSig := koSetup.kyberPkSig
    oneTime := some (koSetup.opkId, ecKey (koPub koSetup.opk)) }

def koAliceBaseList : FileList :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨ecKey (koPub koSetup.aliceId), koSetup.aliceId⟩),
   (registrationIdFile, le32 koSetup.regIdA),
   (identityFile bobUuid, ecKey (koPub koSetup.bobId))]

def koBobBaseList : FileList :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨ecKey (koPub koSetup.bobId), koSetup.bobId⟩),
   (registrationIdFile, le32 koSetup.regIdB),
   (identityFile aliceUuid, ecKey (koPub koSetup.aliceId)),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨koSetup.spkId, ecKey (koPub koSetup.spk), koSetup.spk, koSetup.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨koSetup.kpkId, kyberKey koSetup.kyberPk, kyberKey (koSetup.kyberSec.drop 1), koSetup.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", []),
   ("one-time-pre-keys/3", PreKeyRecordStructure.encode
     ⟨koSetup.opkId, ecKey (koPub koSetup.opk), koSetup.opk⟩)]

theorem koAliceBaseList_valid : validFileList koAliceBaseList = true := by decide +kernel
theorem koBobBaseList_valid : validFileList koBobBaseList = true := by decide +kernel
theorem koBundle_paths_valid : (koBundle.files bundleDir).all (fun x => isCliFilePath x.1) = true := by decide +kernel
theorem koAliceBaseList_no_sess : evalFileList koAliceBaseList koAliceSessPath = none := by decide +kernel
theorem koBobBaseList_no_sess : evalFileList koBobBaseList koBobSessPath = none := by decide +kernel

private theorem parseBundleFiles_congr {d1 d2 : DirectorySnapshot} (h : ∀ p, d1 p = d2 p) :
    parseBundleFiles d1 = parseBundleFiles d2 := by have hd : d1 = d2 := funext h; subst hd; rfl

private def publicBundleEq (a b : PublicBundle) : Bool :=
  a.identityKey == b.identityKey && a.registrationId == b.registrationId &&
  a.signedId == b.signedId && a.signedKey == b.signedKey && a.signedSig == b.signedSig &&
  a.kyberId == b.kyberId && a.kyberKey == b.kyberKey && a.kyberSig == b.kyberSig && a.oneTime == b.oneTime

private theorem parseBundle_koBundle_eval :
    parseBundleFiles (evalFileList (koBundle.files bundleDir)) = some koBundle := by
  have h : (match parseBundleFiles (evalFileList (koBundle.files bundleDir)) with
      | some b => publicBundleEq b koBundle | none => false) = true := by decide +kernel
  cases hp : parseBundleFiles (evalFileList (koBundle.files bundleDir)) <;> rw [hp] at h
  · cases h
  · rename_i b; cases b; unfold publicBundleEq at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

theorem parseBundle_koBundle : parseBundleFiles (filesOf (koBundle.files bundleDir)) = some koBundle := by
  rw [parseBundleFiles_congr (filesOf_eq_evalFileList koBundle_paths_valid)]; exact parseBundle_koBundle_eval

theorem bundleBlob_koBundle_eq_c0In : bundleBlob koBundle = c0InFast := by decide +kernel

theorem koBundle_flat : BundleFilesFlat (koBundle.files bundleDir) := by
  have hdec : (koBundle.files bundleDir).all (fun f =>
      (match normalizePath f.1 with | [d, _] => d == bundleDir | _ => false) &&
      decide (f.2.length < 2 ^ 31)) = true := by decide +kernel
  intro f hf; have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdec f hf)
  refine ⟨?_, of_decide_eq_true h.2⟩
  rcases hnp : normalizePath f.1 with _ | ⟨d, _ | ⟨name, _ | _⟩⟩ <;> rw [hnp] at h
  · cases h.1
  · cases h.1
  · exact ⟨name, congrArg (· :: [name]) (beq_iff_eq.mp h.1)⟩
  · cases h.1

private theorem pubBytes_keepOpkI0 (sk : HwBytes) : pubBytes keepOpkI0 sk = koPub sk := by
  unfold pubBytes koPub
  rw [show keepOpkI0 DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp sk] =
      some (keepOpkLookupPub (clamp sk)) from rfl]
  rfl

private theorem koBundle_honest_slices :
    slice (bundleBlob koBundle) 46 33 = ecKey (koPub koSetup.spk) ∧
    slice (bundleBlob koBundle) 79 64 = koSetup.spkSig ∧
    slice (bundleBlob koBundle) 147 1569 = kyberKey koSetup.kyberPk ∧
    slice (bundleBlob koBundle) 1716 64 = koSetup.kyberPkSig ∧
    slice (bundleBlob koBundle) 1780 33 = ecKey (koPub koSetup.bobId) := by decide +kernel

theorem koBundle_honestFiles_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hcomp : SetupMatches { koSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp) :
    HonestBundleFiles interp r (koBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_koBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, _, _, _, _, _, _, hs1, hs2, ho5, ho6, ho7, _⟩ := hcomp
  dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
  rw [hs1, hs2, ho5, ho6, ho7,
      RealPub.pubBytes_real_spk hReal, RealPub.pubBytes_real_bobId hReal]
  exact koBundle_honest_slices

theorem initDirs_eq_koBase_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hcomp : SetupMatches { koSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp)
    (halice : r.alice = "alice") (hbob : r.bob = "bob") :
    initDirs interp r = (fun q => if q = "alice" then filesOf koAliceBaseList
      else if q = "bob" then filesOf koBobBaseList else fun _ => none) := by
  obtain ⟨_, ⟨hwopk, hopkId, hs6⟩, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hsec, _⟩ := hcomp
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    rw [hspkId]; unfold signedPreKeyFile; rw [show koSetup.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    rw [hkpkId]; unfold lastResortKyberPreKeyFile; rw [show koSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkId]; unfold baseKeysFile; rw [show koSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hopkF : oneTimePreKeyFile r.opkId = "one-time-pre-keys/3" := by
    rw [hopkId]; unfold oneTimePreKeyFile; rw [show koSetup.opkId.toNat = 3 from rfl, toString_three]; rfl
  have hpA : pubBytes interp koSetup.aliceId = koPub koSetup.aliceId :=
    RealPub.pubBytes_real_aliceId hReal
  have hpB : pubBytes interp koSetup.bobId = koPub koSetup.bobId :=
    RealPub.pubBytes_real_bobId hReal
  have hpS : pubBytes interp koSetup.spk = koPub koSetup.spk :=
    RealPub.pubBytes_real_spk hReal
  have hpO : pubBytes interp koSetup.opk = koPub koSetup.opk :=
    RealPub.pubBytes_real_opk hReal
  funext q; unfold initDirs; rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles koAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes,
      DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, regIdOf, peerNameOf, halice,
      hs0, hs1, hregA, hpA, hpB]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles koBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF, hopkF]
      simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.opkSecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf, halice, hba,
        hwopk, hs0, hs1, hs2, hs6, ho5, ho6, ho7, hregB, hspkId, hkpkId, hopkId, hsec,
        hpA, hpB, hpS, hpO]
    · simp [hqa, hqb]

theorem koBundle_honestFiles {r : ProtocolSetup} (hcomp : SetupMatches koSetup keepOpkI0 r) :
    HonestBundleFiles keepOpkI0 r (koBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_koBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, _, _, _, _, _, _, hs1, hs2, ho5, ho6, ho7, _⟩ := hcomp
  dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
  rw [pubBytes_keepOpkI0, pubBytes_keepOpkI0, hs1, hs2, ho5, ho6, ho7]; exact koBundle_honest_slices

theorem initDirs_eq_koBase {r : ProtocolSetup} (hcomp : SetupMatches koSetup keepOpkI0 r)
    (halice : r.alice = "alice") (hbob : r.bob = "bob") :
    initDirs keepOpkI0 r = (fun q => if q = "alice" then filesOf koAliceBaseList
      else if q = "bob" then filesOf koBobBaseList else fun _ => none) := by
  obtain ⟨_, ⟨hwopk, hopkId, hs6⟩, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hsec, _⟩ := hcomp
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    rw [hspkId]; unfold signedPreKeyFile; rw [show koSetup.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    rw [hkpkId]; unfold lastResortKyberPreKeyFile; rw [show koSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkId]; unfold baseKeysFile; rw [show koSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hopkF : oneTimePreKeyFile r.opkId = "one-time-pre-keys/3" := by
    rw [hopkId]; unfold oneTimePreKeyFile; rw [show koSetup.opkId.toNat = 3 from rfl, toString_three]; rfl
  funext q; unfold initDirs; rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles koAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, regIdOf, peerNameOf, halice, pubBytes_keepOpkI0, hs0, hs1, hregA]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles koBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF, hopkF]
      simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.opkSecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm, DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm, DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf, halice, hba, hwopk,
        pubBytes_keepOpkI0, hs0, hs1, hs2, hs6, ho5, ho6, ho7, hregB, hspkId, hkpkId, hopkId, hsec]
    · simp [hqa, hqb]

def s1 : HwBytes := ((parsePreKeyWire koOutBytes1).map (·.message)).getD []
theorem sentBody_koOut1 : sentBody koOutBytes1 = some s1 := by decide +kernel
theorem koOut1_head_ne_whisper : koOutBytes1.head? ≠ some wireWhisperTag := by decide +kernel
theorem koOut1_len_short : koOutBytes1.length + 2048 < 2 ^ 32 := by decide +kernel
theorem koOut1_parsed_ok : ((parsePreKeyWire koOutBytes1).map (fun q =>
    (q.message == s1) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by decide +kernel

theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body := fun m hm => ⟨body, hmem, m, hm, rfl⟩

def koCall0 : CliCall :=
  { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir, bundle := koBundle.files bundleDir, stdin := [], coins := koCoins0 }
def koCall1 : CliCall :=
  { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := koPt1, coins := koCoins1 }
def koCall2 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := koOutBytes1, coins := koCoins2 }

def koInp0 : Inputs := mkInpArgv ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] koCall0 koAliceBaseList
def koInp1 (files0 : FileList) : Inputs := mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] koCall1 (scrubList files0)
def koInp2 : Inputs := mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] koCall2 koBobBaseList

def koOut0 (f0 : FileList) : Outcome := .exited 0 [] (filesOf f0)
def koOut1 (f1 : FileList) : Outcome := .exited 0 koOutBytes1 (filesOf f1)
def koOut2 (f2 : FileList) : Outcome := .exited 0 koOutBytes2 (filesOf f2)

/-! ## Trace Event Equalities (`koRunEvent_eq_0..2`) -/

private theorem runEvent_eq_mk {e1 e2 : RunEvent} (hp : e1.party = e2.party) (hc : e1.cmd = e2.cmd)
    (hi : e1.input = e2.input) (hco : e1.coins = e2.coins) (hex : e1.exit = e2.exit) : e1 = e2 := by
  cases e1; cases e2; dsimp only at hp hc hi hco hex; subst hp hc hi hco hex; rfl

private theorem rawExit_eq {k : Nat} (hk : ∃ out, (rawRunAt k).exit = some (0, out)) :
    (rawRunAt k).exit = some (0, rawExitOutAt k) := by obtain ⟨out, hout⟩ := hk; simp [rawExitOutAt, hout]

theorem koRunEvent_eq_0 : runEventOf koCall0 (some (0, [])) = rawRunAt 0 :=
  runEvent_eq_mk rfl rfl
    (by dsimp only [runEventOf, runInput, koCall0]; rw [parseBundle_koBundle]
        dsimp only [Option.map, Option.getD]; rw [bundleBlob_koBundle_eq_c0In, rawRun0_in_eq])
    rawRun0_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun0_out_eq]; rfl)

theorem koRunEvent_eq_1 : runEventOf koCall1 (some (0, koOutBytes1)) = rawRunAt 1 :=
  runEvent_eq_mk rfl rfl rawRun1_in_eq.symm rawRun1_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun1_out_eq])

theorem koRunEvent_eq_2 : runEventOf koCall2 (some (0, koOutBytes2)) = rawRunAt 2 :=
  runEvent_eq_mk rfl rfl rawRun2_in_eq.symm rawRun2_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun2_out_eq])

/-! ## Turn Transitions, `ValidCall`, and Session 1 Step Combinators -/

def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn :=
  { dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none,
    sent, bobOff }

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot} {s1' s2' : List HwBytes}
    {b1 b2 : Bool} (hd : d1 = d2) (hs : s1' = s2') (hb : b1 = b2) :
    CliTurn.mk d1 s1' b1 = CliTurn.mk d2 s2' b2 := by subst hd hs hb; rfl

theorem sessPath_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = koAliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile, Address.text, bobUuid, koAliceSessPath, nat_repr_one]

theorem sessPath_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "bob" = koBobSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice"),
    sessionFile, Address.text, aliceUuid, koBobSessPath, nat_repr_one]

theorem peerOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "alice" = ⟨bobUuid, 1⟩ := by simp [peerOf, peerNameOf, ha]

theorem peerOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "bob" = ⟨aliceUuid, 1⟩ := by simp [peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice")]

theorem records_alice_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l koAliceSessPath = none)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" = none := by
  simp [CliTurn.records, mkTurn, sessPath_alice_eq ha, filesOf_eq_evalFileList (validFileList_paths hl), hnone]

theorem records_bob_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l koBobSessPath = none)
    (aDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn aDir (filesOf l) sent off).records r "bob" = none := by
  simp [CliTurn.records, mkTurn, (by decide : ("bob" : String) ≠ "alice"), sessPath_bob_eq ha,
    filesOf_eq_evalFileList (validFileList_paths hl), hnone]

theorem records_alice_ne_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hsess : hasNonEmptySession l koAliceSessPath = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" ≠ none := by
  unfold hasNonEmptySession at hsess; cases hev : evalFileList l koAliceSessPath <;> rw [hev] at hsess
  · cases hsess
  · rename_i bs; have hne : bs ≠ [] := fun h => by rw [h] at hsess; cases hsess
    simp [CliTurn.records, mkTurn, sessPath_alice_eq ha, filesOf_eq_evalFileList (validFileList_paths hl), hev, hne]

open Classical in
theorem after_alice_mkTurn {r : ProtocolSetup} (hb : r.bob = "bob")
    {aDir bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    {files : FileList} (hp : c.party = "alice") (hv : validFileList files = true) :
    (mkTurn aDir bDir sent false).after r c 0 out (filesOf files) =
      mkTurn (filesOf (scrubList files)) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) := fun ⟨_, hbob, _⟩ =>
    absurd (hp.symm.trans (hbob.trans hb)) (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]; exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, scrub_filesOf_eq_scrubList hv]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

open Classical in
theorem after_bob_call2 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files2 : FileList} (hv2 : validFileList files2 = true) :
    (mkTurn aDir (filesOf koBobBaseList) sent false).after r koCall2 0 koOutBytes2 (filesOf files2) =
      mkTurn aDir (filesOf (scrubList files2)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf koBobBaseList) sent false) koCall2) := by
    rintro ⟨_, _, _, _, rec_, hrec, _⟩
    rw [hb, records_bob_of_eval_none ha koBobBaseList_valid koBobBaseList_no_sess] at hrec; cases hrec
  have hbob : ((mkTurn aDir (filesOf koBobBaseList) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf koBobBaseList) sent false) koCall2)) = false := by
    rw [show (mkTurn aDir (filesOf koBobBaseList) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show koCall2.party = "bob" from rfl, show koCall2.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv2, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

theorem stdinBounded_prekey_recv {c : CliCall} {peer : Address} (hcmd : c.cmd = .recv peer)
    (hshort : c.stdin.length + 2048 < 2 ^ 32)
    (hparsed : ∀ q, parsePreKeyWire c.stdin = some q → q.message.length + 2048 < 2 ^ 32) :
    StdinBounded c := by
  unfold StdinBounded; rw [hcmd]
  refine ⟨fun body h => ?_, fun _ => by omega, hparsed,
    fun preKeyId spkId kpkId regId ik ek ct msg _ _ _ hst => ?_⟩
  · rw [h] at hshort; simp only [List.length_cons] at hshort; omega
  · have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg
    rw [← hst] at hle; omega

theorem argv_init_bob : ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] =
    (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
theorem argv_send_bob : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
    (Cmd.send ⟨bobUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
theorem argv_recv_alice : ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] =
    (Cmd.recv ⟨aliceUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, aliceUuid, nat_repr_one]

/-- Step combinator for Call 0 (`alice init`) given `HonestBundleFiles`. -/
theorem step_alice_init_of_honest {interp : ExternInterpretation}
    {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hhon : HonestBundleFiles interp r (koBundle.files bundleDir))
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 : FileList} (hv0 : validFileList f0 = true)
    {ev0 : RunEvent} (hev0 : runEventOf koCall0 (some (0, [])) = ev0)
    {evs : List CliEvent}
    (hRun : Rel koInp0 (some (koOut0 f0)))
    (hNext : CliTraces Rel interp r
      (mkTurn (filesOf (scrubList f0)) (filesOf koBobBaseList) [] false) evs) :
    CliTraces Rel interp r
      (mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false)
      (.run ev0 :: evs) := by
  have hvc : ValidCall interp r (mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false) koCall0 := by
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen, koCall0]
    refine ⟨(by decide +kernel), trivial, (by simpa [mkTurn] using filesBounded_of_validFileList koAliceBaseList_valid),
      (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
      (by rw [ha]; exact records_alice_of_eval_none ha koAliceBaseList_valid koAliceBaseList_no_sess _ [] false),
      koBundle_flat, hhon⟩
  have hinp : InputsFor koCall0 ((mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false).dirs koCall0.party) koInp0 := by
    simp only [mkTurn, show koCall0.party = "alice" from rfl, ↓reduceIte, koInp0]
    exact inputsFor_mkInpArgv _ koCall0 koAliceBaseList argv_init_bob koAliceBaseList_valid koBundle_paths_valid
  have haft : (mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false).after r koCall0 0 [] (filesOf f0) =
      mkTurn (filesOf (scrubList f0)) (filesOf koBobBaseList) [] false := by
    simpa [show koCall0.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf koAliceBaseList) (bDir := filesOf koBobBaseList)
        (sent := []) (c := koCall0) (out := []) rfl hv0
  rw [← hev0]
  exact CliTraces.step (leaks := []) (i := koInp0) (fun _ h => nomatch h) hvc hinp hRun (haft.symm ▸ hNext)

/-- Step combinator for Call 0 (`alice init`). -/
theorem step_alice_init {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches koSetup keepOpkI0 r) (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 : FileList} (hv0 : validFileList f0 = true)
    {ev0 : RunEvent} (hev0 : runEventOf koCall0 (some (0, [])) = ev0)
    {evs : List CliEvent}
    (hRun : Rel koInp0 (some (koOut0 f0)))
    (hNext : CliTraces Rel keepOpkI0 r
      (mkTurn (filesOf (scrubList f0)) (filesOf koBobBaseList) [] false) evs) :
    CliTraces Rel keepOpkI0 r
      (mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false)
      (.run ev0 :: evs) :=
  step_alice_init_of_honest (koBundle_honestFiles hcomp) ha hb hv0 hev0 hRun hNext

/-- Step combinator for Alice `send` calls. -/
theorem step_alice_send {interp : ExternInterpretation}
    {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {fPrev fOut : FileList} (hvPrev : validFileList fPrev = true)
    (hsPrev : hasNonEmptySession (scrubList fPrev) koAliceSessPath = true)
    (hvOut : validFileList fOut = true)
    {bDir : DirectorySnapshot} {sent sentNext : List HwBytes}
    (hsent : sent.length < 2 ^ 32 - 1)
    {c : CliCall} {out sBody : HwBytes}
    (hc : c = { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := c.stdin, coins := c.coins })
    (hcoins : c.coins.length = 64) (hstdin : c.stdin.length < 2 ^ 32)
    (hsb : sentBody out = some sBody) (hsentNext : sent ++ [sBody] = sentNext)
    {evk : RunEvent} (hevk : runEventOf c (some (0, out)) = evk)
    {evs : List CliEvent}
    (hRun : Rel (mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] c (scrubList fPrev))
      (some (.exited 0 out (filesOf fOut))))
    (hNext : CliTraces Rel interp r
      (mkTurn (filesOf (scrubList fOut)) bDir sentNext false) evs) :
    CliTraces Rel interp r
      (mkTurn (filesOf (scrubList fPrev)) bDir sent false)
      (.run evk :: evs) := by
  have hvS := scrubList_valid hvPrev
  have hp : c.party = "alice" := by rw [hc]
  have hcmd : c.cmd = .send ⟨bobUuid, 1⟩ := by rw [hc]
  have hbun : c.bundle = [] := by rw [hc]
  have hvc : ValidCall interp r (mkTurn (filesOf (scrubList fPrev)) bDir sent false) c := by
    rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
    refine ⟨hcoins, hstdin, (by simpa [mkTurn] using filesBounded_of_validFileList hvS),
      (fun h => nomatch h), Or.inl ha.symm, (peerOf_alice_eq ha).symm, rfl, hsent,
      records_alice_ne_none ha hvS hsPrev bDir sent false⟩
  have hinp : InputsFor c ((mkTurn (filesOf (scrubList fPrev)) bDir sent false).dirs c.party)
      (mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] c (scrubList fPrev)) := by
    simp only [mkTurn, hp, ↓reduceIte]
    exact inputsFor_mkInpArgv _ c (scrubList fPrev) (by rw [hcmd]; exact argv_send_bob) hvS (by rw [hbun]; rfl) (by rw [hbun]; rfl) (by rw [hcoins]; decide)
  have haft : (mkTurn (filesOf (scrubList fPrev)) bDir sent false).after r c 0 out (filesOf fOut) =
      mkTurn (filesOf (scrubList fOut)) bDir sentNext false := by
    rw [after_alice_mkTurn hb hp hvOut]; simp only [hcmd, hsb, Option.toList, hsentNext]
  rw [← hevk]
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hvc hinp hRun (haft.symm ▸ hNext)

/-- Step combinator for Call 2 (`bob` PreKey `recv` on `koBobBaseList`). -/
theorem step_bob_call2 {interp : ExternInterpretation}
    {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {f2 : FileList} (hv2 : validFileList f2 = true)
    {ev2 : RunEvent} (hev2 : runEventOf koCall2 (some (0, koOutBytes2)) = ev2)
    {evs : List CliEvent}
    (hRun : Rel koInp2 (some (koOut2 f2)))
    (hNext : CliTraces Rel interp r
      (mkTurn aDir (filesOf (scrubList f2)) [s1] false) evs) :
    CliTraces Rel interp r
      (mkTurn aDir (filesOf koBobBaseList) [s1] false)
      (.run ev2 :: evs) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire koOutBytes1 = some q → q.message = s1 ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := koOut1_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
      exact ⟨beq_iff_eq.mp h1, of_decide_eq_true h2⟩
  have hvc : ValidCall interp r (mkTurn aDir (filesOf koBobBaseList) [s1] false) koCall2 :=
    ⟨(by decide +kernel), stdinBounded_prekey_recv rfl koOut1_len_short (fun q hq => (hparsed q hq).2),
      (by simpa [mkTurn, koCall2, hba] using filesBounded_of_validFileList koBobBaseList_valid),
      (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
      Or.inr ⟨hb.symm, Or.inl koOut1_head_ne_whisper, fun q hq =>
        pqFromHonest_of_mem ((hparsed q hq).1.symm ▸ List.mem_singleton.mpr rfl)⟩⟩
  have hinp : InputsFor koCall2 ((mkTurn aDir (filesOf koBobBaseList) [s1] false).dirs koCall2.party) koInp2 := by
    simp only [mkTurn, show koCall2.party = "bob" from rfl, hba, ↓reduceIte, koInp2]
    exact inputsFor_mkInpArgv _ koCall2 koBobBaseList argv_recv_alice koBobBaseList_valid rfl
  have haft := after_bob_call2 (r := r) ha hb (aDir := aDir) (sent := [s1]) hv2
  rw [← hev2]
  exact CliTraces.step (leaks := []) (i := koInp2) (fun _ h => nomatch h) hvc hinp hRun (haft.symm ▸ hNext)

/-! ## Session 1 Prefix Theorems (`Calls 0..2`) -/

/-- `Calls 0..2` (`runEventOf` form) from `(koAliceBaseList, koBobBaseList, [], false)` to
`(scrubList f1, scrubList f2, [s1], false)`. -/
theorem calls0to2_runEvents {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches koSetup keepOpkI0 r) (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 f1 f2 : FileList}
    (hv0 : validFileList f0 = true) (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hs0 : hasNonEmptySession (scrubList f0) koAliceSessPath = true)
    {evsTail : List CliEvent}
    (hRun0 : Rel koInp0 (some (koOut0 f0)))
    (hRun1 : Rel (koInp1 f0) (some (koOut1 f1)))
    (hRun2 : Rel koInp2 (some (koOut2 f2)))
    (hTail : CliTraces Rel keepOpkI0 r
      (mkTurn (filesOf (scrubList f1)) (filesOf (scrubList f2)) [s1] false) evsTail) :
    CliTraces Rel keepOpkI0 r
      (mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false)
      (.run (runEventOf koCall0 (some (0, []))) ::
       .run (runEventOf koCall1 (some (0, koOutBytes1))) ::
       .run (runEventOf koCall2 (some (0, koOutBytes2))) :: evsTail) := by
  refine step_alice_init hcomp ha hb hv0 rfl hRun0 ?_
  refine step_alice_send ha hb hv0 hs0 hv1 (by decide) rfl (by decide +kernel) (by decide +kernel)
    sentBody_koOut1 rfl rfl hRun1 ?_
  exact step_bob_call2 ha hb hv2 rfl hRun2 hTail

/-- `Calls 0..2` (`mkTurn` exit form) starting at `CliTurn.init (initDirs keepOpkI0 r)`. -/
theorem calls0to2_traces_mkTurn {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches koSetup keepOpkI0 r) (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 f1 f2 : FileList}
    (hv0 : validFileList f0 = true) (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hs0 : hasNonEmptySession (scrubList f0) koAliceSessPath = true)
    (hRun0 : Rel koInp0 (some (koOut0 f0)))
    (hRun1 : Rel (koInp1 f0) (some (koOut1 f1)))
    (hRun2 : Rel koInp2 (some (koOut2 f2)))
    {evsTail : List CliEvent}
    (hTail : CliTraces Rel keepOpkI0 r
      (mkTurn (filesOf (scrubList f1)) (filesOf (scrubList f2)) [s1] false) evsTail) :
    CliTraces Rel keepOpkI0 r (CliTurn.init (initDirs keepOpkI0 r))
      (N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail) := by
  have hinit : CliTurn.init (initDirs keepOpkI0 r) =
      mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false := by
    unfold CliTurn.init mkTurn; rw [initDirs_eq_koBase hcomp ha hb]
  have hTake3 : N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail =
      .run (rawRunAt 0) :: .run (rawRunAt 1) :: .run (rawRunAt 2) :: evsTail := rfl
  rw [hinit, hTake3, ← koRunEvent_eq_0, ← koRunEvent_eq_1, ← koRunEvent_eq_2]
  exact calls0to2_runEvents hcomp ha hb hv0 hv1 hv2 hs0 hRun0 hRun1 hRun2 hTail

/-- **Main Session 1 handoff theorem (`Calls 0..2`)**: steps `CliTurn.init (initDirs keepOpkI0 r)`
over `N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail` from the pure `CliSetup`-shaped Session 1 exit turn. -/
theorem calls0to2_traces {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches N33PrekeyOmittedOtpkRemovalCli.setup keepOpkI0 r)
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 f1 f2 : FileList}
    (hv0 : validFileList f0 = true) (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hs0 : hasNonEmptySession (scrubList f0) koAliceSessPath = true)
    (hRun0 : Rel koInp0 (some (koOut0 f0)))
    (hRun1 : Rel (koInp1 f0) (some (koOut1 f1)))
    (hRun2 : Rel koInp2 (some (koOut2 f2)))
    {evsTail : List CliEvent}
    (hTail : CliTraces Rel keepOpkI0 r
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := (sentBody koOutBytes1).toList
        bobOff := false }
      evsTail) :
    CliTraces Rel keepOpkI0 r (CliTurn.init (initDirs keepOpkI0 r))
      (N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail) := by
  have hTurnEq : mkTurn (filesOf (scrubList f1)) (filesOf (scrubList f2)) [s1] false =
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := (sentBody koOutBytes1).toList
        bobOff := false } := by
    unfold mkTurn
    rw [← scrub_filesOf_eq_scrubList hv1, ← scrub_filesOf_eq_scrubList hv2, sentBody_koOut1]
    rfl
  exact calls0to2_traces_mkTurn hcomp ha hb hv0 hv1 hv2 hs0 hRun0 hRun1 hRun2 (hTurnEq.symm ▸ hTail)

/-- **Real-primitive Session 1 handoff theorem (`Calls 0..2`)**: steps `CliTurn.init (initDirs interp r)`
over `N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail` for any `RealPrimsMatch interp` without `keepOpkI0`. -/
theorem calls0to2_traces_real {interp : ExternInterpretation}
    {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches { N33PrekeyOmittedOtpkRemovalCli.setup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp)
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f0 f1 f2 : FileList}
    (hv0 : validFileList f0 = true) (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hs0 : hasNonEmptySession (scrubList f0) koAliceSessPath = true)
    (hRun0 : Rel koInp0 (some (koOut0 f0)))
    (hRun1 : Rel (koInp1 f0) (some (koOut1 f1)))
    (hRun2 : Rel koInp2 (some (koOut2 f2)))
    {evsTail : List CliEvent}
    (hTail : CliTraces Rel interp r
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := (sentBody koOutBytes1).toList
        bobOff := false }
      evsTail) :
    CliTraces Rel interp r (CliTurn.init (initDirs interp r))
      (N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail) := by
  have hTurnEq : mkTurn (filesOf (scrubList f1)) (filesOf (scrubList f2)) [s1] false =
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := (sentBody koOutBytes1).toList
        bobOff := false } := by
    unfold mkTurn
    rw [← scrub_filesOf_eq_scrubList hv1, ← scrub_filesOf_eq_scrubList hv2, sentBody_koOut1]
    rfl
  have hinit : CliTurn.init (initDirs interp r) =
      mkTurn (filesOf koAliceBaseList) (filesOf koBobBaseList) [] false := by
    unfold CliTurn.init mkTurn; rw [initDirs_eq_koBase_real hcomp hReal ha hb]
  have hTake3 : N33PrekeyOmittedOtpkRemovalCli.trace.take 3 ++ evsTail =
      .run (rawRunAt 0) :: .run (rawRunAt 1) :: .run (rawRunAt 2) :: evsTail := rfl
  rw [hinit, hTake3, ← koRunEvent_eq_0, ← koRunEvent_eq_1, ← koRunEvent_eq_2]
  refine step_alice_init_of_honest (koBundle_honestFiles_real hcomp hReal) ha hb hv0 rfl hRun0 ?_
  refine step_alice_send ha hb hv0 hs0 hv1 (by decide) rfl (by decide +kernel) (by decide +kernel)
    sentBody_koOut1 rfl rfl hRun1 ?_
  exact step_bob_call2 ha hb hv2 rfl hRun2 (hTurnEq.symm ▸ hTail)

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Calls0to2
