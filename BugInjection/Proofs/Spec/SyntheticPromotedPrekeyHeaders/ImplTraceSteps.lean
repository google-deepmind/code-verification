/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519

/-!
# Clean-Buildable 5-Call CLI Step Definitions & Helpers for `PromotedPrekeyHeadersCli`

Factors out the clean-buildable 5-call payloads (`pphInp0`..`pphInp4`, `pphOut0`..`pphOut4`,
`c1Out`, `c2Out`, `pt3Out`, `pt4Out`), computable file-list side condition
`ValidStepFiles (files0 files1 files2 files3 files4 : FileList) : Bool`, and per-step
`ValidCall` / `InputsFor` / `CliTurn` / `CliTraces` lemmas for Calls 0–4 of
`Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli` with zero `CV_BUG_INJECTION`
dependency.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTraceSteps

open Arm64 (FsPath FsEntry FsState normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup HonestBundle ecKey kyberKey pubBytes clamp secretBytes setupPublic
   parsePreKeyWire preKeyWire sentBody PqFromHonest slice)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot ValidCall InputsFor FilesBounded StdinBounded
   BobCallAllowed PreKeyNoMatch CliTraces InvertsGuarded SamePath scrub parseBundleFiles
   bundleBlob BundleFilesFlat HonestBundleFiles aliceUuid bobUuid addrOf peerOf nameOf peerNameOf
   sessionPathOf textBytes idSecret peerIdSecret regIdOf commonFiles bobPreKeyFiles initDirs
   runInput runEventOf coinsLen RealHooksAgreeOnInput RealPrimsMatch elfRelGuarded elfRel
   realCliHooks)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession
  (Inputs Outcome CliHooks Cmd PublicBundle Address CliElfAddrs cliRunElf filesOf fsView stdioPaths
   partyDirs bundleDir coinsFile addressFile identityKeyPairFile registrationIdFile identityFile
   sessionFile signedPreKeyFile lastResortKyberPreKeyFile baseKeysFile le32)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup SetupMatches compFitsPinned fillFresh hexBytes)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compLookupPub)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (compHooks0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_publicKey)

abbrev FileList := List (String × HwBytes)

/-! ## 1. Fast Kernel Hex Reduction & Recorded Witness Payloads -/

abbrev pphSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup
abbrev pphTrace : List CliEvent :=
  Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.trace

def rawRunAt (k : Nat) : RunEvent := match pphTrace[k]? with
  | some (.run ev) => ev
  | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

def rawExitOutAt (k : Nat) : HwBytes :=
  match (rawRunAt k).exit with | some (_, out) => out | none => []

private theorem rawExitOutAt_of_some {k : Nat} {c : Nat} {out : HwBytes}
    (h : (rawRunAt k).exit = some (c, out)) : rawExitOutAt k = out := by
  unfold rawExitOutAt; rw [h]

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
set_option maxRecDepth 200000

private meta def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private meta def parseHexStr (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigitVal a + hexDigitVal b) :: go rest | _ => []
  go s.toList

private meta def buildByteListExpr (s : String) : Expr := Id.run do
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut bsExpr := mkApp (mkConst ``List.nil [0]) bv8Ty
  for b in (parseHexStr s).reverse do
    bsExpr := mkApp3 (mkConst ``List.cons [0]) bv8Ty
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b.toNat)) bsExpr
  return bsExpr

local elab "str_of_hex_term " rhs:term : term => do
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
  let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
  return mkStrLit s

local elab "chars_of_hex_term " rhs:term : term => do
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
  let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
  let charTy := mkConst ``Char
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do
    csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
  return csExpr

private def c0InChars : List Char := chars_of_hex_term (rawRunAt 0).input
private theorem c0InStr_eq : (str_of_hex_term (rawRunAt 0).input) = String.ofList c0InChars := rfl

private def c1OutChars : List Char := chars_of_hex_term (rawExitOutAt 1)
private theorem c1OutStr_eq : (str_of_hex_term (rawExitOutAt 1)) = String.ofList c1OutChars := rfl

private def c2OutChars : List Char := chars_of_hex_term (rawExitOutAt 2)
private theorem c2OutStr_eq : (str_of_hex_term (rawExitOutAt 2)) = String.ofList c2OutChars := rfl

private def c4InChars : List Char := chars_of_hex_term (rawRunAt 4).input
private theorem c4InStr_eq : (str_of_hex_term (rawRunAt 4).input) = String.ofList c4InChars := rfl

private meta def precompiledStrEqs : List Name :=
  [ ``c0InStr_eq, ``c1OutStr_eq, ``c2OutStr_eq, ``c4InStr_eq ]

private meta def findPrecompiledStrEq (s : String) : MetaM (Option (Expr × Expr)) := do
  for nm in precompiledStrEqs do
    let ty := (← getConstInfo nm).type
    if ty.isAppOfArity ``Eq 3 then
      if let .lit (.strVal candS) := ty.getAppArgs[1]! then
        let rhs := ty.getAppArgs[2]!
        if candS == s && rhs.isAppOfArity ``String.ofList 1 then
          return some (rhs.getAppArgs[0]!, mkConst nm)
  return none

private meta def buildFastHexProof (s : String) (defConst : Expr) : MetaM Expr := do
  let charTy := mkConst ``Char; let strTy := mkConst ``String
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let sLit := mkStrLit s; let hbPrf := mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty defConst
  if let some (csConst, hsPrf) ← findPrecompiledStrEq s then
    return mkApp5 (mkConst ``hexBytes_of_ofList) sLit csConst defConst hsPrf hbPrf
  if s.length > 512 then throwError "no precompiled Str_eq matches string of length {s.length}"
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
  let hsPrf := mkApp2 (mkConst ``Eq.refl [1]) strTy sLit
  return mkApp5 (mkConst ``hexBytes_of_ofList) sLit csExpr defConst hsPrf hbPrf

local elab "fast_hex_bytes " rhs:term : term => do
  let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
  let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
  return buildByteListExpr s

local elab "def_fast_hex_eq " thmId:ident " : " rhs:term " := " defId:ident : command => do
  liftTermElabM do
    let listBv8Ty := mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let rhsExpr ← instantiateMVars (← Term.elabTermEnsuringType rhs listBv8Ty)
    let defConst := mkConst (← realizeGlobalConstNoOverloadWithInfo defId)
    let .lit (.strVal s) ← whnf (← whnf rhsExpr).getAppArgs[0]! | throwError "expected hex string literal"
    let hexStrExpr := mkApp (mkConst ``Symbolic.BugInjection.hexBytes) (mkStrLit s)
    let eqEv ← if rhsExpr.isAppOfArity ``rawExitOutAt 1 then
        let kExpr := rhsExpr.getAppArgs[0]!
        let hExit ← mkEqRefl (mkProj ``RunEvent 4 (mkApp (mkConst ``rawRunAt) kExpr))
        pure <| mkApp4 (mkConst ``rawExitOutAt_of_some) kExpr (mkNatLit 0) hexStrExpr hExit
      else pure <| mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty rhsExpr
    let eqHexGo ← buildFastHexProof s defConst
    let fullPrf := mkAppN (mkConst ``Eq.trans [1]) #[listBv8Ty, rhsExpr, hexStrExpr, defConst, eqEv, eqHexGo]
    let declName := (← getCurrNamespace) ++ thmId.getId
    let fullTy := mkApp3 (mkConst ``Eq [1]) listBv8Ty rhsExpr defConst
    addDecl <| .thmDecl { name := declName, levelParams := [], type := fullTy, value := fullPrf }

def c0InFast : HwBytes := fast_hex_bytes (rawRunAt 0).input
def coins0 : HwBytes := fast_hex_bytes (rawRunAt 0).coins
def pt1 : HwBytes := fast_hex_bytes (rawRunAt 1).input
def coins1 : HwBytes := fast_hex_bytes (rawRunAt 1).coins
def c1Out : HwBytes := fast_hex_bytes (rawExitOutAt 1)
def pt2 : HwBytes := fast_hex_bytes (rawRunAt 2).input
def coins2 : HwBytes := fast_hex_bytes (rawRunAt 2).coins
def c2Out : HwBytes := fast_hex_bytes (rawExitOutAt 2)
def c3In : HwBytes := fast_hex_bytes (rawRunAt 3).input
def coins3 : HwBytes := fast_hex_bytes (rawRunAt 3).coins
def pt3Out : HwBytes := fast_hex_bytes (rawExitOutAt 3)
def c4In : HwBytes := fast_hex_bytes (rawRunAt 4).input
def coins4 : HwBytes := fast_hex_bytes (rawRunAt 4).coins
def pt4Out : HwBytes := fast_hex_bytes (rawExitOutAt 4)
def nilBytes : HwBytes := []
def_fast_hex_eq rawRun0_in_eq : (rawRunAt 0).input := c0InFast
def_fast_hex_eq rawRun0_coins_eq : (rawRunAt 0).coins := coins0
def_fast_hex_eq rawRun0_out_eq : rawExitOutAt 0 := nilBytes
def_fast_hex_eq rawRun1_in_eq : (rawRunAt 1).input := pt1
def_fast_hex_eq rawRun1_coins_eq : (rawRunAt 1).coins := coins1
def_fast_hex_eq rawRun1_out_eq : rawExitOutAt 1 := c1Out
def_fast_hex_eq rawRun2_in_eq : (rawRunAt 2).input := pt2
def_fast_hex_eq rawRun2_coins_eq : (rawRunAt 2).coins := coins2
def_fast_hex_eq rawRun2_out_eq : rawExitOutAt 2 := c2Out
def_fast_hex_eq rawRun3_in_eq : (rawRunAt 3).input := c3In
def_fast_hex_eq rawRun3_coins_eq : (rawRunAt 3).coins := coins3
def_fast_hex_eq rawRun3_out_eq : rawExitOutAt 3 := pt3Out
def_fast_hex_eq rawRun4_in_eq : (rawRunAt 4).input := c4In
def_fast_hex_eq rawRun4_coins_eq : (rawRunAt 4).coins := coins4
def_fast_hex_eq rawRun4_out_eq : rawExitOutAt 4 := pt4Out
end FastHex

/-! ## 2. `InvertsGuarded` via `invertsGuarded_of_noInverts` -/

def noInvertEvent : CliEvent → Bool
  | .env (.invertDH ..) | .env (.invertKEM ..) => false
  | _ => true

theorem invertsGuarded_of_noInverts {interp : ExternInterpretation} {r : ProtocolSetup}
    {evs : List CliEvent} (h : evs.all noInvertEvent = true) : InvertsGuarded interp r evs := by
  intro pre post e heq
  have hok := List.all_eq_true.mp h (.env e) (by rw [heq]; simp)
  cases e <;> simp [noInvertEvent] at hok ⊢

theorem pphTrace_invertsGuarded (r : ProtocolSetup) : InvertsGuarded compI0 r pphTrace :=
  invertsGuarded_of_noInverts (by decide +kernel)

/-! ## 3. Pure `evalFileList` Algebra for `filesOf`, `scrub`, and `InputsFor` -/

def cliDirPaths : List FsPath := partyDirs.map normalizePath ++ [[bundleDir]]

def isCliFilePath (p : String) : Bool :=
  let np := normalizePath p
  !np.isEmpty && !(stdioPaths.map normalizePath).contains np && !cliDirPaths.contains np &&
    ((FsPath.nonEmptyPrefixes np).dropLast).all (fun pref => cliDirPaths.contains pref) &&
    !Arm64.hasLeadingSlash p && !Arm64.hasDotDot p

def validFileList (l : FileList) : Bool :=
  l.all (fun x => isCliFilePath x.1 && decide (x.2.length < 2 ^ 31))

def foldStep (np : FsPath) (acc : Option HwBytes) (x : String × HwBytes) : Option HwBytes :=
  if np == normalizePath x.1 then some x.2 else acc

def evalFileList (l : FileList) (p : String) : Option HwBytes :=
  l.foldl (foldStep (normalizePath p)) none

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

/-- Exact evaluation equation: on any list of valid CLI file paths, `filesOf l p = evalFileList l p`. -/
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

/-! ## 4. Setup Bundle, Base Directories, and Wire Message Facts -/

def pphAliceSessPath : String := "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"
def pphBobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
def pphPub (sk : HwBytes) : HwBytes := compLookupPub (clamp sk)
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

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl
private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

def pphBundle : PublicBundle :=
  { identityKey := ecKey (pphPub pphSetup.bobId), registrationId := pphSetup.regIdB
    signedId := pphSetup.spkId, signedKey := ecKey (pphPub pphSetup.spk), signedSig := pphSetup.spkSig
    kyberId := pphSetup.kpkId, kyberKey := kyberKey pphSetup.kyberPk, kyberSig := pphSetup.kyberPkSig, oneTime := none }

def pphAliceBaseList : FileList :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨ecKey (pphPub pphSetup.aliceId), pphSetup.aliceId⟩),
   (registrationIdFile, le32 pphSetup.regIdA), (identityFile bobUuid, ecKey (pphPub pphSetup.bobId))]

def pphBobBaseList : FileList :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨ecKey (pphPub pphSetup.bobId), pphSetup.bobId⟩),
   (registrationIdFile, le32 pphSetup.regIdB), (identityFile aliceUuid, ecKey (pphPub pphSetup.aliceId)),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨pphSetup.spkId, ecKey (pphPub pphSetup.spk), pphSetup.spk, pphSetup.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨pphSetup.kpkId, kyberKey pphSetup.kyberPk, kyberKey (pphSetup.kyberSec.drop 1), pphSetup.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

theorem pphAliceBaseList_valid : validFileList pphAliceBaseList = true := by decide +kernel
theorem pphBobBaseList_valid : validFileList pphBobBaseList = true := by decide +kernel
theorem pphBundle_paths_valid : (pphBundle.files bundleDir).all (fun x => isCliFilePath x.1) = true := by decide +kernel
theorem pphAliceBaseList_no_sess : evalFileList pphAliceBaseList pphAliceSessPath = none := by decide +kernel
theorem pphBobBaseList_no_sess : evalFileList pphBobBaseList pphBobSessPath = none := by decide +kernel

private theorem parseBundleFiles_congr {d1 d2 : DirectorySnapshot} (h : ∀ p, d1 p = d2 p) :
    parseBundleFiles d1 = parseBundleFiles d2 := by have hd : d1 = d2 := funext h; subst hd; rfl

private def publicBundleEq (a b : PublicBundle) : Bool :=
  a.identityKey == b.identityKey && a.registrationId == b.registrationId &&
  a.signedId == b.signedId && a.signedKey == b.signedKey && a.signedSig == b.signedSig &&
  a.kyberId == b.kyberId && a.kyberKey == b.kyberKey && a.kyberSig == b.kyberSig && a.oneTime == b.oneTime

private theorem parseBundle_pphBundle_eval :
    parseBundleFiles (evalFileList (pphBundle.files bundleDir)) = some pphBundle := by
  have h : (match parseBundleFiles (evalFileList (pphBundle.files bundleDir)) with
      | some b => publicBundleEq b pphBundle | none => false) = true := by decide +kernel
  cases hp : parseBundleFiles (evalFileList (pphBundle.files bundleDir)) <;> rw [hp] at h
  · cases h
  · rename_i b; cases b; unfold publicBundleEq at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

private theorem parseBundle_pphBundle : parseBundleFiles (filesOf (pphBundle.files bundleDir)) = some pphBundle := by
  rw [parseBundleFiles_congr (filesOf_eq_evalFileList pphBundle_paths_valid)]; exact parseBundle_pphBundle_eval

private theorem bundleBlob_pphBundle_eq_c0In : bundleBlob pphBundle = c0InFast := by decide +kernel

private theorem pphBundle_flat : BundleFilesFlat (pphBundle.files bundleDir) := by
  have hdec : (pphBundle.files bundleDir).all (fun f =>
      (match normalizePath f.1 with | [d, _] => d == bundleDir | _ => false) &&
      decide (f.2.length < 2 ^ 31)) = true := by decide +kernel
  intro f hf; have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdec f hf)
  refine ⟨?_, of_decide_eq_true h.2⟩
  rcases hnp : normalizePath f.1 with _ | ⟨d, _ | ⟨name, _ | _⟩⟩ <;> rw [hnp] at h
  · cases h.1
  · cases h.1
  · exact ⟨name, congrArg (· :: [name]) (beq_iff_eq.mp h.1)⟩
  · cases h.1

private theorem pubBytes_compI0 (sk : HwBytes) : pubBytes compI0 sk = pphPub sk := by
  rw [pubBytes, compI0_publicKey]; rfl

private theorem pphBundle_honest_slices :
    slice (bundleBlob pphBundle) 46 33 = ecKey (pphPub pphSetup.spk) ∧
    slice (bundleBlob pphBundle) 79 64 = pphSetup.spkSig ∧
    slice (bundleBlob pphBundle) 147 1569 = kyberKey pphSetup.kyberPk ∧
    slice (bundleBlob pphBundle) 1716 64 = pphSetup.kyberPkSig ∧
    slice (bundleBlob pphBundle) 1780 33 = ecKey (pphPub pphSetup.bobId) := by decide +kernel

private theorem pphBundle_honestFiles {r : ProtocolSetup} (hfit : compFitsPinned pphSetup compI0 r) :
    HonestBundleFiles compI0 r (pphBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_pphBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, _, _, _, _, _, _, hs1, hs2, ho5, ho6, ho7, _⟩ := hfit.1
  dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
  rw [pubBytes_compI0, pubBytes_compI0, hs1, hs2, ho5, ho6, ho7]; exact pphBundle_honest_slices

theorem initDirs_eq_pphBase {r : ProtocolSetup} (hfit : compFitsPinned pphSetup compI0 r) :
    initDirs compI0 r = (fun q => if q = "alice" then filesOf pphAliceBaseList
      else if q = "bob" then filesOf pphBobBaseList else fun _ => none) := by
  obtain ⟨_, hopk, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hsec, _⟩ := hfit.1
  change r.withOpk = false at hopk
  obtain ⟨halice, hbob⟩ := hfit.2.2.2.1; have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    rw [hspkId]; unfold signedPreKeyFile; rw [show pphSetup.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    rw [hkpkId]; unfold lastResortKyberPreKeyFile; rw [show pphSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkId]; unfold baseKeysFile; rw [show pphSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  funext q; unfold initDirs; rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles pphAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, regIdOf, peerNameOf, halice, pubBytes_compI0, hs0, hs1, hregA]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles pphBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF]
      simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm, DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm, DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf, halice, hba, hopk,
        pubBytes_compI0, hs0, hs1, hs2, ho5, ho6, ho7, hregB, hspkId, hkpkId, hsec]
    · simp [hqa, hqb]

def s1 : HwBytes := ((parsePreKeyWire c1Out).map (·.message)).getD []
def s2 : HwBytes := ((parsePreKeyWire c2Out).map (·.message)).getD []

theorem sentBody_c1Out : sentBody c1Out = some s1 := by decide +kernel
theorem sentBody_c2Out : sentBody c2Out = some s2 := by decide +kernel
theorem coins0_len : coins0.length = 192 := by decide +kernel
theorem coins1_len : coins1.length = 64 := by decide +kernel
theorem coins2_len : coins2.length = 64 := by decide +kernel
theorem coins3_len : coins3.length = 32 := by decide +kernel
theorem coins4_len : coins4.length = 32 := by decide +kernel
theorem pt1_len_lt : pt1.length < 2 ^ 32 := by decide +kernel
theorem pt2_len_lt : pt2.length < 2 ^ 32 := by decide +kernel
private theorem c3In_head_ne_whisper : c3In.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c4In_head_ne_whisper : c4In.head? ≠ some wireWhisperTag := by decide +kernel
private theorem c3In_len_short : c3In.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c4In_len_short : c4In.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem c3In_parsed_ok : ((parsePreKeyWire c3In).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by decide +kernel
private theorem c4In_parsed_ok : ((parsePreKeyWire c4In).map (fun q =>
    decide (q.message ∈ [s1, s2]) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by decide +kernel

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

private theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body := fun m hm => ⟨body, hmem, m, hm, rfl⟩

/-! ## 5. The 5 Calls (`pphInp0`..`pphInp4`, `pphOut0`..`pphOut4`), `ValidStepFiles`, and Step Lemmas -/

def pphCall0 : CliCall := { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir, bundle := pphBundle.files bundleDir, stdin := [], coins := coins0 }
def pphCall1 : CliCall := { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := pt1, coins := coins1 }
def pphCall2 : CliCall := { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := pt2, coins := coins2 }
def pphCall3 : CliCall := { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c3In, coins := coins3 }
def pphCall4 : CliCall := { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩, bundle := [], stdin := c4In, coins := coins4 }

/-- `toString`-free process `Inputs` for the 5 calls of `PromotedPrekeyHeadersCli`. -/
def pphInp0 : Inputs := mkInpArgv ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] pphCall0 pphAliceBaseList
def pphInp1 (files0 : FileList) : Inputs := mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] pphCall1 (scrubList files0)
def pphInp2 (files1 : FileList) : Inputs := mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] pphCall2 (scrubList files1)
def pphInp3 : Inputs := mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] pphCall3 pphBobBaseList
def pphInp4 (files3 : FileList) : Inputs := mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] pphCall4 (scrubList files3)

/-- Expected outcomes for the 5 calls of `PromotedPrekeyHeadersCli`. -/
def pphOut0 (files0 : FileList) : Outcome := .exited 0 [] (filesOf files0)
def pphOut1 (files1 : FileList) : Outcome := .exited 0 c1Out (filesOf files1)
def pphOut2 (files2 : FileList) : Outcome := .exited 0 c2Out (filesOf files2)
def pphOut3 (files3 : FileList) : Outcome := .exited 0 pt3Out (filesOf files3)
def pphOut4 (files4 : FileList) : Outcome := .exited 0 pt4Out (filesOf files4)

def hasNonEmptySession (l : FileList) (sessPath : String) : Bool :=
  match evalFileList l sessPath with | some b => !b.isEmpty | none => false

def ValidStepFiles (f0 f1 f2 f3 f4 : FileList) : Bool :=
  validFileList f0 && validFileList f1 && validFileList f2 &&
  validFileList f3 && validFileList f4 &&
  hasNonEmptySession (scrubList f0) pphAliceSessPath &&
  hasNonEmptySession (scrubList f1) pphAliceSessPath

theorem ValidStepFiles.unpack {f0 f1 f2 f3 f4 : FileList}
    (h : ValidStepFiles f0 f1 f2 f3 f4 = true) :
    validFileList f0 = true ∧ validFileList f1 = true ∧ validFileList f2 = true ∧
    validFileList f3 = true ∧ validFileList f4 = true ∧
    hasNonEmptySession (scrubList f0) pphAliceSessPath = true ∧
    hasNonEmptySession (scrubList f1) pphAliceSessPath = true := by
  unfold ValidStepFiles at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn :=
  { dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none, sent, bobOff }

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot} {s1' s2' : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1' = s2') (hb : b1 = b2) : CliTurn.mk d1 s1' b1 = CliTurn.mk d2 s2' b2 := by
  subst hd hs hb; rfl

private theorem sessPath_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = pphAliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile, Address.text, bobUuid, pphAliceSessPath, nat_repr_one]

private theorem sessPath_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "bob" = pphBobSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice"),
    sessionFile, Address.text, aliceUuid, pphBobSessPath, nat_repr_one]

private theorem peerOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "alice" = ⟨bobUuid, 1⟩ := by simp [peerOf, peerNameOf, ha]

private theorem peerOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "bob" = ⟨aliceUuid, 1⟩ := by simp [peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice")]

private theorem records_alice_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l pphAliceSessPath = none)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" = none := by
  simp [CliTurn.records, mkTurn, sessPath_alice_eq ha, filesOf_eq_evalFileList (validFileList_paths hl), hnone]

private theorem records_bob_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l pphBobSessPath = none)
    (aDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn aDir (filesOf l) sent off).records r "bob" = none := by
  simp [CliTurn.records, mkTurn, (by decide : ("bob" : String) ≠ "alice"), sessPath_bob_eq ha,
    filesOf_eq_evalFileList (validFileList_paths hl), hnone]

private theorem records_alice_ne_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hsess : hasNonEmptySession l pphAliceSessPath = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" ≠ none := by
  unfold hasNonEmptySession at hsess; cases hev : evalFileList l pphAliceSessPath <;> rw [hev] at hsess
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
theorem after_bob_call3 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir : DirectorySnapshot} {sent : List HwBytes} {files3 : FileList} (hv3 : validFileList files3 = true) :
    (mkTurn aDir (filesOf pphBobBaseList) sent false).after r pphCall3 0 pt3Out (filesOf files3) =
      mkTurn aDir (filesOf (scrubList files3)) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf pphBobBaseList) sent false) pphCall3) := by
    rintro ⟨_, _, _, _, rec_, hrec, _⟩
    rw [hb, records_bob_of_eval_none ha pphBobBaseList_valid pphBobBaseList_no_sess] at hrec; cases hrec
  have hbob : ((mkTurn aDir (filesOf pphBobBaseList) sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir (filesOf pphBobBaseList) sent false) pphCall3)) = false := by
    rw [show (mkTurn aDir (filesOf pphBobBaseList) sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]
  simp only [show pphCall3.party = "bob" from rfl, show pphCall3.cmd = .recv ⟨aliceUuid, 1⟩ from rfl,
    scrub_filesOf_eq_scrubList hv3, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

theorem validCall_init {r : ProtocolSetup} (hfit : compFitsPinned pphSetup compI0 r)
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_nosess : evalFileList aList pphAliceSessPath = none)
    {bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall}
    (hc : c = { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
                bundle := pphBundle.files bundleDir, stdin := [], coins := c.coins })
    (hcoins : c.coins.length = 192) :
    ValidCall compI0 r (mkTurn (filesOf aList) bDir sent false) c := by
  obtain ⟨ha, _⟩ := hfit.2.2.2.1; rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
  refine ⟨hcoins, trivial, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
    (by rw [ha]; exact records_alice_of_eval_none ha ha_valid ha_nosess bDir sent false),
    pphBundle_flat, pphBundle_honestFiles hfit⟩

theorem validCall_send {r : ProtocolSetup} (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList pphAliceSessPath = true)
    {bDir : DirectorySnapshot} {sent : List HwBytes} (hsent : sent.length < 2 ^ 32 - 1) {c : CliCall}
    (hc : c = { party := "alice", cmd := .send ⟨bobUuid, 1⟩, bundle := [], stdin := c.stdin, coins := c.coins })
    (hcoins : c.coins.length = 64) (hstdin : c.stdin.length < 2 ^ 32) :
    ValidCall compI0 r (mkTurn (filesOf aList) bDir sent false) c := by
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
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

theorem validCall0 {r : ProtocolSetup} (hfit : compFitsPinned pphSetup compI0 r)
    (bDir : DirectorySnapshot) :
    ValidCall compI0 r (mkTurn (filesOf pphAliceBaseList) bDir [] false) pphCall0 :=
  validCall_init hfit pphAliceBaseList_valid pphAliceBaseList_no_sess rfl coins0_len

theorem validCall1 {r : ProtocolSetup} (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList pphAliceSessPath = true)
    (bDir : DirectorySnapshot) :
    ValidCall compI0 r (mkTurn (filesOf aList) bDir [] false) pphCall1 :=
  validCall_send ha ha_valid ha_sess (by decide) rfl coins1_len pt1_len_lt

theorem validCall2 {r : ProtocolSetup} (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList pphAliceSessPath = true)
    (bDir : DirectorySnapshot) :
    ValidCall compI0 r (mkTurn (filesOf aList) bDir [s1] false) pphCall2 :=
  validCall_send ha ha_valid ha_sess (by decide) rfl coins2_len pt2_len_lt

theorem validCall3 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    (aDir : DirectorySnapshot) :
    ValidCall compI0 r (mkTurn aDir (filesOf pphBobBaseList) [s1, s2] false) pphCall3 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c3In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c3In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins3_len, stdinBounded_recv rfl c3In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, pphCall3, hba] using filesBounded_of_validFileList pphBobBaseList_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c3In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

/-- Admits Call 4 (`pphCall4`): Bob runs `recv` starting from his post-Call-3 directory (`bList`)
while `bobOff = false` on a non-whisper pre-key wire payload (`c4In.head? ≠ some wireWhisperTag`)
whose inner message is `s1 ∈ [s1, s2]` (`ValidCall`'s second `.recv` disjunct in `Statement.lean`). -/
theorem validCall4 {r : ProtocolSetup} (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true) (aDir : DirectorySnapshot) :
    ValidCall compI0 r (mkTurn aDir (filesOf bList) [s1, s2] false) pphCall4 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c4In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c4In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins4_len, stdinBounded_recv rfl c4In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, pphCall4, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c4In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

theorem argv_init_bob : ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] =
    (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
theorem argv_send_bob : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
    (Cmd.send ⟨bobUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]
theorem argv_recv_alice : ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] =
    (Cmd.recv ⟨aliceUuid, 1⟩).argv := by simp [Cmd.argv, Address.text, aliceUuid, nat_repr_one]

theorem inputsFor0 (bDir : DirectorySnapshot) :
    InputsFor pphCall0 ((mkTurn (filesOf pphAliceBaseList) bDir [] false).dirs pphCall0.party) pphInp0 := by
  simp only [mkTurn, show pphCall0.party = "alice" from rfl, ↓reduceIte, pphInp0]
  exact inputsFor_mkInpArgv _ pphCall0 pphAliceBaseList argv_init_bob pphAliceBaseList_valid pphBundle_paths_valid

theorem inputsFor1 {files0 : FileList} (hv0 : validFileList files0 = true) (bDir : DirectorySnapshot) :
    InputsFor pphCall1 ((mkTurn (filesOf (scrubList files0)) bDir [] false).dirs pphCall1.party) (pphInp1 files0) := by
  simp only [mkTurn, show pphCall1.party = "alice" from rfl, ↓reduceIte, pphInp1]
  exact inputsFor_mkInpArgv _ pphCall1 (scrubList files0) argv_send_bob (scrubList_valid hv0) rfl

theorem inputsFor2 {files1 : FileList} (hv1 : validFileList files1 = true) (bDir : DirectorySnapshot) :
    InputsFor pphCall2 ((mkTurn (filesOf (scrubList files1)) bDir [s1] false).dirs pphCall2.party) (pphInp2 files1) := by
  simp only [mkTurn, show pphCall2.party = "alice" from rfl, ↓reduceIte, pphInp2]
  exact inputsFor_mkInpArgv _ pphCall2 (scrubList files1) argv_send_bob (scrubList_valid hv1) rfl

theorem inputsFor3 (aDir : DirectorySnapshot) :
    InputsFor pphCall3 ((mkTurn aDir (filesOf pphBobBaseList) [s1, s2] false).dirs pphCall3.party) pphInp3 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  simp only [mkTurn, show pphCall3.party = "bob" from rfl, hba, ↓reduceIte, pphInp3]
  exact inputsFor_mkInpArgv _ pphCall3 pphBobBaseList argv_recv_alice pphBobBaseList_valid rfl

theorem inputsFor4 {files3 : FileList} (hv3 : validFileList files3 = true) (aDir : DirectorySnapshot) :
    InputsFor pphCall4 ((mkTurn aDir (filesOf (scrubList files3)) [s1, s2] false).dirs pphCall4.party) (pphInp4 files3) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  simp only [mkTurn, show pphCall4.party = "bob" from rfl, hba, ↓reduceIte, pphInp4]
  exact inputsFor_mkInpArgv _ pphCall4 (scrubList files3) argv_recv_alice (scrubList_valid hv3) rfl

private theorem pphTrace_decomp :
    pphTrace = [.run (rawRunAt 0), .run (rawRunAt 1), .run (rawRunAt 2),
      .run (rawRunAt 3), .run (rawRunAt 4)] := rfl

private theorem runEvent_eq_mk {e1 e2 : RunEvent} (hp : e1.party = e2.party) (hc : e1.cmd = e2.cmd)
    (hi : e1.input = e2.input) (hco : e1.coins = e2.coins) (hex : e1.exit = e2.exit) : e1 = e2 := by
  cases e1; cases e2; dsimp only at hp hc hi hco hex; subst hp hc hi hco hex; rfl

private theorem rawExit_eq {k : Nat} (hk : ∃ out, (rawRunAt k).exit = some (0, out)) :
    (rawRunAt k).exit = some (0, rawExitOutAt k) := by
  obtain ⟨out, hout⟩ := hk; simp [rawExitOutAt, hout]

theorem pphTrace_events_eq :
    [.run (runEventOf pphCall0 (some (0, []))),
     .run (runEventOf pphCall1 (some (0, c1Out))),
     .run (runEventOf pphCall2 (some (0, c2Out))),
     .run (runEventOf pphCall3 (some (0, pt3Out))),
     .run (runEventOf pphCall4 (some (0, pt4Out)))] = pphTrace := by
  rw [pphTrace_decomp]
  have he0 : runEventOf pphCall0 (some (0, [])) = rawRunAt 0 := runEvent_eq_mk rfl rfl
    (by dsimp only [runEventOf, runInput, pphCall0]; rw [parseBundle_pphBundle]
        dsimp only [Option.map, Option.getD]; rw [bundleBlob_pphBundle_eq_c0In, rawRun0_in_eq])
    rawRun0_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun0_out_eq]; rfl)
  have he1 : runEventOf pphCall1 (some (0, c1Out)) = rawRunAt 1 := runEvent_eq_mk rfl rfl
    rawRun1_in_eq.symm rawRun1_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun1_out_eq])
  have he2 : runEventOf pphCall2 (some (0, c2Out)) = rawRunAt 2 := runEvent_eq_mk rfl rfl
    rawRun2_in_eq.symm rawRun2_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun2_out_eq])
  have he3 : runEventOf pphCall3 (some (0, pt3Out)) = rawRunAt 3 := runEvent_eq_mk rfl rfl
    rawRun3_in_eq.symm rawRun3_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun3_out_eq])
  have he4 : runEventOf pphCall4 (some (0, pt4Out)) = rawRunAt 4 := runEvent_eq_mk rfl rfl
    rawRun4_in_eq.symm rawRun4_coins_eq.symm (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun4_out_eq])
  rw [he0, he1, he2, he3, he4]

/-- Assembles the 5-step `CliTraces` derivation from `CliTurn.init (initDirs compI0 r)` for
`pphTrace` given `ValidStepFiles`, the 5 `cliRunElf H addrs` outcomes, and `RealHooksAgreeOnInput`. -/
theorem cliTraces_of_five_calls_elf (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs) {r : ProtocolSetup}
    (hfit : compFitsPinned pphSetup compI0 r)
    (files0 files1 files2 files3 files4 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 = true)
    (hRun0 : cliRunElf H addrs pphInp0 = some (pphOut0 files0))
    (hRun1 : cliRunElf H addrs (pphInp1 files0) = some (pphOut1 files1))
    (hRun2 : cliRunElf H addrs (pphInp2 files1) = some (pphOut2 files2))
    (hRun3 : cliRunElf H addrs pphInp3 = some (pphOut3 files3))
    (hRun4 : cliRunElf H addrs (pphInp4 files3) = some (pphOut4 files4))
    (hAgree0 : RealHooksAgreeOnInput compHooks0 pphInp0)
    (hAgree1 : RealHooksAgreeOnInput compHooks0 (pphInp1 files0))
    (hAgree2 : RealHooksAgreeOnInput compHooks0 (pphInp2 files1))
    (hAgree3 : RealHooksAgreeOnInput compHooks0 pphInp3)
    (hAgree4 : RealHooksAgreeOnInput compHooks0 (pphInp4 files3)) :
    CliTraces (elfRelGuarded H compI0 compHooks0) compI0 r (CliTurn.init (initDirs compI0 r)) pphTrace := by
  obtain ⟨hv0, hv1, hv2, hv3, _hv4, hs0, hs1⟩ := ValidStepFiles.unpack hValid
  obtain ⟨ha, hb⟩ := hfit.2.2.2.1
  let a0 := pphAliceBaseList; let b0 := pphBobBaseList
  let a1 := scrubList files0; let a2 := scrubList files1; let a3 := scrubList files2
  let b3 := scrubList files3
  have hv_a1 := scrubList_valid hv0
  have hv_a2 := scrubList_valid hv1
  have hv_b3 := scrubList_valid hv3
  let t0 := mkTurn (filesOf a0) (filesOf b0) [] false
  let t1 := mkTurn (filesOf a1) (filesOf b0) [] false
  let t2 := mkTurn (filesOf a2) (filesOf b0) [s1] false
  let t3 := mkTurn (filesOf a3) (filesOf b0) [s1, s2] false
  let t4 := mkTurn (filesOf a3) (filesOf b3) [s1, s2] false
  have hinit : CliTurn.init (initDirs compI0 r) = t0 := by
    unfold CliTurn.init t0 mkTurn; rw [initDirs_eq_pphBase hfit]
  rw [hinit, ← pphTrace_events_eq]
  have ht01 : t0.after r pphCall0 0 [] (filesOf files0) = t1 := by
    simpa [t0, t1, a1, show pphCall0.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a0) (bDir := filesOf b0) (sent := []) (c := pphCall0) (out := []) rfl hv0
  have ht12 : t1.after r pphCall1 0 c1Out (filesOf files1) = t2 := by
    simpa [t1, t2, a2, show pphCall1.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c1Out] using
      after_alice_mkTurn hb (aDir := filesOf a1) (bDir := filesOf b0) (sent := []) (c := pphCall1) (out := c1Out) rfl hv1
  have ht23 : t2.after r pphCall2 0 c2Out (filesOf files2) = t3 := by
    simpa [t2, t3, a3, show pphCall2.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c2Out] using
      after_alice_mkTurn hb (aDir := filesOf a2) (bDir := filesOf b0) (sent := [s1]) (c := pphCall2) (out := c2Out) rfl hv2
  have ht34 : t3.after r pphCall3 0 pt3Out (filesOf files3) = t4 := after_bob_call3 ha hb hv3
  let Rel := elfRelGuarded H compI0 compHooks0
  have hs4 : CliTraces Rel compI0 r t4 _ :=
    CliTraces.step (leaks := []) (i := pphInp4 files3) (fun _ h => nomatch h)
      (validCall4 ha hb hv_b3 (filesOf a3)) (inputsFor4 hv3 (filesOf a3)) ⟨hRun4, hAgree4⟩ (CliTraces.done _)
  have hs3 : CliTraces Rel compI0 r t3 _ :=
    CliTraces.step (leaks := []) (i := pphInp3) (fun _ h => nomatch h)
      (validCall3 ha hb (filesOf a3)) (inputsFor3 (filesOf a3)) ⟨hRun3, hAgree3⟩ (ht34.symm ▸ hs4)
  have hs2 : CliTraces Rel compI0 r t2 _ :=
    CliTraces.step (leaks := []) (i := pphInp2 files1) (fun _ h => nomatch h)
      (validCall2 ha hv_a2 hs1 (filesOf b0)) (inputsFor2 hv1 (filesOf b0)) ⟨hRun2, hAgree2⟩ (ht23.symm ▸ hs3)
  have hs1_tr : CliTraces Rel compI0 r t1 _ :=
    CliTraces.step (leaks := []) (i := pphInp1 files0) (fun _ h => nomatch h)
      (validCall1 ha hv_a1 hs0 (filesOf b0)) (inputsFor1 hv0 (filesOf b0)) ⟨hRun1, hAgree1⟩ (ht12.symm ▸ hs2)
  exact CliTraces.step (leaks := []) (i := pphInp0) (fun _ h => nomatch h)
    (validCall0 hfit (filesOf b0)) (inputsFor0 (filesOf b0)) ⟨hRun0, hAgree0⟩ (ht01.symm ▸ hs1_tr)

/-! ## 6. Real-Primitive (`elfRel`) `initDirs`, `ValidCall`, and 5-Call `CliTraces` -/

theorem pphTrace_invertsGuarded_any (interp : ExternInterpretation) (r : ProtocolSetup) :
    InvertsGuarded interp r pphTrace :=
  invertsGuarded_of_noInverts (by decide +kernel)

theorem pubBytes_of_realPrimsMatch {interp : ExternInterpretation} {sk : HwBytes}
    (hReal : RealPrimsMatch interp) (hsk : sk.length = 32) :
    pubBytes interp sk = CryptoGames.RFC7748.x25519Pubkey (clamp sk) := by
  have hcl : (clamp sk).length = 32 := by simp [clamp, hsk]
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, hcl⟩
  have hv : interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList] =
      some (realCliHooks.C.pubKey v).toList := hReal.2.2.2.2.1 v
  unfold pubBytes
  change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD [] = _
  rw [hv, Option.getD_some]
  rfl

private theorem x25519Pubkey_eq_compLookupPub_of_idx {s : HwBytes} {i : Fin 12}
    (hidx : CliExec.CompHooks0.Interp0.compSecretIdx s = some i)
    (htbl : CliExec.CompHooks0.Interp0.compLookupPub s = compLookupPub s) :
    CryptoGames.RFC7748.x25519Pubkey s = compLookupPub s :=
  (CliExec.CompHooks0RealX25519.compLookupPub_eq_x25519Pubkey_of_secretIdx hidx).symm.trans htbl

private theorem pubBytes_pph_real {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    pubBytes interp pphSetup.aliceId = pphPub pphSetup.aliceId ∧
    pubBytes interp pphSetup.bobId = pphPub pphSetup.bobId ∧
    pubBytes interp pphSetup.spk = pphPub pphSetup.spk := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pubBytes_of_realPrimsMatch hReal (by decide +kernel)]
    exact x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨0, by omega⟩) (by decide +kernel) (by decide +kernel)
  · rw [pubBytes_of_realPrimsMatch hReal (by decide +kernel)]
    exact x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨4, by omega⟩) (by decide +kernel) (by decide +kernel)
  · rw [pubBytes_of_realPrimsMatch hReal (by decide +kernel)]
    exact x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨3, by omega⟩) (by decide +kernel) (by decide +kernel)

private theorem pphBundle_honestFiles_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hsetup : SetupMatches { pphSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp) :
    HonestBundleFiles interp r (pphBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_pphBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, _, _, _, _, _, _, hs1, hs2, ho5, ho6, ho7, _⟩ := hsetup
  obtain ⟨_, hpubB, hpubS⟩ := pubBytes_pph_real hReal
  dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
  rw [hs1, hs2, ho5, ho6, ho7, hpubS, hpubB]
  exact pphBundle_honest_slices

theorem initDirs_eq_pphBase_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hsetup : SetupMatches { pphSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp) (halice : r.alice = "alice") (hbob : r.bob = "bob") :
    initDirs interp r = (fun q => if q = "alice" then filesOf pphAliceBaseList
      else if q = "bob" then filesOf pphBobBaseList else fun _ => none) := by
  obtain ⟨_, hopk, hregA, hregB, hspkId, hkpkId, hs0, hs1, hs2, ho5, ho6, ho7, hsec, _⟩ := hsetup
  change r.withOpk = false at hopk
  obtain ⟨hpubA, hpubB, hpubS⟩ := pubBytes_pph_real hReal
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddrA : (addrOf r "alice").text = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, halice, aliceUuid, Address.text, nat_repr_one]
  have haddrB : (addrOf r "bob").text = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, halice, hba, bobUuid, Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile r.spkId = "signed-pre-keys/7" := by
    rw [hspkId]; unfold signedPreKeyFile; rw [show pphSetup.spkId.toNat = 7 from rfl, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile r.kpkId = "last-resort-kyber-pre-keys/9" := by
    rw [hkpkId]; unfold lastResortKyberPreKeyFile; rw [show pphSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  have hbkF : baseKeysFile r.kpkId = "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkId]; unfold baseKeysFile; rw [show pphSetup.kpkId.toNat = 9 from rfl, toString_nine]; rfl
  funext q; unfold initDirs; rw [halice, hbob]
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; congr 1; unfold commonFiles pphAliceBaseList
    rw [haddrA, textBytes_eq_fast]
    simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes,
      DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes, regIdOf, peerNameOf, halice,
      hs0, hs1, hregA, hpubA, hpubB]
  · by_cases hqb : q = "bob"
    · subst hqb; simp only [hba, ↓reduceIte]; congr 1
      unfold commonFiles bobPreKeyFiles pphBobBaseList
      rw [haddrB, textBytes_eq_fast, hspkF, hkpkF, hbkF]
      simp [idSecret, peerIdSecret, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm,
        regIdOf, peerNameOf, halice, hba, hopk,
        hs0, hs1, hs2, ho5, ho6, ho7, hregB, hspkId, hkpkId, hsec, hpubA, hpubB, hpubS]
    · simp [hqa, hqb]

private theorem validCall0_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hsetup : SetupMatches { pphSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp) (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn (filesOf pphAliceBaseList) bDir [] false) pphCall0 := by
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen, pphCall0]
  refine ⟨coins0_len, trivial,
    (by simpa [mkTurn] using filesBounded_of_validFileList pphAliceBaseList_valid),
    (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
    (by rw [ha]; exact records_alice_of_eval_none ha pphAliceBaseList_valid pphAliceBaseList_no_sess bDir [] false),
    pphBundle_flat, pphBundle_honestFiles_real hsetup hReal⟩

private theorem validCall1_real (interp : ExternInterpretation) {r : ProtocolSetup}
    (ha : r.alice = "alice") {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList pphAliceSessPath = true) (bDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn (filesOf aList) bDir [] false) pphCall1 := by
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen, pphCall1]
  refine ⟨coins1_len, pt1_len_lt, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), Or.inl ha.symm, (peerOf_alice_eq ha).symm, rfl,
    (by show ([] : List HwBytes).length < 2 ^ 32 - 1; decide),
    records_alice_ne_none ha ha_valid ha_sess bDir [] false⟩

private theorem validCall2_real (interp : ExternInterpretation) {r : ProtocolSetup}
    (ha : r.alice = "alice") {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList pphAliceSessPath = true) (bDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn (filesOf aList) bDir [s1] false) pphCall2 := by
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen, pphCall2]
  refine ⟨coins2_len, pt2_len_lt, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), Or.inl ha.symm, (peerOf_alice_eq ha).symm, rfl,
    (by show ([s1] : List HwBytes).length < 2 ^ 32 - 1; decide),
    records_alice_ne_none ha ha_valid ha_sess bDir [s1] false⟩

private theorem validCall3_real (interp : ExternInterpretation) {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf pphBobBaseList) [s1, s2] false) pphCall3 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c3In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c3In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins3_len, stdinBounded_recv rfl c3In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, pphCall3, hba] using filesBounded_of_validFileList pphBobBaseList_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c3In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

private theorem validCall4_real (interp : ExternInterpretation) {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true) (aDir : DirectorySnapshot) :
    ValidCall interp r (mkTurn aDir (filesOf bList) [s1, s2] false) pphCall4 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire c4In = some q → q.message ∈ [s1, s2] ∧ q.message.length + 2048 < 2 ^ 32 :=
    fun q hq => by
      have hok := c4In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  refine ⟨coins4_len, stdinBounded_recv rfl c4In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, pphCall4, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl c4In_head_ne_whisper, fun q hq => pqFromHonest_of_mem (hparsed q hq).1⟩⟩

/-- Assembles the 5-step `CliTraces` derivation under `elfRel H` (zero
`RealHooksAgreeOnInput` obligations) from `ValidStepFiles` and the 5 `cliRunElf H addrs` outcomes. -/
theorem cliTraces_real_of_five_calls_elf (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    (hsetup : SetupMatches { pphSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp) (ha : r.alice = "alice") (hb : r.bob = "bob")
    (files0 files1 files2 files3 files4 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 = true)
    (hRun0 : cliRunElf H addrs pphInp0 = some (pphOut0 files0))
    (hRun1 : cliRunElf H addrs (pphInp1 files0) = some (pphOut1 files1))
    (hRun2 : cliRunElf H addrs (pphInp2 files1) = some (pphOut2 files2))
    (hRun3 : cliRunElf H addrs pphInp3 = some (pphOut3 files3))
    (hRun4 : cliRunElf H addrs (pphInp4 files3) = some (pphOut4 files4)) :
    CliTraces (elfRel H) interp r (CliTurn.init (initDirs interp r)) pphTrace := by
  obtain ⟨hv0, hv1, hv2, hv3, _hv4, hs0, hs1⟩ := ValidStepFiles.unpack hValid
  let a0 := pphAliceBaseList; let b0 := pphBobBaseList
  let a1 := scrubList files0; let a2 := scrubList files1; let a3 := scrubList files2
  let b3 := scrubList files3
  have hv_a1 := scrubList_valid hv0
  have hv_a2 := scrubList_valid hv1
  have hv_b3 := scrubList_valid hv3
  let t0 := mkTurn (filesOf a0) (filesOf b0) [] false
  let t1 := mkTurn (filesOf a1) (filesOf b0) [] false
  let t2 := mkTurn (filesOf a2) (filesOf b0) [s1] false
  let t3 := mkTurn (filesOf a3) (filesOf b0) [s1, s2] false
  let t4 := mkTurn (filesOf a3) (filesOf b3) [s1, s2] false
  have hinit : CliTurn.init (initDirs interp r) = t0 := by
    unfold CliTurn.init t0 mkTurn; rw [initDirs_eq_pphBase_real hsetup hReal ha hb]
  rw [hinit, ← pphTrace_events_eq]
  have ht01 : t0.after r pphCall0 0 [] (filesOf files0) = t1 := by
    simpa [t0, t1, a1, show pphCall0.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a0) (bDir := filesOf b0) (sent := []) (c := pphCall0) (out := []) rfl hv0
  have ht12 : t1.after r pphCall1 0 c1Out (filesOf files1) = t2 := by
    simpa [t1, t2, a2, show pphCall1.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c1Out] using
      after_alice_mkTurn hb (aDir := filesOf a1) (bDir := filesOf b0) (sent := []) (c := pphCall1) (out := c1Out) rfl hv1
  have ht23 : t2.after r pphCall2 0 c2Out (filesOf files2) = t3 := by
    simpa [t2, t3, a3, show pphCall2.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_c2Out] using
      after_alice_mkTurn hb (aDir := filesOf a2) (bDir := filesOf b0) (sent := [s1]) (c := pphCall2) (out := c2Out) rfl hv2
  have ht34 : t3.after r pphCall3 0 pt3Out (filesOf files3) = t4 := after_bob_call3 ha hb hv3
  let Rel := elfRel H
  have hs4 : CliTraces Rel interp r t4 _ :=
    CliTraces.step (leaks := []) (i := pphInp4 files3) (fun _ h => nomatch h)
      (validCall4_real interp ha hb hv_b3 (filesOf a3)) (inputsFor4 hv3 (filesOf a3)) hRun4 (CliTraces.done _)
  have hs3 : CliTraces Rel interp r t3 _ :=
    CliTraces.step (leaks := []) (i := pphInp3) (fun _ h => nomatch h)
      (validCall3_real interp ha hb (filesOf a3)) (inputsFor3 (filesOf a3)) hRun3 (ht34.symm ▸ hs4)
  have hs2 : CliTraces Rel interp r t2 _ :=
    CliTraces.step (leaks := []) (i := pphInp2 files1) (fun _ h => nomatch h)
      (validCall2_real interp ha hv_a2 hs1 (filesOf b0)) (inputsFor2 hv1 (filesOf b0)) hRun2 (ht23.symm ▸ hs3)
  have hs1_tr : CliTraces Rel interp r t1 _ :=
    CliTraces.step (leaks := []) (i := pphInp1 files0) (fun _ h => nomatch h)
      (validCall1_real interp ha hv_a1 hs0 (filesOf b0)) (inputsFor1 hv0 (filesOf b0)) hRun1 (ht12.symm ▸ hs2)
  exact CliTraces.step (leaks := []) (i := pphInp0) (fun _ h => nomatch h)
    (validCall0_real hsetup hReal ha (filesOf b0)) (inputsFor0 (filesOf b0)) hRun0 (ht01.symm ▸ hs1_tr)

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTraceSteps
