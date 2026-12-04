/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.RealPub

/-!
# Session 2 CLI Trace Step Inversions (Calls 3–5) & `InvertsGuarded` for `natural-33-prekey-omitted-otpk-removal`

Proves `koTrace_invertsGuarded` across all 6 events of `N33PrekeyOmittedOtpkRemovalCli.trace` and `calls3to5_traces`
for Session 2 (clearing Alice's session, Call 3 `init A2` reusing `opkId = 3` with `withOpk = true`,
Call 4 `send m2`, and Call 5 `recv m2` on Bob exiting `0`) against `keepOpkI0`, completely
decoupled from `Calls0to2` so Session 1 and Session 2 compile in parallel.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Calls3to5

open Arm64 (FsPath FsEntry FsState normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength)
open DY.Libsignal.Refinement (x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup HonestBundle ecKey kyberKey pubBytes clamp secretBytes setupPublic
   parsePreKeyWire preKeyWire sentBody PqFromHonest slice leBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot ValidCall InputsFor FilesBounded StdinBounded
   BobCallAllowed PreKeyNoMatch CliTraces InvertsGuarded SamePath scrub parseBundleFiles
   bundleBlob BundleFilesFlat HonestBundleFiles RealPrimsMatch aliceUuid bobUuid peerOf peerNameOf
   sessionPathOf runInput runEventOf coinsLen)
open CryptoVerification.SignalSession
  (Inputs Outcome Cmd PublicBundle Address filesOf fsView stdioPaths partyDirs bundleDir coinsFile
   sessionFile le32)
open Symbolic.BugInjection (PQXDHSpqrSetup hexBytes SetupMatches)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0 (keepOpkI0 keepOpkLookupPub)

private theorem keepOpkI0_publicKey (sk : HwBytes) :
    keepOpkI0 x25519PublicKeySymbol [sk] = some (keepOpkLookupPub sk) := by
  simp [keepOpkI0]

abbrev FileList := List (String × HwBytes)
abbrev koSetup : PQXDHSpqrSetup := Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.setup
abbrev koTrace : List CliEvent := Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace

/-! ## 1. Fast Kernel Hex Reduction & Session 2 Payloads (Calls 3–5) -/

def rawRunAt (k : Nat) : RunEvent := match koTrace[k]? with
  | some (.run ev) => ev | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }
def rawExitOutAt (k : Nat) : HwBytes := match (rawRunAt k).exit with | some (_, out) => out | none => []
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

private meta def buildCharListExpr (s : String) : Expr := Id.run do
  let charTy := mkConst ``Char
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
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

def nilBytes : HwBytes := []
def c3InFast : HwBytes := fast_hex_bytes (rawRunAt 3).input
def koCoins3 : HwBytes := fast_hex_bytes (rawRunAt 3).coins
def koPt4 : HwBytes := fast_hex_bytes (rawRunAt 4).input
def koCoins4 : HwBytes := fast_hex_bytes (rawRunAt 4).coins
def koOutBytes4 : HwBytes := fast_hex_bytes (rawExitOutAt 4)
def koC5In : HwBytes := fast_hex_bytes (rawRunAt 5).input
def koCoins5 : HwBytes := fast_hex_bytes (rawRunAt 5).coins
def koOutBytes5 : HwBytes := fast_hex_bytes (rawExitOutAt 5)

def_fast_hex_eq rawRun3_in_eq : (rawRunAt 3).input := c3InFast
def_fast_hex_eq rawRun3_coins_eq : (rawRunAt 3).coins := koCoins3
def_fast_hex_eq rawRun3_out_eq : rawExitOutAt 3 := nilBytes
def_fast_hex_eq rawRun4_in_eq : (rawRunAt 4).input := koPt4
def_fast_hex_eq rawRun4_coins_eq : (rawRunAt 4).coins := koCoins4
def_fast_hex_eq rawRun4_out_eq : rawExitOutAt 4 := koOutBytes4
def_fast_hex_eq rawRun5_in_eq : (rawRunAt 5).input := koC5In
def_fast_hex_eq rawRun5_coins_eq : (rawRunAt 5).coins := koCoins5
def_fast_hex_eq rawRun5_out_eq : rawExitOutAt 5 := koOutBytes5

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

theorem koTrace_invertsGuarded_any (interp : ExternInterpretation) (r : ProtocolSetup) :
    InvertsGuarded interp r koTrace :=
  invertsGuarded_of_noInverts (by decide +kernel)

theorem koTrace_invertsGuarded (r : ProtocolSetup) : InvertsGuarded keepOpkI0 r koTrace :=
  koTrace_invertsGuarded_any keepOpkI0 r

/-! ## 3. Pure `evalFileList` Algebra for `filesOf`, `scrub`, `clearSession`, and `InputsFor` -/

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

private theorem validFileList_paths {l : FileList} (h : validFileList l = true) :
    l.all (fun x => isCliFilePath x.1) = true :=
  List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

private theorem validFileList_filter {l : FileList} (pred : (String × HwBytes) → Bool)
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

def scrubPred (np : FsPath) : Bool := (np == normalizePath coinsFile) || (np.head? == some bundleDir)
def scrubList (l : FileList) : FileList := l.filter (fun x => !scrubPred (normalizePath x.1))
def clearSessionList (sessPath : String) (l : FileList) : FileList :=
  l.filter (fun x => !(normalizePath x.1 == normalizePath sessPath))

private theorem scrubList_valid {l : FileList} (h : validFileList l = true) :
    validFileList (scrubList l) = true :=
  validFileList_filter (fun x => !scrubPred (normalizePath x.1)) h

private theorem clearSessionList_valid (s : String) {l : FileList} (h : validFileList l = true) :
    validFileList (clearSessionList s l) = true :=
  validFileList_filter (fun x => !(normalizePath x.1 == normalizePath s)) h

theorem scrub_filesOf_eq_scrubList {l : FileList} (hl : validFileList l = true) :
    scrub (filesOf l) = filesOf (scrubList l) := by
  have hp_orig := validFileList_paths hl; have hp_scr := validFileList_paths (scrubList_valid hl)
  funext p; rw [filesOf_eq_evalFileList hp_scr, scrubList, evalFileList_filterOutPath]
  unfold scrub SamePath scrubPred; rw [filesOf_eq_evalFileList hp_orig]

private theorem clearSession_filesOf_eq_clearSessionList (sessPath : String) {l : FileList}
    (hl : validFileList l = true) :
    (fun path => if SamePath path sessPath then none else filesOf l path) =
      filesOf (clearSessionList sessPath l) := by
  funext path; rw [filesOf_eq_evalFileList (validFileList_paths (clearSessionList_valid sessPath hl)),
    clearSessionList, evalFileList_filterOutPath (fun np => np == normalizePath sessPath) l path,
    filesOf_eq_evalFileList (validFileList_paths hl)]; rfl

def mkInpArgv (argv : List String) (c : CliCall) (base : FileList) : Inputs :=
  { argv, dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => []),
    files := base ++ c.extra, stdin := c.stdin }

private theorem extra_paths_valid (c : CliCall) (hb : c.bundle.all (fun x => isCliFilePath x.1) = true) :
    c.extra.all (fun x => isCliFilePath x.1) = true := by
  unfold CliCall.extra; rw [List.all_append, hb, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only; decide

private theorem inputsFor_mkInpArgv (argv : List String) (c : CliCall) (base : FileList)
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

/-! ## 4. Setup Bundle (`withOpk = true`) and Session 2 Wire Facts -/

def koAliceSessPath : String := "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"
def koBobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
def koPub (sk : HwBytes) : HwBytes := keepOpkLookupPub (clamp sk)

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

def koBundle : PublicBundle :=
  { identityKey := ecKey (koPub koSetup.bobId)
    registrationId := koSetup.regIdB
    signedId := koSetup.spkId
    signedKey := ecKey (koPub koSetup.spk)
    signedSig := koSetup.spkSig
    kyberId := koSetup.kpkId
    kyberKey := kyberKey koSetup.kyberPk
    kyberSig := koSetup.kyberPkSig
    oneTime := some (koSetup.opkId, ecKey (koPub koSetup.opk)) }

private theorem koBundle_paths_valid :
    (koBundle.files bundleDir).all (fun x => isCliFilePath x.1) = true := by decide +kernel

private theorem parseBundleFiles_congr {d1 d2 : DirectorySnapshot} (h : ∀ p, d1 p = d2 p) :
    parseBundleFiles d1 = parseBundleFiles d2 := by
  have hd : d1 = d2 := funext h; subst hd; rfl

private def publicBundleEq (a b : PublicBundle) : Bool :=
  a.identityKey == b.identityKey && a.registrationId == b.registrationId &&
  a.signedId == b.signedId && a.signedKey == b.signedKey && a.signedSig == b.signedSig &&
  a.kyberId == b.kyberId && a.kyberKey == b.kyberKey && a.kyberSig == b.kyberSig &&
  a.oneTime == b.oneTime

private theorem parseBundle_koBundle_eval :
    parseBundleFiles (evalFileList (koBundle.files bundleDir)) = some koBundle := by
  have h : (match parseBundleFiles (evalFileList (koBundle.files bundleDir)) with
      | some b => publicBundleEq b koBundle | none => false) = true := by decide +kernel
  cases hp : parseBundleFiles (evalFileList (koBundle.files bundleDir)) <;> rw [hp] at h
  · cases h
  · rename_i b; cases b; unfold publicBundleEq at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; rfl

private theorem parseBundle_koBundle :
    parseBundleFiles (filesOf (koBundle.files bundleDir)) = some koBundle := by
  rw [parseBundleFiles_congr (filesOf_eq_evalFileList koBundle_paths_valid)]
  exact parseBundle_koBundle_eval

private theorem bundleBlob_koBundle_eq_c3In : bundleBlob koBundle = c3InFast := by decide +kernel

private theorem koBundle_flat : BundleFilesFlat (koBundle.files bundleDir) := by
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
  rw [pubBytes, keepOpkI0_publicKey]; rfl

private theorem koBundle_honest_slices :
    slice (bundleBlob koBundle) 46 33 = ecKey (koPub koSetup.spk) ∧
    slice (bundleBlob koBundle) 79 64 = koSetup.spkSig ∧
    slice (bundleBlob koBundle) 147 1569 = kyberKey koSetup.kyberPk ∧
    slice (bundleBlob koBundle) 1716 64 = koSetup.kyberPkSig ∧
    slice (bundleBlob koBundle) 1780 33 = ecKey (koPub koSetup.bobId) := by decide +kernel

private theorem koBundle_honestFiles_real {interp : ExternInterpretation} {r : ProtocolSetup}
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

private theorem koBundle_honestFiles {r : ProtocolSetup} (hcomp : SetupMatches koSetup keepOpkI0 r) :
    HonestBundleFiles keepOpkI0 r (koBundle.files bundleDir) := by
  intro b hb; rw [parseBundle_koBundle] at hb; injection hb with hb'; subst hb'; intro _
  obtain ⟨_, _, _, _, _, _, _, hs1, hs2, ho5, ho6, ho7, _⟩ := hcomp
  dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm,
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
  rw [pubBytes_keepOpkI0, pubBytes_keepOpkI0, hs1, hs2, ho5, ho6, ho7]
  exact koBundle_honest_slices

def s4 : HwBytes := ((parsePreKeyWire koOutBytes4).map (·.message)).getD []

private theorem sentBody_koOut4 : sentBody koOutBytes4 = some s4 := by decide +kernel
private theorem koCoins3_len : koCoins3.length = 192 := by decide +kernel
private theorem koCoins4_len : koCoins4.length = 64 := by decide +kernel
private theorem koCoins5_len : koCoins5.length = 32 := by decide +kernel
private theorem koPt4_len_lt : koPt4.length < 2 ^ 32 := by decide +kernel
private theorem koC5In_head_ne_whisper : koC5In.head? ≠ some wireWhisperTag := by decide +kernel
private theorem koC5In_len_short : koC5In.length + 2048 < 2 ^ 32 := by decide +kernel
private theorem koC5In_parsed_ok : ((parsePreKeyWire koC5In).map (fun q =>
    (q.message == s4) && decide (q.message.length + 2048 < 2 ^ 32))) = some true := by decide +kernel

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

private theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body := fun m hm => ⟨body, hmem, m, hm, rfl⟩

/-! ## 5. Session 2 Calls (`koCall3..5`, `koInp3..5`, `koOut3..5`) and Step Inversions -/

def koCall3 : CliCall :=
  { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
    bundle := koBundle.files bundleDir, stdin := [], coins := koCoins3 }
def koCall4 : CliCall :=
  { party := "alice", cmd := .send ⟨bobUuid, 1⟩,
    bundle := [], stdin := koPt4, coins := koCoins4 }
def koCall5 : CliCall :=
  { party := "bob", cmd := .recv ⟨aliceUuid, 1⟩,
    bundle := [], stdin := koC5In, coins := koCoins5 }

def koInp3 (files1 : FileList) : Inputs :=
  mkInpArgv ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
    koCall3 (clearSessionList koAliceSessPath (scrubList files1))
def koInp4 (files3 : FileList) : Inputs :=
  mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
    koCall4 (scrubList files3)
def koInp5 (files2 : FileList) : Inputs :=
  mkInpArgv ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
    koCall5 (scrubList files2)

def koOut3 (files3 : FileList) : Outcome := .exited 0 [] (filesOf files3)
def koOut4 (files4 : FileList) : Outcome := .exited 0 koOutBytes4 (filesOf files4)
def koOut5 (files5 : FileList) : Outcome := .exited 0 koOutBytes5 (filesOf files5)

def hasNonEmptySession (l : FileList) (sessPath : String) : Bool :=
  match evalFileList l sessPath with | some b => !b.isEmpty | none => false

def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn :=
  { dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none,
    sent, bobOff }

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1' s2' : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1' = s2') (hb : b1 = b2) :
    CliTurn.mk d1 s1' b1 = CliTurn.mk d2 s2' b2 := by
  subst hd hs hb; rfl

private theorem sessPath_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    sessionPathOf r "alice" = koAliceSessPath := by
  simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile, Address.text, bobUuid,
    koAliceSessPath, nat_repr_one]

private theorem peerOf_alice_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "alice" = ⟨bobUuid, 1⟩ := by
  simp [peerOf, peerNameOf, ha]

private theorem peerOf_bob_eq {r : ProtocolSetup} (ha : r.alice = "alice") :
    peerOf r "bob" = ⟨aliceUuid, 1⟩ := by
  simp [peerOf, peerNameOf, ha, (by decide : ("bob" : String) ≠ "alice")]

private theorem records_alice_of_eval_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hnone : evalFileList l koAliceSessPath = none)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" = none := by
  simp [CliTurn.records, mkTurn, sessPath_alice_eq ha,
    filesOf_eq_evalFileList (validFileList_paths hl), hnone]

private theorem records_alice_ne_none {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (hsess : hasNonEmptySession l koAliceSessPath = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (off : Bool) :
    (mkTurn (filesOf l) bDir sent off).records r "alice" ≠ none := by
  unfold hasNonEmptySession at hsess
  cases hev : evalFileList l koAliceSessPath <;> rw [hev] at hsess
  · cases hsess
  · rename_i bs
    have hne : bs ≠ [] := fun h => by rw [h] at hsess; cases hsess
    simp [CliTurn.records, mkTurn, sessPath_alice_eq ha,
      filesOf_eq_evalFileList (validFileList_paths hl), hev, hne]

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

private theorem clearSession_alice_mkTurn {r : ProtocolSetup} (ha : r.alice = "alice")
    {l : FileList} (hl : validFileList l = true) (bDir : DirectorySnapshot) (sent : List HwBytes) :
    (mkTurn (filesOf l) bDir sent false).clearSession r "alice" =
      mkTurn (filesOf (clearSessionList koAliceSessPath l)) bDir sent false := by
  unfold CliTurn.clearSession mkTurn; simp only [Bool.false_and, sessPath_alice_eq ha]
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp only [↓reduceIte]; exact clearSession_filesOf_eq_clearSessionList koAliceSessPath hl
  · simp [hqa]

private theorem validCall_init_of_honest {interp : ExternInterpretation} {r : ProtocolSetup}
    (hhon : HonestBundleFiles interp r (koBundle.files bundleDir)) (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_nosess : evalFileList aList koAliceSessPath = none)
    {bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall}
    (hc : c = { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
                bundle := koBundle.files bundleDir, stdin := [], coins := c.coins })
    (hcoins : c.coins.length = 192) :
    ValidCall interp r (mkTurn (filesOf aList) bDir sent false) c := by
  rw [hc]; dsimp only [ValidCall, StdinBounded, BobCallAllowed, coinsLen]
  refine ⟨hcoins, trivial, (by simpa [mkTurn] using filesBounded_of_validFileList ha_valid),
    (fun h => nomatch h), ha.symm, (by rw [ha, peerOf_alice_eq ha]), rfl, rfl,
    (by rw [ha]; exact records_alice_of_eval_none ha ha_valid ha_nosess bDir sent false),
    koBundle_flat, hhon⟩

private theorem validCall_init {r : ProtocolSetup}
    (hcomp : SetupMatches koSetup keepOpkI0 r) (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_nosess : evalFileList aList koAliceSessPath = none)
    {bDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall}
    (hc : c = { party := "alice", cmd := .init ⟨bobUuid, 1⟩ bundleDir,
                bundle := koBundle.files bundleDir, stdin := [], coins := c.coins })
    (hcoins : c.coins.length = 192) :
    ValidCall keepOpkI0 r (mkTurn (filesOf aList) bDir sent false) c :=
  validCall_init_of_honest (koBundle_honestFiles hcomp) ha ha_valid ha_nosess hc hcoins

private theorem validCall_send {interp : ExternInterpretation} {r : ProtocolSetup} (ha : r.alice = "alice")
    {aList : FileList} (ha_valid : validFileList aList = true)
    (ha_sess : hasNonEmptySession aList koAliceSessPath = true)
    {bDir : DirectorySnapshot} {sent : List HwBytes} (hsent : sent.length < 2 ^ 32 - 1) {c : CliCall}
    (hc : c = { party := "alice", cmd := .send ⟨bobUuid, 1⟩,
                bundle := [], stdin := c.stdin, coins := c.coins })
    (hcoins : c.coins.length = 64) (hstdin : c.stdin.length < 2 ^ 32) :
    ValidCall interp r (mkTurn (filesOf aList) bDir sent false) c := by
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
  · have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg
    rw [← hst] at hle; omega

private theorem validCall5 {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {bList : FileList} (hb_valid : validFileList bList = true)
    (aDir : DirectorySnapshot) (sent1 : List HwBytes) :
    ValidCall interp r (mkTurn aDir (filesOf bList) (sent1 ++ [s4]) false) koCall5 := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hparsed : ∀ q, parsePreKeyWire koC5In = some q →
      q.message = s4 ∧ q.message.length + 2048 < 2 ^ 32 := fun q hq => by
    have hok := koC5In_parsed_ok; rw [hq, Option.map_some, Option.some.injEq] at hok
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
    exact ⟨beq_iff_eq.mp h1, of_decide_eq_true h2⟩
  refine ⟨koCoins5_len, stdinBounded_recv rfl koC5In_len_short (fun q hq => (hparsed q hq).2),
    (by simpa [mkTurn, koCall5, hba] using filesBounded_of_validFileList hb_valid),
    (fun h => nomatch h), Or.inr hb.symm, (peerOf_bob_eq ha).symm, rfl,
    Or.inr ⟨hb.symm, Or.inl koC5In_head_ne_whisper, fun q hq => ?_⟩⟩
  rw [(hparsed q hq).1]
  exact pqFromHonest_of_mem (List.mem_append_right sent1 (List.mem_singleton_self s4))

private theorem runEvent_eq_mk {e1 e2 : RunEvent} (hp : e1.party = e2.party) (hc : e1.cmd = e2.cmd)
    (hi : e1.input = e2.input) (hco : e1.coins = e2.coins) (hex : e1.exit = e2.exit) : e1 = e2 := by
  cases e1; cases e2; dsimp only at hp hc hi hco hex; subst hp hc hi hco hex; rfl

private theorem rawExit_eq {k : Nat} (hk : ∃ out, (rawRunAt k).exit = some (0, out)) :
    (rawRunAt k).exit = some (0, rawExitOutAt k) := by
  obtain ⟨out, hout⟩ := hk; simp [rawExitOutAt, hout]

private theorem koTrace_drop3_decomp :
    koTrace.drop 3 = [.run (rawRunAt 3), .run (rawRunAt 4), .run (rawRunAt 5)] := rfl

private theorem koTrace_drop3_events_eq :
    [.run (runEventOf koCall3 (some (0, []))),
     .run (runEventOf koCall4 (some (0, koOutBytes4))),
     .run (runEventOf koCall5 (some (0, koOutBytes5)))] = koTrace.drop 3 := by
  rw [koTrace_drop3_decomp]
  have he3 : runEventOf koCall3 (some (0, [])) = rawRunAt 3 := runEvent_eq_mk rfl rfl
    (by dsimp only [runEventOf, runInput, koCall3]; rw [parseBundle_koBundle]
        dsimp only [Option.map, Option.getD]; rw [bundleBlob_koBundle_eq_c3In, rawRun3_in_eq])
    rawRun3_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun3_out_eq]; rfl)
  have he4 : runEventOf koCall4 (some (0, koOutBytes4)) = rawRunAt 4 := runEvent_eq_mk rfl rfl
    rawRun4_in_eq.symm rawRun4_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun4_out_eq])
  have he5 : runEventOf koCall5 (some (0, koOutBytes5)) = rawRunAt 5 := runEvent_eq_mk rfl rfl
    rawRun5_in_eq.symm rawRun5_coins_eq.symm
    (by dsimp only [runEventOf]; rw [rawExit_eq ⟨_, rfl⟩, rawRun5_out_eq])
  rw [he3, he4, he5]

private theorem argv_init_bob : ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir] =
    (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by
  simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]

private theorem argv_send_bob : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
    (Cmd.send ⟨bobUuid, 1⟩).argv := by
  simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]

private theorem argv_recv_alice : ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] =
    (Cmd.recv ⟨aliceUuid, 1⟩).argv := by
  simp [Cmd.argv, Address.text, aliceUuid, nat_repr_one]

/-- **Session 2 CLI trace builder (Calls 3–5)**: starting from any post-Session-1 turn where Alice
holds `scrub (filesOf f1)`, Bob holds `scrub (filesOf f2)` (`bobOff = false`), and `sent1` has
length `< 2^32 - 1`, clears Alice's session and steps Call 3 (`init A2` reusing `opkId = 3`),
Call 4 (`send m2`), and Call 5 (`recv m2` on Bob exiting `0`) to `CliTraces.done`. -/
theorem calls3to5_traces {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches koSetup keepOpkI0 r)
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f1 f2 f3 f4 f5 : FileList}
    (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hv3 : validFileList f3 = true) (hv4 : validFileList f4 = true)
    (hs3 : hasNonEmptySession (scrubList f3) koAliceSessPath = true)
    {sent1 : List HwBytes} (hsent1 : sent1.length < 2 ^ 32 - 1)
    (hRun3 : Rel (koInp3 f1) (some (koOut3 f3)))
    (hRun4 : Rel (koInp4 f3) (some (koOut4 f4)))
    (hRun5 : Rel (koInp5 f2) (some (koOut5 f5))) :
    CliTraces Rel keepOpkI0 r
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := sent1
        bobOff := false }
      (koTrace.drop 3) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  let a2 := scrubList f1
  let b2 := scrubList f2
  let a3 := clearSessionList koAliceSessPath a2
  let a4 := scrubList f3
  let a5 := scrubList f4
  have hv_a2 := scrubList_valid hv1
  have hv_b2 := scrubList_valid hv2
  have hv_a3 := clearSessionList_valid koAliceSessPath hv_a2
  have hv_a4 := scrubList_valid hv3
  have ha3_nosess : evalFileList a3 koAliceSessPath = none := by
    simpa [a3, clearSessionList] using
      evalFileList_filterOutPath (fun np => np == normalizePath koAliceSessPath) a2 koAliceSessPath
  let t3Pre := mkTurn (filesOf a2) (filesOf b2) sent1 false
  let t3 := mkTurn (filesOf a3) (filesOf b2) sent1 false
  let t4 := mkTurn (filesOf a4) (filesOf b2) sent1 false
  let t5 := mkTurn (filesOf a5) (filesOf b2) (sent1 ++ [s4]) false
  have hstart :
      ({ dirs := fun q =>
           if q = "alice" then scrub (filesOf f1)
           else if q = "bob" then scrub (filesOf f2) else fun _ => none
         sent := sent1
         bobOff := false } : CliTurn) = t3Pre := by
    unfold t3Pre mkTurn
    rw [scrub_filesOf_eq_scrubList hv1, scrub_filesOf_eq_scrubList hv2]
  rw [hstart, ← koTrace_drop3_events_eq]
  have hclr : t3Pre.clearSession r "alice" = t3 :=
    clearSession_alice_mkTurn ha hv_a2 (filesOf b2) sent1
  have ht34 : t3.after r koCall3 0 [] (filesOf f3) = t4 := by
    simpa [t3, t4, a4, show koCall3.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a3) (bDir := filesOf b2) (sent := sent1)
        (c := koCall3) (out := []) rfl hv3
  have ht45 : t4.after r koCall4 0 koOutBytes4 (filesOf f4) = t5 := by
    simpa [t4, t5, a5, show koCall4.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_koOut4] using
      after_alice_mkTurn hb (aDir := filesOf a4) (bDir := filesOf b2) (sent := sent1)
        (c := koCall4) (out := koOutBytes4) rfl hv4
  have hs5_tr : CliTraces Rel keepOpkI0 r t5 _ :=
    CliTraces.step (leaks := []) (i := koInp5 f2) (fun _ h => nomatch h)
      (validCall5 ha hb hv_b2 (filesOf a5) sent1)
      (by simp only [t5, mkTurn, show koCall5.party = "bob" from rfl, hba, ↓reduceIte, b2, koInp5]
          exact inputsFor_mkInpArgv _ koCall5 b2 argv_recv_alice hv_b2 rfl)
      hRun5 (CliTraces.done _)
  have hs4_tr : CliTraces Rel keepOpkI0 r t4 _ :=
    CliTraces.step (leaks := []) (i := koInp4 f3) (fun _ h => nomatch h)
      (validCall_send ha hv_a4 hs3 hsent1 rfl koCoins4_len koPt4_len_lt)
      (by simp only [t4, mkTurn, show koCall4.party = "alice" from rfl, ↓reduceIte, a4, koInp4]
          exact inputsFor_mkInpArgv _ koCall4 a4 argv_send_bob hv_a4 rfl)
      hRun4 (ht45.symm ▸ hs5_tr)
  have hs3_tr : CliTraces Rel keepOpkI0 r t3 _ :=
    CliTraces.step (leaks := []) (i := koInp3 f1) (fun _ h => nomatch h)
      (validCall_init hcomp ha hv_a3 ha3_nosess rfl koCoins3_len)
      (by simp only [t3, mkTurn, show koCall3.party = "alice" from rfl, ↓reduceIte, a3, a2, koInp3]
          exact inputsFor_mkInpArgv _ koCall3 a3 argv_init_bob hv_a3 koBundle_paths_valid)
      hRun3 (ht34.symm ▸ hs4_tr)
  exact CliTraces.clear "alice" (hclr.symm ▸ hs3_tr)

/-- **Real-primitive Session 2 CLI trace builder (Calls 3–5)**: steps Calls 3–5 to `CliTraces.done`
for any `RealPrimsMatch interp` without `keepOpkI0`. -/
theorem calls3to5_traces_real {interp : ExternInterpretation}
    {Rel : Inputs → Option Outcome → Prop} {r : ProtocolSetup}
    (hcomp : SetupMatches { koSetup with kyberCts := [] } interp r)
    (hReal : RealPrimsMatch interp)
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {f1 f2 f3 f4 f5 : FileList}
    (hv1 : validFileList f1 = true) (hv2 : validFileList f2 = true)
    (hv3 : validFileList f3 = true) (hv4 : validFileList f4 = true)
    (hs3 : hasNonEmptySession (scrubList f3) koAliceSessPath = true)
    {sent1 : List HwBytes} (hsent1 : sent1.length < 2 ^ 32 - 1)
    (hRun3 : Rel (koInp3 f1) (some (koOut3 f3)))
    (hRun4 : Rel (koInp4 f3) (some (koOut4 f4)))
    (hRun5 : Rel (koInp5 f2) (some (koOut5 f5))) :
    CliTraces Rel interp r
      { dirs := fun q => if q = "alice" then scrub (filesOf f1)
          else if q = "bob" then scrub (filesOf f2) else fun _ => none
        sent := sent1
        bobOff := false }
      (koTrace.drop 3) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  let a2 := scrubList f1
  let b2 := scrubList f2
  let a3 := clearSessionList koAliceSessPath a2
  let a4 := scrubList f3
  let a5 := scrubList f4
  have hv_a2 := scrubList_valid hv1
  have hv_b2 := scrubList_valid hv2
  have hv_a3 := clearSessionList_valid koAliceSessPath hv_a2
  have hv_a4 := scrubList_valid hv3
  have ha3_nosess : evalFileList a3 koAliceSessPath = none := by
    simpa [a3, clearSessionList] using
      evalFileList_filterOutPath (fun np => np == normalizePath koAliceSessPath) a2 koAliceSessPath
  let t3Pre := mkTurn (filesOf a2) (filesOf b2) sent1 false
  let t3 := mkTurn (filesOf a3) (filesOf b2) sent1 false
  let t4 := mkTurn (filesOf a4) (filesOf b2) sent1 false
  let t5 := mkTurn (filesOf a5) (filesOf b2) (sent1 ++ [s4]) false
  have hstart :
      ({ dirs := fun q =>
           if q = "alice" then scrub (filesOf f1)
           else if q = "bob" then scrub (filesOf f2) else fun _ => none
         sent := sent1
         bobOff := false } : CliTurn) = t3Pre := by
    unfold t3Pre mkTurn
    rw [scrub_filesOf_eq_scrubList hv1, scrub_filesOf_eq_scrubList hv2]
  rw [hstart, ← koTrace_drop3_events_eq]
  have hclr : t3Pre.clearSession r "alice" = t3 :=
    clearSession_alice_mkTurn ha hv_a2 (filesOf b2) sent1
  have ht34 : t3.after r koCall3 0 [] (filesOf f3) = t4 := by
    simpa [t3, t4, a4, show koCall3.cmd = .init ⟨bobUuid, 1⟩ bundleDir from rfl] using
      after_alice_mkTurn hb (aDir := filesOf a3) (bDir := filesOf b2) (sent := sent1)
        (c := koCall3) (out := []) rfl hv3
  have ht45 : t4.after r koCall4 0 koOutBytes4 (filesOf f4) = t5 := by
    simpa [t4, t5, a5, show koCall4.cmd = .send ⟨bobUuid, 1⟩ from rfl, sentBody_koOut4] using
      after_alice_mkTurn hb (aDir := filesOf a4) (bDir := filesOf b2) (sent := sent1)
        (c := koCall4) (out := koOutBytes4) rfl hv4
  have hs5_tr : CliTraces Rel interp r t5 _ :=
    CliTraces.step (leaks := []) (i := koInp5 f2) (fun _ h => nomatch h)
      (validCall5 ha hb hv_b2 (filesOf a5) sent1)
      (by simp only [t5, mkTurn, show koCall5.party = "bob" from rfl, hba, ↓reduceIte, b2, koInp5]
          exact inputsFor_mkInpArgv _ koCall5 b2 argv_recv_alice hv_b2 rfl)
      hRun5 (CliTraces.done _)
  have hs4_tr : CliTraces Rel interp r t4 _ :=
    CliTraces.step (leaks := []) (i := koInp4 f3) (fun _ h => nomatch h)
      (validCall_send ha hv_a4 hs3 hsent1 rfl koCoins4_len koPt4_len_lt)
      (by simp only [t4, mkTurn, show koCall4.party = "alice" from rfl, ↓reduceIte, a4, koInp4]
          exact inputsFor_mkInpArgv _ koCall4 a4 argv_send_bob hv_a4 rfl)
      hRun4 (ht45.symm ▸ hs5_tr)
  have hs3_tr : CliTraces Rel interp r t3 _ :=
    CliTraces.step (leaks := []) (i := koInp3 f1) (fun _ h => nomatch h)
      (validCall_init_of_honest (koBundle_honestFiles_real hcomp hReal) ha hv_a3 ha3_nosess rfl koCoins3_len)
      (by simp only [t3, mkTurn, show koCall3.party = "alice" from rfl, ↓reduceIte, a3, a2, koInp3]
          exact inputsFor_mkInpArgv _ koCall3 a3 argv_init_bob hv_a3 koBundle_paths_valid)
      hRun3 (ht34.symm ▸ hs4_tr)
  exact CliTraces.clear "alice" (hclr.symm ▸ hs3_tr)

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Calls3to5
