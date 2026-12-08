/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process.StaticCarve
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Cli.Base
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms

/-!
# Reusable Static-Carve & Placement Rebinding Helpers for Mutant ELFs (`MutantCarveHelpers`)

Image-free (zero `GeneratedLean.BugInjectionMutant*` imports) helpers shared
across all 13 Tier 1a `DisproofComputational.lean` leaves:

1. `aliasCanonId` / `rebindCliPl`: unifies the 5 overlapping `Runtime`/`RustStd`
   code atoms (`from_utf8`, `Formatter::{pad,write_str}`, `Display::fmt`) plus
   optional per-mutant `(cleanAtomId, mutAtomId)` aliases.
2. `rebind_sep_prop%` & `rebind_sep_eq%`: O(N) metaprogram rebinding a balanced
   `StaticCarve` `LoadedCtx` / `WritableInit` tree to a rebound `LinkPlacement`.
3. `roData_of_merged_pl`, `mutantLoaded_to_plus`, and `CliParsePrimaryCtx` /
   `LibsignalCliExtraPrimaryCtx` projections matching `CliElfCarve.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers

open Arm64
open AtomSep (
  SepProp SepPersistent Entails pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)
open VerifiedLibraries.MuslRust (MuslAllocDepsCtx memsetAtom)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom
  init_cpu_features_constructor_isra_0Atom
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer codeAtomRelocsMatch
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliExtraLoaded
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrExtRoCtx)

/-! ## 1. Overlapping `Runtime`/`RustStd` Alias Map & Generic Placement Rebind -/

/-- Maps the 5 `core_cli` (`Runtime`) code atoms also claimed by `RustStd` to
their canonical `RustStd` `AtomId`s. -/
def aliasCanonId (id : AtomId) : Option AtomId :=
  if id.unit == "core_cli" then
    if id.idx == LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
      some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
    else if id.idx == LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
      some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
    else none
  else none

/-- Extends `aliasCanonId` with an explicit list of `(cleanId, mutantId)` atom
rebindings. -/
def aliasWithExtra (extra : List (AtomId × AtomId)) (id : AtomId) :
    Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
    match extra.find? (fun p => p.1 == id) with
    | some p => some p.2
    | none => none

/-- Rebind `atomAddr` in `pl` according to `aliasOf` while keeping `veneerAt`
definitionally identical to `pl.veneerAt`. -/
def rebindPlWith (aliasOf : AtomId → Option AtomId) (pl : LinkPlacement) :
    LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasOf id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

def noAliasedTarget (aliasOf : AtomId → Option AtomId) : TargetRef → Bool
  | .atom id _ => (aliasOf id).isNone
  | .sym _ _ => true

def noAliasedRelocs (aliasOf : AtomId → Option AtomId)
    (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget aliasOf r.target

theorem rebindPlWith_atomAddr_of_isNone (aliasOf : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (h : (aliasOf id).isNone = true) :
    (rebindPlWith aliasOf pl).atomAddr id = pl.atomAddr id := by
  unfold rebindPlWith
  cases hc : aliasOf id with
  | none => simp [hc]
  | some _ => simp [hc] at h

theorem rebindPlWith_veneerAt_of_isNone (aliasOf : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (off : Nat)
    (_h : (aliasOf id).isNone = true) :
    (rebindPlWith aliasOf pl).veneerAt id off = pl.veneerAt id off :=
  rfl

private theorem rebindPlWith_targetBase_of_noAlias
    (aliasOf : AtomId → Option AtomId) (pl : LinkPlacement) (t : TargetRef)
    (h : noAliasedTarget aliasOf t = true) :
    (rebindPlWith aliasOf pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id _ =>
    simp only [LinkPlacement.targetBase,
      rebindPlWith_atomAddr_of_isNone aliasOf pl id h]

private theorem rebindPlWith_resolveTarget_of_noAlias
    (aliasOf : AtomId → Option AtomId) (pl : LinkPlacement) (t : TargetRef)
    (a : Int) (h : noAliasedTarget aliasOf t = true) :
    (rebindPlWith aliasOf pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget,
    rebindPlWith_targetBase_of_noAlias aliasOf pl t h]

private theorem rebindPlWith_isUndefWeakTarget
    (aliasOf : AtomId → Option AtomId) (pl : LinkPlacement) (t : TargetRef) :
    (rebindPlWith aliasOf pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindPlWith
    (aliasOf : AtomId → Option AtomId) {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hself : (aliasOf atomId).isNone = true)
    (hno : noAliasedTarget aliasOf r.target = true) :
    singleRelocRealizesWord atomId (rebindPlWith aliasOf pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindPlWith_resolveTarget_of_noAlias aliasOf pl r.target r.addend hno,
      rebindPlWith_isUndefWeakTarget,
      rebindPlWith_veneerAt_of_isNone aliasOf pl atomId off hself]
  rfl

private theorem codeAtomRealizesWords_rebindPlWith
    (aliasOf : AtomId → Option AtomId) (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hself : (aliasOf atom.id).isNone = true)
    (hno : noAliasedRelocs aliasOf atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindPlWith aliasOf pl) base n off atomRest
        sliceRest =
      codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindPlWith aliasOf hself
        (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [
        rebindPlWith_resolveTarget_of_noAlias aliasOf pl r1.target r1.addend
          hno1,
        codeAtomRealizesWords_rebindPlWith aliasOf atom pl base hself hno k'
          (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [
          rebindPlWith_targetBase_of_noAlias aliasOf pl r1.target hno1,
          codeAtomRealizesWords_rebindPlWith aliasOf atom pl base hself hno k'
            (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [
            rebindPlWith_targetBase_of_noAlias aliasOf pl r1.target hno1,
            codeAtomRealizesWords_rebindPlWith aliasOf atom pl base hself hno k'
              (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none =>
                    (Arm64.word32OfBytesLE sliceRest 0 ==
                      Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindPlWith aliasOf pl)
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0)
                      (Arm64.word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none =>
                    (Arm64.word32OfBytesLE sliceRest 0 ==
                      Arm64.word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0)
                      (Arm64.word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindPlWith aliasOf hself
                (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindPlWith aliasOf atom pl base hself hno
              (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindPlWith
    (aliasOf : AtomId → Option AtomId) (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hno : noAliasedRelocs aliasOf atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindPlWith aliasOf pl) base fuel off
        atomRest sliceRest =
      dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindPlWith aliasOf atom pl base hno fuel
          (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [
          rebindPlWith_resolveTarget_of_noAlias aliasOf pl r.target r.addend
            hno1]
        cases r.kind <;>
          simp only [
            dataAtomRealizesBytes_rebindPlWith aliasOf atom pl base hno fuel]

theorem codeAtomLoaded_rebindPlWith (aliasOf : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (aliasOf atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasOf atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindPlWith aliasOf pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindPlWith aliasOf pl)
      slice = codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself,
      codeAtomRealizesWords_rebindPlWith aliasOf atom pl (pl.atomAddr atom.id)
        hself hrel]
  simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself, hreal]

theorem roDataAtomLoaded_rebindPlWith (aliasOf : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasOf atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasOf atom.relocs = true) :
    RODataAtomLoaded atom pl =
      RODataAtomLoaded atom (rebindPlWith aliasOf pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPlWith aliasOf pl)
      slice = dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself,
      dataAtomRealizesBytes_rebindPlWith aliasOf atom pl (pl.atomAddr atom.id)
        hrel]
  simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself, hreal]

theorem rwDataAtomInit_rebindPlWith (aliasOf : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasOf atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasOf atom.relocs = true) :
    RWDataAtomInit atom pl =
      RWDataAtomInit atom (rebindPlWith aliasOf pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPlWith aliasOf pl)
      slice = dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself,
      dataAtomRealizesBytes_rebindPlWith aliasOf atom pl (pl.atomAddr atom.id)
        hrel]
  simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself, hreal]

theorem bssDataAtomInit_rebindPlWith (aliasOf : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasOf atom.id).isNone = true) :
    BssDataAtomInit atom pl =
      BssDataAtomInit atom (rebindPlWith aliasOf pl) := by
  unfold BssDataAtomInit
  simp only [rebindPlWith_atomAddr_of_isNone aliasOf pl atom.id hself]

theorem gotSlotFrozen_rebindPlWith (aliasOf : AtomId → Option AtomId)
    (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget aliasOf tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindPlWith aliasOf pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindPlWith_targetBase_of_noAlias aliasOf pl tgt hno]
  rfl

theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

/-! ## 2. O(N) Balanced `SepProp` Tree Rebinding Elaborators -/

meta partial def rebindSepTreeWith (aliasOfE pl' : Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let eqTrue := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTreeWith aliasOfE pl' a
    let (b', hb) ← rebindSepTreeWith aliasOfE pl' b
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) a' b',
      Lean.mkAppN (Lean.mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      Lean.mkAppN (Lean.mkConst ``codeAtomLoaded_rebindPlWith)
        #[aliasOfE, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      Lean.mkAppN (Lean.mkConst ``roDataAtomLoaded_rebindPlWith)
        #[aliasOfE, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      Lean.mkAppN (Lean.mkConst ``gotSlotFrozen_rebindPlWith)
        #[aliasOfE, plE, tgtE, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      Lean.mkAppN (Lean.mkConst ``rwDataAtomInit_rebindPlWith)
        #[aliasOfE, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      Lean.mkAppN (Lean.mkConst ``bssDataAtomInit_rebindPlWith)
        #[aliasOfE, atomE, plE, eqTrue])
  else
    return (e, ← Lean.Meta.mkEqRefl e)

elab "rebind_sep_prop% " aliasId:ident plId:ident ctxId:ident : term => do
  let aliasE ← Lean.Elab.Term.elabIdent aliasId none
  let plE ← Lean.Elab.Term.elabIdent plId none
  let e ← Lean.Elab.Term.elabIdent ctxId none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (prop, _) ← rebindSepTreeWith aliasE plE body
  return prop

elab "rebind_sep_eq% " aliasId:ident plId:ident ctxId:ident : term => do
  let aliasE ← Lean.Elab.Term.elabIdent aliasId none
  let plE ← Lean.Elab.Term.elabIdent plId none
  let e ← Lean.Elab.Term.elabIdent ctxId none
  let body := (← Lean.Meta.unfoldDefinition? e).getD e
  let (_, eqPrf) ← rebindSepTreeWith aliasE plE body
  return eqPrf

/-! ## 3. Merged-Atom & Subsystem Projection Helpers -/

theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom}
    (pl : LinkPlacement) (base : BitVec 64)
    (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Computable check that two `ObjDataAtom`s have identical relocation sites
and resolved target addresses under `pl` at every offset `< a1.size`. -/
def dataRelocsMatch (a1 a2 : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  (List.range a1.size).all fun off =>
    match relocSiteAt a1.relocs off, relocSiteAt a2.relocs off with
    | none, none => true
    | some r1, some r2 =>
      (r1.kind == r2.kind) &&
      (pl.resolveTarget r1.target r1.addend ==
        pl.resolveTarget r2.target r2.addend)
    | _, _ => false

private theorem dataAtomRealizesBytes_reloc_congr {a1 a2 : ObjDataAtom}
    (pl : LinkPlacement) (base : BitVec 64) (hsz : a2.size = a1.size)
    (hm : dataRelocsMatch a1 a2 pl = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    unfold dataAtomRealizesBytes
    rw [hsz]
    split
    · rfl
    · rename_i hlt
      have hoff : off < a1.size := Nat.lt_of_not_le hlt
      have hm_off : (match relocSiteAt a1.relocs off, relocSiteAt a2.relocs off with
        | none, none => true
        | some r1, some r2 =>
          (r1.kind == r2.kind) &&
          (pl.resolveTarget r1.target r1.addend ==
            pl.resolveTarget r2.target r2.addend)
        | _, _ => false) = true := by
        unfold dataRelocsMatch at hm
        exact List.all_eq_true.mp hm off (List.mem_range.mpr hoff)
      cases hr1 : relocSiteAt a1.relocs off with
      | none =>
        cases hr2 : relocSiteAt a2.relocs off with
        | none =>
          simp only [dataAtomRealizesBytes_reloc_congr pl base hsz hm fuel]
        | some _ => rw [hr1, hr2] at hm_off; cases hm_off
      | some r1 =>
        cases hr2 : relocSiteAt a2.relocs off with
        | none => rw [hr1, hr2] at hm_off; cases hm_off
        | some r2 =>
          rw [hr1, hr2] at hm_off
          simp only [Bool.and_eq_true, beq_iff_eq] at hm_off
          rcases hm_off with ⟨hk, ht⟩
          dsimp only
          rw [← hk, ← ht]
          cases r1.kind <;>
            simp only [dataAtomRealizesBytes_reloc_congr pl base hsz hm fuel]

/-- Project a `.rodata` atom (possibly with relocations) from a byte- and
reloc-target-identical `.rodata` atom at the same address in `pl`. -/
theorem roData_of_reloc_match {ctx : SepProp} [SepPersistent ctx]
    (pl : LinkPlacement) (primary secondary : ObjDataAtom)
    (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hrel : dataRelocsMatch primary secondary pl = true := by decide)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by
      decide) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_reloc_congr pl (pl.atomAddr primary.id) hsz hrel]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Project a secondary `.rodata` atom from a byte-identical merged primary
`.rodata` atom at the same address in `pl`. -/
theorem roData_of_merged_pl {ctx : SepProp} [SepPersistent ctx]
    (pl : LinkPlacement) (primary secondary : ObjDataAtom)
    (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by
      decide) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz
      (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Stride-4 strictly increasing offset check for zipped relocation pairs. -/
def relocsStride4Sorted : List (RelocSite × RelocSite) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    decide (p.1.offset + 4 ≤ q.1.offset) && relocsStride4Sorted (q :: rest)

/-- Adjacent `offset` / `offset + 4` target-equality check for relaxable pairs. -/
def relocsAdjTargetMatch : List (RelocSite × RelocSite) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    (if q.1.offset == p.1.offset + 4 then
      (p.1.target == q.1.target) == (p.2.target == q.2.target)
    else true) && relocsAdjTargetMatch (q :: rest)

/-- Linear-time `O(R)` check that `a1` and `a2` realize identically under the
same `LinkPlacement` `pl`: skips placement lookups whenever `r1.target ==
r2.target` and checks adjacent target equality only at stride-4 `off` /
`off + 4` pairs. -/
def codeAtomRelocsMatchFast (a1 a2 : CodeAtom) (pl : LinkPlacement) : Bool :=
  let pairs := List.zip a1.relocs a2.relocs
  a1.bytes == a2.bytes &&
  a1.align == a2.align &&
  pl.atomAddr a1.id == pl.atomAddr a2.id &&
  a1.relocs.length == a2.relocs.length &&
  pairs.all (fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    r1.addend == r2.addend &&
    (r1.target == r2.target ||
      (pl.resolveTarget r1.target r1.addend ==
          pl.resolveTarget r2.target r2.addend &&
        pl.targetBase r1.target == pl.targetBase r2.target &&
        pl.isUndefWeakTarget r1.target == pl.isUndefWeakTarget r2.target &&
        pl.gotSlot r1.target == pl.gotSlot r2.target)) &&
    pl.veneerAt a1.id r1.offset == pl.veneerAt a2.id r2.offset) &&
  relocsStride4Sorted pairs &&
  relocsAdjTargetMatch pairs

private def fastRelocPairMatches (id1 id2 : AtomId) (pl : LinkPlacement)
    (r1 r2 : RelocSite) : Prop :=
  r1.offset = r2.offset ∧
  r1.kind = r2.kind ∧
  r1.addend = r2.addend ∧
  pl.resolveTarget r1.target r1.addend = pl.resolveTarget r2.target r2.addend ∧
  pl.targetBase r1.target = pl.targetBase r2.target ∧
  pl.isUndefWeakTarget r1.target = pl.isUndefWeakTarget r2.target ∧
  pl.gotSlot r1.target = pl.gotSlot r2.target ∧
  pl.veneerAt id1 r1.offset = pl.veneerAt id2 r2.offset

private theorem relocsStride4Sorted_mem_ge {p : RelocSite × RelocSite}
    {xs : List (RelocSite × RelocSite)}
    (hs : relocsStride4Sorted (p :: xs) = true) :
    ∀ x ∈ xs, p.1.offset + 4 ≤ x.1.offset := by
  induction xs generalizing p with
  | nil => intro x hx; cases hx
  | cons q rest ih =>
    simp only [relocsStride4Sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hs.1
    · have hq := ih hs.2 x hmem; omega

private theorem relocsAdjTarget_of_offset_add4
    {pairs : List (RelocSite × RelocSite)}
    (hs : relocsStride4Sorted pairs = true)
    (ha : relocsAdjTargetMatch pairs = true)
    {p q : RelocSite × RelocSite}
    (hp : p ∈ pairs) (hq : q ∈ pairs)
    (hoff : q.1.offset = p.1.offset + 4) :
    (p.1.target == q.1.target) = (p.2.target == q.2.target) := by
  induction pairs with
  | nil => cases hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hx1 : p = x := List.mem_singleton.mp hp
      have hx2 : q = x := List.mem_singleton.mp hq
      subst hx1; subst hx2; omega
    | cons y ys =>
      simp only [relocsStride4Sorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [relocsAdjTargetMatch, Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · simp only [hoff, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ha
            exact ha.1
          · have hge := relocsStride4Sorted_mem_ge hs.2 q hq''
            omega
      · rcases List.mem_cons.mp hq with rfl | hq'
        · have hge := relocsStride4Sorted_mem_ge (by
            simp only [relocsStride4Sorted, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨hs.1, hs.2⟩) p hp'
          omega
        · exact ih hs.2 ha.2 hp' hq'

private theorem fastSingleReloc_eq {id1 id2 : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r1 r2 : RelocSite}
    (hoff : r1.offset = off) (hm : fastRelocPairMatches id1 id2 pl r1 r2) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl pc off w0 wElf r2 := by
  rcases hm with ⟨ho, hk, _, hres, _, huw, hgot, hven⟩
  rw [hoff, ← ho, hoff] at hven
  unfold singleRelocRealizesWord
  rw [hk, hres, huw, hgot, hven]

private theorem fastFindZipMatch {rs1 rs2 : List RelocSite}
    {P : RelocSite → RelocSite → Prop} (hlen : rs1.length = rs2.length)
    (hall : ∀ p ∈ List.zip rs1 rs2, p.1.offset = p.2.offset ∧ P p.1 p.2)
    (off : Nat) :
    (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
    (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
      r1.offset = off ∧ (r1, r2) ∈ List.zip rs1 rs2 ∧ P r1 r2) := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hhd := hall (a1, a2) (by simp)
      have htl : ∀ p ∈ List.zip t1 t2, p.1.offset = p.2.offset ∧ P p.1 p.2 :=
        fun p hp => hall p (by simp [hp])
      unfold relocSiteAt
      simp only [List.find?_cons]
      have hbeq : (a1.offset == off) = (a2.offset == off) := by rw [hhd.1]
      rw [hbeq]
      cases hhit : (a2.offset == off) with
      | true =>
        have ha2 : a2.offset = off := beq_iff_eq.mp hhit
        exact Or.inr ⟨a1, a2, rfl, rfl, hhd.1.trans ha2, by simp, hhd.2⟩
      | false =>
        rcases ih hlen' htl with ⟨h1, h2⟩ | ⟨r1, r2, h1, h2, ho, hmem, hp⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨r1, r2, h1, h2, ho, by simp [hmem], hp⟩

private theorem fastCodeAtomRealizesWords_eq {a1 a2 : CodeAtom}
    {pl : LinkPlacement} {base : BitVec 64}
    (hbytes : a1.bytes = a2.bytes)
    (hlen : a1.relocs.length = a2.relocs.length)
    (hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      fastRelocPairMatches a1.id a2.id pl p.1 p.2)
    (hadj : ∀ p ∈ List.zip a1.relocs a2.relocs,
      ∀ q ∈ List.zip a1.relocs a2.relocs,
      q.1.offset = p.1.offset + 4 →
      (p.1.target == q.1.target) = (p.2.target == q.2.target)) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl base n off atomRest sliceRest =
        codeAtomRealizesWords a2 pl base n off atomRest sliceRest := by
  have hall' : ∀ p ∈ List.zip a1.relocs a2.relocs,
      p.1.offset = p.2.offset ∧ fastRelocPairMatches a1.id a2.id pl p.1 p.2 :=
    fun p hp => ⟨(hall p hp).1, hall p hp⟩
  have hrelAt : ∀ off,
      (relocSiteAt a1.relocs off = none ∧ relocSiteAt a2.relocs off = none) ∨
      (∃ r1 r2, relocSiteAt a1.relocs off = some r1 ∧
        relocSiteAt a2.relocs off = some r2 ∧
        r1.offset = off ∧ (r1, r2) ∈ List.zip a1.relocs a2.relocs ∧
        fastRelocPairMatches a1.id a2.id pl r1 r2) :=
    fun off => fastFindZipMatch hlen hall' off
  have hadrp : ∀ off,
      (relaxableAdrpAddAt a1 off = none ∧ relaxableAdrpAddAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableAdrpAddAt a1 off = some (rd, r1) ∧
        relaxableAdrpAddAt a2 off = some (rd, r2) ∧
        fastRelocPairMatches a1.id a2.id pl r1 r2) := by
    intro off; unfold relaxableAdrpAddAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho1, hm1, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1]
      by_cases hk : (r2.kind != .adrpHi21) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with
          ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', ho2, hm2, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          rw [hbytes, hpm2.2.1, hpm1.2.2.1, hpm2.2.2.1,
            hadj (r1, r2) hm1 (r1', r2') hm2 (by dsimp only; omega)]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have hgot : ∀ off,
      (relaxableGotPairAt a1 off = none ∧ relaxableGotPairAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableGotPairAt a1 off = some (rd, r1) ∧
        relaxableGotPairAt a2 off = some (rd, r2) ∧
        fastRelocPairMatches a1.id a2.id pl r1 r2) := by
    intro off; unfold relaxableGotPairAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho1, hm1, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1, hpm1.2.2.1]
      by_cases hk : (r2.kind != .adrGotPage || r2.addend != 0) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with
          ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', ho2, hm2, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          rw [hbytes, hpm2.2.1, hpm2.2.2.1,
            hadj (r1, r2) hm1 (r1', r2') hm2 (by dsimp only; omega)]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have htls : ∀ off,
      (relaxableTlsIePairAt a1 off = none ∧ relaxableTlsIePairAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableTlsIePairAt a1 off = some (rd, r1) ∧
        relaxableTlsIePairAt a2 off = some (rd, r2) ∧
        fastRelocPairMatches a1.id a2.id pl r1 r2) := by
    intro off; unfold relaxableTlsIePairAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho1, hm1, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1, hpm1.2.2.1]
      by_cases hk : (r2.kind != .tlsieAdrGottprelPage21 || r2.addend != 0) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with
          ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', ho2, hm2, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          rw [hbytes, hpm2.2.1, hpm2.2.2.1,
            hadj (r1, r2) hm1 (r1', r2') hm2 (by dsimp only; omega)]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho, _, hpm⟩
      · rw [hn1, hn2]
      · rw [hs1, hs2]; exact fastSingleReloc_eq ho hpm
    | k' + 2 =>
      simp only [codeAtomRealizesWords]
      rcases hadrp off with ⟨hn1, hn2⟩ | ⟨rd, r1, r2, hs1, hs2, hpm⟩
      · rw [hn1, hn2]
        rcases hgot off with ⟨hn1g, hn2g⟩ | ⟨rd, r1, r2, hs1g, hs2g, hpm⟩
        · rw [hn1g, hn2g]
          rcases htls off with ⟨hn1t, hn2t⟩ | ⟨rd, r1, r2, hs1t, hs2t, hpm⟩
          · rw [hn1t, hn2t]
            have hword :
                (match relocSiteAt a1.relocs off with
                  | none =>
                    (Arm64.word32OfBytesLE sliceRest 0 ==
                      Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a1.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0)
                      (Arm64.word32OfBytesLE sliceRest 0) r) =
                (match relocSiteAt a2.relocs off with
                  | none =>
                    (Arm64.word32OfBytesLE sliceRest 0 ==
                      Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a2.id pl
                      (base + BitVec.ofNat 64 off) off
                      (Arm64.word32OfBytesLE atomRest 0)
                      (Arm64.word32OfBytesLE sliceRest 0) r) := by
              rcases hrelAt off with
                ⟨hn1r, hn2r⟩ | ⟨r1, r2, hs1r, hs2r, ho, _, hpm⟩
              · rw [hn1r, hn2r]
              · rw [hs1r, hs2r]; exact fastSingleReloc_eq ho hpm
            dsimp only
            exact congrArg₂ (· && ·) hword
              (ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4)
                (sliceRest.drop 4))
          · rw [hs1t, hs2t]; dsimp only
            rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
              ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
        · rw [hs1g, hs2g]; dsimp only
          rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
            ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
      · rw [hs1, hs2]; dsimp only
        rw [hpm.2.2.2.1,
          ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]

/-- Fast `O(R)` transfer `CodeAtomLoaded a2 pl ⊢ CodeAtomLoaded a1 pl` under a
shared `LinkPlacement`. -/
theorem codeAtomLoaded_transfer_fast {a1 a2 : CodeAtom} {pl : LinkPlacement}
    (hmatch : codeAtomRelocsMatchFast a1 a2 pl = true) :
    CodeAtomLoaded a2 pl ⊢ CodeAtomLoaded a1 pl := by
  unfold codeAtomRelocsMatchFast at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
  rcases hmatch with
    ⟨⟨⟨⟨⟨⟨hbytes, halign⟩, haddr⟩, hlen⟩, hall0⟩, hsort⟩, hadj0⟩
  have hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      fastRelocPairMatches a1.id a2.id pl p.1 p.2 := by
    intro ⟨r1, r2⟩ hp
    have h := hall0 (r1, r2) hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, htgt⟩, h8⟩
    rcases htgt with heq | ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩
    · unfold fastRelocPairMatches; dsimp only; rw [heq, h3]
      exact ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, h8⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hadj : ∀ p ∈ List.zip a1.relocs a2.relocs,
      ∀ q ∈ List.zip a1.relocs a2.relocs, q.1.offset = p.1.offset + 4 →
      (p.1.target == q.1.target) = (p.2.target == q.2.target) :=
    fun _ hp _ hq hoff => relocsAdjTarget_of_offset_add4 hsort hadj0 hp hq hoff
  have hrelAll :
      a1.relocs.all (fun r => r.offset % 4 == 0 &&
        decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r => r.offset % 4 == 0 &&
        decide (r.offset + 4 ≤ a2.bytes.length)) := by
    rw [hbytes]
    have haux : ∀ (l1 l2 : List RelocSite),
        l1.length = l2.length →
        (∀ p ∈ List.zip l1 l2, p.1.offset = p.2.offset) →
        l1.all (fun r => r.offset % 4 == 0 &&
          decide (r.offset + 4 ≤ a2.bytes.length)) =
        l2.all (fun r => r.offset % 4 == 0 &&
          decide (r.offset + 4 ≤ a2.bytes.length)) := by
      intro l1 l2 hl ho
      induction l1 generalizing l2 with
      | nil => cases l2 with | nil => rfl | cons _ _ => simp at hl
      | cons x1 xs1 ih =>
        cases l2 with
        | nil => simp at hl
        | cons x2 xs2 =>
          have hhd : x1.offset = x2.offset := ho (x1, x2) (by simp)
          simp only [List.all_cons, hhd]
          congr 1
          exact ih xs2 (by simpa using hl) (fun p hp => ho p (by simp [hp]))
    exact haux a1.relocs a2.relocs hlen (fun p hp => (hall p hp).1)
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  rw [← hreal]
  unfold codeAtomRealizesSlice
  dsimp only
  rw [haddr, halign, hrelAll,
    fastCodeAtomRealizesWords_eq hbytes hlen hall hadj]
  rw [hbytes]

/-- Augments a carved mutant `LoadedCtx` with the 5 overlapping `Runtime` code
atoms and 1 `Runtime` `.rodata` atom merged with `RustStd`. -/
def MutantLoadedPlus (pl : LinkPlacement) (base : SepProp) : SepProp :=
  base ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl

instance instSepPersistentMutantLoadedPlus (pl : LinkPlacement)
    (base : SepProp) [SepPersistent base] :
    SepPersistent (MutantLoadedPlus pl base) := by
  unfold MutantLoadedPlus; infer_instance

/-- Derives `MutantLoadedPlus pl base` from `base` via `codeAtomLoaded_transfer`
and `roData_of_merged_pl`. -/
theorem mutantLoaded_to_plus {pl : LinkPlacement} {base : SepProp}
    [SepPersistent base]
    (h1 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl)
    (h2 : base ⊢ RODataAtomLoaded
      VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl)
    (h3 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (h4 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl)
    (h5 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (h6 : base ⊢ CodeAtomLoaded
      VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl)
    (hm1 : codeAtomRelocsMatch
      LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
      VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
      pl pl = true := by decide)
    (ha2 : pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id =
      pl.atomAddr
      VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id := by decide)
    (hal2 : (pl.atomAddr
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat %
      LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.align.max 1 = 0 := by decide)
    (hm3 : codeAtomRelocsMatch
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom
      pl pl = true := by decide)
    (hm4 : codeAtomRelocsMatch
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
      VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
      pl pl = true := by decide)
    (hm5 : codeAtomRelocsMatch
      LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
      VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom
      pl pl = true := by decide)
    (hm6 : codeAtomRelocsMatch
      LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
      VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
      pl pl = true := by decide) :
    base ⊢ MutantLoadedPlus pl base := by
  unfold MutantLoadedPlus
  exact dup_entails Entails.rfl
    (dup_entails (Entails.trans h1 (codeAtomLoaded_transfer hm1))
    (dup_entails (roData_of_merged_pl pl _ _ h2 ha2 (by decide) (by decide) rfl rfl hal2)
    (dup_entails (Entails.trans h3 (codeAtomLoaded_transfer hm3))
    (dup_entails (Entails.trans h4 (codeAtomLoaded_transfer hm4))
    (dup_entails (Entails.trans h5 (codeAtomLoaded_transfer hm5))
      (Entails.trans h6 (codeAtomLoaded_transfer hm6)))))))

/-- Primary atoms of `CliParseLoadedCtx` (excluding the merged `cst16_off30`). -/
def CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

/-- Primary atoms of `LibsignalCliExtraLoaded` (excluding merged `str1_1_off4d`). -/
def LibsignalCliExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

theorem cliParseLoaded_of_primary {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hprim : ctx ⊢ CliParsePrimaryCtx pl)
    (hcst : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off30Atom pl) :
    ctx ⊢ CliParseLoadedCtx pl := by
  refine Entails.trans (dup_entails hprim hcst) ?_
  unfold CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

theorem cliExtraLoaded_of_primary {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hprim : ctx ⊢ LibsignalCliExtraPrimaryCtx pl)
    (hstr : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off4dAtom pl) :
    ctx ⊢ LibsignalCliExtraLoaded pl := by
  refine Entails.trans (dup_entails hprim hstr) ?_
  unfold LibsignalCliExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

theorem cliAllLoaded_of_parts {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (hmain : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx pl)
    (hfmt : ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmFmtHelpersCtx pl)
    (hparse : ctx ⊢ CliParseLoadedCtx pl)
    (hdrop : ctx ⊢ LibsignalBinary.Proofs.Cli.StoresDrop1.CliStoresDropLoadedCtx pl)
    (hstores : ctx ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresLoadedCtx pl)
    (hspqr : ctx ⊢ LibsignalBinary.Proofs.Cli.SpqrSendPlacement.CliSpqrSendLoadedCtx pl)
    (hmisc : ctx ⊢
      MuslAllocDepsCtx pl ∗
      CodeAtomLoaded memsetAtom pl ∗
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
      MallocngExtCodeCtx pl ∗
      CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
      CodeAtomLoaded init_cpu_featuresAtom pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl) :
    ctx ⊢ CliAllLoadedCtx pl := by
  unfold CliAllLoadedCtx
  exact dup_entails hmain
    (dup_entails hfmt
      (dup_entails hparse (dup_entails hdrop (dup_entails hstores (dup_entails hspqr hmisc)))))

end BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
