/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public meta import Lean
public meta import ProofLib.Logic
public meta import ProofLib.Object.StaticTypes

/-!
# Shared Placement Rebinding & Loaded-Context Helpers (`SynPqxdh.CarveCommon`)

Image-free lemmas, persistent-context combinators, and tree-rebinding elaborators shared across all
five `SynPqxdh` mutant ELF carving modules (`NaturalBug01Carve`, `NaturalBug16Carve`,
`NaturalBug17Carve`, `NaturalBug38Carve`, and `Bug10Carve`):
1. Generic `LinkPlacement` aliasing (`rebindPl`, `noAliasedTarget`, `noAliasedRelocs`) and
   preservation of all non-aliased `CodeAtomLoaded`, `RODataAtomLoaded`, `RWDataAtomInit`,
   `BssDataAtomInit`, and `GotSlotFrozen` assertions (`*_rebindPl`).
2. Persistent-context fan-out (`dup_entails`) and `.rodata` transfer helpers
   (`dataAtomRealizesBytes_congr`, `roData_of_merged`, `dataAtomRelocsMatch`, `roData_transfer`).
3. Shared `Runtime → RustStd` alias helper (`runtimeRustStdAliasCanonId`), `SpqrExtRoCtx` /
   `CliParseLoadedCtx` / `LibsignalCliExtraLoaded` / `CliAllLoadedCtx` / `CliNonProtocolLoaded` /
   `ProtocolCoreSubCtxs` projection combinators.
4. Generic `rebindSepTree` metaprogram and `__rebind_sep_prop%` / `__rebind_sep_eq%` elaborators.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.CarveCommon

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
  init_have_lse_atomicsAtom init_cpu_featuresAtom init_cpu_features_constructor_isra_0Atom
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCtx
  protocolSessionCtx_to_core
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtPrimaryRoCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx SpqrExtRoCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx cliHrmLoadedCtx_to_mainCore cliHrmLoadedCtx_to_fmtHelpers
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliExtraLoaded
)

/-! ## 1. Generic `LinkPlacement` Aliasing & Rebinding Lemmas -/

/-- Rebind aliased `AtomId`s in `pl` to their canonical mutant placement IDs while leaving
`symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all non-aliased `atomAddr` entries intact. -/
@[expose] def rebindPl (aliasCanonId : AtomId → Option AtomId) (pl : LinkPlacement) :
    LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasCanonId id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

/-- True iff `t` is not an atom reference rewritten by `aliasCanonId`. -/
@[expose] def noAliasedTarget (aliasCanonId : AtomId → Option AtomId) : TargetRef → Bool
  | .atom id _ => (aliasCanonId id).isNone
  | .sym _ _ => true

/-- True iff no relocation in `rs` targets an atom rewritten by `aliasCanonId`. -/
@[expose] def noAliasedRelocs (aliasCanonId : AtomId → Option AtomId)
    (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget aliasCanonId r.target

/-- Overlapping `core_cli` `Runtime → RustStd` atom IDs shared across all mutant ELFs. -/
@[expose] def runtimeRustStdAliasCanonId (id : AtomId) : Option AtomId :=
  if id.idx ==
      LibsignalBinary.Generated.Runtime.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id.idx then
    some VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id
  else if id.idx ==
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id.idx then
    some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id
  else if id.idx ==
      LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id.idx then
    some VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id
  else if id.idx ==
      LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id.idx then
    some VerifiedLibraries.RustStd.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id
  else if id.idx ==
      LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id.idx then
    some VerifiedLibraries.RustStd.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom.id
  else none

theorem rebindPl_atomAddr_of_isNone (aliasCanonId : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (h : (aliasCanonId id).isNone = true) :
    (rebindPl aliasCanonId pl).atomAddr id = pl.atomAddr id := by
  unfold rebindPl
  cases hc : aliasCanonId id with
  | none => simp [hc]
  | some _ => simp [hc] at h

theorem rebindPl_targetBase_of_noAlias (aliasCanonId : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (h : noAliasedTarget aliasCanonId t = true) :
    (rebindPl aliasCanonId pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindPl_atomAddr_of_isNone aliasCanonId pl id h]

theorem rebindPl_resolveTarget_of_noAlias (aliasCanonId : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (a : Int)
    (h : noAliasedTarget aliasCanonId t = true) :
    (rebindPl aliasCanonId pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindPl_targetBase_of_noAlias aliasCanonId pl t h]

theorem rebindPl_isUndefWeakTarget (aliasCanonId : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) :
    (rebindPl aliasCanonId pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

theorem singleRelocRealizesWord_rebindPl {aliasCanonId : AtomId → Option AtomId}
    {atomId : AtomId} {pl : LinkPlacement} {pc : BitVec 64} {off : Nat}
    {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget aliasCanonId r.target = true) :
    singleRelocRealizesWord atomId (rebindPl aliasCanonId pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindPl_resolveTarget_of_noAlias aliasCanonId pl r.target r.addend hno,
      rebindPl_isUndefWeakTarget]
  rfl

theorem codeAtomRealizesWords_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasCanonId atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindPl aliasCanonId pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindPl_resolveTarget_of_noAlias aliasCanonId pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindPl aliasCanonId atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindPl_targetBase_of_noAlias aliasCanonId pl r1.target hno1,
          codeAtomRealizesWords_rebindPl aliasCanonId atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindPl_targetBase_of_noAlias aliasCanonId pl r1.target hno1,
            codeAtomRealizesWords_rebindPl aliasCanonId atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindPl aliasCanonId pl)
                      (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindPl aliasCanonId atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

theorem dataAtomRealizesBytes_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasCanonId atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindPl aliasCanonId pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindPl aliasCanonId atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindPl_resolveTarget_of_noAlias aliasCanonId pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindPl aliasCanonId atom pl base hno fuel]

theorem codeAtomLoaded_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasCanonId atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindPl aliasCanonId pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindPl aliasCanonId pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself,
      codeAtomRealizesWords_rebindPl aliasCanonId atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself, hreal]

theorem roDataAtomLoaded_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasCanonId atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindPl aliasCanonId pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPl aliasCanonId pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself,
      dataAtomRealizesBytes_rebindPl aliasCanonId atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself, hreal]

theorem rwDataAtomInit_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasCanonId atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindPl aliasCanonId pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPl aliasCanonId pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself,
      dataAtomRealizesBytes_rebindPl aliasCanonId atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself, hreal]

theorem bssDataAtomInit_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasCanonId atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindPl aliasCanonId pl) := by
  unfold BssDataAtomInit
  simp only [rebindPl_atomAddr_of_isNone aliasCanonId pl atom.id hself]

theorem gotSlotFrozen_rebindPl (aliasCanonId : AtomId → Option AtomId)
    (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget aliasCanonId tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindPl aliasCanonId pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindPl_targetBase_of_noAlias aliasCanonId pl tgt hno]
  rfl

theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

/-! ## 2. Persistent-Context Combinators & `.rodata` Transfer Lemmas -/

/-- Persistent conjunction fan-out helper. -/
theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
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

/-- Transfer `RODataAtomLoaded primary pl` to a linker-merged zero-reloc `secondary` atom at the
same address with identical size and bytes. -/
theorem roData_of_merged {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl)
    (hr2 : secondary.relocs = [] := by rfl)
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0 := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-- Decidable equality check for two relocated `.rodata` atoms under `pl`. -/
@[expose] def dataAtomRelocsMatch (a1 a2 : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  a1.size == a2.size &&
  a1.bytes == a2.bytes &&
  a1.align == a2.align &&
  pl.atomAddr a1.id == pl.atomAddr a2.id &&
  a1.relocs.length == a2.relocs.length &&
  (List.zip a1.relocs a2.relocs).all (fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend)

private theorem relocSiteAt_zip_eq (pl : LinkPlacement) (off : Nat) :
    ∀ (rs1 rs2 : List RelocSite),
      rs1.length = rs2.length →
      (List.zip rs1 rs2).all (fun (r1, r2) =>
        r1.offset == r2.offset &&
        r1.kind == r2.kind &&
        pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend) = true →
      match relocSiteAt rs1 off, relocSiteAt rs2 off with
      | none, none => True
      | some r1, some r2 =>
        r1.kind = r2.kind ∧
        pl.resolveTarget r1.target r1.addend = pl.resolveTarget r2.target r2.addend
      | _, _ => False
  | [], [], _, _ => trivial
  | r1 :: t1, r2 :: t2, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨⟨⟨hoff, hkind⟩, hres⟩, hrest⟩
    unfold relocSiteAt
    simp only [List.find?_cons, hoff]
    cases hEq : (r2.offset == off)
    · exact relocSiteAt_zip_eq pl off t1 t2 (Nat.succ.inj hlen) hrest
    · exact ⟨hkind, hres⟩

private theorem dataAtomRealizesBytes_of_match {a1 a2 : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hsz : a1.size = a2.size) (hlen : a1.relocs.length = a2.relocs.length)
    (hall : (List.zip a1.relocs a2.relocs).all (fun (r1, r2) =>
      r1.offset == r2.offset &&
      r1.kind == r2.kind &&
      pl.resolveTarget r1.target r1.addend == pl.resolveTarget r2.target r2.addend) = true) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a1 pl base fuel off ar sr =
        dataAtomRealizesBytes a2 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz]
    split
    · rfl
    · have hm := relocSiteAt_zip_eq pl off a1.relocs a2.relocs hlen hall
      cases h1 : relocSiteAt a1.relocs off with
      | none =>
        cases h2 : relocSiteAt a2.relocs off with
        | none =>
          dsimp only
          rw [dataAtomRealizesBytes_of_match hsz hlen hall fuel]
        | some r2 =>
          simp only [h1, h2] at hm
      | some r1 =>
        cases h2 : relocSiteAt a2.relocs off with
        | none =>
          simp only [h1, h2] at hm
        | some r2 =>
          simp only [h1, h2] at hm
          rcases hm with ⟨hkind, hres⟩
          dsimp only
          rw [hkind, hres]
          cases r2.kind <;>
            simp only [dataAtomRealizesBytes_of_match hsz hlen hall fuel]

/-- Transfer `RODataAtomLoaded primary pl` to `secondary` when `dataAtomRelocsMatch` holds
(handles relocated `.rodata` atoms such as panic-location descriptors). -/
theorem roData_transfer {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (primary : ObjDataAtom) {secondary : ObjDataAtom}
    (hprim : ctx ⊢ RODataAtomLoaded primary pl := by extract_loaded_ctx)
    (hm : dataAtomRelocsMatch secondary primary pl = true := by decide) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  unfold dataAtomRelocsMatch at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨hsz, hbs⟩, hal⟩, haddr⟩, hlen⟩, hall⟩
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    dsimp only at hreal ⊢
    rw [haddr, hsz, hbs, hal]
    rw [dataAtomRealizesBytes_of_match (a1 := secondary) (a2 := primary) hsz hlen hall
      primary.size 0 primary.bytes slice]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-! ## 3. Shared Context Bundles & Projection Combinators -/

/-- Six primary sibling `.rodata` atoms covering all 14 cross-unit `SHF_MERGE` atoms of
`SpqrExtRoCtx`. -/
@[expose] def SpqrExtPrimaryRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst32_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst32_off100Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom pl

/-- Decidable address/alignment check linking all 14 `SpqrExtRoCtx` atoms to `SpqrExtPrimaryRoCtx`. -/
@[expose] def spqrExtRoAddrsOk (pl : LinkPlacement) : Bool :=
  let chk (sec prim : ObjDataAtom) : Bool :=
    pl.atomAddr sec.id == pl.atomAddr prim.id &&
    (pl.atomAddr sec.id).toNat % sec.align.max 1 == 0
  let h20 := LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom
  chk LibsignalBinary.Generated.Spqr.cst32_off0Atom LibsignalBinary.Generated.Cli.cst32_off0Atom &&
  chk LibsignalBinary.Generated.Spqr.cst32_off40Atom
    LibsignalBinary.Generated.Protocol.cst32_off100Atom &&
  chk LibsignalBinary.Generated.Spqr.cst16_offb0Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off100Atom
    LibsignalBinary.Generated.Protocol.cst16_off170Atom &&
  chk LibsignalBinary.Generated.Spqr.cst8_off0Atom LibsignalBinary.Generated.Cli.cst8_off10Atom &&
  chk LibsignalBinary.Generated.Spqr.cst8_off48Atom LibsignalBinary.Generated.Cli.cst8_off68Atom &&
  chk LibsignalBinary.Generated.Spqr.cst16_off0Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off10Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off20Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off30Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off40Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off50Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off60Atom h20 &&
  chk LibsignalBinary.Generated.Spqr.cst16_off70Atom h20

/-- Discharge `SpqrExtRoCtx pl` from `SpqrExtPrimaryRoCtx pl` and `spqrExtRoAddrsOk pl = true`. -/
theorem spqrExtRoCtx_of_primary {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hprim : ctx ⊢ SpqrExtPrimaryRoCtx pl)
    (hok : spqrExtRoAddrsOk pl = true := by decide) :
    ctx ⊢ SpqrExtRoCtx pl := by
  have hp1 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst32_off0Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp2 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst32_off100Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp3 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp4 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off170Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp5 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  have hp6 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom pl :=
    Entails.trans hprim (by unfold SpqrExtPrimaryRoCtx; extract_loaded_ctx)
  simp only [spqrExtRoAddrsOk, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  unfold SpqrExtRoCtx
  exact dup_entails (roData_of_merged _ hp1 h1.1 (by decide) (by decide) rfl rfl h1.2)
    (dup_entails (roData_of_merged _ hp2 h2.1 (by decide) (by decide) rfl rfl h2.2)
    (dup_entails (roData_of_merged _ hp3 h3.1 (by decide) (by decide) rfl rfl h3.2)
    (dup_entails (roData_of_merged _ hp4 h4.1 (by decide) (by decide) rfl rfl h4.2)
    (dup_entails (roData_of_merged _ hp5 h5.1 (by decide) (by decide) rfl rfl h5.2)
    (dup_entails (roData_of_merged _ hp6 h6.1 (by decide) (by decide) rfl rfl h6.2)
    (dup_entails (roData_of_merged _ hp3 h7.1 (by decide) (by decide) rfl rfl h7.2)
    (dup_entails (roData_of_merged _ hp3 h8.1 (by decide) (by decide) rfl rfl h8.2)
    (dup_entails (roData_of_merged _ hp3 h9.1 (by decide) (by decide) rfl rfl h9.2)
    (dup_entails (roData_of_merged _ hp3 h10.1 (by decide) (by decide) rfl rfl h10.2)
    (dup_entails (roData_of_merged _ hp3 h11.1 (by decide) (by decide) rfl rfl h11.2)
    (dup_entails (roData_of_merged _ hp3 h12.1 (by decide) (by decide) rfl rfl h12.2)
    (dup_entails (roData_of_merged _ hp3 h13.1 (by decide) (by decide) rfl rfl h13.2)
      (roData_of_merged _ hp3 h14.1 (by decide) (by decide) rfl rfl h14.2)))))))))))))

/-- Primary atoms of `CliParseLoadedCtx` (all atoms except the linker-merged `Cli.cst16_off30Atom`). -/
@[expose] def CliParsePrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCslxaXlBbp2xk_5prost5error11DecodeErrorECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECs1I412x8Eqqt_13libsignal_cliAtom
    pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
    pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_64Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst4_offcAtom pl

/-- Discharge `CliParseLoadedCtx pl` from `CliParsePrimaryCtx pl` and the `cst16_off30Atom` merge. -/
theorem cliParseLoadedCtx_of_primary {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hprim : ctx ⊢ CliParsePrimaryCtx pl)
    (haddr : pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off30Atom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off20Atom.id := by decide)
    (hal : (pl.atomAddr LibsignalBinary.Generated.Cli.cst16_off30Atom.id).toNat %
      LibsignalBinary.Generated.Cli.cst16_off30Atom.align.max 1 = 0 := by decide) :
    ctx ⊢ CliParseLoadedCtx pl := by
  have h20 : ctx ⊢ RODataAtomLoaded LibsignalBinary.Generated.Cli.cst16_off20Atom pl :=
    Entails.trans hprim (by unfold CliParsePrimaryCtx; extract_loaded_ctx)
  refine Entails.trans (dup_entails hprim
    (roData_of_merged LibsignalBinary.Generated.Cli.cst16_off20Atom
      (secondary := LibsignalBinary.Generated.Cli.cst16_off30Atom)
      h20 haddr (by decide) (by decide) rfl rfl hal)) ?_
  unfold CliParsePrimaryCtx CliParseLoadedCtx
  sep_perm

/-- Primary atoms of `LibsignalCliExtraLoaded` (all atoms except the linker-merged
`Protocol.str1_1_off4dAtom`). -/
@[expose] def ExtraPrimaryCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmtAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXNtCs2kXltWtc1W_4core3anyReNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
    pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.str1_1_off271Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Runtime.cst16_off90Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_145Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_160Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off761Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Spqr.str1_1_off811Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off5a1Atom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ∗
  RODataAtomLoaded
    LibsignalBinary.Generated.Runtime.lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Runtime.rNvXNtNtNtCs2kXltWtc1W_4core3fmt3num3imphNtB6_7Display3fmtAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom
    pl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Crypto.rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom
    pl

/-- Discharge `LibsignalCliExtraLoaded pl` from `ExtraPrimaryCtx pl` and the
`Protocol.str1_1_off4dAtom` merge. -/
theorem extraLoadedCtx_of_primary {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hprim : ctx ⊢ ExtraPrimaryCtx pl)
    (hstr : ctx ⊢
      RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom pl)
    (haddr : pl.atomAddr LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.id =
      pl.atomAddr LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom.id := by
      decide)
    (hal : (pl.atomAddr LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.id).toNat %
      LibsignalBinary.Generated.Protocol.str1_1_off4dAtom.align.max 1 = 0 := by decide) :
    ctx ⊢ LibsignalCliExtraLoaded pl := by
  refine Entails.trans (dup_entails hprim
    (roData_of_merged LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
      (secondary := LibsignalBinary.Generated.Protocol.str1_1_off4dAtom)
      hstr haddr (by decide) (by decide) rfl rfl hal)) ?_
  unfold ExtraPrimaryCtx LibsignalCliExtraLoaded
  sep_perm

/-- Assemble `CliAllLoadedCtx pl` from `CliHrmLoadedCtx` and its remaining 5 sibling contexts. -/
theorem cliAllLoadedCtx_of_parts {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hhrm : ctx ⊢ CliHrmLoadedCtx pl)
    (hparse : ctx ⊢ CliParseLoadedCtx pl)
    (hdrop : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hstores : ctx ⊢ CliStoresLoadedCtx pl)
    (hsend : ctx ⊢ CliSpqrSendLoadedCtx pl)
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
  exact dup_entails (cliHrmLoadedCtx_to_mainCore hhrm)
    (dup_entails (cliHrmLoadedCtx_to_fmtHelpers hhrm)
    (dup_entails hparse
    (dup_entails hdrop
    (dup_entails hstores
    (dup_entails hsend hmisc)))))

/-- Assemble `CliNonProtocolLoaded` from its 9 component projections. -/
theorem cliNonProtocolLoaded_of_parts {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {phdrVaddr tlsVaddr : BitVec 64} {phdrBytes ptTlsInit : List (BitVec 8)}
    (hcore : ctx ⊢ LibsignalCliCoreLoaded pl phdrVaddr tlsVaddr phdrBytes ptTlsInit)
    (hpanic : ctx ⊢ PanicHookLoadedCtx pl)
    (hcrypto : ctx ⊢ CryptoFullLoadedCtx pl)
    (hprotoRo : ctx ⊢ ProtocolExtRoCtx pl)
    (hspqr : ctx ⊢ SpqrFullLoadedCtx pl)
    (hspqrRo : ctx ⊢ SpqrExtRoCtx pl)
    (hwire : ctx ⊢ WireLoadedCtx pl)
    (hcliAll : ctx ⊢ CliAllLoadedCtx pl)
    (hextra : ctx ⊢ LibsignalCliExtraLoaded pl) :
    ctx ⊢ CliNonProtocolLoaded pl phdrVaddr tlsVaddr phdrBytes ptTlsInit := by
  unfold CliNonProtocolLoaded
  exact dup_entails hcore
    (dup_entails hpanic
      (dup_entails hcrypto
        (dup_entails hprotoRo
          (dup_entails hspqr
            (dup_entails hspqrRo
              (dup_entails hwire
                (dup_entails hcliAll hextra)))))))

/-- Assemble `ProtocolCoreSubCtxs pl ctx` from a rebound-plus context and its 8 component
projections. -/
theorem protocolCoreSubCtxs_of_parts {ctx ctxRebound ctxPlus : SepProp} {pl : LinkPlacement}
    (heq : ctx = ctxRebound)
    (hplus : ctxRebound ⊢ ctxPlus)
    (hcore : ctxPlus ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctxPlus ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (halloc : ctxPlus ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctxPlus ⊢ ProtocolRatchetCoreCtx pl)
    (hextra : ctxPlus ⊢ ProtocolExtraCtx pl)
    (hfmt : ctxPlus ⊢ ProtocolFmtPrimaryRoCtx pl) :
    ProtocolCoreSubCtxs pl ctx :=
  { core := heq ▸ Entails.trans hplus hcore
    crypto := heq ▸ Entails.trans hplus hcrypto
    codecsCore := hcodecs.trans protocolCodecsCoreCtx_to_noTryFrom
    session := hsess.trans protocolSessionCtx_to_core
    allocDrop := heq ▸ Entails.trans hplus halloc
    ratchetCore := heq ▸ Entails.trans hplus hratchet
    extra := heq ▸ Entails.trans hplus hextra
    fmtPrimary := heq ▸ Entails.trans hplus hfmt }

end BugInjection.Proofs.Computational.SynPqxdh.CarveCommon
end

/-! ## 4. Generic `rebindSepTree` Metaprogram & Term Elaborators -/

public meta section

namespace BugInjection.Proofs.Computational.SynPqxdh.CarveCommon

open Lean Meta Elab

/-- Recursively rebind every leaf placement in a balanced `SepProp` tree from `pl` to `plName`
via `aliasFnName`, returning `(reboundProp, eqProof)`. -/
partial def rebindSepTree (aliasFnName plName : Name) (e : Expr) :
    MetaM (Expr × Expr) := do
  let eqTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let afn := mkConst aliasFnName
  let pl' := mkConst plName
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (a', ha) ← rebindSepTree aliasFnName plName a
    let (b', hb) ← rebindSepTree aliasFnName plName b
    return (mkApp2 (mkConst ``AtomSep.sepConj) a' b',
      mkAppN (mkConst ``congr_sepConj) #[a, a', b, b', ha, hb])
  else if e.isAppOfArity ``AtomSep.ObjLink.CodeAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE pl',
      mkAppN (mkConst ``codeAtomLoaded_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RODataAtomLoaded 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE pl',
      mkAppN (mkConst ``roDataAtomLoaded_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.GotSlotFrozen 2 then
    let plE := e.appFn!.appArg!
    let tgtE := e.appArg!
    return (mkApp2 (mkConst ``AtomSep.ObjLink.GotSlotFrozen) pl' tgtE,
      mkAppN (mkConst ``gotSlotFrozen_rebindPl) #[afn, plE, tgtE, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.RWDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (mkApp2 (mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE pl',
      mkAppN (mkConst ``rwDataAtomInit_rebindPl) #[afn, atomE, plE, eqTrue, eqTrue])
  else if e.isAppOfArity ``AtomSep.ObjLink.BssDataAtomInit 2 then
    let atomE := e.appFn!.appArg!
    let plE := e.appArg!
    return (mkApp2 (mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE pl',
      mkAppN (mkConst ``bssDataAtomInit_rebindPl) #[afn, atomE, plE, eqTrue])
  else
    return (e, ← mkEqRefl e)

/-- Synthesize the rebound `SepProp` obtained by applying `rebindSepTree` to `treeId`. -/
syntax (name := synPqxdhRebindPropTerm)
  "__rebind_sep_prop% " ident ppSpace ident ppSpace ident : term

@[term_elab synPqxdhRebindPropTerm]
def elabSynPqxdhRebindProp : Term.TermElab := fun stx _ => do
  match stx with
  | `(__rebind_sep_prop% $aliasId:ident $plId:ident $treeId:ident) =>
    let afn ← realizeGlobalConstNoOverload aliasId
    let pln ← realizeGlobalConstNoOverload plId
    let e ← Term.elabIdent treeId none
    let body := (← unfoldDefinition? e).getD e
    let (prop, _) ← rebindSepTree afn pln body
    return prop
  | _ => throwUnsupportedSyntax

/-- Synthesize the equality proof `treeId = (__rebind_sep_prop% aliasId plId treeId)`. -/
syntax (name := synPqxdhRebindEqTerm)
  "__rebind_sep_eq% " ident ppSpace ident ppSpace ident : term

@[term_elab synPqxdhRebindEqTerm]
def elabSynPqxdhRebindEq : Term.TermElab := fun stx _ => do
  match stx with
  | `(__rebind_sep_eq% $aliasId:ident $plId:ident $treeId:ident) =>
    let afn ← realizeGlobalConstNoOverload aliasId
    let pln ← realizeGlobalConstNoOverload plId
    let e ← Term.elabIdent treeId none
    let body := (← unfoldDefinition? e).getD e
    let (_, eqPrf) ← rebindSepTree afn pln body
    return eqPrf
  | _ => throwUnsupportedSyntax

end BugInjection.Proofs.Computational.SynPqxdh.CarveCommon
end
