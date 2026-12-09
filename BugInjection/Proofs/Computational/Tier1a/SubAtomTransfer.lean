/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
public import BugInjection.Proofs.Computational.Tier1a.AtomTransfer

/-!
# Batch Sub-Atom Window Transfer (`SubAtomTransfer`)

Combines `SpqrSendStateEncodeSubAtom.codeAtomLoaded_subAtom` with
`AtomTransfer.codeAtomLoaded_transfer_relocs` so a static list of executed
sub-atom windows (referencing canonical clean `AtomId`s) is discharged from a
real mutant `CodeAtomLoaded parent pl1` in a single `decide +kernel` check.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

open AtomSep (Entails SepProp emp sepConj_mono sepConj_emp)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl
  shiftAtomPl_atomAddr_self
)
open BugInjection.Proofs.Computational.Tier1a.AtomTransfer (
  codeAtomLoaded_transfer_relocs relocsEquivAtPl
)

/-- Transfer a single executed sub-atom window `sub` at offset `startOff` from
`CodeAtomLoaded parent pl1` to `shiftAtomPl pl2 dstParentId sub.id startOff`. -/
theorem codeAtomLoaded_subAtom_transfer
    {parent sub : CodeAtom} {pl1 pl2 : LinkPlacement}
    {dstParentId : AtomId} {startOff : Nat}
    (hbase : pl1.atomAddr parent.id = pl2.atomAddr dstParentId)
    (hcarve : checkSubCodeAtom parent
        (carveSubAtom parent "__raw_sub" startOff sub.bytes.length)
        startOff = true)
    (hbytes : (carveSubAtom parent "__raw_sub" startOff sub.bytes.length).bytes =
        sub.bytes)
    (halign : sub.align = 4)
    (hrel : relocsEquivAtPl
        (shiftAtomPl pl1 parent.id { unit := "__raw_sub", idx := startOff }
          startOff)
        (shiftAtomPl pl2 dstParentId sub.id startOff)
        { unit := "__raw_sub", idx := startOff } sub.id
        (carveSubAtom parent "__raw_sub" startOff sub.bytes.length).relocs
        sub.relocs = true) :
    CodeAtomLoaded parent pl1 ⊢
      CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) := by
  let raw := carveSubAtom parent "__raw_sub" startOff sub.bytes.length
  have h1 : CodeAtomLoaded parent pl1 ⊢
      CodeAtomLoaded raw (shiftAtomPl pl1 parent.id raw.id startOff) :=
    codeAtomLoaded_subAtom hcarve
  have h2 : CodeAtomLoaded raw (shiftAtomPl pl1 parent.id raw.id startOff) ⊢
      CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) :=
    codeAtomLoaded_transfer_relocs
      (by simp [shiftAtomPl_atomAddr_self, hbase])
      hbytes halign.symm hrel
  exact Entails.trans h1 h2

/-- Conjunction of `CodeAtomLoaded` assertions for a list of `(startOff, sub)`
sub-atom windows anchored at `dstParentId` under `pl2`. -/
def subAtomsLoaded (pl2 : LinkPlacement) (dstParentId : AtomId) :
    List (Nat × CodeAtom) → SepProp
  | [] => emp
  | (startOff, sub) :: rest =>
    CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) ∗
      subAtomsLoaded pl2 dstParentId rest

/-- Computable boolean validator checking every window in `wins` against
`parent` under `(pl1, pl2, dstParentId)`. -/
def subAtomWindowChecksOk (parent : CodeAtom) (pl1 pl2 : LinkPlacement)
    (dstParentId : AtomId) (wins : List (Nat × CodeAtom)) : Bool :=
  wins.all fun (startOff, sub) =>
    let raw := carveSubAtom parent "__raw_sub" startOff sub.bytes.length
    checkSubCodeAtom parent raw startOff &&
    (raw.bytes == sub.bytes) &&
    (sub.align == 4) &&
    relocsEquivAtPl
      (shiftAtomPl pl1 parent.id raw.id startOff)
      (shiftAtomPl pl2 dstParentId sub.id startOff)
      raw.id sub.id raw.relocs sub.relocs

/-- Discharge an entire list of sub-atom windows from a single
`CodeAtomLoaded parent pl1` via one `decide +kernel` check. -/
theorem codeAtomLoaded_subAtoms_transfer
    {parent : CodeAtom} {pl1 pl2 : LinkPlacement} {dstParentId : AtomId}
    {wins : List (Nat × CodeAtom)}
    (hbase : pl1.atomAddr parent.id = pl2.atomAddr dstParentId)
    (hok : subAtomWindowChecksOk parent pl1 pl2 dstParentId wins = true) :
    CodeAtomLoaded parent pl1 ⊢ subAtomsLoaded pl2 dstParentId wins := by
  induction wins with
  | nil =>
    dsimp only [subAtomsLoaded]
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (AtomSep.sepConj_elim_right _ _)
  | cons w rest ih =>
    rcases w with ⟨startOff, sub⟩
    unfold subAtomWindowChecksOk at hok
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hcarve, hbytes⟩, halign⟩, hrel⟩, hrest⟩
    have hhead : CodeAtomLoaded parent pl1 ⊢
        CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) :=
      codeAtomLoaded_subAtom_transfer hbase hcarve hbytes halign hrel
    have htail : CodeAtomLoaded parent pl1 ⊢
        subAtomsLoaded pl2 dstParentId rest := ih hrest
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup (CodeAtomLoaded parent pl1)))
      (sepConj_mono hhead htail)

instance instSepPersistentSubAtomsLoaded (pl2 : LinkPlacement)
    (dstParentId : AtomId) (wins : List (Nat × CodeAtom)) :
    AtomSep.SepPersistent (subAtomsLoaded pl2 dstParentId wins) := by
  induction wins with
  | nil => dsimp only [subAtomsLoaded]; infer_instance
  | cons w rest ih =>
    rcases w with ⟨startOff, sub⟩
    dsimp only [subAtomsLoaded]
    haveI := ih
    infer_instance

theorem subAtomsLoaded_mem {pl2 : LinkPlacement} {dstParentId : AtomId}
    {wins : List (Nat × CodeAtom)} {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ wins) :
    subAtomsLoaded pl2 dstParentId wins ⊢
      CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) := by
  induction wins with
  | nil => cases hmem
  | cons w rest ih =>
    rcases w with ⟨so, s⟩
    dsimp only [subAtomsLoaded]
    cases hmem with
    | head => exact AtomSep.sepConj_elim_left _ _
    | tail _ h => exact Entails.trans (AtomSep.sepConj_elim_right _ _) (ih h)

/-- Lift a symbol-based `AbiCallOk` into a shifted sub-atom placement. -/
theorem liftSubSymOk {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AtomSep.AbiSpec}
    (h : AtomSep.AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AtomSep.AbiCallOk onExit
      ((shiftAtomPl pl parentId subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)
      spec :=
  AtomSep.AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) h

/-- Lift an atom-based `AbiCallOk` into a shifted sub-atom placement. -/
theorem liftSubAtomOk {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId}
    {spec : AtomSep.AbiSpec}
    (h : AtomSep.AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AtomSep.AbiCallOk onExit
      ((shiftAtomPl pl parentId subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx)
      spec := by
  rw [LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_atomAddr_ne
    pl parentId subAtom.id calleeId startOff hne]
  exact AtomSep.AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) h

/-- Focus a `Reaches` goal at `pl.atomAddr parentId + offBv` onto a loaded
sub-atom window `subAtom` at `localOff`, without requiring `CliHrmLoadedCtx`. -/
theorem reaches_with_subWindow {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx rest : SepProp}
    [AtomSep.SepPersistent ctx]
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsub : ctx ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff))
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by rfl)
    (hperm : P ⊢ ctx ∗ rest)
    (hk :
      let plSub := shiftAtomPl pl parentId subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [AtomSep.SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      AtomSep.Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    AtomSep.Reaches onExit (pl.atomAddr parentId + offBv) P post := by
  let plSub := shiftAtomPl pl parentId subAtom.id startOff
  let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
  have hdup : ctx ⊢ ctxSub :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (AtomSep.sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr parentId + offBv =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    rw [hoff]
    dsimp only [plSub]
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hvenSub : ∀ id off, plSub.veneerAt id off = none :=
    LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl_no_veneers hven
  rw [hpc]
  exact AtomSep.Reaches.mono_pre
    (Entails.trans hperm (AtomSep.sepConj_mono_left rest hdup))
    (hk (AtomSep.sepConj_elim_left _ _) hvenSub)

end BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
