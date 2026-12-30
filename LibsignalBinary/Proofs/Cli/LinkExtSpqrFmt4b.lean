/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import

/-!
# Bounded 2-Argument `core::fmt::write` Template (`Cli.LinkExtSpqrFmt4b`)

Verifies `bfmt_write2_ok` on `fmtTemplate2Bytes` via
`VerifiedLibraries.RustStd.fmt_write_pieces_guarded_sym_ok` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails
  RODataAtomLoaded Reaches SepPersistent SepProp
  emp pers_dup ptsTo pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_extract_slice)
open VerifiedLibraries.RustStd (
  FmtArgEntry FmtPiece FmtPiecesArgsValid FmtPiecesCallbacksGuardedOk FmtPiecesCanWrite
  FmtWriteGuardedVtable FmtWriteStepRel defaultFmtFlags fmtArgRelGuardedSpec fmtArgsRes
  fmtArgsTableBytes fmtTemplateBytes fmtWritePiecesGuardedSpec fmtWriteStrSpec
  fmt_write_pieces_guarded_sym_ok formatterBytes formatterBytes_length
  rNvNtCs2kXltWtc1W_4core3fmt5writeAtom
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (fmtTemplate2Bytes fmtTemplateSuffix)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (BoundedFmtVtable bfmtArgSpec bfmtWriteStrSpec)

/-- Bounded `core::fmt::write` contract on `atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2`. -/
@[expose] def fmtWriteTpl2BoundedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (argStack0 argStack1 b0 b1 : Nat) (argRes0 argRes1 : SepProp)
    (lit0 lit1 lit2 : List (BitVec 8)) (dataPtr tplPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64)
    (adq : Dfrac) (rem : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max (Nat.max argStack0 argStack1) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr ∧
      1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧ lit1.length < 128 ∧ lit2.length < 128 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ vt.recv dataPtr rem
  post := fun _ rb' =>
    ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
    argRes0 ∗ argRes1 ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    vt.recv dataPtr (rem - (lit0.length + b0 + lit1.length + b1 + lit2.length))

#derive_abi_frames fmtWriteTpl2BoundedSpec

private def toRustStdGuarded {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (vt : BoundedFmtVtable onExit ctx) : FmtWriteGuardedVtable onExit ctx Nat where
  vtablePtr := vt.vtablePtr
  writeStrFn := vt.writeStrFn
  stackNeed := vt.stackNeed
  recv := fun dataPtr rem failed => ⌜failed = false⌝ ∗ vt.recv dataPtr rem
  onWrite := fun rem bs rem' failed => failed = false ∧ rem' = rem - bs.length
  canWrite := fun rem bs => bs.length ≤ rem
  hvtable_slot := vt.hvtable_slot
  hwrite_str := fun dataPtr strPtr dq bs rem hcan =>
    AbiCallOk.conseq (spec := bfmtWriteStrSpec vt.stackNeed vt.recv dataPtr strPtr dq bs rem)
      (Nat.le_refl _)
      (fun _ => by
        dsimp only [fmtWriteStrSpec, bfmtWriteStrSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)))
      (fun _ _ => by
        dsimp only [fmtWriteStrSpec, bfmtWriteStrSpec]
        refine sepConj_mono_right _ (pure_sepConj_elim_left fun hr0 => ?_)
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ (rem - bs.length))
        exact pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, hr0⟩ (pure_sepConj_intro_left rfl Entails.rfl))
      (vt.hwrite_str dataPtr strPtr dq bs rem hcan)

private theorem bfmtArg_to_guarded {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {entry : BitVec 64} (vt : BoundedFmtVtable onExit ctx)
    (argStackNeed argStackMax budget : Nat) (argRes : SepProp)
    (valPtr fmtPtr dataPtr : BitVec 64) (rem : Nat) (hle : argStackNeed ≤ argStackMax)
    (hok : AbiCallOk onExit entry ctx (bfmtArgSpec vt argStackNeed budget argRes valPtr fmtPtr dataPtr rem)) :
    AbiCallOk onExit entry ctx
      (fmtArgRelGuardedSpec (toRustStdGuarded vt) argStackMax argRes
        (fun r r' f => f = false ∧ r' = r - budget) valPtr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 rem) := by
  refine AbiCallOk.conseq (spec := bfmtArgSpec vt argStackNeed budget argRes valPtr fmtPtr dataPtr rem)
    hle (fun _ => ?_) (fun _ _ => ?_) hok
  · dsimp only [fmtArgRelGuardedSpec, bfmtArgSpec, toRustStdGuarded]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ => Entails.rfl)))
  · dsimp only [fmtArgRelGuardedSpec, bfmtArgSpec, toRustStdGuarded]
    refine sepConj_mono_right _ (sepConj_mono ?_ ?_)
    · refine Entails.trans ?_ (sepExists_intro _ (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16))
      exact pure_sepConj_intro_left (formatterBytes_length _ _ _ _ _) Entails.rfl
    · refine pure_sepConj_elim_left fun hr0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ false)
      refine Entails.trans ?_ (sepExists_intro _ (rem - budget))
      exact pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, hr0⟩ (pure_sepConj_intro_left rfl Entails.rfl)

private theorem argsPtr_even_of_align8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    p &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change p.toNat &&& 1 = 0
  rw [Nat.and_one_is_mod]; omega

/-- Symbol-level `AbiCallOk` for `core::fmt::write` on `atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2`. -/
theorem bfmt_write2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (argStack0 argStack1 b0 b1 : Nat) (argRes0 argRes1 : SepProp)
    (atom : ObjDataAtom) (lit0 lit1 lit2 : List (BitVec 8))
    (dataPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) (adq : Dfrac) (rem : Nat)
    (hrem : lit0.length + b0 + lit1.length + b1 + lit2.length ≤ rem)
    (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size)
    (htpl : atom.bytes = fmtTemplate2Bytes lit0 lit1 lit2)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfn0 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn0 ctx (bfmtArgSpec vt argStack0 b0 argRes0 valPtr0 fmtPtr dataPtr (rem - lit0.length)))
    (hfn1 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn1 ctx (bfmtArgSpec vt argStack1 b1 argRes1 valPtr1 fmtPtr dataPtr
        (rem - lit0.length - b0 - lit1.length))) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteTpl2BoundedSpec vt argStack0 argStack1 b0 b1 argRes0 argRes1 lit0 lit1 lit2
        dataPtr (pl.atomAddr atom.id) argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 adq rem) := by
  let vtG := toRustStdGuarded vt
  let pieces : List FmtPiece :=
    if lit2 = [] then [.litShort lit0, .argDefault, .litShort lit1, .argDefault]
    else [.litShort lit0, .argDefault, .litShort lit1, .argDefault, .litShort lit2]
  let args : List (FmtArgEntry Nat) :=
    [⟨valPtr0, fmtFn0, argRes0, fun r r' f => f = false ∧ r' = r - b0⟩,
     ⟨valPtr1, fmtFn1, argRes1, fun r r' f => f = false ∧ r' = r - b1⟩]
  have hTplEq : fmtTemplateBytes pieces = atom.bytes := by
    rw [htpl]; by_cases h2 : lit2 = [] <;>
      simp [pieces, h2, fmtTemplateBytes, fmtTemplate2Bytes, fmtTemplateSuffix, FmtPiece.bytes, List.append_assoc]
  have hArgsEq : fmtArgsTableBytes args =
      leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1) := by
    simp [args, fmtArgsTableBytes, List.append_assoc]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hTplPts : ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded (fmtTemplateBytes pieces) := by
    have h := roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hsz
    rw [BitVec.add_zero, List.drop_zero, List.take_of_length_le (by omega), ← hTplEq] at h
    exact Entails.trans hro h
  have hcan : FmtPiecesCanWrite vtG.onWrite vtG.canWrite pieces args rem := by
    intro pref suf p bs hEq hp sCur hRel
    have h4 : ∀ (tail : List FmtPiece),
        [.litShort lit0, .argDefault, .litShort lit1, .argDefault] ++ tail = pref ++ p :: suf →
        (p = .litShort bs ∨ p = .litLong bs) →
        FmtWriteStepRel vtG.onWrite args pref 0 rem sCur false →
        (tail = [] ∨ tail = [.litShort lit2]) →
        vtG.canWrite sCur bs := by
      intro tail hE hp' hR hT
      rcases pref with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, pref'⟩⟩⟩⟩
      · simp at hE; rcases hE with ⟨rfl, _⟩; rcases hR with ⟨_, rfl⟩
        rcases hp' with h | h <;> cases h; dsimp [vtG, toRustStdGuarded]; omega
      · simp at hE; rcases hE with ⟨_, rfl, _⟩; rcases hp' with h | h <;> cases h
      · simp at hE; rcases hE with ⟨rfl, rfl, rfl, _⟩; rcases hp' with h | h <;> cases h
        rcases hR with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
        · cases hc
        · cases hc
        · dsimp [vtG, toRustStdGuarded]; omega
      · simp at hE; rcases hE with ⟨_, _, _, rfl, _⟩; rcases hp' with h | h <;> cases h
      · simp at hE; rcases hE with ⟨rfl, rfl, rfl, rfl, hTail⟩
        rcases hT with rfl | rfl
        · cases pref' <;> simp at hTail
        · rcases pref' with _ | ⟨_, _⟩ <;> simp at hTail
          rcases hTail with ⟨rfl, _⟩; rcases hp' with h | h <;> cases h
          rcases hR with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩⟩⟩
          all_goals first | cases hc | (dsimp [vtG, toRustStdGuarded]; omega)
    by_cases h2 : lit2 = []
    · exact h4 [] (by simpa [pieces, h2] using hEq) hp hRel (Or.inl rfl)
    · exact h4 [.litShort lit2] (by simpa [pieces, h2] using hEq) hp hRel (Or.inr rfl)
  have hcb : FmtPiecesCallbacksGuardedOk vtG (Nat.max argStack0 argStack1) pieces args dataPtr rem := by
    intro pref suf p hEq hp e hAt sCur hRel fmtPtr hAl hBd
    have h4 : ∀ (tail : List FmtPiece),
        [.litShort lit0, .argDefault, .litShort lit1, .argDefault] ++ tail = pref ++ p :: suf →
        (p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos) →
        args[p.effArgIdx (VerifiedLibraries.RustStd.fmtPiecesNextArgIdx pref 0)]? = some e →
        FmtWriteStepRel vtG.onWrite args pref 0 rem sCur false →
        (tail = [] ∨ tail = [.litShort lit2]) →
        AbiCallOk onExit e.fmtFn ctx
          (fmtArgRelGuardedSpec vtG (Nat.max argStack0 argStack1) e.res e.rel e.valPtr fmtPtr dataPtr
            p.effFlags p.effWidth p.effPrec sCur) := by
      intro tail hE hp' hA hR hT
      rcases pref with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, pref'⟩⟩⟩⟩
      · simp at hE; rcases hE with ⟨rfl, _⟩; rcases hp' with h | ⟨_, _, _, _, _, h⟩ <;> cases h
      · simp at hE; rcases hE with ⟨rfl, rfl, _⟩
        simp only [args, FmtPiece.effArgIdx, VerifiedLibraries.RustStd.fmtPiecesNextArgIdx,
          FmtPiece.nextArgIdx, List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        rcases hR with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · cases hc
        · exact bfmtArg_to_guarded vt argStack0 (Nat.max argStack0 argStack1) b0 argRes0 valPtr0 fmtPtr dataPtr
            (rem - lit0.length) (Nat.le_max_left _ _) (hfn0 fmtPtr hAl hBd)
      · simp at hE; rcases hE with ⟨_, _, rfl, _⟩; rcases hp' with h | ⟨_, _, _, _, _, h⟩ <;> cases h
      · simp at hE; rcases hE with ⟨rfl, rfl, rfl, rfl, _⟩
        simp only [args, FmtPiece.effArgIdx, VerifiedLibraries.RustStd.fmtPiecesNextArgIdx,
          FmtPiece.nextArgIdx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        rcases hR with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩⟩
        · cases hc
        · cases hc
        · cases hc
        · exact bfmtArg_to_guarded vt argStack1 (Nat.max argStack0 argStack1) b1 argRes1 valPtr1 fmtPtr dataPtr
            (rem - lit0.length - b0 - lit1.length) (Nat.le_max_right _ _) (hfn1 fmtPtr hAl hBd)
      · simp at hE; rcases hE with ⟨_, _, _, _, hTail⟩
        rcases hT with rfl | rfl
        · cases pref' <;> simp at hTail
        · rcases pref' with _ | ⟨_, _⟩ <;> simp at hTail
          rcases hTail with ⟨rfl, _⟩; rcases hp' with h | ⟨_, _, _, _, _, h⟩ <;> cases h
    by_cases h2 : lit2 = []
    · exact h4 [] (by simpa [pieces, h2] using hEq) hp hAt hRel (Or.inl rfl)
    · exact h4 [.litShort lit2] (by simpa [pieces, h2] using hEq) hp hAt hRel (Or.inr rfl)
  have hMain := fmt_write_pieces_guarded_sym_ok onExit pl ctx vtG (Nat.max argStack0 argStack1)
    pieces args dataPtr (pl.atomAddr atom.id) .discarded argsPtr adq rem
    hplPh.sym_fmt_write hcode hcan hcb
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => ?_) (hMain rb cap hsp hcap)
  · dsimp only [fmtWriteTpl2BoundedSpec, fmtWritePiecesGuardedSpec, vtG, toRustStdGuarded]
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hTplPts)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = argsPtr ∧
        1 ≤ lit0.length ∧ lit0.length < 128 ∧ 1 ≤ lit1.length ∧ lit1.length < 128 ∧ lit2.length < 128 ∧
        argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hl0a, hl0b, hl1a, hl1b, hl2b, hAl, _⟩ => ?_
    have hVal : FmtPiecesArgsValid args pieces 0 := by
      by_cases h2n : lit2 = []
      · simp [pieces, args, h2n, FmtPiecesArgsValid, hl0a, hl0b, hl1a, hl1b]
      · have hl2a : 1 ≤ lit2.length := by cases lit2 with | nil => exact absurd rfl h2n | cons _ _ => simp
        simp [pieces, args, h2n, FmtPiecesArgsValid, hl0a, hl0b, hl1a, hl1b, hl2a, hl2b]
    rw [hArgsEq]; dsimp only [fmtArgsRes, args]
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
      (ptsTo (pl.atomAddr atom.id) .discarded (fmtTemplateBytes pieces) ∗
       ptsTo argsPtr adq (leBytes64 valPtr0 ++ leBytes64 fmtFn0 ++ (leBytes64 valPtr1 ++ leBytes64 fmtFn1)) ∗
       (argRes0 ∗ argRes1 ∗ emp) ∗ vt.recv dataPtr rem)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨h0, h1, h2, h3, argsPtr_even_of_align8 hAl, hVal, by simp⟩
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left rfl Entails.rfl)))))))
  · dsimp only [fmtWriteTpl2BoundedSpec, fmtWritePiecesGuardedSpec, vtG, toRustStdGuarded]
    rw [hArgsEq]; dsimp only [fmtArgsRes, args]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [AtomSep.sepConj_emp, sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_elim_right _ _)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepExists_elim fun failed => sepExists_elim fun s' =>
      pure_sepConj_elim_left fun ⟨hRel, hr0⟩ => pure_sepConj_elim_left fun hFail => ?_
    subst hFail
    have hs' : s' = rem - (lit0.length + b0 + lit1.length + b1 + lit2.length) := by
      by_cases h2n : lit2 = []
      · subst h2n
        simp only [pieces, ↓reduceIte, FmtWriteStepRel, VerifiedLibraries.RustStd.fmtArgRelAt] at hRel
        rcases hRel with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩⟩⟩
        all_goals first | cases hc | (simp; omega)
      · simp only [pieces, h2n, ↓reduceIte, FmtWriteStepRel, VerifiedLibraries.RustStd.fmtArgRelAt] at hRel
        rcases hRel with ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨hc, _⟩ | ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩⟩⟩⟩
        all_goals first | cases hc | omega
    subst hs'
    exact pure_sepConj_intro_left hr0 Entails.rfl

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b
