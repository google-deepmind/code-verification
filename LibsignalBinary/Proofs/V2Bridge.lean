/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2

/-!
# Shared ProofLib V2 Live-Veneer Bridge & ABI Adapters (`Proofs.V2Bridge`)

Subsystem-agnostic ProofLib V2 helpers shared across `LibsignalBinary.Proofs.*`
(imports only `ProofLib.*` so comparator slices stay minimal):
- `cut_hyp`: IPM separation-logic cut helper.
- `v2CalleeEnv_liveVen` / `liftFn_sound_liveVen`: VDec V2 soundness wrapper requiring
  `veneerAt = none` only on `m.liveCallOffsets`, with symbolic `maxCalleeStack`,
  supporting GPR / `sret` arguments and `0`/`1`/`2` GPR returns.
- `abiC` / `abiSret`, `fnSpecAt_of_abi`, and `liftFn_abi_liveVen`: O(1) V1 `AbiSpec` ↔
  V2 `CallSpec` / `FnSpecAt` adapters without expanding `List.finRange 8`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.V2Bridge

open Arm64 (Reg)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent MachineRegs AbiFlavor AbiSpec AbiCallOk Entails Reaches
  regsOwn StackBelow affine_elim pers_eq_self pers_dup_box
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_left_comm
  sepConj_emp sepImp_mp_symm sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  AbiVal RegLoc CallSig CallSpec FnSpecAt
  readGpr8 atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt_conseq
)
open VDec.IR (IRFn IRCallSpec Val Ty allocasUninit AllocaBaseBoundsOk)
open VDec.Lift (
  FnMachCFG FnHints FrameLayout CalleeAbiEnvTailSpOn FnAbiBridgeSp GotSlotsOk
  allocaBaseOf allocaBaseOf_nonNull
  checkFnDecompiled checkFnDecompiledGotAt checkFnDecompiledGotAt_withMaxCalleeStack
  valsMatchEntryLocs valsMatchRetLocs valsMatchRetRegs isStandardRetRegs
  liftFnAtom_sound_tail_gotAt_sp_on
)
open VDec.V2 (
  CallCfg FnV2Ok ArgsMatchSig ArgsMatchLocs
  abiValOfVal abiValsOfVals regLocToEntryLoc allSigsStrong allSigsStrong_ok
  checkFnCallSpecShape v2CalleeEnv
  v2CalleeEnv_calleeAbiEnvTailSpOn v2CalleeEnv_calleeAddrOk wpBlock_sound
  checkFnDecompiledGotAt_of_checkFnDecompiled
)

/-! ## 1. Separation-Logic Cut & Live-Only Veneer VDec V2 Soundness Wrapper -/

/-- Cut helper for applying an entailment `A ⊢ B` inside an IPM goal. -/
theorem cut_hyp {A B G : SepProp} (h : A ⊢ B) : (A ∗ (B -∗ G)) ⊢ G :=
  Entails.trans (sepConj_mono_left _ h) (sepImp_mp_symm B G)

private def regLocReadVal (rb : MachineRegs) : RegLoc → Val
  | .x i  => .i64 (readGpr8 rb i)
  | .sret => .i64 rb.x8
  | .v _  => .i64 0#64

private theorem readReg64_eq_readGpr8 (rb : MachineRegs) (i : Fin 8) :
    rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem regLocReadVal_eq {rb : MachineRegs} :
    ∀ {locs : List RegLoc}, (∀ l ∈ locs, (∃ i, l = .x i) ∨ l = .sret) →
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) (locs.map (regLocReadVal rb)) ∧
      abiValsOfVals (locs.map (regLocReadVal rb)) = locs.map (RegLoc.read rb) ∧
      ArgsMatchLocs locs (locs.map (regLocReadVal rb))
  | [], _ => ⟨trivial, rfl, trivial⟩
  | l :: ls, h => by
    have ih := regLocReadVal_eq (rb := rb) (fun l' hl' => h l' (.tail _ hl'))
    rcases h l (.head _) with ⟨i, rfl⟩ | rfl
    · exact ⟨⟨readReg64_eq_readGpr8 rb i, ih.1⟩, congrArg (AbiVal.gpr (readGpr8 rb i) :: ·) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    · exact ⟨⟨rfl, ih.1⟩, congrArg (AbiVal.gpr rb.x8 :: ·) ih.2.1, ⟨trivial, ih.2.2⟩⟩

private theorem valsMatchEntryLocs_abiVals {rb : MachineRegs} :
    ∀ {locs : List RegLoc} {args : List Val}, (∀ l ∈ locs, (∃ i, l = .x i) ∨ l = .sret) →
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) args →
      abiValsOfVals args = locs.map (RegLoc.read rb)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => False.elim h
  | l :: _, [], hloc, h => by rcases hloc l (.head _) with ⟨_, rfl⟩ | rfl <;> cases h
  | l :: ls, v :: vs, hloc, h => by
    have ih := valsMatchEntryLocs_abiVals (rb := rb) (args := vs) (fun l' hl' => hloc l' (.tail _ hl'))
    rcases hloc l (.head _) with ⟨i, rfl⟩ | rfl
    · cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValsOfVals, abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, readReg64_eq_readGpr8]; exact congrArg _ (ih h.2)
    · cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValsOfVals, abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1]; exact congrArg _ (ih h.2)

private theorem valsMatchRetRegs_gpr {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    abiValsOfVals retVals = (RegLoc.gprs retRegs.length).map (RegLoc.read rb') ∧
    retVals.length = retRegs.length ∧ (∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x) := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 with
      | i64 w =>
        simp only [valsMatchRetRegs] at hvm
        have hg1 : RegLoc.gprs 1 = [.x 0] := by simp [RegLoc.gprs, List.finRange]
        have hlen1 : ([(Reg.gpr 0#5, Ty.i64)] : List (Reg × Ty)).length = 1 := rfl
        have h0 : w = rb'.x0 := hvm.1.symm
        rw [hlen1, hg1, h0]
        exact ⟨rfl, rfl, fun v hv => by simp at hv; exact ⟨_, hv⟩⟩
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 with
      | i64 w0 =>
        cases v1 with
        | i64 w1 =>
          simp only [valsMatchRetRegs] at hvm
          have hg2 : RegLoc.gprs 2 = [.x 0, .x 1] := by simp [RegLoc.gprs, List.finRange]
          have hlen2 : ([(Reg.gpr 0#5, Ty.i64), (Reg.gpr 1#5, Ty.i64)] : List (Reg × Ty)).length = 2 := rfl
          have h0 : w0 = rb'.x0 := hvm.1.symm
          have h1 : w1 = rb'.x1 := hvm.2.1.symm
          rw [hlen2, hg2, h0, h1]
          exact ⟨rfl, rfl, fun v hv => by simp at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩⟩
        | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
      cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

/-- Live-only veneer `CalleeAbiEnvTailSpOn` bridge for `v2CalleeEnv`. -/
theorem v2CalleeEnv_liveVen {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false) :
    ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx mcs
        (hints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (v2CalleeEnv onExit (CallCfg.ofFn pl m hints mcs flavor))
        (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs := by
  let pl' : LinkPlacement :=
    { pl with veneerAt := fun id off =>
        if id = atom.id ∧ off ∈ m.liveCallOffsets then pl.veneerAt id off else none }
  have hnoVen' : ∀ off, pl'.veneerAt atom.id off = none := fun off => by
    dsimp only [pl']
    split
    · rename_i h; exact hven off h.2
    · rfl
  have hbase := v2CalleeEnv_calleeAbiEnvTailSpOn (onExit := onExit)
    (atom := atom) (m := m) (hints := hints) (pl := pl') (ctx := ctx) (mcs := mcs) (flavor := flavor)
    (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hnoVen')) hweak
  intro sp0
  have hb := hbase sp0
  have hcta : ∀ off ∈ m.liveCallOffsets, ∀ target addend,
      pl'.callTargetAddend atom.id off target addend = pl.callTargetAddend atom.id off target addend := by
    intro off hoff target addend
    unfold LinkPlacement.callTargetAddend
    have hv : pl'.veneerAt atom.id off = pl.veneerAt atom.id off := by simp only [pl', hoff, and_self, ↓reduceIte]
    rw [hv]; rfl
  exact {
    call26_ok := fun off _ _ _ _ _ _ _ hoff h1 h2 h3 h4 h5 h6 h7 => by
      have h := hb.call26_ok off _ _ _ _ _ _ _ hoff h1 h2 h3 h4 h5 h6 h7; rwa [hcta off hoff] at h
    jump26_ok := fun off _ _ _ _ _ _ _ hoff h1 h2 h3 h4 h5 h6 h7 => by
      have h := hb.jump26_ok off _ _ _ _ _ _ _ hoff h1 h2 h3 h4 h5 h6 h7; rwa [hcta off hoff] at h
    symAddr_ok := hb.symAddr_ok, selfCall_ok := hb.selfCall_ok, selfTailCall_ok := hb.selfTailCall_ok
  }

private theorem argLocs_gprOrSret_of_all {locs : List RegLoc}
    (h : (locs.all fun | .x _ => true | .sret => true | .v _ => false) = true) :
    ∀ l ∈ locs, (∃ i, l = .x i) ∨ l = .sret := by
  intro l hl
  have h1 := List.all_eq_true.mp h l hl
  cases l with
  | x i => exact Or.inl ⟨i, rfl⟩
  | sret => exact Or.inr rfl
  | v _ => cases h1

/-- O(1) `AbiSpec → CallSpec` wrapper for GPR calls `(x0..x_{nArgs-1}) → (x0..x_{nRets-1})`. -/
@[expose, reducible] def abiC (nArgs nRets : Nat) (abi : AbiSpec) : CallSpec where
  sig  := .c nArgs nRets abi.stackNeed
  pre  := fun args => abi.pre
    { x0 := CallSpec.a64 args 0, x1 := CallSpec.a64 args 1, x2 := CallSpec.a64 args 2,
      x3 := CallSpec.a64 args 3, x4 := CallSpec.a64 args 4, x5 := CallSpec.a64 args 5 }
  post := fun args rets => abi.post
    { x0 := CallSpec.a64 args 0, x1 := CallSpec.a64 args 1, x2 := CallSpec.a64 args 2,
      x3 := CallSpec.a64 args 3, x4 := CallSpec.a64 args 4, x5 := CallSpec.a64 args 5 }
    { x0 := CallSpec.a64 rets 0, x1 := CallSpec.a64 rets 1 }

/-- O(1) `AbiSpec → CallSpec` wrapper for indirect-return (`sret`) calls `(x8, x0..x_{nArgs-1}) → ()`. -/
@[expose, reducible] def abiSret (nArgs : Nat) (abi : AbiSpec) : CallSpec where
  sig  := .sret nArgs abi.stackNeed
  pre  := fun args => abi.pre
    { x8 := CallSpec.a64 args 0, x0 := CallSpec.a64 args 1, x1 := CallSpec.a64 args 2,
      x2 := CallSpec.a64 args 3, x3 := CallSpec.a64 args 4 }
  post := fun args _ => abi.post
    { x8 := CallSpec.a64 args 0, x0 := CallSpec.a64 args 1, x1 := CallSpec.a64 args 2,
      x2 := CallSpec.a64 args 3, x3 := CallSpec.a64 args 4 } {}

/-- VDec V2 soundness wrapper requiring `veneerAt = none` only on `m.liveCallOffsets`, with
    symbolic `maxCalleeStack` (supports GPR / `sret` args and `0`/`1`/`2` GPR returns). -/
theorem liftFn_sound_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor) ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnoVRet : hints.retVRegs = [] := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first
        | decide
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [LibsignalBinary.Proofs.V2Bridge.abiC, LibsignalBinary.Proofs.V2Bridge.abiSret,
           AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.sret]; decide)
    (hargsBool : (spec.sig.argLocs.all fun | .x _ => true | .sret => true | .v _ => false) = true :=
      by dsimp only [LibsignalBinary.Proofs.V2Bridge.abiC, LibsignalBinary.Proofs.V2Bridge.abiSret,
           AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.sret]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  have hargs := argLocs_gprOrSret_of_all hargsBool
  unfold checkFnCallSpecShape at hchkShape
  simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
  rcases hchkShape with ⟨⟨⟨⟨hall64, hallocEq⟩, hstdRet⟩, hretLocs⟩, hentry⟩
  cases hentryBin : hints.blockIns[m.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
    let cfg := CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor
    let callees := v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → IRCallSpec := fun _ =>
      { pre  := fun args => ⌜ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (abiValsOfVals args) (abiValsOfVals rv) else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hdec' : checkFnDecompiledGotAt atom m hints' fn spec.sig.flavor = true :=
      checkFnDecompiledGotAt_withMaxCalleeStack maxCalleeStack
        (checkFnDecompiledGotAt_of_checkFnDecompiled hdec hentry0)
    have hgotOk : GotSlotsOk m pl ctx := fun t ht => by rw [hnoGot] at ht; cases ht
    have hcallees := v2CalleeEnv_liveVen (onExit := onExit) (atom := atom) (m := m) (hints := hints')
      (pl := pl) (ctx := ctx) (mcs := maxCalleeStack) (flavor := spec.sig.flavor)
      hven (allSigsStrong_ok hstrong)
    have hstdGpr : isStandardRetRegs hints.retRegs = true := by
      unfold VDec.Lift.isStandardRetLocs at hstdRet; rw [hnoVRet] at hstdRet; exact hstdRet
    have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := hstack, pre_ok := ?_, post_ok := ?_ }
      · intro rb0
        have hr := regLocReadVal_eq (rb := rb0) hargs
        let args := spec.sig.argLocs.map (regLocReadVal rb0)
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
        refine pure_sepConj_intro_left (by rw [← hentry]; exact hr.1) ?_
        simp only [bridgeAbi, irSpec, CallSig.readArgs]; rw [hr.2.1]; exact pure_sepConj_intro_left hr.2.2 Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        have ha := valsMatchEntryLocs_abiVals hargs (by rwa [hentry])
        have hret' : valsMatchRetRegs rb' hints.retRegs retVals := by
          dsimp only [hints'] at hret; unfold valsMatchRetLocs at hret; rw [hnoVRet] at hret; exact hret
        have ⟨hretAbi, hretLen, hretI64⟩ := valsMatchRetRegs_gpr hstdGpr hret'
        have hvalid : cfg.validRets retVals = true := by
          dsimp only [CallCfg.validRets, VDec.V2.validRetsG, VDec.V2.arm64V2Arch,
            VDec.V2.validRetValsBool, VDec.V2.validRetValsBoolG, cfg, CallCfg.ofFn]
          rw [hnoVRet]; simp only [List.length_nil, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          exact ⟨hretLen, fun v hv => by obtain ⟨x, rfl⟩ := hretI64 v hv; rfl⟩
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hvalid, ↓reduceIte]
        rw [ha, hretLocs, hnoVRet, List.length_nil, RegLoc.simds, List.take_zero, List.map_nil,
          List.append_nil, hretAbi]; exact Entails.rfl
    have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
        hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
        sp0.toNat % 16 = 0 →
        (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
          (allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ Arm64.USER_VA_LIMIT) →
        AllocaBaseBoundsOk fn.allocas (allocaBaseOf hints'.layout sp0) := by
      intro sp0 hvalid hcap _ hva i sz hi
      rw [hallocEq] at hi
      exact ⟨(allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith (AllocaBaseBoundsOk fn.allocas) fn callees (irSpec sp0) := by
      intro sp0 allocaBase args hab
      simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
      have hwp := hok allocaBase args hab hmatch
      cases hall : fn.allocas with
      | nil =>
        rw [hall] at hwp; dsimp only
        have hir := wpBlock_sound hwp; rw [hall, List.isEmpty_nil] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir <;>
          simp only [↓reduceIte, allocasUninit, sepConj_emp] <;> exact Entails.rfl
      | cons sz rest =>
        rw [hall] at hwp; dsimp only
        have hir := wpBlock_sound hwp; rw [hall, List.isEmpty_cons] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
        · simp only [↓reduceIte]; exact Entails.rfl
    have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsOk fn.allocas)
      atom m hints' fn (fun _ => callees) irSpec bridgeAbi entryBin
      hcode hgotOk hdec' hall64 hentryBin hcallees hbridge hinv hirOk
      (fun _ => v2CalleeEnv_calleeAddrOk)
    have hcore : ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
      refine fnSpecAt_of_abiCallOk ?_; rw [AbiCallOk.def_iff] at habi ⊢; intro rb cap hsp hcap
      refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
      have hdup : ctx ⊢ (ctx ∗ ctx) := Entails.trans (Entails.of_eq (pers_eq_self ctx).symm)
        (Entails.trans (Entails.of_eq (pers_dup_box _))
          (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))
      refine Entails.trans (sepConj_mono_left _ hdup) ?_
      simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
      rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]; exact Entails.rfl
    rwa [hentry0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hcore

/-! ## 2. O(1) `AbiSpec` ↔ `CallSpec` / `FnSpecAt` Adapters -/

/-- O(1) V1 `AbiCallOk` → V2 `FnSpecAt` bridge (avoids `List.finRange 8` expansion). -/
theorem fnSpecAt_of_abi {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : CallSpec}
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ abi.pre rb)
    (hpost : ∀ rb rb', abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hok : AbiCallOk onExit entry ctx abi spec.sig.flavor)
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed := by exact Nat.le_refl _) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_conseq hstack hpre (fun rb rb' _ => hpost rb rb') hok

/-- Direct V2 `liftFn_sound_liveVen` → V1 `AbiCallOk` export via `abiC` / `abiSret`. -/
theorem liftFn_abi_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (abi : AbiSpec) (spec : CallSpec) (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hpre : ∀ rb, abi.pre rb ⊢ spec.pre (spec.sig.readArgs rb))
    (hpost : ∀ rb rb', spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ⊢ abi.post rb rb')
    (hok : FnV2Ok onExit (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor) ctx fn spec)
    (hstkAbi : spec.sig.stackNeed ≤ abi.stackNeed := by exact Nat.le_refl _)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnoVRet : hints.retVRegs = [] := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first
        | decide
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [LibsignalBinary.Proofs.V2Bridge.abiC, LibsignalBinary.Proofs.V2Bridge.abiSret,
           AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.sret]; decide)
    (hargsBool : (spec.sig.argLocs.all fun | .x _ => true | .sret => true | .v _ => false) = true :=
      by dsimp only [LibsignalBinary.Proofs.V2Bridge.abiC, LibsignalBinary.Proofs.V2Bridge.abiSret,
           AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.sret]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abi spec.sig.flavor :=
  abiCallOk_of_fnSpecAt_conseq hstkAbi hpre (fun rb rb' _ => hpost rb rb')
    (liftFn_sound_liveVen atom m hints fn spec maxCalleeStack hcode hven hdec hok
      hstack hnoGot hentry0 hnoVRet hnonnull hchkShape hargsBool hstrong)

end LibsignalBinary.Proofs.V2Bridge
