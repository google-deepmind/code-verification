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
public import VerifiedLibraries.MuslRust
import ProofLib.IPM

/-!
# Shared ProofLib V2 Infrastructure for `Crypto/MlKem` (`MlKemV2Defs`)

Private internal helpers shared across ProofLib V2 migrations in `LibsignalBinary/Proofs/Crypto/MlKem/`:
- Live-veneer VDec V2 soundness bridges (`liftFn_sound_liveVen`, `liftFn_abiCallOk_liveVen`) that
  only require `pl.veneerAt atom.id off = none` on offsets in `m.liveCallOffsets` (excluding cold
  panic/bounds-check blocks) for GPR-ABI functions (`retVRegs = []`, `symSimdSigs = []`).
- O(1) V1 `AbiCallOk` → V2 `FnSpecAt` adapters and direct `memcpy` / `memset` V2 `CallSpec`s.
- Shared `ptsTo` / `ptsToUninit` slice, carving, reclamation, and stack-zeroing lemmas.

Always imported via private `import` (never `public import`) to preserve Pillar 4 encapsulation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiFlavor AbiSpec AbiCallOk MachineRegs Entails Reaches
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_left_comm sepConj_emp
  sepExists_intro pure_sepConj_intro_left affine_elim bupd_mono
  pers_eq_self pers_dup_box StackBelow regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded relocSiteAt_some)
open AtomSep.ABI.V2 (AbiVal RegLoc CallSig CallSpec FnSpecAt GotSlotsLoaded readGpr8 readSimd8
  fnSpecAt_of_abiCallOk fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt abiCallOk_self_fnSpecAt)
open VerifiedLibraries.MuslRust (memcpySpec memcpyUninitSpec memsetUninitSpec)
open VDec.IR (AllocaBaseBoundsOk AllocaId IRCallSpec IRFn Ty Val allocasUninit)
open VDec.Lift (CalleeAbiEnvTailSpOn CalleeAddrOk FnAbiBridgeSp FnHints
  FnMachCFG FrameLayout GotSlotsOk allocaBaseOf allocaBaseOf_nonNull checkFnDecompiled
  checkFnDecompiledGotAt checkFnDecompiledGotAt_withMaxCalleeStack checkFnDecompiled_withMaxCalleeStack
  effectiveCallTarget isStandardRetRegs liftFnAtom_sound_tail_gotAt_sp_on readCallRetVals
  resolveTarget_eq_targetBase_effectiveCallTarget symSimdSigOf
  valsMatchCallArgs valsMatchCallArgsBy valsMatchEntryLocs valsMatchRetRegs)
open VDec.V2 (ArgsMatchLocs ArgsMatchSig CallCfg FnV2Ok abiValOfVal abiValsOfVals allSigsStrong
  allSigsStrong_ok checkFnCallSpec checkFnCallSpecShape checkFnDecompiledGotAt_of_checkFnDecompiled
  regLocToEntryLoc symAddrOfSigs symSigOfSigs v2CalleeEnv v2CalleeEnv_calleeAddrOk
  v2IrSpec validRetValsBoolG_iff wpBlock wpBlock_sound wpOps wpOps_pure wpOps_load wpOps_loadD
  wpOps_loadQ wpOps_loadPairQ wpOps_storeQ_uninit wpOps_storePairQ_uninit wpOps_storePairQ_full)

/-! ## 1. Live-Veneer VDec V2 Soundness Bridge (GPR-ABI) -/

private theorem fitsCall_unpack {sig : CallSig} {isSret : Bool}
    {argCount retCount maxStack : Nat} {flavor : AbiFlavor}
    (h : sig.fitsCall isSret argCount retCount maxStack flavor 0 0 = true) :
    argCount ≤ 8 ∧ retCount ≤ 2 ∧
    sig.argLocs = (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ∧
    sig.retLocs = RegLoc.gprs retCount ∧
    sig.stackNeed ≤ maxStack ∧ sig.flavor = flavor := by
  unfold CallSig.fitsCall at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩
  have hsim0 : RegLoc.simds 0 = [] := rfl
  rw [hsim0, List.append_nil] at h5 h6
  have hflav : sig.flavor = flavor := by
    cases hfa : sig.flavor <;> cases hfb : flavor <;> simp [hfa, hfb] at h8 ⊢ <;> cases h8
  exact ⟨h1, h3, h5, h6, h7, hflav⟩

private theorem readGpr8_eq (rb : MachineRegs) (i : Fin 8) :
    rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem readSimd8_eq (rb : MachineRegs) (i : Fin 8) :
    rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem valsMatchCallArgs_eq_read {rb : MachineRegs} {n : Nat} {vs : List Val}
    (hle : n ≤ 8) (h : valsMatchCallArgs rb 0 n vs) :
    abiValsOfVals vs = (RegLoc.gprs n).map (RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List Val), i + m ≤ 8 → valsMatchCallArgs rb i m ws →
      abiValsOfVals ws = (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb (.x j)) := by
    intro i m
    induction m generalizing i with
    | zero => intro ws _ hw; cases ws <;> simp [valsMatchCallArgs] at hw ⊢
    | succ m ih =>
      intro ws him hw
      rcases ws with _ | ⟨w0, ws'⟩
      · cases hw
      · cases w0 with
        | i32 _ | v128 _ | flags _ => cases hw
        | i64 v0 =>
          rcases hw with ⟨hv0, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, VDec.V2.abiValsOfVals_cons, abiValOfVal,
              ← hv0, readGpr8_eq rb ⟨i, hi8⟩]
          exact congrArg (AbiVal.gpr (readGpr8 rb ⟨i, hi8⟩) :: ·) (ih (i + 1) ws' (by omega) hrest)
  simpa [RegLoc.gprs, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsBy_eq_read {isSret : Bool} {rb : MachineRegs}
    {argCount : Nat} {vs : List Val} (hle : argCount ≤ 8)
    (h : valsMatchCallArgsBy isSret rb argCount vs) :
    abiValsOfVals vs =
      (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount).map (RegLoc.read rb) := by
  cases isSret with
  | false =>
    simp only [valsMatchCallArgsBy, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact valsMatchCallArgs_eq_read hle h
  | true =>
    simp only [valsMatchCallArgsBy, ↓reduceIte, VDec.Lift.valsMatchCallArgsSret] at h ⊢
    rcases h with ⟨rest, rfl, hrest⟩
    exact congrArg (AbiVal.gpr rb.x8 :: ·) (valsMatchCallArgs_eq_read hle hrest)

private theorem readCallRetVals_eq_read {rb' : MachineRegs} {retCount : Nat} (hle : retCount ≤ 2) :
    abiValsOfVals (readCallRetVals rb' retCount) = (RegLoc.gprs retCount).map (RegLoc.read rb') := by
  match retCount, hle with
  | 0, _ | 1, _ | 2, _ => rfl

private def regLocReadVal (rb : MachineRegs) : RegLoc → Val
  | .x i  => .i64 (readGpr8 rb i)
  | .sret => .i64 rb.x8
  | .v i  => .v128 (readSimd8 rb i)

private theorem regLocReadVal_eq {rb : MachineRegs} :
    ∀ {locs : List RegLoc},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) (locs.map (regLocReadVal rb)) ∧
      abiValsOfVals (locs.map (regLocReadVal rb)) = locs.map (RegLoc.read rb) ∧
      ArgsMatchLocs locs (locs.map (regLocReadVal rb))
  | [] => ⟨trivial, rfl, trivial⟩
  | l :: ls => by
    have ih := regLocReadVal_eq (rb := rb) (locs := ls)
    cases l with
    | x i => exact ⟨⟨readGpr8_eq rb i, ih.1⟩, congrArg _ ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | sret => exact ⟨⟨rfl, ih.1⟩, congrArg _ ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | v i => exact ⟨⟨readSimd8_eq rb i, ih.1⟩, congrArg _ ih.2.1, ⟨trivial, ih.2.2⟩⟩

private theorem valsMatchEntryLocs_abiVals {rb : MachineRegs} :
    ∀ {locs : List RegLoc} {args : List Val},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) args →
      abiValsOfVals args = locs.map (RegLoc.read rb)
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => False.elim h
  | l :: _, [] => fun h => by cases l <;> cases h
  | l :: _, v :: _ => fun h => by
    cases l with
    | x i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, readGpr8_eq rb i]; exact congrArg _ (valsMatchEntryLocs_abiVals h.2)
    | sret =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1]; exact congrArg _ (valsMatchEntryLocs_abiVals h.2)
    | v i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, readSimd8_eq rb i]; exact congrArg _ (valsMatchEntryLocs_abiVals h.2)

private theorem valsMatchRetRegs_info {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    abiValsOfVals retVals = (RegLoc.gprs retRegs.length).map (RegLoc.read rb') ∧
    retVals.length = retRegs.length ∧ ∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _ <;> simp [valsMatchRetRegs, RegLoc.gprs] at hvm ⊢
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 with
      | i64 w =>
        simp only [valsMatchRetRegs] at hvm
        have hg1 : RegLoc.gprs 1 = [.x 0] := by simp [RegLoc.gprs, List.finRange]
        refine ⟨?_, rfl, by simp⟩
        rw [show ([(Reg.gpr 0#5, Ty.i64)] : List (Reg × Ty)).length = 1 from rfl, hg1, ← hvm.1]
        rfl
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
          refine ⟨?_, rfl, by simp⟩
          rw [show ([(Reg.gpr 0#5, Ty.i64), (Reg.gpr 1#5, Ty.i64)] : List (Reg × Ty)).length = 2 from rfl,
              hg2, ← hvm.1, ← hvm.2.1]
          rfl
        | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem v2CalleeBranch_ok {onExit : ProcessOutcome → Prop}
    {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hnoSimd : m.symSimdSigs = [])
    {symId argCount retCount maxStack : Nat} {irSpec : IRCallSpec} {callAddr : BitVec 64}
    {sigTarget : AtomSep.ObjLink.TargetRef}
    (hhas : ∃ (spec : CallSpec) (ac rc : Nat),
      (match (CallCfg.ofFn pl m hints mcs flavor).symSig? symId with
       | some p => p = (ac, rc)
       | none => True) ∧
      spec.sig.fitsCall (m.sretSyms.contains symId) ac rc maxStack flavor
        (symSimdSigOf m.symSimdSigs symId).1 (symSimdSigOf m.symSimdSigs symId).2 = true ∧
      irSpec = v2IrSpec onExit ((CallCfg.ofFn pl m hints mcs flavor).symAddr symId) spec
        (symSimdSigOf m.symSimdSigs symId).1 (symSimdSigOf m.symSimdSigs symId).2)
    (hsig : m.symSigs[symId]? = some (sigTarget, argCount, retCount))
    (haddr : callAddr = (CallCfg.ofFn pl m hints mcs flavor).symAddr symId) :
    ∃ (abi : AbiSpec), abi.FrameX30 ∧ abi.stackNeed ≤ maxStack ∧
      AbiCallOk onExit callAddr ctx abi flavor ∧
      (∀ (rb : MachineRegs) (argVals : List Val),
        valsMatchCallArgsBy (m.sretSyms.contains symId) rb argCount argVals →
        irSpec.pre argVals ⊢ abi.pre rb) ∧
      (∀ (rb rb' : MachineRegs) (argVals : List Val),
        valsMatchCallArgsBy (m.sretSyms.contains symId) rb argCount argVals →
        abi.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
  let cfg := CallCfg.ofFn pl m hints mcs flavor
  rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
  have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
    simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
  rw [hcfgSome] at hcfgSig
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
  have hsimd0 : symSimdSigOf m.symSimdSigs symId = (0, 0) := by
    rw [hnoSimd]; simp [symSimdSigOf]
  simp only [hsimd0] at hfits hirEq
  obtain ⟨hleA, hleR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
  refine ⟨{
    stackNeed := spec.sig.stackNeed
    pre  := fun rb => FnSpecAt onExit (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
    post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
    ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩,
    hstack,
    ?_, ?_, ?_⟩
  · have hok := abiCallOk_self_fnSpecAt onExit (cfg.symAddr symId) ctx spec
    rw [haddr]; rw [hflav] at hok; exact hok
  · intro rb argVals hvm
    rw [hirEq, v2IrSpec]; dsimp only
    rw [valsMatchCallArgsBy_eq_read hleA hvm]
    simp [CallSig.readArgs, hargLocs]
    exact Entails.rfl
  · intro rb rb' argVals hvm
    rw [hirEq, v2IrSpec]; dsimp only
    rw [valsMatchCallArgsBy_eq_read hleA hvm, readCallRetVals_eq_read hleR]
    simp [CallSig.readArgs, CallSig.readRets, hargLocs, hretLocs]
    exact Entails.rfl

/-- Live-veneer `CalleeAbiEnvTailSpOn` for `v2CalleeEnv` (GPR-ABI callees): only requires
    `pl.veneerAt atom.id off = none` for offsets in `m.liveCallOffsets`. -/
theorem v2CalleeEnv_calleeAbiEnvTailSpOn_liveVen {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hnoSimd : m.symSimdSigs = [])
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false) :
    ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx mcs
        (hints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (v2CalleeEnv onExit (CallCfg.ofFn pl m hints mcs flavor))
        (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs := by
  intro sp0
  have hsimd0 : ∀ sid, symSimdSigOf m.symSimdSigs sid = (0, 0) := fun sid => by
    rw [hnoSimd]; simp [symSimdSigOf]
  refine {
    call26_ok := ?_, jump26_ok := ?_, symAddr_ok := ?_, selfCall_ok := ?_, selfTailCall_ok := ?_
  }
  · intro off symId sigTarget target addend argCount retCount irSpec hlive hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    have hrel_pair := relocSiteAt_some hreloc
    have hnov : pl.veneerAt atom.id off = none :=
      hrel_pair.2 ▸ hnoVen r hrel_pair.1 (Or.inl hrkind) (hrel_pair.2 ▸ hlive)
    have hcallEq : pl.callTargetAddend atom.id off target addend = (CallCfg.ofFn pl m hints mcs flavor).symAddr symId := by
      rw [LinkPlacement.callTargetAddend_noVeneer _ _ _ _ _ hnov, ← hrtgt, ← hradd]
      simp only [CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hweak _ (List.mem_of_getElem? hsig)
    · obtain ⟨abi, hfx30, hst, hok, hpre, hpost⟩ := v2CalleeBranch_ok (ctx := ctx) hnoSimd hhas hsig hcallEq
      refine ⟨abi, hfx30, hst, hok, ?_, ?_⟩
      · intro rb avs _ hvm; rw [hsimd0 symId] at hvm; exact hpre rb avs hvm
      · intro rb rb' avs _ hvm _; rw [hsimd0 symId] at hvm ⊢; exact hpost rb rb' avs hvm
  · intro off symId sigTarget target addend argCount retCount irSpec hlive hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    have hrel_pair := relocSiteAt_some hreloc
    have hnov : pl.veneerAt atom.id off = none :=
      hrel_pair.2 ▸ hnoVen r hrel_pair.1 (Or.inr hrkind) (hrel_pair.2 ▸ hlive)
    have hcallEq : pl.callTargetAddend atom.id off target addend = (CallCfg.ofFn pl m hints mcs flavor).symAddr symId := by
      rw [LinkPlacement.callTargetAddend_noVeneer _ _ _ _ _ hnov, ← hrtgt, ← hradd]
      simp only [CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hweak _ (List.mem_of_getElem? hsig)
    · obtain ⟨abi, hfx30, hst, hok, hpre, hpost⟩ := v2CalleeBranch_ok (ctx := ctx) hnoSimd hhas hsig hcallEq
      refine ⟨abi, hfx30, by simpa [CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hst, hok, ?_, ?_⟩
      · intro rb avs _ hvm; rw [hsimd0 symId] at hvm; exact hpre rb avs hvm
      · intro rb rb' avs _ hvm _; rw [hsimd0 symId] at hvm ⊢; exact hpost rb rb' avs hvm
  · intro symId target _ _ hsig
    simp [v2CalleeEnv, CallCfg.ofFn, symAddrOfSigs, hsig]
  · intro _ symId argCount retCount irSpec hhas hsig _ _ _ _ _ _
    have haddr : pl.atomAddr atom.id = (CallCfg.ofFn pl m hints mcs flavor).symAddr symId := by
      simp [CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    obtain ⟨abi, hfx30, hst, hok, hpre, hpost⟩ := v2CalleeBranch_ok (ctx := ctx) hnoSimd hhas hsig haddr
    refine ⟨abi, hfx30, hst, hok, ?_, ?_⟩
    · intro rb avs _ hvm; rw [hsimd0 symId] at hvm; exact hpre rb avs hvm
    · intro rb rb' avs _ hvm _; rw [hsimd0 symId] at hvm ⊢; exact hpost rb rb' avs hvm
  · intro _ symId argCount retCount irSpec hhas hsig _ _ _
    have haddr : pl.atomAddr atom.id = (CallCfg.ofFn pl m hints mcs flavor).symAddr symId := by
      simp [CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    obtain ⟨abi, hfx30, hst, hok, hpre, hpost⟩ := v2CalleeBranch_ok (ctx := ctx) hnoSimd hhas hsig haddr
    refine ⟨abi, hfx30, by simpa [CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hst, hok, ?_, ?_⟩
    · intro rb avs _ hvm; rw [hsimd0 symId] at hvm; exact hpre rb avs hvm
    · intro rb rb' avs _ hvm _; rw [hsimd0 symId] at hvm ⊢; exact hpost rb rb' avs hvm

/-- Upper-bound-only alloca invariant (for functions with `maxCalleeStack = 0` and an alloca at `sp + 0`). -/
@[expose] def AllocaUpperBoundsOk (allocas : List Nat) (ab : AllocaId → BitVec 64) : Prop :=
  ∀ i sz, allocas[i]? = some sz → (ab i).toNat + sz ≤ USER_VA_LIMIT

/-- VDec V2 function obligation requiring only upper bounds on alloca bases (no `ab i ≠ 0`). -/
@[expose] def FnV2OkUpper (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (ab : AllocaId → BitVec 64) (args : List Val),
    AllocaUpperBoundsOk fn.allocas ab →
    ArgsMatchSig spec.sig args →
    (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit ab fn.allocas 0) ⊢
      wpBlock onExit cfg fn ab
        (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit ab fn.allocas 0)
        fn.entry args
        (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

/-- Generic core VDec V2 soundness theorem parameterized by the alloca invariant `allocaInv`. -/
theorem liftFn_sound_core_liveVen_with {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocaInv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hframeLe : hints.layout.frameSize ≤ spec.sig.stackNeed)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hnoSimd : hints.retVRegs = [] ∧ m.symSimdSigs = [])
    (hinv : ∀ (sp0 : BitVec 64),
      ({ hints.layout with maxCalleeStack := spec.sig.stackNeed - hints.layout.frameSize } : FrameLayout).checkValid = true →
      hints.layout.frameSize + (spec.sig.stackNeed - hints.layout.frameSize) ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf { hints.layout with maxCalleeStack := spec.sig.stackNeed - hints.layout.frameSize } sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      allocaInv (allocaBaseOf { hints.layout with maxCalleeStack := spec.sig.stackNeed - hints.layout.frameSize } sp0))
    (hok : ∀ (ab : AllocaId → BitVec 64) (args : List Val),
      allocaInv ab → ArgsMatchSig spec.sig args →
      (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit ab fn.allocas 0) ⊢
        wpBlock onExit (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor) fn ab
          (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
            allocasUninit ab fn.allocas 0)
          fn.entry args
          (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
  unfold checkFnCallSpecShape at hchkShape
  simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
  rcases hchkShape with ⟨⟨⟨⟨hall64, _hallocEq⟩, hstdRet⟩, hretLocs⟩, hentry⟩
  cases hentryBin : hints.blockIns[m.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    let mcs := spec.sig.stackNeed - hints.layout.frameSize
    let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    let cfg := CallCfg.ofFn pl m hints mcs spec.sig.flavor
    let callees := v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → IRCallSpec := fun _ =>
      { pre  := fun args => ⌜ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (abiValsOfVals args) (abiValsOfVals rv)
          else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := by simp [bridgeAbi, hints', mcs]; omega, pre_ok := ?_, post_ok := ?_ }
      · intro rb0
        have hr := regLocReadVal_eq (rb := rb0) (locs := spec.sig.argLocs)
        refine Entails.trans ?_ (sepExists_intro _ (spec.sig.argLocs.map (regLocReadVal rb0)))
        refine pure_sepConj_intro_left (hentry ▸ hr.1) ?_
        simp only [bridgeAbi, irSpec, CallSig.readArgs]; rw [hr.2.1]
        exact pure_sepConj_intro_left hr.2.2 Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        have ha := valsMatchEntryLocs_abiVals (rb := rb0) (locs := spec.sig.argLocs) (by rwa [hentry])
        have hret0 : valsMatchRetRegs rb' hints.retRegs retVals := by
          simpa [hints', hnoSimd.1] using hret
        have hstd0 : isStandardRetRegs hints.retRegs = true := by
          simpa [VDec.Lift.isStandardRetLocs, hnoSimd.1] using hstdRet
        have hr := valsMatchRetRegs_info hstd0 hret0
        have hsim0 : RegLoc.simds 0 = [] := rfl
        have hrl : spec.sig.retLocs = RegLoc.gprs hints.retRegs.length := by
          simpa [hnoSimd.1, hsim0] using hretLocs
        have hv : cfg.validRets retVals = true :=
          validRetValsBoolG_iff.mpr (by simpa [cfg, CallCfg.ofFn, hnoSimd.1, VDec.IR.retValsValid] using hr.2)
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hv, ↓reduceIte]
        rw [ha, hr.1, hrl]; exact Entails.rfl
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith allocaInv fn callees (irSpec sp0) := by
      intro _ allocaBase args hab
      simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
      have hwp := hok allocaBase args hab hmatch
      change (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0) ⊢
        wpBlock onExit cfg fn allocaBase
          (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
            allocasUninit allocaBase fn.allocas 0)
          fn.entry args
          (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv)) at hwp
      cases hall : fn.allocas with
      | nil =>
        rw [hall] at hwp; have hir := wpBlock_sound hwp; rw [hall, List.isEmpty_nil] at hir
        refine VDec.IR.IRReaches.mono_posts (fun _ => ?_) (fun _ => ?_) hir <;>
          simp only [↓reduceIte, allocasUninit, sepConj_emp] <;> exact Entails.rfl
      | cons sz rest =>
        rw [hall] at hwp; have hir := wpBlock_sound hwp; rw [hall, List.isEmpty_cons] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
        · simp only [↓reduceIte]; exact Entails.rfl
    have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ => allocaInv)
      atom m hints' fn (fun _ => callees) irSpec bridgeAbi entryBin
      hctx (fun _ ht => Entails.trans hgot (GotSlotsLoaded.get ht))
      (checkFnDecompiledGotAt_withMaxCalleeStack mcs hdec) hall64 hentryBin
      (v2CalleeEnv_calleeAbiEnvTailSpOn_liveVen hnoSimd.2 hnoVen hweak)
      hbridge hinv hirOk (fun _ => v2CalleeEnv_calleeAddrOk)
    refine fnSpecAt_of_abiCallOk ?_
    rw [AbiCallOk.def_iff] at habi ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    have hdup : ctx ⊢ (ctx ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_eq_self ctx).symm)
        (Entails.trans (Entails.of_eq (pers_dup_box _))
          (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
    exact Entails.rfl

/-- Core VDec V2 soundness theorem requiring veneer absence only on `m.liveCallOffsets`. -/
theorem liftFn_sound_core_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hnoSimd : hints.retVRegs = [] ∧ m.symSimdSigs = [])
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
  unfold checkFnCallSpec at hchkSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkSpec
  rcases hchkSpec with ⟨⟨hnonnull, hframeLe⟩, hchkShape⟩
  have hallocEq : fn.allocas = hints.layout.allocaSizes := by
    unfold checkFnCallSpecShape at hchkShape
    simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
    exact hchkShape.1.1.1.2
  exact liftFn_sound_core_liveVen_with (AllocaBaseBoundsOk fn.allocas) atom m hints fn spec
    hctx hnoVen hgot hdec hframeLe hchkShape hweak hnoSimd
    (fun sp0 hvalid hcap _ hva i sz hi => by
      rw [hallocEq] at hi
      exact ⟨(allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩)
    hok

/-- Decompiled VDec V2 soundness wrapper without `allAllocasNonNull` (for `maxCalleeStack = 0` with `sp+0` alloca). -/
theorem liftFn_sound_liveVen_noNonNull {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUpper onExit (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor) ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack := by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide)
    (hnoSimd : hints.retVRegs = [] ∧ m.symSimdSigs = [] := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
  have hsub : spec.sig.stackNeed - hints'.layout.frameSize = maxCalleeStack := by simp only [hints']; omega
  have hallocEq : fn.allocas = hints'.layout.allocaSizes := by
    unfold checkFnCallSpecShape at hchkShape
    simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
    exact hchkShape.1.1.1.2
  have hcore := liftFn_sound_core_liveVen_with (AllocaUpperBoundsOk fn.allocas)
    atom m hints' fn spec hcode hnoVen
    (by rw [hnoGot]; unfold GotSlotsLoaded; exact affine_elim ctx)
    (checkFnDecompiledGotAt_of_checkFnDecompiled (checkFnDecompiled_withMaxCalleeStack maxCalleeStack hdec) hentry0)
    (by simp only [hints']; omega) hchkShape (allSigsStrong_ok hstrong) hnoSimd
    (fun sp0 _ _ _ hva i sz hi => by rw [hallocEq] at hi; exact hva i sz hi)
    (by rw [hsub]; exact hok)
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Decompiled VDec V2 soundness wrapper requiring veneer absence only on `m.liveCallOffsets`,
    with separate `hchkShape` (typed via `CallSig.c`/`CallSig.sret`). -/
theorem liftFn_sound_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor) ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack := by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first | decide
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide)
    (hnoSimd : hints.retVRegs = [] ∧ m.symSimdSigs = [] := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
  have hsub : spec.sig.stackNeed - hints'.layout.frameSize = maxCalleeStack := by simp only [hints']; omega
  have hchkSpec : checkFnCallSpec m hints' fn spec.sig = true := by
    unfold checkFnCallSpec; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by rw [hsub]; exact hnonnull, by simp only [hints']; omega⟩, hchkShape⟩
  have hcore := liftFn_sound_core_liveVen atom m hints' fn spec hcode hnoVen
    (by rw [hnoGot]; unfold GotSlotsLoaded; exact affine_elim ctx)
    (checkFnDecompiledGotAt_of_checkFnDecompiled (checkFnDecompiled_withMaxCalleeStack maxCalleeStack hdec) hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hnoSimd (by rw [hsub]; exact hok)
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Export a live-veneer VDec V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_liveVen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor) ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack := by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first | decide
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
               | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide)
    (hnoSimd : hints.retVRegs = [] ∧ m.symSimdSigs = [] := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_liveVen atom m hints fn spec maxCalleeStack hcode hnoVen hdec hok
      hstack hnoGot hentry0 hnonnull hchkShape hstrong hnoSimd)

/-- Discharge live-veneer obligation when all call/jump relocations are in dead blocks. -/
theorem noLiveVen_of_empty {atom : CodeAtom} {m : FnMachCFG} {pl : LinkPlacement}
    (h : m.liveCallOffsets = [] := by decide) :
    ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none := by
  intro _ _ _ hmem; rw [h] at hmem; cases hmem

/-- Discharge live-veneer obligation from an explicit list of live call offsets. -/
theorem noLiveVen_of_offsets {atom : CodeAtom} {m : FnMachCFG} {pl : LinkPlacement}
    (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hsub : m.liveCallOffsets.all (fun off => offs.contains off) = true := by decide) :
    ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ m.liveCallOffsets → pl.veneerAt atom.id r.offset = none := by
  intro r _ _ hlive
  exact hven r.offset (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r.offset hlive))

/-! ## 2. O(1) V1 `AbiCallOk` → V2 `FnSpecAt` Adapters & Direct `memcpy`/`memset` Specs -/

/-- Wrap a 1-arg, 1-ret V1 `AbiSpec` as a V2 `CallSpec` without `List.finRange` unfolding. -/
@[expose] def abiToCallSpec1 (abi : AbiSpec) (stackNeed : Nat := abi.stackNeed) : CallSpec :=
  .fn1 (stackNeed := stackNeed)
    (pre := fun x0 => abi.pre { x0 := x0 })
    (post := fun x0 r0 => abi.post { x0 := x0 } { x0 := r0 })

theorem fnSpecAt_of_abiCallOk_1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx abi .sysv)
    (hsn : abi.stackNeed ≤ stackNeed := by omega)
    (hpre : ∀ rb, abi.pre { x0 := rb.x0 } ⊢ abi.pre rb := by intro _; exact Entails.rfl)
    (hpost : ∀ rb rb', abi.post rb rb' ⊢ abi.post { x0 := rb.x0 } { x0 := rb'.x0 } :=
      by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit entry (abiToCallSpec1 abi stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq hsn hpre (fun rb rb' _ => hpost rb rb') hok

/-- Wrap a 3-arg, 1-ret V1 `AbiSpec` as a V2 `CallSpec` without `List.finRange` unfolding. -/
@[expose] def abiToCallSpec3 (abi : AbiSpec) (stackNeed : Nat := abi.stackNeed) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 => abi.pre { x0 := x0, x1 := x1, x2 := x2 })
    (post := fun x0 x1 x2 r0 => abi.post { x0 := x0, x1 := x1, x2 := x2 } { x0 := r0 })

theorem fnSpecAt_of_abiCallOk_3 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx abi .sysv)
    (hsn : abi.stackNeed ≤ stackNeed := by omega)
    (hpre : ∀ rb, abi.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } ⊢ abi.pre rb :=
      by intro _; exact Entails.rfl)
    (hpost : ∀ rb rb', abi.post rb rb' ⊢
      abi.post { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } { x0 := rb'.x0 } :=
      by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit entry (abiToCallSpec3 abi stackNeed) :=
  fnSpecAt_of_abiCallOk_conseq hsn hpre (fun rb rb' _ => hpost rb rb') hok

/-- Direct V2 `CallSpec` for `memcpy` (avoids `abiToCallSpec3` + `len.toNat` unfolding at call sites). -/
@[expose] def memcpyCallSpec (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun dst src len =>
      ⌜srcBs.length = n ∧ len = BitVec.ofNat 64 n ∧
        dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n ∗ ptsTo src dq srcBs)
    (post := fun dst src _ ret =>
      ⌜ret = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs)

private theorem gprs3_eq : RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by simp [RegLoc.gprs, List.finRange]
private theorem gprs1_eq : RegLoc.gprs 1 = [.x 0] := by simp [RegLoc.gprs, List.finRange]

theorem fnSpecAt_memcpy {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {srcBs : List (BitVec 8)} {n stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs) .sysv)
    (hn : n < 2 ^ 64 := by omega)
    (hsn : (VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs).stackNeed ≤ stackNeed :=
      by dsimp [VerifiedLibraries.MuslRust.memcpyUninitSpec]; decide) :
    ctx ⊢ FnSpecAt onExit entry (memcpyCallSpec dq srcBs n stackNeed) := by
  refine fnSpecAt_of_abiCallOk_conseq (spec := memcpyCallSpec dq srcBs n stackNeed) hsn ?_ ?_ hok
  · intro rb
    dsimp only [memcpyCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.c]
    rw [gprs3_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [%hp hdstU hsrcP]
    obtain ⟨hlen, hx2, hdst, hsrc⟩ := hp
    dsimp only [memcpyUninitSpec]
    have hx2n : rb.x2.toNat = n := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    iSplitL []
    · iPureIntro; exact ⟨by rw [hlen, hx2n], by rw [hx2n]; exact hdst, by rw [hx2n]; exact hsrc⟩
    · rw [hx2n]; iFrame
  · intro rb rb' _
    dsimp only [memcpyUninitSpec, memcpyCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.readRets, CallSig.c]
    rw [gprs3_eq, gprs1_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [h1 h2 %hr]
    iSplitL []; · iPureIntro; exact hr
    iFrame

/-- Direct V2 `CallSpec` for `memcpy` overwriting initialized `dstBs` of length `n`. -/
@[expose] def memcpyFullCallSpec (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun dst src len =>
      ⌜dstBs.length = n ∧ srcBs.length = n ∧ len = BitVec.ofNat 64 n ∧
        dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs)
    (post := fun dst src _ ret =>
      ⌜ret = dst⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs)

theorem fnSpecAt_memcpy_full {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {dstBs srcBs : List (BitVec 8)}
    {n stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (memcpySpec dq dstBs srcBs) .sysv)
    (hn : n < 2 ^ 64 := by omega)
    (hsn : (VerifiedLibraries.MuslRust.memcpySpec dq dstBs srcBs).stackNeed ≤ stackNeed :=
      by dsimp [VerifiedLibraries.MuslRust.memcpySpec]; decide) :
    ctx ⊢ FnSpecAt onExit entry (memcpyFullCallSpec dq dstBs srcBs n stackNeed) := by
  refine fnSpecAt_of_abiCallOk_conseq (spec := memcpyFullCallSpec dq dstBs srcBs n stackNeed) hsn ?_ ?_ hok
  · intro rb
    dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.c]
    rw [gprs3_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [%hp hdstP hsrcP]
    obtain ⟨hdlen, hslen, hx2, hdst, hsrc⟩ := hp
    dsimp only [memcpySpec]
    have hx2n : rb.x2.toNat = n := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    iSplitL []
    · iPureIntro
      exact ⟨by rw [hdlen, hx2n], by rw [hslen, hx2n], by rw [hx2n]; exact hdst, by rw [hx2n]; exact hsrc⟩
    · iFrame
  · intro rb rb' _
    dsimp only [memcpySpec, memcpyFullCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.readRets, CallSig.c]
    rw [gprs3_eq, gprs1_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [h1 h2 %hr]
    iSplitL []; · iPureIntro; exact hr
    iFrame

/-- Direct V2 `CallSpec` for `memset` into uninitialized memory. -/
@[expose] def memsetCallSpec (n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun dst _ len =>
      ⌜len = BitVec.ofNat 64 n ∧ dst.toNat + n ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n)
    (post := fun dst c len ret =>
      ⌜ret = dst⌝ ∗ ptsTo dst .full (List.replicate len.toNat (c.truncate 8)))

theorem fnSpecAt_memset {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {n stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx memsetUninitSpec .sysv)
    (hn : n < 2 ^ 64 := by omega)
    (hsn : VerifiedLibraries.MuslRust.memsetUninitSpec.stackNeed ≤ stackNeed :=
      by dsimp [VerifiedLibraries.MuslRust.memsetUninitSpec]; decide) :
    ctx ⊢ FnSpecAt onExit entry (memsetCallSpec n stackNeed) := by
  refine fnSpecAt_of_abiCallOk_conseq (spec := memsetCallSpec n stackNeed) hsn ?_ ?_ hok
  · intro rb
    dsimp only [memsetCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.c]
    rw [gprs3_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [%hp hdstU]
    obtain ⟨hx2, hdst⟩ := hp
    dsimp only [memsetUninitSpec]
    have hx2n : rb.x2.toNat = n := by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    iSplitL []
    · iPureIntro; rw [hx2n]; exact hdst
    · rw [hx2n]; iExact hdstU
  · intro rb rb' _
    dsimp only [memsetUninitSpec, memsetCallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.readRets, CallSig.c]
    rw [gprs3_eq, gprs1_eq]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, RegLoc.read, readGpr8]
    iStart as [hdst %hr]
    iSplitL []; · iPureIntro; exact hr
    iExact hdst

/-! ## 3. Shared Memory, Uninit Carving, & Stack-Zeroing Helpers -/

theorem ptsTo_to_uninit_exact {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  Entails.trans (ptsTo_uninit_of_full p bs) (bupd_mono (Entails.of_eq (by rw [h])))

theorem ptsToU64_to_uninit (p v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_to_uninit_exact (AtomSep.Pure.leBytes64_length v)

theorem ptsToU128_to_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_to_uninit_exact (AtomSep.Pure.leBytes128_length v)

theorem ptsTo_slice_split {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (k : Nat) (hk : k ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have happ := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp; omega)
  rw [List.take_append_drop, hlen] at happ; exact happ

theorem ptsTo_carve_chunk {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (off len : Nat) (h : off + len ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  rw [ptsTo_slice_split off (by omega) hbnd,
      ptsTo_slice_split (base := base + BitVec.ofNat 64 off) (bs := bs.drop off) len (by simp; omega) (by simp; omega),
      List.drop_drop, BitVec.add_assoc,
      show BitVec.ofNat 64 off + BitVec.ofNat 64 len = BitVec.ofNat 64 (off + len) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]

theorem ptsToUninit_carve_mid (base : BitVec 64) {len off m : Nat}
    (hle : off + m ≤ len) (hlen : len ≤ 2 ^ 64) :
    ptsToUninit base len =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
       (ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 (off + m)) (len - (off + m)))) := by
  have h1 : len = off + (m + (len - (off + m))) := by omega
  have heq : ptsToUninit base len =
      ptsToUninit base off ∗ (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
        ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 m) (len - (off + m))) := by
    conv => lhs; rw [h1]
    rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
  rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add, AtomSep.sepConj_left_comm]

/-- Discharge a single dead `.storeQ` into an uninitialized stack buffer (reclaiming it immediately). -/
theorem wpOps_discard_storeQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {aIdx vIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {len off : Nat}
    (ha : (VDec.IR.envGet env aIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 16 ≤ len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit base len ∗ (ptsToUninit base len -∗ wpOps onExit cfg ab ops env K)) ⊢
      wpOps onExit cfg ab (.storeQ aIdx vIdx :: ops) env K := by
  iStart as [hun hcont]
  rw [ptsToUninit_carve_mid base hle hlen]
  iDestruct hun as [hmid [hpre hsuf]]
  iApply (wpOps_storeQ_uninit (addrIdx := aIdx) (valIdx := vIdx))
  rw [ha]
  iSplitL [hmid]; · iExact hmid
  iIntros hwritten
  iMod (ptsToU128_to_uninit _ _) with [hwritten] as hmid'
  iApply hcont; iFrame

/-- Discharge an unrolled `allocaAddr 0 0; const64 off; add64; storeQ` zeroing step. -/
theorem wpOps_discard_storeQ4_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {off : BitVec 64} {vIdx : Nat} {ops : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {baseOff len : Nat} {P : SepProp}
    (hlo : baseOff ≤ off.toNat) (hhi : off.toNat + 16 ≤ baseOff + len) (hlen : len ≤ 2 ^ 64)
    (hnext : (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ P) ⊢
      wpOps onExit cfg ab ops (.i64 (ab 0 + off) :: .i64 off :: .i64 (ab 0) :: env) K) :
    (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗ P) ⊢
      wpOps onExit cfg ab
        (.pure (.allocaAddr 0 0) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] :: .storeQ 0 vIdx :: ops)
        env K := by
  iStart as [hun hP]
  wp_steps
  iApply (wpOps_discard_storeQ (base := ab 0 + BitVec.ofNat 64 baseOff) (len := len)
    (off := off.toNat - baseOff)
    (by simp only [VDec.IR.Val.as64, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_of_le hlo, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by omega) hlen)
  iSplitL [hun]; · iExact hun
  iIntros hun'
  iApply (hnext); iFrame

/-- Discharge a single dead `.storePairQ` into an uninitialized stack buffer. -/
theorem wpOps_discard_storePairQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {aIdx v1Idx v2Idx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {len off : Nat}
    (ha : (VDec.IR.envGet env aIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 32 ≤ len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit base len ∗ (ptsToUninit base len -∗ wpOps onExit cfg ab ops env K)) ⊢
      wpOps onExit cfg ab (.storePairQ aIdx v1Idx v2Idx :: ops) env K := by
  iStart as [hun hcont]
  rw [ptsToUninit_carve_mid base hle hlen]
  iDestruct hun as [hmid [hpre hsuf]]
  iApply (wpOps_storePairQ_uninit (addrIdx := aIdx) (val1Idx := v1Idx) (val2Idx := v2Idx))
  rw [ha]
  iSplitL [hmid]; · iExact hmid
  iIntros [hw1 hw2]
  iMod (ptsToU128_to_uninit _ _) with [hw1] as hu1
  iMod (ptsToU128_to_uninit _ _) with [hw2] as hu2
  iApply hcont
  rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
  iFrame

/-- Discharge an unrolled `allocaAddr 0 baseOff; const64 off; add64; storePairQ` zeroing step. -/
theorem wpOps_discard_storePairQ4_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {baseOff : Int} {off : BitVec 64} {v1Idx v2Idx : Nat}
    {ops : List VDec.IR.Op} {env : List Val} {K : List Val → SepProp} {len : Nat} {P : SepProp}
    (hhi : off.toNat + 32 ≤ len) (hlen : len ≤ 2 ^ 64)
    (hnext : (ptsToUninit (ab 0 + BitVec.ofInt 64 baseOff) len ∗ P) ⊢
      wpOps onExit cfg ab ops
        (.i64 ((ab 0 + BitVec.ofInt 64 baseOff) + off) :: .i64 off :: .i64 (ab 0 + BitVec.ofInt 64 baseOff) :: env) K) :
    (ptsToUninit (ab 0 + BitVec.ofInt 64 baseOff) len ∗ P) ⊢
      wpOps onExit cfg ab
        (.pure (.allocaAddr 0 baseOff) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] ::
          .storePairQ 0 v1Idx v2Idx :: ops)
        env K := by
  iStart as [hun hP]
  wp_steps
  iApply (wpOps_discard_storePairQ (base := ab 0 + BitVec.ofInt 64 baseOff) (len := len)
    (off := off.toNat)
    (by simp only [VDec.IR.Val.as64, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hhi hlen)
  iSplitL [hun]; · iExact hun
  iIntros hun'
  iApply (hnext); iFrame

/-! ## 4. Slice-Load, 32-Byte Dual-Lane Pair, & Pure-Run V2 Helpers -/

private theorem getD_drop_take_lt (bs : List (BitVec 8)) (off len i : Nat) (hi : i < len) :
    ((bs.drop off).take len).getD i 0#8 = bs.getD (off + i) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

private theorem word32OfBytesLE_drop_take (bs : List (BitVec 8)) (off len k : Nat)
    (hk : k + 4 ≤ len) :
    word32OfBytesLE ((bs.drop off).take len) k = word32OfBytesLE bs (off + k) := by
  unfold word32OfBytesLE
  rw [getD_drop_take_lt bs off len k (by omega),
      getD_drop_take_lt bs off len (k + 1) (by omega),
      getD_drop_take_lt bs off len (k + 2) (by omega),
      getD_drop_take_lt bs off len (k + 3) (by omega)]
  simp only [Nat.add_assoc]

theorem word64OfBytesLE_drop_take8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE ((bs.drop off).take 8) 0 = word64OfBytesLE bs off := by
  unfold word64OfBytesLE
  rw [word32OfBytesLE_drop_take bs off 8 0 (by decide),
      word32OfBytesLE_drop_take bs off 8 4 (by decide)]
  simp only [Nat.add_zero]

theorem word128OfBytesLE_drop_take16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE ((bs.drop off).take 16) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE
  rw [word32OfBytesLE_drop_take bs off 16 0 (by decide),
      word32OfBytesLE_drop_take bs off 16 4 (by decide),
      word32OfBytesLE_drop_take bs off 16 8 (by decide),
      word32OfBytesLE_drop_take bs off 16 12 (by decide)]
  simp only [Nat.add_zero, show off + 8 + 4 = off + 12 by omega]

theorem word128OfBytesLE_leBytes128_append_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have hlen : (leBytes128 a).length = 16 := AtomSep.Pure.leBytes128_length a
  have htake : ((leBytes128 a ++ leBytes128 b).drop 0).take 16 = leBytes128 a := by
    simp [hlen]
  rw [← word128OfBytesLE_drop_take16 (leBytes128 a ++ leBytes128 b) 0, htake]
  exact AtomSep.Pure.word128OfBytesLE_leBytes128 a

theorem word128OfBytesLE_leBytes128_append_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have hlen : (leBytes128 a).length = 16 := AtomSep.Pure.leBytes128_length a
  have htake : ((leBytes128 a ++ leBytes128 b).drop 16).take 16 = leBytes128 b := by
    simp [hlen]; exact List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length]; omega)
  rw [← word128OfBytesLE_drop_take16 (leBytes128 a ++ leBytes128 b) 16, htake]
  exact AtomSep.Pure.word128OfBytesLE_leBytes128 b

theorem decodeVecN_true_2_leBytes128 (a b : BitVec 128) :
    (VDec.IR.decodeVecN true 2 (leBytes128 a ++ leBytes128 b)).reverse = [.v128 b, .v128 a] := by
  simp only [VDec.IR.decodeVecN, VDec.IR.decodeVecNAux, ↓reduceIte, Nat.zero_add,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]

/-- Load 8 bytes at `base + off` directly from a larger `ptsTo base dq bs` without splitting it. -/
theorem wpOps_load64_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 8 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg ab ops (.i64 (word64OfBytesLE bs off) :: env) K)) ⊢
    wpOps onExit cfg ab (.load .X64 false true addrIdx :: ops) env K := by
  have h8 : ((bs.drop off).take 8).length = 8 := by simp [List.length_take, List.length_drop]; omega
  have hcarve := ptsTo_carve_chunk (base := base) (dq := dq) (bs := bs) off 8 hle hbnd
  iStart as [hbs hcont]
  iDestruct (Entails.of_eq hcarve) with [hbs] as [hpre hmid hsuf]
  iApply (wpOps_load (w := .X64) (signed := false) (out64 := true) (dq := dq) h8)
  rw [ha]
  iSplitL [hmid]; · iExact hmid
  iIntros hmid'
  iDestruct (Entails.of_eq hcarve.symm) with [hpre hmid' hsuf] as hbs'
  have hdec : VDec.IR.decodeLoadVal .X64 false true ((bs.drop off).take 8) =
      .i64 (word64OfBytesLE bs off) := by
    simp only [VDec.IR.decodeLoadVal, word64OfBytesLE_drop_take8]
  rw [hdec]
  iApply hcont; iExact hbs'

/-- Load a 64-bit SIMD scalar (`loadD`) at `base + off` directly from a larger `ptsTo base dq bs`. -/
theorem wpOps_loadD_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 8 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg ab ops (.v128 ((word64OfBytesLE bs off).zeroExtend 128) :: env) K)) ⊢
    wpOps onExit cfg ab (.loadD addrIdx :: ops) env K := by
  have h8 : ((bs.drop off).take 8).length = 8 := by simp [List.length_take, List.length_drop]; omega
  have hcarve := ptsTo_carve_chunk (base := base) (dq := dq) (bs := bs) off 8 hle hbnd
  iStart as [hbs hcont]
  iDestruct (Entails.of_eq hcarve) with [hbs] as [hpre hmid hsuf]
  iApply (wpOps_loadD (dq := dq) h8)
  rw [ha]
  iSplitL [hmid]; · iExact hmid
  iIntros hmid'
  iDestruct (Entails.of_eq hcarve.symm) with [hpre hmid' hsuf] as hbs'
  rw [word64OfBytesLE_drop_take8]
  iApply hcont; iExact hbs'

/-- Load 16 bytes (`loadQ`) at `base + off` directly from a larger `ptsTo base dq bs`. -/
theorem wpOps_loadQ_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 16 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg ab ops (.v128 (word128OfBytesLE bs off) :: env) K)) ⊢
    wpOps onExit cfg ab (.loadQ addrIdx :: ops) env K := by
  have h16 : ((bs.drop off).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have hcarve := ptsTo_carve_chunk (base := base) (dq := dq) (bs := bs) off 16 hle hbnd
  iStart as [hbs hcont]
  iDestruct (Entails.of_eq hcarve) with [hbs] as [hpre hmid hsuf]
  iApply (wpOps_loadQ (dq := dq) h16)
  rw [ha]
  iSplitL [hmid]; · iExact hmid
  iIntros hmid'
  iDestruct (Entails.of_eq hcarve.symm) with [hpre hmid' hsuf] as hbs'
  rw [word128OfBytesLE_drop_take16]
  iApply hcont; iExact hbs'

/-- Load two consecutive 16-byte vectors (`loadPairQ`) at `base + off` directly from a larger `ptsTo base dq bs`. -/
theorem wpOps_loadPairQ_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hle : off + 32 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        wpOps onExit cfg ab ops
          (.v128 (word128OfBytesLE bs (off + 16)) :: .v128 (word128OfBytesLE bs off) :: env) K)) ⊢
    wpOps onExit cfg ab (.loadPairQ addrIdx :: ops) env K := by
  have h16a : ((bs.drop off).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have h16b : ((bs.drop (off + 16)).take 16).length = 16 := by simp [List.length_take, List.length_drop]; omega
  have hcarve1 := ptsTo_carve_chunk (base := base) (dq := dq) (bs := bs) off 32 hle hbnd
  have htake32 : (bs.drop off).take 32 = (bs.drop off).take 16 ++ (bs.drop (off + 16)).take 16 := by
    have hsplit : (bs.drop off).take (16 + 16) =
        (bs.drop off).take 16 ++ ((bs.drop off).drop 16).take 16 := by
      have := List.take_add (l := bs.drop off) (i := 16) (j := 16)
      exact this
    simpa [List.drop_drop] using hsplit
  have hcarve2 :
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 32) =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 16) ∗
       ptsTo ((base + BitVec.ofNat 64 off) + 16#64) dq ((bs.drop (off + 16)).take 16)) := by
    rw [htake32, ptsTo_append (by rw [h16a, h16b]; decide), h16a]
  iStart as [hbs hcont]
  iDestruct (Entails.of_eq hcarve1) with [hbs] as [hpre hmid hsuf]
  iDestruct (Entails.of_eq hcarve2) with [hmid] as [hm1 hm2]
  iApply (wpOps_loadPairQ (dq := dq) h16a h16b)
  rw [ha]
  iSplitL [hm1]; · iExact hm1
  iSplitL [hm2]; · iExact hm2
  iIntros [hm1' hm2']
  iDestruct (Entails.of_eq hcarve2.symm) with [hm1' hm2'] as hmid'
  iDestruct (Entails.of_eq hcarve1.symm) with [hpre hmid' hsuf] as hbs'
  rw [word128OfBytesLE_drop_take16, word128OfBytesLE_drop_take16]
  iApply hcont; iExact hbs'

/-- Load the lower 16 bytes of a 32-byte dual-lane cell without permanently splitting it. -/
theorem wpOps_loadQ_of_ptsTo32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {dq : Dfrac} {a b : BitVec 128} :
    (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) ∗
      (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) -∗
        wpOps onExit cfg ab ops (.v128 a :: env) K)) ⊢
    wpOps onExit cfg ab (.loadQ addrIdx :: ops) env K := by
  have h16a : (leBytes128 a).length = 16 := AtomSep.Pure.leBytes128_length a
  have h16b : (leBytes128 b).length = 16 := AtomSep.Pure.leBytes128_length b
  have hsp : ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) =
      (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a) ∗
       ptsTo ((VDec.IR.envGet env addrIdx).as64 + 16#64) dq (leBytes128 b)) := by
    rw [ptsTo_append (by rw [h16a, h16b]; decide), h16a]
  iStart as [hp hcont]
  iDestruct (Entails.of_eq hsp) with [hp] as [ha hb]
  iApply (wpOps_loadQ (dq := dq) h16a)
  iSplitL [ha]; · iExact ha
  iIntros ha'
  iDestruct (Entails.of_eq hsp.symm) with [ha' hb] as hp'
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iApply hcont; iExact hp'

/-- Load both 16-byte lanes from a contiguous 32-byte `ptsTo` cell via `.loadPairQ`. -/
theorem wpOps_loadPairQ_of_ptsTo32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {dq : Dfrac} {a b : BitVec 128} :
    (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) ∗
      (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) -∗
        wpOps onExit cfg ab ops (.v128 b :: .v128 a :: env) K)) ⊢
    wpOps onExit cfg ab (.loadPairQ addrIdx :: ops) env K := by
  have h16a : (leBytes128 a).length = 16 := AtomSep.Pure.leBytes128_length a
  have h16b : (leBytes128 b).length = 16 := AtomSep.Pure.leBytes128_length b
  have hsp : ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a ++ leBytes128 b) =
      (ptsTo (VDec.IR.envGet env addrIdx).as64 dq (leBytes128 a) ∗
       ptsTo ((VDec.IR.envGet env addrIdx).as64 + 16#64) dq (leBytes128 b)) := by
    rw [ptsTo_append (by rw [h16a, h16b]; decide), h16a]
  iStart as [hp hcont]
  iDestruct (Entails.of_eq hsp) with [hp] as [ha hb]
  iApply (wpOps_loadPairQ (dq := dq) h16a h16b)
  iSplitL [ha]; · iExact ha
  iSplitL [hb]; · iExact hb
  iIntros [ha' hb']
  iDestruct (Entails.of_eq hsp.symm) with [ha' hb'] as hp'
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128]
  iApply hcont; iExact hp'

/-- Overwrite a contiguous 32-byte `ptsTo` cell via `.storePairQ`. -/
theorem wpOps_storePairQ_of_ptsTo32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {ops : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {a b : BitVec 128} :
    (ptsTo (VDec.IR.envGet env addrIdx).as64 .full (leBytes128 a ++ leBytes128 b) ∗
      (ptsTo (VDec.IR.envGet env addrIdx).as64 .full
          (leBytes128 (VDec.IR.envGet env v1Idx).as128 ++
           leBytes128 (VDec.IR.envGet env v2Idx).as128) -∗
        wpOps onExit cfg ab ops env K)) ⊢
    wpOps onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: ops) env K := by
  have h16a : (leBytes128 a).length = 16 := AtomSep.Pure.leBytes128_length a
  have h16b : (leBytes128 b).length = 16 := AtomSep.Pure.leBytes128_length b
  have hsp : ptsTo (VDec.IR.envGet env addrIdx).as64 .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo (VDec.IR.envGet env addrIdx).as64 .full (leBytes128 a) ∗
       ptsTo ((VDec.IR.envGet env addrIdx).as64 + 16#64) .full (leBytes128 b)) := by
    rw [ptsTo_append (by rw [h16a, h16b]; decide), h16a]
  have hsp' :
      ptsTo (VDec.IR.envGet env addrIdx).as64 .full
        (leBytes128 (VDec.IR.envGet env v1Idx).as128 ++
         leBytes128 (VDec.IR.envGet env v2Idx).as128) =
      (ptsTo (VDec.IR.envGet env addrIdx).as64 .full (leBytes128 (VDec.IR.envGet env v1Idx).as128) ∗
       ptsTo ((VDec.IR.envGet env addrIdx).as64 + 16#64) .full
         (leBytes128 (VDec.IR.envGet env v2Idx).as128)) := by
    rw [ptsTo_append (by simp only [AtomSep.Pure.leBytes128_length]; decide),
        AtomSep.Pure.leBytes128_length]
  iStart as [hp hcont]
  iDestruct (Entails.of_eq hsp) with [hp] as [ha hb]
  iApply (wpOps_storePairQ_full (addrIdx := addrIdx) (val1Idx := v1Idx) (val2Idx := v2Idx) h16a h16b)
  iSplitL [ha]; · iExact ha
  iSplitL [hb]; · iExact hb
  iIntros [ha' hb']
  iDestruct (Entails.of_eq hsp'.symm) with [ha' hb'] as hp'
  iApply hcont; iExact hp'

end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
