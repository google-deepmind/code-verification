/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
public import ProofLib.IPM
public import ProofLib.VDec.High.Fuse
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd

/-!
# Shared ProofLib V2 Bridges & Callee `CallSpec` Adapters for SPQR Encode / Serialize (`ProtoEncodeV2Defs`)

Factors out the common V2 infrastructure amortized across `Spqr/Varint.lean`, `Spqr/ProtoEncodedLen*.lean`,
`Spqr/ProtoEncodeMsg*.lean`, `Spqr/ProtoEncodeState*.lean`, and `Spqr/StatesIntoPb*.lean`:
1. `v2CalleeEnv_liveVen`: transports `v2CalleeEnv_calleeAbiEnvTailSpOn` when veneers are absent on
   `m.liveCallOffsets` (without needing `AtomVeneersLoaded` on cold/unreachable relocations).
2. `liftFn_sound_liveVen_deadBlocks` / `liftFn_abiCallOk_liveVen_deadBlocks`: generic `CallSpec`-level
   V2 soundness wrapper supporting dead blocks, symbolic `maxCalleeStack`, live-only veneer hypotheses,
   and relaxed `allAllocasNonNull` (for `alloca` functions with `maxCalleeStack = 0` such as
   `spqrDecodeVarintSlow`).
3. Thin V2 `CallSpec` adapters for `memcpy`, `__rust_alloc`, `__rust_dealloc`,
   `__rust_no_alloc_shim_is_unstable_v2`, and `prost::Message::encoded_len`.
4. Pure bitvector/branch/word-cell helpers and generic V2 `wpBlock` / `wpOps` stepping combinators.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiFlavor AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append addPState subPState
  sepConj_assoc sepConj_left_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_intro sepForall_intro sepImp_intro sepImp_mp
  pure_sepConj_intro_left pure_sepConj_elim_left affine_elim
  pers_eq_self pers_dup pers_dup_box bupd_frame_r bupd_mono
  Reaches
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (
  AbiVal RegLoc CallSig CallSpec FnSpecAt
  fnSpecAt_of_abiCallOk abiCallOk_of_fnSpecAt atomVeneersLoaded_of_relocs
  readGpr8 readSimd8
)
open VDec.IR (
  Ty Op Val BlockId AllocaId IRFn IRCallSpec AllocaBaseOk allocasUninit retValsValid
  envGet envGetList
)
open VDec.Lift (
  FnMachCFG FnHints FrameLayout FnAbiBridgeSp CalleeAbiEnvTailSpOn CalleeAddrOk
  checkFnDecompiled checkFnDecompiled_markDeadBlocks checkFnDecompiled_withMaxCalleeStack
  allBlockIn64_withMaxCalleeStack allocaBaseOf allocaBaseOf_nonNull_and_align8
  valsMatchEntryLocs valsMatchRetRegs valsMatchRetVRegs valsMatchRetLocs
  isStandardRetRegs isStandardRetVRegs isStandardRetVRegsAux isStandardRetLocs
  liftFnAtom_sound_tail_gotAt_sp_deadBlocks
)
open VDec.V2 (
  CallCfg wpBlock wpBlock_step wpBlock_closed wpBlock_sound wpOps wpTerm wpSwitch
  wpOps_nil wpOps_pure wpOps_load wpOps_loadPair64 wpOps_loadQ wpOps_loadPairQ
  wpOps_store_uninit wpOps_storePair64_uninit wpOps_storeQ_uninit wpOps_storePairQ_uninit
  wpOps_call_1 wpTerm_jump wpTerm_condBr wpTerm_ret wpTerm_switch
  checkFnDecompiledGotAt_of_checkFnDecompiled allSigsStrong allSigsStrong_ok
  v2CalleeEnv v2CalleeEnv_calleeAbiEnvTailSpOn v2CalleeEnv_calleeAddrOk
  abiValOfVal abiValsOfVals regLocToEntryLoc
  ArgsMatchLocs ArgsMatchSig checkFnCallSpecShape validRetValsBoolG_iff
)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)

/-! ## 1. Live-Offset Veneer Transport & Relaxed-Alloca Generic V2 Soundness -/

/-- Generic `FnV2Ok` parameterized by an alloca-base invariant `inv` (e.g. `fun _ => True` for
    relaxed `allAllocasNonNull = false` or `AllocaBaseOk fn.allocas` for 8-byte aligned allocas). -/
@[expose] public def FnV2OkWith (inv : (VDec.IR.AllocaId → BitVec 64) → Prop)
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (allocaBase : VDec.IR.AllocaId → BitVec 64) (args : List Val),
    inv allocaBase →
    ArgsMatchSig spec.sig args →
    (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0) ⊢
      wpBlock onExit cfg fn allocaBase
        (fun retVals =>
          spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit allocaBase fn.allocas 0)
        fn.entry args
        (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

/-- Relaxed `FnV2Ok` predicate that does not require `AllocaBaseBoundsOk` (allowing functions with
    `allAllocasNonNull = false`, e.g. `spqrDecodeVarintSlow` with `alloca 0:48` and `mcs = 0`). -/
@[expose] public def FnV2OkRelaxed (onExit : ProcessOutcome → Prop) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (allocaBase : VDec.IR.AllocaId → BitVec 64) (args : List Val),
    ArgsMatchSig spec.sig args →
    (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0) ⊢
      wpBlock onExit cfg fn allocaBase
        (fun retVals =>
          spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit allocaBase fn.allocas 0)
        fn.entry args
        (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

/-- Transport `v2CalleeEnv_calleeAbiEnvTailSpOn` when veneers are absent on `m.liveCallOffsets`
    (avoiding `AtomVeneersLoaded` over dead cold-path/panic relocations). -/
public theorem v2CalleeEnv_liveVen {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false) :
    ∀ sp0 : BitVec 64,
      CalleeAbiEnvTailSpOn onExit atom pl ctx mcs (hints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0 m.symSigs
        (v2CalleeEnv onExit (CallCfg.ofFn pl m hints mcs flavor))
        (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs := by
  let pl0 : LinkPlacement :=
    { pl with veneerAt := fun id off => if id == atom.id then none else pl.veneerAt id off }
  have hven0 : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl0 :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r _ _ => by simp [pl0])
  have hbase := v2CalleeEnv_calleeAbiEnvTailSpOn (onExit := onExit) (atom := atom) (m := m)
    (hints := hints) (pl := pl0) (ctx := ctx) (mcs := mcs) (flavor := flavor) hven0 hweak
  intro sp0
  have hb := hbase sp0
  refine {
    call26_ok := fun off symId sigTarget target addend ac rc irSpec hlive h2 h3 h4 h5 h6 h7 h8 => by
      have hres := hb.call26_ok off symId sigTarget target addend ac rc irSpec hlive h2 h3 h4 h5 h6 h7 h8
      have hct : pl.callTargetAddend atom.id off target addend =
          pl0.callTargetAddend atom.id off target addend := by
        simp [LinkPlacement.callTargetAddend, hven off hlive, pl0]; rfl
      rw [hct]; exact hres
    jump26_ok := fun off symId sigTarget target addend ac rc irSpec hlive h2 h3 h4 h5 h6 h7 h8 => by
      have hres := hb.jump26_ok off symId sigTarget target addend ac rc irSpec hlive h2 h3 h4 h5 h6 h7 h8
      have hct : pl.callTargetAddend atom.id off target addend =
          pl0.callTargetAddend atom.id off target addend := by
        simp [LinkPlacement.callTargetAddend, hven off hlive, pl0]; rfl
      rw [hct]; exact hres
    symAddr_ok := hb.symAddr_ok
    selfCall_ok := hb.selfCall_ok
    selfTailCall_ok := hb.selfTailCall_ok }

private def regLocReadVal' (rb : MachineRegs) : RegLoc → Val
  | .x i => .i64 (readGpr8 rb i)
  | .sret => .i64 rb.x8
  | .v i => .v128 (readSimd8 rb i)

private theorem regLocReadVal_eq' {rb : MachineRegs} :
    ∀ {locs : List RegLoc},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) (locs.map (regLocReadVal' rb)) ∧
      abiValsOfVals (locs.map (regLocReadVal' rb)) = locs.map (RegLoc.read rb) ∧
      ArgsMatchLocs locs (locs.map (regLocReadVal' rb))
  | [] => ⟨trivial, rfl, trivial⟩
  | l :: ls => by
    have ih := regLocReadVal_eq' (rb := rb) (locs := ls)
    cases l with
    | x i =>
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hgpr, ih.1⟩, congrArg (fun xs => AbiVal.gpr (readGpr8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | sret =>
      exact ⟨⟨rfl, ih.1⟩, congrArg (fun xs => AbiVal.gpr rb.x8 :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | v i =>
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hvec, ih.1⟩, congrArg (fun xs => AbiVal.simd (readSimd8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩

private theorem valsMatchEntryLocs_abiVals' {rb : MachineRegs} :
    ∀ {locs : List RegLoc} {args : List Val},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) args →
      abiValsOfVals args = locs.map (RegLoc.read rb)
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => False.elim h
  | _ :: _, [] => fun h => by rename_i l _; cases l <;> cases h
  | l :: ls, v :: vs => fun h => by
    cases l with
    | x i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, hgpr]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | sret =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | v i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, hvec]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)

private theorem valsMatchRetRegs_abiVals' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    abiValsOfVals retVals = (RegLoc.gprs retRegs.length).map (RegLoc.read rb') := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · rfl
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
        simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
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
          simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
        | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
      cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem valsMatchRetRegs_validRets' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    retVals.length = retRegs.length ∧ ∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · simp
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem isStandardRetVRegsAux_abiVals' {rb' : MachineRegs} :
    ∀ (i : Nat) (vrs : List VReg) (vs : List Val),
      isStandardRetVRegsAux i vrs = true →
      valsMatchRetVRegs rb' vrs vs →
      abiValsOfVals vs = (((List.finRange 8).drop i).take vrs.length).map (fun j => RegLoc.read rb' (.v j)) ∧
      vs.length = vrs.length ∧
      ∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q
  | _, [], [], _, _ => by simp
  | _, [], _ :: _, _, hvm => False.elim hvm
  | _, _ :: _, [], _, hvm => False.elim hvm
  | i, vr :: rest, v :: vs, hstd, hvm => by
    unfold isStandardRetVRegsAux at hstd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstd
    rcases hstd with ⟨⟨hi8, hvr⟩, hrest⟩
    cases v with
    | i32 _ | i64 _ | flags _ => exact False.elim hvm
    | v128 q =>
      simp only [valsMatchRetVRegs] at hvm
      have ih := isStandardRetVRegsAux_abiVals' (i + 1) rest vs hrest hvm.2
      have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have hvec : rb'.readVReg128 vr = readSimd8 rb' ⟨i, hi8⟩ := by
        rw [hvr]
        match i, hi8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_cons, hdrop, List.take_succ_cons, List.map_cons]
        simp only [abiValsOfVals, RegLoc.read]
        rw [← hvm.1, hvec]
        exact congrArg (fun xs => AbiVal.simd (readSimd8 rb' ⟨i, hi8⟩) :: xs) ih.1
      · simp [ih.2.1]
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact ⟨q, rfl⟩
        · exact ih.2.2 w hmem

private theorem valsMatchRetLocs_abiVals' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    abiValsOfVals retVals =
      (RegLoc.gprs retRegs.length ++ RegLoc.simds retVRegs.length).map (RegLoc.read rb') := by
  cases retVRegs with
  | nil =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [List.length_nil, hsim0, List.append_nil]
    exact valsMatchRetRegs_abiVals' hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd
    simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_abiVals' hstd.1 hgpr
    have h2 := (isStandardRetVRegsAux_abiVals' 0 (vr :: rest) vVals hstd.2 hvec).1
    simp only [abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals gprVals = gprVals.map abiValOfVal from rfl,
        ← show abiValsOfVals vVals = vVals.map abiValOfVal from rfl, h1]
    congr 1
    simpa [RegLoc.simds, Function.comp_def] using h2

private theorem valsMatchRetLocs_validRets' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    retValsValid retRegs.length retVRegs.length retVals := by
  cases retVRegs with
  | nil => exact valsMatchRetRegs_validRets' hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd
    simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_validRets' hstd.1 hgpr
    have h2 := isStandardRetVRegsAux_abiVals' 0 (vr :: rest) vVals hstd.2 hvec
    simp only [retValsValid, List.length_cons, List.length_append, h1.1, h2.2.1]
    refine ⟨trivial, ?_, ?_⟩
    · rw [← h1.1, List.take_left]; exact h1.2
    · rw [← h1.1, List.drop_left]; exact h2.2.2

/-- Core VDec V2 soundness wrapper parameterized by an arbitrary alloca-base invariant `inv`. -/
public theorem liftFn_sound_liveVen_deadBlocks_withInv {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (inv : (VDec.IR.AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (deadBlocks : List BlockId) (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets,
      pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hinv : ∀ (sp0 : BitVec 64),
      ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).checkValid = true →
      hints.layout.frameSize + maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf { hints.layout with maxCalleeStack := maxCalleeStack } sp0 i).toNat + sz ≤
          USER_VA_LIMIT) →
      inv (allocaBaseOf { hints.layout with maxCalleeStack := maxCalleeStack } sp0))
    (hok : FnV2OkWith inv onExit
      (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints maxCalleeStack spec.sig.flavor)
      ctx (fn.markDeadBlocks deadBlocks) spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  unfold checkFnCallSpecShape at hchkShape
  simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
  rcases hchkShape with ⟨⟨⟨⟨hall64, _hallocEq⟩, hstdRet⟩, hretLocs⟩, hentry⟩
  cases hentryBin : hints.blockIns[m.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    let m' := m.markDeadBlocks deadBlocks
    let fn' := fn.markDeadBlocks deadBlocks
    let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
    let cfg := CallCfg.ofFn pl m' hints maxCalleeStack spec.sig.flavor
    let callees := v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → IRCallSpec := fun _ =>
      { pre := fun args => ⌜ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (abiValsOfVals args) (abiValsOfVals rv)
          else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hdec' : checkFnDecompiled atom m hints' fn spec.sig.flavor = true :=
      checkFnDecompiled_withMaxCalleeStack maxCalleeStack hdec
    have hdecGotAt := checkFnDecompiledGotAt_of_checkFnDecompiled hdec' hentry0
    have hall64' : hints'.allBlockIn64 = true := allBlockIn64_withMaxCalleeStack maxCalleeStack hall64
    have hweak : ∀ p ∈ m'.symSigs, pl.isUndefWeakTarget p.1 = false := allSigsStrong_ok hstrong
    have hcallees : ∀ sp0 : BitVec 64,
        CalleeAbiEnvTailSpOn onExit atom pl ctx maxCalleeStack
          (hints'.layout.frameSize + maxCalleeStack)
          (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
          m'.symSigs callees (· ∈ m'.liveCallOffsets) m'.sretSyms spec.sig.flavor m'.symSimdSigs :=
      v2CalleeEnv_liveVen hven hweak
    have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := ?_, pre_ok := ?_, post_ok := ?_ }
      · simp [bridgeAbi, hints', hstack]
      · intro rb0
        have hr := regLocReadVal_eq' (rb := rb0) (locs := spec.sig.argLocs)
        let args := spec.sig.argLocs.map (regLocReadVal' rb0)
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
        refine pure_sepConj_intro_left ?_ ?_
        · rw [← hentry]; exact hr.1
        · simp only [bridgeAbi, irSpec, CallSig.readArgs]
          rw [hr.2.1]
          exact pure_sepConj_intro_left hr.2.2 Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        have hvm' : valsMatchEntryLocs rb0 (spec.sig.argLocs.map regLocToEntryLoc) args := by
          rwa [hentry]
        have ha := valsMatchEntryLocs_abiVals' hvm'
        have hr := valsMatchRetLocs_abiVals' hstdRet hret
        have hv : cfg.validRets retVals = true :=
          validRetValsBoolG_iff.mpr (valsMatchRetLocs_validRets' hstdRet hret)
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hv, ↓reduceIte]
        rw [ha, hr, ← hretLocs]
        exact Entails.rfl
    have habi := liftFnAtom_sound_tail_gotAt_sp_deadBlocks (fun _ => inv)
      atom m hints' fn deadBlocks (fun _ => callees) irSpec bridgeAbi entryBin
      hcode (fun t ht => by rw [hnoGot] at ht; cases ht)
      hdecGotAt hall64' hentryBin hcallees hbridge
      (fun sp0 hvalid hcap hsp hva => hinv sp0 hvalid hcap hsp hva)
      (fun _ allocaBase args hab => by
        simp only [irSpec, sepConj_assoc]
        refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
        have hwp := hok allocaBase args hab hmatch
        change (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn'.allocas 0) ⊢
          wpBlock onExit cfg fn' allocaBase
            (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
              allocasUninit allocaBase fn'.allocas 0)
            fn'.entry args
            (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv)) at hwp
        cases hall : fn'.allocas with
        | nil =>
          rw [hall] at hwp
          have hir := wpBlock_sound hwp
          rw [hall, List.isEmpty_nil] at hir
          refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
          · simp only [↓reduceIte, allocasUninit, AtomSep.sepConj_emp]; exact Entails.rfl
          · simp only [allocasUninit, AtomSep.sepConj_emp]; exact Entails.rfl
        | cons sz rest =>
          rw [hall] at hwp
          have hir := wpBlock_sound hwp
          rw [hall, List.isEmpty_cons] at hir
          refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases cfg.validRets rv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
          · simp only [↓reduceIte]; exact Entails.rfl)
      (fun _ => v2CalleeEnv_calleeAddrOk)
    rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at habi
    refine fnSpecAt_of_abiCallOk ?_
    rw [AbiCallOk.def_iff] at habi ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) :=
      Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _))
        (sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))))
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
    rw [sepConj_left_comm ctx (AtomSep.regsOwn rb), sepConj_left_comm ctx (AtomSep.StackBelow rb.sp cap)]
    exact Entails.rfl

/-- Generic VDec V2 soundness wrapper with live-offset-only veneer hypotheses, dead blocks,
    symbolic `maxCalleeStack`, and relaxed `allAllocasNonNull`. -/
public theorem liftFn_sound_liveVen_deadBlocks {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (deadBlocks : List BlockId) (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets,
      pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkRelaxed onExit
      (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints maxCalleeStack spec.sig.flavor)
      ctx (fn.markDeadBlocks deadBlocks) spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec :=
  liftFn_sound_liveVen_deadBlocks_withInv (fun _ => True) atom m hints fn spec deadBlocks
    maxCalleeStack hcode hven hdec (fun _ _ _ _ _ => trivial)
    (fun ab args _ hm => hok ab args hm) hstack hnoGot hentry0 hchkShape hstrong

private theorem markDeadIRBlocksAux_nil (i : Nat) :
    ∀ bs : List VDec.IR.BasicBlock, VDec.Lift.markDeadIRBlocksAux [] i bs = bs
  | [] => rfl
  | _ :: rest => congrArg _ (markDeadIRBlocksAux_nil (i + 1) rest)

private theorem markDeadMachBlocksAux_nil (i : Nat) :
    ∀ bs : List VDec.Lift.FnMachBlock, VDec.Lift.markDeadFnMachBlocksAux [] i bs = bs
  | [] => rfl
  | _ :: rest => congrArg _ (markDeadMachBlocksAux_nil (i + 1) rest)

/-- 8-byte-aligned alloca V2 soundness wrapper (preserves `AllocaBaseOk fn.allocas`, including
    `(allocaBase i).toNat % 8 = 0`, which `VDec.V2.liftFn_sound_core`'s `AllocaBaseBoundsOk` drops). -/
public theorem liftFn_abiCallOk_liveVen_align8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true)
    (hok : FnV2OkWith (AllocaBaseOk fn.allocas) onExit
      (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor)
      ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor := by
  have hmkM : m.markDeadBlocks [] = m := by
    cases m; simp [FnMachCFG.markDeadBlocks, markDeadMachBlocksAux_nil]
  have hmkF : fn.markDeadBlocks [] = fn := by
    cases fn; simp [IRFn.markDeadBlocks, markDeadIRBlocksAux_nil]
  have hallocEq : fn.allocas = hints.layout.allocaSizes := by
    unfold checkFnCallSpecShape at hchkShape
    simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
    exact hchkShape.1.1.1.2
  refine abiCallOk_of_fnSpecAt
    (liftFn_sound_liveVen_deadBlocks_withInv (AllocaBaseOk fn.allocas) atom m hints fn spec []
      maxCalleeStack hcode (by rw [hmkM]; exact hven) hdec ?_ (by rw [hmkM, hmkF]; exact hok)
      hstack hnoGot hentry0 hchkShape hstrong)
  intro sp0 hvalid hcap hsp hva i sz hi
  rw [hallocEq] at hi
  have halign' : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasAligned8 = true :=
    halign
  have ⟨_, hnn, hal⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign' hnonnull hcap hsp hi
  exact ⟨hnn, hal, hva i sz hi⟩

/-- Export `liftFn_sound_liveVen_deadBlocks` directly to V1 `AbiCallOk`. -/
public theorem liftFn_abiCallOk_liveVen_deadBlocks {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (deadBlocks : List BlockId) (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets,
      pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkRelaxed onExit
      (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints maxCalleeStack spec.sig.flavor)
      ctx (fn.markDeadBlocks deadBlocks) spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_liveVen_deadBlocks atom m hints fn spec deadBlocks maxCalleeStack
      hcode hven hdec hok hstack hnoGot hentry0 hchkShape hstrong)

/-- Convenience wrapper for live-offset veneer soundness without dead blocks. -/
public theorem liftFn_abiCallOk_liveVen {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ m.liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkRelaxed onExit
      (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor)
      ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor := by
  have hmkM : m.markDeadBlocks [] = m := by
    cases m; simp [FnMachCFG.markDeadBlocks, markDeadMachBlocksAux_nil]
  have hmkF : fn.markDeadBlocks [] = fn := by
    cases fn; simp [IRFn.markDeadBlocks, markDeadIRBlocksAux_nil]
  refine liftFn_abiCallOk_liveVen_deadBlocks atom m hints fn spec [] maxCalleeStack
    hcode (by rw [hmkM]; exact hven) hdec (by rw [hmkM, hmkF]; exact hok)
    hstack hnoGot hentry0 hchkShape hstrong

/-! ## 2. Thin V2 `CallSpec` Adapters for Runtime/Allocator Callees -/

/-- V2 `CallSpec` adapter for `memcpy(dst, src, n)` into uninitialized `dst`. -/
@[expose] public def memcpyUninitV2Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3 (stackNeed := 0)
    (pre := fun dst src n =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs)
    (post := fun dst src _ ret => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝)

public theorem fnSpecAt_memcpyUninit {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {srcBs : List (BitVec 8)}
    (h : AbiCallOk onExit addr ctx (memcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit addr (memcpyUninitV2Spec dq srcBs) :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

/-- V2 `CallSpec` adapter for `__rust_alloc(size, align)` / `__rdl_alloc(size, align)`. -/
@[expose] public def rdlAllocV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 (stackNeed := stackNeed)
    (pre := fun reqBv alignBv =>
      let req := reqBv.toNat
      let align := alignBv.toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (post := fun reqBv _ ptr =>
      let req := reqBv.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))

public theorem fnSpecAt_rdlAlloc {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx (rdlAllocSpec heap block physAvail slotsAvail stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr (rdlAllocV2Spec heap block physAvail slotsAvail stackNeed) :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

/-- V2 `CallSpec` adapter for `__rust_dealloc(ptr, size, align)` via `freeBlockBudgetSpec`. -/
@[expose] public def freeBlockBudgetV2Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3_void (stackNeed := stackNeed)
    (pre := fun p _ _ =>
      ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail)
    (post := fun _ _ _ => heap (physAvail + freePhysRefund req) slotsAvail)

public theorem fnSpecAt_freeBlockBudget {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req physAvail slotsAvail stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (freeBlockBudgetV2Spec heap block ptr req physAvail slotsAvail stackNeed) :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

/-- V2 `CallSpec` adapter for `__rust_no_alloc_shim_is_unstable_v2()`. -/
@[expose] public def rustNoAllocShimV2Spec : CallSpec :=
  CallSpec.fn0_void (stackNeed := 0) (pre := emp) (post := emp)

public theorem fnSpecAt_rustNoAllocShim {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (h : AbiCallOk onExit addr ctx rustNoAllocShimSpec) :
    ctx ⊢ FnSpecAt onExit addr rustNoAllocShimV2Spec :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) h)

/-- V2 `CallSpec` adapter for `prost::Message::encoded_len` (`fn(&self) -> usize`). -/
@[expose] public def encLenV2Spec (ptr : BitVec 64) (Own : SepProp) (n stack : Nat) : CallSpec :=
  CallSpec.fn1 (stackNeed := stack)
    (pre := fun a0 => ⌜a0 = ptr ∧ n < 2 ^ 63⌝ ∗ Own)
    (post := fun _ r0 => ⌜r0 = BitVec.ofNat 64 n⌝ ∗ Own)

/-! ## 3. Pure BitVec, Branch, & Word-Cell Helpers -/

/-- Helper to expose `ptsToU64` as `ptsTo _ _ (leBytes64 _)` for `wp_steps`. -/
public theorem ptsToU64_eq (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w = ptsTo p dq (leBytes64 w) := rfl

public theorem ptsToU64_open (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w ⊢ ptsTo p dq (leBytes64 w) := Entails.rfl

public theorem ptsToU64_close (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsTo p dq (leBytes64 w) ⊢ ptsToU64 p dq w := Entails.rfl

public theorem ptsTo_append_u64 (a : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    ptsTo a dq (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 a dq v1 ∗ ptsToU64 (a + 8#64) dq v2) :=
  ptsTo_append (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp)

public theorem word128OfBytesLE_append_leBytes64 (lo hi : BitVec 64) :
    word128OfBytesLE (leBytes64 lo ++ leBytes64 hi) 0 = hi ++ lo := by
  rw [← AtomSep.Pure.leBytes128_append, AtomSep.Pure.word128OfBytesLE_leBytes128]

public theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

public theorem ofNat_add_one (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

public theorem add_bound_le {p : BitVec 64} {k m total : Nat}
    (hbnd : p.toNat + total ≤ 2 ^ 64) (hle : k + m ≤ total := by omega) :
    (p + BitVec.ofNat 64 k).toNat + m ≤ 2 ^ 64 := by
  by_cases hsum : p.toNat + k < 2 ^ 64
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hm0 : m = 0 := by omega
    rw [hm0, Nat.add_zero]; exact Nat.le_of_lt (p + BitVec.ofNat 64 k).isLt

public theorem sub_eq_cap_ne_len {cap len : Nat} (hlt : len < cap) (hc63 : cap < 2 ^ 63)
    (h : ConditionHolds .EQ (subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 len)) = true) :
    False := by
  simp only [ConditionHolds, subPState, AtomSep.AddWithCarry, beq_iff_eq] at h
  have h0 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    ite_true] at h0
  omega

public theorem sub_hi_false {cap cur need : Nat} (hfit : cur + need ≤ cap) (hc63 : cap < 2 ^ 63)
    (h : ConditionHolds .HI (subPState (BitVec.ofNat 64 need)
      (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur)) = true) : False := by
  simp only [ConditionHolds, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hc, hz⟩
  have hcap : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcur : (BitVec.ofNat 64 cur).toNat = cur := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur).toNat = cap - cur := by
    rw [BitVec.toNat_sub, hcap, hcur,
      show 2 ^ 64 - cur + cap = 2 ^ 64 + (cap - cur) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 need).toNat = need := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [subPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat, ite_true,
    beq_eq_false_iff_ne] at hc hz
  rw [h1] at hc
  have hne : need ≠ cap - cur := by
    intro heq; apply hz; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [h1]; omega
  omega

public theorem cmn1_ofNat_eq_false {cap : Nat} (hc63 : cap < 2 ^ 63)
    (h : ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 1#64) = true) : False := by
  simp only [ConditionHolds, addPState, AtomSep.AddWithCarry, beq_iff_eq] at h
  have h0 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    show (if false = true then 1#65 else 0#65) = 0#65 from rfl] at h0
  omega

/-! ## 4. Generic ProofLib V2 `wpBlock` / `wpOps` Stepping Combinators -/

public theorem v2_wpOps_elim_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {K : List Val → SepProp} :
    (|==> wpOps onExit cfg ab ops env K) ⊢ wpOps onExit cfg ab ops env K :=
  (VDec.V2.instElimBupdWpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops env K).elim_bupd

public theorem v2_wpOps_bupd_conseq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P Q : SepProp}
    (h : P ⊢ |==> Q) (hnext : Q ⊢ ctx -∗ wpOps onExit cfg ab ops env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab ops env K :=
  sepImp_intro (Entails.trans (sepConj_mono_left ctx h)
    (Entails.trans (bupd_frame_r Q ctx)
      (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _)))
        v2_wpOps_elim_bupd)))

public theorem v2_wpBlock_bupd_conseq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {ctx P Q : SepProp}
    (h : P ⊢ |==> Q) (hnext : Q ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost) :
    P ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost :=
  sepImp_intro (Entails.trans (sepConj_mono_left ctx h)
    (Entails.trans (bupd_frame_r Q ctx)
      (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _)))
        (wpBlock_closed onExit cfg fn ab post bid args tailPost).1)))

public theorem v2_wpBlock_enter {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {b : VDec.IR.BasicBlock} {ctx P : SepProp}
    (hb : fn.blocks[bid]? = some b)
    (hnext : P ⊢ ctx -∗ wpOps onExit cfg ab b.ops args.reverse (fun env' =>
      wpTerm onExit cfg
        (fun nextBid nextArgs => wpBlock onExit cfg fn ab post nextBid nextArgs tailPost)
        post b.term env' fn.allocas ab tailPost)) :
    P ⊢ ctx -∗ wpBlock onExit cfg fn ab post bid args tailPost :=
  sepImp_intro (Entails.trans (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))
    (wpBlock_step hb))

public theorem v2_wpOps_pure {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {pOp : VDec.IR.PureOp} {args : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp} {ctx P : SepProp}
    (hnext : P ⊢ ctx -∗ wpOps onExit cfg ab rest
      (VDec.IR.evalPureOp cfg.symAddr ab pOp (envGetList env args) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.pure pOp args :: rest) env K :=
  sepImp_intro (Entails.trans (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))
    wpOps_pure)

public theorem v2_wpOps_pure_eq {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {pOp : VDec.IR.PureOp} {args : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {ctx P : SepProp} {v : Val}
    (hv : VDec.IR.evalPureOp cfg.symAddr ab pOp (envGetList env args) = v)
    (hnext : P ⊢ ctx -∗ wpOps onExit cfg ab rest (v :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.pure pOp args :: rest) env K := by
  subst hv
  exact v2_wpOps_pure hnext

public theorem v2_wpOps_load64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} (dq : Dfrac) (v : BitVec 64)
    (haddr : (envGet env addrIdx).as64 = a)
    (hent : P ⊢ ptsToU64 a dq v ∗ R := by
      dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl)
    (hnext : (ptsToU64 a dq v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest (.i64 v :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.load .X64 false true addrIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm :
      (ptsToU64 a dq v ∗ R) ∗ ctx ⊢ ptsTo a dq (leBytes64 v) ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := .X64) (signed := false) (out64 := true) (addrIdx := addrIdx) (rest := rest)
    (env := env) (K := K) (dq := dq) (bs := leBytes64 v) (by simp)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hdec : VDec.IR.decodeLoadVal .X64 false true (leBytes64 v) = .i64 v := by
    simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hdec]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ ptsTo a dq (leBytes64 v) ⊢ (ptsToU64 a dq v ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_load64_u64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = a)
    (hent : P ⊢ ptsToU64 a dq v ∗ R)
    (hnext : (ptsToU64 a dq v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest (.i64 v :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.load .X64 false true addrIdx :: rest) env K :=
  v2_wpOps_load64 dq v haddr hent hnext

public theorem v2_wpOps_load32_u32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} (dq : Dfrac) (v : BitVec 32)
    (haddr : (envGet env addrIdx).as64 = a)
    (hent : P ⊢ ptsToU32 a dq v ∗ R := by
      dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl)
    (hnext : (ptsToU32 a dq v ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest (.i32 v :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.load .W32 false false addrIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm :
      (ptsToU32 a dq v ∗ R) ∗ ctx ⊢ ptsTo a dq (leBytes32 v) ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := .W32) (signed := false) (out64 := false) (addrIdx := addrIdx) (rest := rest)
    (env := env) (K := K) (dq := dq) (bs := leBytes32 v) (by simp)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hdec : VDec.IR.decodeLoadVal .W32 false false (leBytes32 v) = .i32 v := by
    simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word32OfBytesLE_leBytes32]
  rw [hdec]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ ptsTo a dq (leBytes32 v) ⊢ (ptsToU32 a dq v ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_load32_s64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} (dq : Dfrac) (v : BitVec 32)
    (haddr : (envGet env addrIdx).as64 = a)
    (hent : P ⊢ ptsToU32 a dq v ∗ R := by
      dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; sep_frame; exact Entails.rfl)
    (hnext : (ptsToU32 a dq v ∗ R) ⊢ ctx -∗
      wpOps onExit cfg ab rest (.i64 (v.signExtend 64) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.load .W32 true true addrIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm :
      (ptsToU32 a dq v ∗ R) ∗ ctx ⊢ ptsTo a dq (leBytes32 v) ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := .W32) (signed := true) (out64 := true) (addrIdx := addrIdx) (rest := rest)
    (env := env) (K := K) (dq := dq) (bs := leBytes32 v) (by simp)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hdec : VDec.IR.decodeLoadVal .W32 true true (leBytes32 v) = .i64 (v.signExtend 64) := by
    simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word32OfBytesLE_leBytes32]
  rw [hdec]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ ptsTo a dq (leBytes32 v) ⊢ (ptsToU32 a dq v ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_load8_u32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {P R : SepProp} {a : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    (haddr : (envGet env addrIdx).as64 = a)
    (hent : P ⊢ ptsTo a dq [b] ∗ R)
    (hnext : R ⊢ wpOps onExit cfg ab rest (.i32 (BitVec.zeroExtend 32 b) :: env) K) :
    P ⊢ wpOps onExit cfg ab (.load .B8 false false addrIdx :: rest) env K := by
  refine Entails.trans hent ?_
  have hwp := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := .B8) (signed := false) (out64 := false) (addrIdx := addrIdx) (rest := rest)
    (env := env) (K := K) (dq := dq) (bs := [b]) rfl
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hdec : VDec.IR.decodeLoadVal .B8 false false [b] = .i32 (BitVec.zeroExtend 32 b) := rfl
  rw [hdec]
  exact Entails.trans (sepConj_elim_left R _) hnext

public theorem v2_wpOps_load16_u32_slice {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp}
    (base : BitVec 64) (dq : Dfrac) (fullBs : List (BitVec 8)) (idx : Nat)
    (hperm : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 (2 * idx))
    (hbnd : 2 * idx + 2 ≤ fullBs.length)
    (hnext : (ptsTo base dq fullBs ∗ R) ⊢ ctx -∗
      wpOps onExit cfg ab rest
        (.i32 (BitVec.zeroExtend 32 (word16OfBytesLE fullBs (2 * idx))) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.load .H16 false false addrIdx :: rest) env K := by
  let slice := AtomSep.Pure.readSlice fullBs (2 * idx) 2
  have hlen : slice.length = 2 := by simp [slice, AtomSep.Pure.readSlice]; omega
  have hdec : VDec.IR.decodeLoadVal .H16 false false slice =
      .i32 (BitVec.zeroExtend 32 (word16OfBytesLE fullBs (2 * idx))) := by
    have h16 : slice = Arm64.leBytes16 (word16OfBytesLE fullBs (2 * idx)) :=
      (AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice hbnd).symm
    simp only [VDec.IR.decodeLoadVal, h16, AtomSep.Pure.word16OfBytesLE_leBytes16]
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hperm) ?_
  refine Entails.trans (sepConj_mono_left ctx
    (sepConj_mono_left R (AtomSep.ptsTo_focus_ro haddr hbnd))) ?_
  refine Entails.trans (by sep_perm :
      ((ptsTo (envGet env addrIdx).as64 dq slice ∗
        (ptsTo (envGet env addrIdx).as64 dq slice -∗ ptsTo base dq fullBs)) ∗ R) ∗ ctx ⊢
      ptsTo (envGet env addrIdx).as64 dq slice ∗
        ((ptsTo (envGet env addrIdx).as64 dq slice -∗ ptsTo base dq fullBs) ∗ R ∗ ctx)) ?_
  refine Entails.trans ?_
    (wpOps_load (w := .H16) (signed := false) (out64 := false) (dq := dq) (bs := slice) hlen)
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [hdec]
  refine Entails.trans (by sep_perm :
      ((ptsTo (envGet env addrIdx).as64 dq slice -∗ ptsTo base dq fullBs) ∗ R ∗ ctx) ∗
        ptsTo (envGet env addrIdx).as64 dq slice ⊢
      ((ptsTo (envGet env addrIdx).as64 dq slice -∗ ptsTo base dq fullBs) ∗
        ptsTo (envGet env addrIdx).as64 dq slice) ∗ (R ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
  exact Entails.trans (by sep_perm : ptsTo base dq fullBs ∗ (R ∗ ctx) ⊢ (ptsTo base dq fullBs ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_loadPair64_u64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp}
    {a1 a2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    (h1 : (envGet env addrIdx).as64 = a1) (h2 : a1 + 8#64 = a2)
    (hent : P ⊢ ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R)
    (hnext : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest (.i64 v2 :: .i64 v1 :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.loadPair64 addrIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm :
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R) ∗ ctx ⊢
      ptsTo a1 dq (leBytes64 v1) ∗ ptsTo a2 dq (leBytes64 v2) ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_loadPair64 (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (rest := rest) (env := env) (K := K)
    (dq := dq) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp) (by simp)
  rw [h1, h2] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ (ptsTo a1 dq (leBytes64 v1) ∗ ptsTo a2 dq (leBytes64 v2)) ⊢
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_loadQ {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {a : BitVec 64} (dq : Dfrac) (bs : List (BitVec 8))
    (haddr : (envGet env addrIdx).as64 = a) (hlen : bs.length = 16)
    (hent : P ⊢ ptsTo a dq bs ∗ R)
    (hnext : (ptsTo a dq bs ∗ R) ⊢ ctx -∗
      wpOps onExit cfg ab rest (.v128 (Arm64.word128OfBytesLE bs 0) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.loadQ addrIdx :: rest) env K := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by sep_perm : (ptsTo a dq bs ∗ R) ∗ ctx ⊢ ptsTo a dq bs ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_loadQ (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq) (bs := bs) hlen
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  exact Entails.trans (by sep_perm : (R ∗ ctx) ∗ ptsTo a dq bs ⊢ (ptsTo a dq bs ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_loadQ_u64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp}
    {a1 a2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    (h1 : (envGet env addrIdx).as64 = a1) (h2 : a1 + 8#64 = a2)
    (hent : P ⊢ ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R)
    (hnext : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest (.v128 (v2 ++ v1) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.loadQ addrIdx :: rest) env K := by
  have hm : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2) = ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← h2]; exact (ptsTo_append_u64 a1 dq v1 v2).symm
  refine v2_wpOps_loadQ dq (leBytes64 v1 ++ leBytes64 v2) h1 (by simp)
    (Entails.trans hent (by rw [← hm]; sep_perm)) ?_
  rw [word128OfBytesLE_append_leBytes64]
  exact Entails.trans (by rw [← hm]; sep_perm) hnext

public theorem v2_wpOps_loadPairQ_u64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp}
    {a1 a2 a3 a4 : BitVec 64} {dq : Dfrac} {v1 v2 v3 v4 : BitVec 64}
    (h1 : (envGet env addrIdx).as64 = a1)
    (h2 : a1 + 8#64 = a2) (h3 : a1 + 16#64 = a3) (h4 : a1 + 24#64 = a4)
    (hent : P ⊢ ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R)
    (hnext : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest (.v128 (v4 ++ v3) :: .v128 (v2 ++ v1) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.loadPairQ addrIdx :: rest) env K := by
  have hm1 : (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2) = ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [← h2]; exact (ptsTo_append_u64 a1 dq v1 v2).symm
  have ha38 : a3 + 8#64 = a4 := by rw [← h3, ← h4, BitVec.add_assoc]; rfl
  have hm2 : (ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4) = ptsTo a3 dq (leBytes64 v3 ++ leBytes64 v4) := by
    rw [← ha38]; exact (ptsTo_append_u64 a3 dq v3 v4).symm
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left ctx hent) ?_
  refine Entails.trans (by rw [← hm1, ← hm2]; sep_perm :
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R) ∗ ctx ⊢
      ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) ∗
        ptsTo a3 dq (leBytes64 v3 ++ leBytes64 v4) ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_loadPairQ (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (rest := rest) (env := env) (K := K)
    (dq := dq) (bs1 := leBytes64 v1 ++ leBytes64 v2) (bs2 := leBytes64 v3 ++ leBytes64 v4)
    (by simp) (by simp)
  rw [h1, h3] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [word128OfBytesLE_append_leBytes64, word128OfBytesLE_append_leBytes64]
  exact Entails.trans (by rw [← hm1, ← hm2]; sep_perm :
      (R ∗ ctx) ∗
        (ptsTo a1 dq (leBytes64 v1 ++ leBytes64 v2) ∗ ptsTo a3 dq (leBytes64 v3 ++ leBytes64 v4)) ⊢
      (ptsToU64 a1 dq v1 ∗ ptsToU64 a2 dq v2 ∗ ptsToU64 a3 dq v3 ∗ ptsToU64 a4 dq v4 ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_store64_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {addr newV : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv : (envGet env valIdx).as64 = newV)
    (hcarve : P ⊢ |==> (ptsToUninit addr 8 ∗ R))
    (hnext : (ptsToU64 addr .full newV ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.store .X64 addrIdx valIdx :: rest) env K := by
  refine v2_wpOps_bupd_conseq hcarve (sepImp_intro ?_)
  refine Entails.trans (by sep_perm : (ptsToUninit addr 8 ∗ R) ∗ ctx ⊢ ptsToUninit addr 8 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_store_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have henc : VDec.IR.encodeStoreVal .X64 (envGet env valIdx) = leBytes64 newV := by
    simp [VDec.IR.encodeStoreVal, hv]
  rw [henc]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ ptsTo addr .full (leBytes64 newV) ⊢ (ptsToU64 addr .full newV ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_storePair64_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {addr a2 new1 new2 : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = addr) (ha2 : addr + 8#64 = a2)
    (hv1 : (envGet env v1Idx).as64 = new1) (hv2 : (envGet env v2Idx).as64 = new2)
    (hcarve : P ⊢ |==> (ptsToUninit addr 16 ∗ R))
    (hnext : (ptsToU64 addr .full new1 ∗ ptsToU64 a2 .full new2 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.storePair64 addrIdx v1Idx v2Idx :: rest) env K := by
  refine v2_wpOps_bupd_conseq hcarve (sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
      (ptsToUninit addr 16 ∗ R) ∗ ctx ⊢ ptsToUninit addr 16 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_storePair64_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (val1Idx := v1Idx) (val2Idx := v2Idx) (rest := rest) (env := env) (K := K)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [ha2, hv1, hv2]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ (ptsTo addr .full (leBytes64 new1) ∗ ptsTo a2 .full (leBytes64 new2)) ⊢
      (ptsToU64 addr .full new1 ∗ ptsToU64 a2 .full new2 ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_storeQ_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx valIdx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {addr a2 lo hi : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = addr) (ha2 : addr + 8#64 = a2)
    (hv : leBytes128 (envGet env valIdx).as128 = leBytes64 lo ++ leBytes64 hi)
    (hcarve : P ⊢ |==> (ptsToUninit addr 16 ∗ R))
    (hnext : (ptsToU64 addr .full lo ∗ ptsToU64 a2 .full hi ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.storeQ addrIdx valIdx :: rest) env K := by
  refine v2_wpOps_bupd_conseq hcarve (sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
      (ptsToUninit addr 16 ∗ R) ∗ ctx ⊢ ptsToUninit addr 16 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_storeQ_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [hv, ptsTo_append_u64, ha2]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ (ptsToU64 addr .full lo ∗ ptsToU64 a2 .full hi) ⊢
      (ptsToU64 addr .full lo ∗ ptsToU64 a2 .full hi ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_storePairQ_bupd {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val}
    {K : List Val → SepProp} {ctx P R : SepProp} {addr a2 a3 a4 lo1 hi1 lo2 hi2 : BitVec 64}
    (haddr : (envGet env addrIdx).as64 = addr)
    (ha2 : addr + 8#64 = a2) (ha3 : addr + 16#64 = a3) (ha4 : addr + 24#64 = a4)
    (hv1 : leBytes128 (envGet env v1Idx).as128 = leBytes64 lo1 ++ leBytes64 hi1)
    (hv2 : leBytes128 (envGet env v2Idx).as128 = leBytes64 lo2 ++ leBytes64 hi2)
    (hcarve : P ⊢ |==> (ptsToUninit addr 32 ∗ R))
    (hnext : (ptsToU64 addr .full lo1 ∗ ptsToU64 a2 .full hi1 ∗
      ptsToU64 a3 .full lo2 ∗ ptsToU64 a4 .full hi2 ∗ R) ⊢
      ctx -∗ wpOps onExit cfg ab rest env K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  have ha38 : a3 + 8#64 = a4 := by rw [← ha3, ← ha4, BitVec.add_assoc]; rfl
  refine v2_wpOps_bupd_conseq hcarve (sepImp_intro ?_)
  refine Entails.trans (by sep_perm :
      (ptsToUninit addr 32 ∗ R) ∗ ctx ⊢ ptsToUninit addr 32 ∗ (R ∗ ctx)) ?_
  have hwp := wpOps_storePairQ_uninit (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (val1Idx := v1Idx) (val2Idx := v2Idx) (rest := rest) (env := env) (K := K)
  rw [haddr] at hwp
  refine Entails.trans ?_ hwp
  refine sepConj_mono_right _ (sepImp_intro ?_)
  rw [hv1, hv2, ptsTo_append_u64, ptsTo_append_u64, ha2, ha3, ha38]
  exact Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ ((ptsToU64 addr .full lo1 ∗ ptsToU64 a2 .full hi1) ∗
        (ptsToU64 a3 .full lo2 ∗ ptsToU64 a4 .full hi2)) ⊢
      (ptsToU64 addr .full lo1 ∗ ptsToU64 a2 .full hi1 ∗
       ptsToU64 a3 .full lo2 ∗ ptsToU64 a4 .full hi2 ∗ R) ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hnext) (sepImp_mp _ _))

public theorem v2_wpOps_nil_jump {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {target : BlockId} {argIdxs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    (h : P ⊢ ctx -∗ onJump target (envGetList env argIdxs)) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.jump target argIdxs) env' allocas ab onTailRet) :=
  sepImp_intro (Entails.trans (Entails.trans (sepConj_mono_left ctx h) (sepImp_mp _ _))
    (Entails.trans
      (wpTerm_jump (onExit := onExit) (cfg := cfg) (onJump := onJump) (onRet := onRet)
        (allocas := allocas) (allocaBase := ab) (onTailRet := onTailRet))
      (wpOps_nil (K := fun env' =>
        wpTerm onExit cfg onJump onRet (.jump target argIdxs) env' allocas ab onTailRet))))

public theorem v2_wpOps_nil_condBr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {c : VDec.IR.Cond} {tTarget : BlockId} {tArgs : List Nat}
    {fTarget : BlockId} {fArgs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    (h : (VDec.IR.evalCond env c = true → P ⊢ ctx -∗ onJump tTarget (envGetList env tArgs)) ∧
         (VDec.IR.evalCond env c = false → P ⊢ ctx -∗ onJump fTarget (envGetList env fArgs))) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs) env' allocas ab onTailRet) :=
  sepImp_intro (Entails.trans
    (wpTerm_condBr (onExit := onExit) (cfg := cfg) (onJump := onJump) (onRet := onRet)
      (allocas := allocas) (allocaBase := ab) (onTailRet := onTailRet)
      (fun ht => Entails.trans (sepConj_mono_left ctx (h.1 ht)) (sepImp_mp _ _))
      (fun hf => Entails.trans (sepConj_mono_left ctx (h.2 hf)) (sepImp_mp _ _)))
    (wpOps_nil (K := fun env' =>
      wpTerm onExit cfg onJump onRet (.condBr c tTarget tArgs fTarget fArgs) env' allocas ab onTailRet)))

public theorem v2_wpOps_nil_ret {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {valIdxs : List Nat} {allocas : List Nat} {ctx P : SepProp}
    (h : P ⊢ onRet (envGetList env valIdxs)) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.ret valIdxs) env' allocas ab onTailRet) :=
  sepImp_intro (Entails.trans (sepConj_elim_left P ctx)
    (Entails.trans h (Entails.trans
      (wpTerm_ret (onExit := onExit) (cfg := cfg) (onJump := onJump) (onRet := onRet)
        (allocas := allocas) (allocaBase := ab) (onTailRet := onTailRet))
      (wpOps_nil (K := fun env' =>
        wpTerm onExit cfg onJump onRet (.ret valIdxs) env' allocas ab onTailRet)))))

public theorem v2_wpOps_nil_switch {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {env : List Val}
    {onJump : BlockId → List Val → SepProp} {onRet onTailRet : List Val → SepProp}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)}
    {allocas : List Nat} {ctx P : SepProp}
    (h : P ⊢ ctx -∗ wpSwitch onJump env (envGet env scrut).as64 cases) :
    P ⊢ ctx -∗ wpOps onExit cfg ab [] env (fun env' =>
      wpTerm onExit cfg onJump onRet (.switch scrut cases) env' allocas ab onTailRet) :=
  sepImp_intro (Entails.trans
    (wpTerm_switch (onExit := onExit) (cfg := cfg) (onJump := onJump) (onRet := onRet)
      (allocas := allocas) (allocaBase := ab) (onTailRet := onTailRet)
      (Entails.trans (sepConj_mono_left ctx h) (sepImp_mp _ _)))
    (wpOps_nil (K := fun env' =>
      wpTerm onExit cfg onJump onRet (.switch scrut cases) env' allocas ab onTailRet)))

public theorem v2_wpOps_call_encLen {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ctx : SepProp} [SepPersistent ctx] {ab : AllocaId → BitVec 64}
    {sym argIdx : Nat} {rest : List Op} {env : List Val} {K : List Val → SepProp}
    {P Own R : SepProp} {ptr : BitVec 64} {n stack : Nat}
    (hchk : cfg.checkCall (some sym) 1 1 (.c 1 1 stack) false (cfg.symSimdSig sym).1 0 = true)
    (hfn : ctx ⊢ FnSpecAt onExit (cfg.symAddr sym) (encLenV2Spec ptr Own n stack))
    (harg : envGet env argIdx = .i64 ptr) (hfit : n < 2 ^ 63)
    (hP : P ⊢ Own ∗ R)
    (hk : (Own ∗ R) ⊢ ctx -∗ wpOps onExit cfg ab rest (.i64 (BitVec.ofNat 64 n) :: env) K) :
    P ⊢ ctx -∗ wpOps onExit cfg ab (.call sym [argIdx] 1 0 :: rest) env K := by
  let spec := encLenV2Spec ptr Own n stack
  apply sepImp_intro
  refine Entails.trans (sepConj_mono hP (Entails.of_eq (pers_dup ctx))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left ctx hfn)) ?_
  refine Entails.trans (by
      have harg' : spec.pre (abiValsOfVals (envGetList env [argIdx])) =
          (⌜ptr = ptr ∧ n < 2 ^ 63⌝ ∗ Own) := by
        simp only [spec, encLenV2Spec, CallSpec.fn1, abiValsOfVals, abiValOfVal,
          CallSpec.a64, CallSpec.listGetD, List.map, harg]
      rw [harg']
      exact Entails.trans (by sep_perm :
          (Own ∗ R) ∗ (FnSpecAt onExit (cfg.symAddr sym) spec ∗ ctx) ⊢
          FnSpecAt onExit (cfg.symAddr sym) spec ∗ Own ∗ (R ∗ ctx))
        (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hfit⟩ Entails.rfl))) :
      (Own ∗ R) ∗ (FnSpecAt onExit (cfg.symAddr sym) spec ∗ ctx) ⊢
      FnSpecAt onExit (cfg.symAddr sym) spec ∗
        spec.pre (abiValsOfVals (envGetList env [argIdx])) ∗ (R ∗ ctx)) ?_
  refine Entails.trans ?_ (wpOps_call_1 spec hchk)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepForall_intro fun r0 => sepImp_intro ?_))
  have hpost' : spec.post (abiValsOfVals (envGetList env [argIdx])) [.gpr r0] =
      (⌜r0 = BitVec.ofNat 64 n⌝ ∗ Own) := by
    simp only [spec, encLenV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD]
  rw [hpost']
  refine Entails.trans (by sep_perm :
      (R ∗ ctx) ∗ (⌜r0 = BitVec.ofNat 64 n⌝ ∗ Own) ⊢
      ⌜r0 = BitVec.ofNat 64 n⌝ ∗ ((Own ∗ R) ∗ ctx)) ?_
  exact pure_sepConj_elim_left fun hr0 => by
    subst hr0; exact Entails.trans (sepConj_mono_left ctx hk) (sepImp_mp _ _)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
