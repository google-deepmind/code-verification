/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Arm64.Sep.Tactics

/-!
# Legacy ProofLib V4 Shallow Compatibility Wrappers (`LibsignalBinary.Proofs.Common.V4ShallowCompat`)

Local compatibility wrappers retained for the 5 remaining `LibsignalBinary/Proofs/` V4 callers
after `asm-verify` migrated `VerifiedLibraries/{Mallocng,MuslRust,RustStd}` onto ProofLib V5
and retired their per-library `*ShallowHelpers` modules.
-/

set_option autoImplicit false

public section

open AtomSep (AbiCallOk AbiFlavor AbiSpec CalleeSavedPreservedFor Entails MachineRegs SepNoTpidr SepPersistent SepProp StackBelow bupd bupd_intro emp emp_sepConj ptsTo ptsToU32 ptsToU64 ptsToU8 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_comm sepConj_elim_left sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sepImp_intro sepOr_elim tpidrOwn)
open AtomSep.ABI.V2 (CallSig FnSpecAt fnSpecAt_of_abiCallOk)

namespace LibsignalBinary.Proofs.Common.V4ShallowCompat

open Arm64 Arm64.Process
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- Lift an arbitrary `SepProp` directly into `WorldState.user`. -/
@[expose] def shallowStateOfSep : ShallowState SepProp SepProp where
  interpState P := P

@[simp] theorem shallow_interpWorld_sep (w : WorldState SepProp) :
    Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w =
      (Shallow.interp (L := arm64V4Arch.logic) w.mem ∗ w.user) := rfl

/-- Build a `MemState` from an explicit list of optional `(Origin × Bytes)` entries. -/
@[expose] def memStateOfEntries (entries : List (Option (Origin × Bytes))) : MemState where
  origins := entries.map (Option.map Prod.fst)
  bytes i := match entries[i]? with
    | some (some (_, bs)) => bs
    | _ => []

@[expose] def memState2 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1)]

theorem memStateOfEntries_wellSized (entries : List (Option (Origin × Bytes)))
    (h : ∀ (i : Nat) (o : Origin) (bs : Bytes),
      entries[i]? = some (some (o, bs)) → bs.length = o.ext.len) :
    (memStateOfEntries entries).WellSized := by
  intro i o ho
  simp only [memStateOfEntries, List.getElem?_map] at ho ⊢
  cases hEntry : entries[i]? with
  | none => simp [hEntry] at ho
  | some opt =>
    cases opt with
    | none => simp [hEntry] at ho
    | some p =>
      simp [hEntry] at ho
      subst ho
      exact h i p.1 p.2 hEntry

theorem fnSpecAt_of_abiCallOk_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  exact AtomSep.AbiCallOk.conseq hStack hPre hPost hOk

theorem abiCallOk_of_v4_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) .sysv :=
    abiCallOk_of_abiLowerSoundTermTpidr hLower hWp
  exact AtomSep.AbiCallOk.conseq hStack hPre hPost hOk

theorem abiCallOk_of_v4_noTpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp
  exact AtomSep.AbiCallOk.conseq hStack hPre hPost hOk

theorem abiCallOk_of_v4_noTpidr_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine AtomSep.Entails.trans (hWp args ab) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AtomSep.AbiCallOk.conseq hStack hPre hPost hOk

theorem abiCallOk_of_v4_noTpidrWith_rb {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AtomSep.AbiCallOk.def_iff]
  intro rb cap hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (post rb) (post rb) hsp (Nat.le_trans hStack hcap)
  refine AtomSep.Reaches.conseq ?_ (fun pc' => ?_) hReach
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (AtomSep.Entails.trans (hWp rb ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))))
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine AtomSep.Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs)))

theorem abiCallOk_of_v4_tpidrWithTailAlloca {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> post rb rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AtomSep.AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine AtomSep.Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine AtomSep.Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (by
      refine AtomSep.Entails.trans (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      exact sepExists_mono fun tp => by sep_perm) ?_
  refine AtomSep.Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
  refine AtomSep.Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine AtomSep.Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro (AtomSep.Entails.trans (hWp tp rb ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · refine AtomSep.Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine AtomSep.Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs
      (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs))))

theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args,
      v4Spec.pre args ⊢
        ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
      rw [hAllocaEmp, sepConj_emp]
      refine AtomSep.Entails.trans (hPre args) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hPre0
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      rw [hEntry] at hGoal
      refine AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_emp _).symm) (AtomSep.Entails.trans hGoal ?_)
      exact wpBlockTerm_mono arm64V4Arch .erased _ _ _ _
        (fun _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ => AtomSep.Entails.trans (AtomSep.Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ _ h => h) _ _
  exact AtomSep.AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

theorem wpOps_cons_load_world_off_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {oid : OriginId} {o : Origin} {off : Nat} {F : SepProp}
    (hO : world.mem.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hWs : world.mem.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (world.mem.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves world.mem.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  exact wpOps_cons_load_world_erased (s := s) hAddr hRes hWs hCont

theorem regionLiftTerm_loop_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {rv : RegionView} {blk : V4Block}
    (inv : List Val → WorldState U → Prop)
    (meas : List Val → WorldState U → Nat)
    (exitPost : RegionPost U)
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (m : Nat) (bArgs : List Val) (w : WorldState U) (F : SepProp),
      inv bArgs w → meas bArgs w = m →
      (∀ (tgt : BlockId) (tArgs : List Val) (w' : WorldState U),
        tgt ∈ (rv.entry :: rv.exits) →
        ((tgt = rv.entry ∧ inv tArgs w' ∧ meas tArgs w' < m) ∨
          (tgt ∈ rv.exits ∧ exitPost tgt tArgs w')) →
        (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgt tArgs) →
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops bArgs.reverse
          (fun env => wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env)) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv inv exitPost := by
  refine regionLiftTerm_loop inv meas exitPost fun m => ?_
  refine regionLiftTerm_single_block_erased
    (rv := { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits })
    hBlk fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
  exact hStep m bArgs w F hInv hMeas hExit

section WpOpsHelpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

theorem wpOps_store_u8_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 newV)
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU8 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  unfold ptsToU8 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w8 addrVar valVar rest env k P addr [oldV]
    hAddr rfl ?_
  rw [hVal]; change (P ∗ ptsTo addr .full [newV]) ⊢ _; exact AtomSep.Entails.trans (by sep_perm) hCont

theorem wpOps_store_u64_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU64 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  unfold ptsToU64 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w64 addrVar valVar rest env k P addr (leBytes64 oldV)
    hAddr (AtomSep.Pure.leBytes64_length oldV) ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes64 newV)) ⊢ _; exact AtomSep.Entails.trans (by sep_perm) hCont

theorem wpOps_store_uninit_u8_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 newV)
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 1 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  unfold ptsToU8 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w8 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full [newV]) ⊢ _; exact AtomSep.Entails.trans (by sep_perm) hCont

theorem wpOps_store_uninit_u32_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w32 newV)
    (hCont : (ptsToU32 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 4 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  unfold ptsToU32 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w32 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes32 newV)) ⊢ _; exact AtomSep.Entails.trans (by sep_perm) hCont

theorem wpOps_cons_call_0_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} {QPost : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPost : spec.post (envGetList env argVars) [] ⊢ QPost)
    (hPostOther : ∀ r, r ≠ [] → spec.post (envGetList env argVars) r ⊢ ⌜False⌝)
    (hCont : (QPost ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec P hCall fun retVals => ?_
  cases retVals with
  | nil =>
    exact AtomSep.Entails.trans (sepConj_mono_right P hPost) (AtomSep.Entails.trans (by sep_perm) hCont)
  | cons v vs =>
    exact AtomSep.Entails.trans (sepConj_mono_right P (hPostOther (v :: vs) (by simp)))
      (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))

theorem wpOps_cons_call_1_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} {QPost : BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPost : ∀ r : BitVec 64, spec.post (envGetList env argVars) [.int .w64 r] ⊢ QPost r)
    (hPostOther : ∀ retVals, (∀ r : BitVec 64, retVals ≠ [.int .w64 r]) →
      spec.post (envGetList env argVars) retVals ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (QPost r ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec P hCall fun retVals => ?_
  have elimOther : ∀ {Q : SepProp}, (∀ r : BitVec 64, retVals ≠ [.int .w64 r]) →
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢ Q := fun hNe =>
    AtomSep.Entails.trans (sepConj_mono_right P (hPostOther retVals hNe))
      (AtomSep.Entails.trans (AtomSep.Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))
  cases retVals with
  | nil => exact elimOther (fun _ h => by cases h)
  | cons v tl =>
    cases tl with
    | cons _ _ => exact elimOther (fun _ h => by cases h)
    | nil =>
      cases v with
      | int w r =>
        cases w with
        | w64 =>
          exact AtomSep.Entails.trans (sepConj_mono_right P (hPost r)) (AtomSep.Entails.trans (by sep_perm) (hCont r))
        | _ => exact elimOther (fun _ h => by cases h)
      | _ => exact elimOther (fun _ h => by cases h)

end WpOpsHelpers

end LibsignalBinary.Proofs.Common.V4ShallowCompat
