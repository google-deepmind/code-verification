/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.TracedRules
public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V4.Arm64CtBridge

import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics

/-!
# AArch64 ProofLib V5 Trace-Threaded Constant-Time Bridge (`ProofLib.Arm64.V5.Arm64CtBridge`)

- **Layer / Role**: AArch64 ProofLib V5 constant-time bridge (`prooflib-arm64`, `Role::Proof`,
  `0 TCB`, zero Shallow V4 `Origins`/`MemState`/`v4_vcgen` dependencies).
- **Soundness**:
  Instantiates `ProofLib.Core.V5.TracedArch` over `arm64V4Arch`, `arm64V5LeakToEffects?`, and
  `arm64V4Arch.emitLeak .traced`. Every IR leakage event explicitly advances the concrete effect
  trace `tr : List Arm64.Effect`, and `.rawVarTime _` fails closed to `⌜False⌝`. Hardware
  `AtomSep.ctTraceOwn` linkage is enforced at the `Arm64FnLowerSoundTraced` lowering boundary.
- **Exports**:
  1. **Carrier & Helpers**: `arm64V5LeakToEffects?`, `arm64TracedArch`,
     `instHasSyscallFrameArm64Traced`, `reachesEff_materialize_uninit`.
  2. **Arm64-Specialized Traced Stepping Rules**: automatic `memCredits` + `ditOwn .discarded true`
     and `ctUnboundedCtx` stepping rules for block entry, pure non-div, `undef`, `assert`,
     slice loads/stores, `isaRaw` (`.ditSafe`, `.leakInputs`, fail-closed `.varTime`), and
     terminators (`br`, `condBr`, `ret`).
  3. **Inhabited Traced Lowering Certificate**: `Arm64FnLowerSoundTraced` (explicitly owning
     `ctTraceOwn ct0 ∗ ditOwn .discarded true` in `ReachesEff` pre and producing
     `∃ₛ delta, ctTraceOwn (ct0 ++ hwTrace delta) ∗ ditOwn .discarded true ∗ ...` in post) and
     `Arm64FnLowerSoundTraced.weaken_ctx`.
  4. **Multi-Function `MidProg` Traced Linking**: `v4TracedCallSpecToCallSpec`,
     `machCallWpTraced`, `machCallWpTraced_mono`, `Arm64ProgLinkedTraced`, and
     `prog_link_sound_traced`.
  5. **1-Line Exports**: `fnSpecEffAt_of_wpTracedFn`, `ctFnSpecAt_of_wpTracedFn`,
     `fnSpecEffAt_of_wpTracedProgCall_ctx`, `ctFnSpecAt_of_wpTracedProgCall_ctx`,
     `Arm64CtWitness.ofV5Trace`, and `elfRunsTo_memExact_of_v5_traced`.
-/

set_option autoImplicit false

open AtomSep
open AtomSep.ABI.V2
open AtomSep.Effects
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5

namespace ProofLib.Arm64.V5

public section

/-! ## 1. `arm64TracedArch` Carrier, Trace Accounting, & `ReachesEff` Helpers -/

/-- V5 trace-threaded `LeakEvent` → `List Arm64.Effect` projection matching hardware `instEffects`
    (including per-instruction `arm64RawSimdLeakWords` payloads for bitwise `FMOV (general)` and
    non-DIT SIMD islands, and fail-closed `none` on `.rawVarTime _`). -/
@[expose] def arm64V5LeakToEffects? : LeakEvent → Option (List _root_.Arm64.Effect)
  | .blockEntry blk => some [.pc (BitVec.ofNat 64 blk)]
  | .branch blk taken => some [.pc (BitVec.ofNat 64 blk), .pc (if taken then 1#64 else 0#64)]
  | .switchArm blk idx => some [.pc (BitVec.ofNat 64 blk), .pc (BitVec.ofNat 64 idx)]
  | .memRead addr w => some [.memRead addr w.bytes]
  | .memWrite addr w => some [.memWrite addr w.bytes]
  | .divOp w signed lhs rhs => some [.divOp (arm64DivWidth w) signed lhs rhs]
  | .indTarget addr => some [.pc addr]
  | .rawInputs id ins => some [.nonDit (arm64RawSimdLeakWords id ins)]
  | .rawVarTime _ => none
  | .syscallObs nr args => some [.svcObs nr args]

/-- AArch64 `TracedArch` pairing `arm64V4Arch` with exact `arm64V5LeakToEffects?` projection
    and `arm64V4Arch.emitLeak .traced` (`memCredits` + `ditOwn .discarded true`). -/
@[expose] def arm64TracedArch : TracedArch SepProp where
  arch := arm64V4Arch
  leakToEffects? := arm64V5LeakToEffects?
  leakRes := arm64V4Arch.emitLeak .traced
  varTime_none := fun _ => rfl

/-- Projection equation exposing `arm64TracedArch.arch = arm64V4Arch` to `simp`. -/
@[simp] theorem arm64TracedArch_arch : arm64TracedArch.arch = arm64V4Arch := rfl

/-- Synthesizable `HasSyscallFrame` instance for `arm64TracedArch.arch` in `.traced` mode
    (needed by typeclass resolution on `wpTracedProgOps_call`). -/
instance instHasSyscallFrameArm64Traced : HasSyscallFrame arm64TracedArch.arch .traced :=
  instHasSyscallFrameArm64 .traced

/-- Materialize `ptsToUninit addr len` into `ptsTo addr .full bs` (for some `bs` of length `len`)
    on demand under `ReachesEff`. -/
theorem reachesEff_materialize_uninit
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      ReachesEff onExit pc (ptsTo addr .full bs ∗ P) post) :
    ReachesEff onExit pc (ptsToUninit addr len ∗ P) post := by
  rw [ReachesEff.iff_execAtEff, sepConj_assoc]
  exact ExecAtEff.materialize_uninit addr len fun bs hbs => by
    rw [← sepConj_assoc]
    exact ReachesEff.iff_execAtEff.mp (h bs hbs)

private theorem callConvToCallSig?_flavor_traced {cc : CallConv Arm64Loc} {sn : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc sn flavor = some sig) : sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at hSig
  subst hSig; rfl

private theorem callConvToCallSig?_stackNeed_traced {cc : CallConv Arm64Loc} {sn : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc sn flavor = some sig) : sig.stackNeed = sn := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at hSig
  subst hSig; rfl

private theorem ditOwn_dup_entails :
    ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) := by
  rw [← pers_dup (ditOwn .discarded true)]
  exact Entails.refl _

/-! ## 2. Arm64-Specialized Trace-Threaded Stepping Rules -/

section Arm64TracedSteps

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
  {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
  {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}

/-- Enter block `blkId` under `ditOwn .discarded true`, appending `[.pc blkId.toBitVec64]`
    to the running trace `tr` while preserving persistent `ditOwn .discarded true`. -/
theorem arm64WpTracedBlock_enter_dit {fn : V4Fn} {blkId : BlockId} {blk : V4Block}
    {args : List Val} {tr : List _root_.Arm64.Effect}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {P : SepProp}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : (P ∗ ditOwn .discarded true) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
        blk.ops args.reverse (tr ++ [.pc (BitVec.ofNat 64 blkId)]) fun env' tr' =>
          wpTracedTerm arm64TracedArch envCtx callRec callInd blkId
            (wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit)
            post tailPost blk.term env' tr') :
    (P ∗ ditOwn .discarded true) ⊢
      wpTracedBlock arm64TracedArch envCtx cfg callRec callInd fn ab post tailPost onExit
        blkId args tr := by
  refine Entails.trans ?_ (wpTracedBlock_enter (T := arm64TracedArch) hCallMono hBlk rfl
    (effs := [.pc (BitVec.ofNat 64 blkId)]) rfl
    (Rest := P ∗ ditOwn .discarded true) (Entails.refl _) hBody)
  refine Entails.trans (sepConj_mono_right P ditOwn_dup_entails) ?_
  change (P ∗ ditOwn .discarded true ∗ ditOwn .discarded true) ⊢
    (ditOwn .discarded true ∗ (P ∗ ditOwn .discarded true))
  sep_perm

/-- Step a non-division pure op with zero trace change and zero resource overhead. -/
theorem arm64WpTracedOps_pure_nonDiv {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {Pre : SepProp}
    (hNotDiv : pop.isDiv = false)
    (hCont : Pre ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          pop (envGetList env argVars) :: env) tr k) :
    Pre ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
        (.pure pop argVars :: rest) env tr k :=
  wpTracedOps_pure_nonDiv (T := arm64TracedArch) hNotDiv hCont

/-- Step `Op.undef` on `arm64TracedArch`. -/
theorem arm64WpTracedOps_undef {ty : Ty} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {Pre : SepProp}
    (hCont : ∀ v : Val, v.ty = ty →
      Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest (v :: env) tr k) :
    Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit (.undef ty :: rest) env tr k := by
  dsimp only [wpTracedOps, wpTracedOp]
  refine sepForall_intro fun v => sepImp_intro ?_
  rw [sepConj_comm]
  exact pure_sepConj_elim_left (fun hty => hCont v hty)

/-- Step `Op.assert` on `arm64TracedArch`. -/
theorem arm64WpTracedOps_assert {condVar : VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {Pre : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest env tr k) :
    Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit (.assert condVar :: rest) env tr k := by
  dsimp only [wpTracedOps, wpTracedOp]
  exact pure_sepConj_intro_left hCond hCont

/-- Step a slice `Op.load` from `ptsTo base dq bs` at offset `off`, consuming `w.bytes` from
    `memCredits (w.bytes + restCred)` and appending `[.memRead (base + off) w.bytes]` to `tr`. -/
theorem arm64WpTracedOps_load_slice_credits {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off restCred : Nat} {Rest : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ memCredits restCred ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env)
        (tr ++ [.memRead (base + BitVec.ofNat 64 off) w.bytes]) k) :
    (ptsTo base dq bs ∗ memCredits (w.bytes + restCred) ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar :: rest) env tr k := by
  refine wpTracedOps_load_slice (T := arm64TracedArch) (dq := dq) (bs := bs) hAddr hBound
    (effs := [.memRead (base + BitVec.ofNat 64 off) w.bytes]) rfl
    (Rest := memCredits restCred ∗ ditOwn .discarded true ∗ Rest) ?_ hCont
  have hSplit := arm64EmitLeak_traced_mem_split (base + BitVec.ofNat 64 off) w restCred
  change (ptsTo base dq bs ∗ memCredits (w.bytes + restCred) ∗ ditOwn .discarded true ∗ Rest) ⊢
    (arm64V4Arch.emitLeak .traced (.memRead (base + BitVec.ofNat 64 off) w) ∗ ptsTo base dq bs ∗
      memCredits restCred ∗ ditOwn .discarded true ∗ Rest)
  exact Entails.trans
    (Entails.trans (by sep_perm)
      (sepConj_mono hSplit (Entails.refl (ptsTo base dq bs ∗ Rest))))
    (by sep_perm)

/-- Step a slice `Op.load` from `ptsTo base dq bs` at offset `off` under `ctUnboundedCtx ∗ ditOwn`,
    appending `[.memRead (base + off) w.bytes]` to `tr`. -/
theorem arm64WpTracedOps_load_slice_unbounded {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {Rest : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env)
        (tr ++ [.memRead (base + BitVec.ofNat 64 off) w.bytes]) k) :
    (ptsTo base dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar :: rest) env tr k := by
  refine wpTracedOps_load_slice (T := arm64TracedArch) (dq := dq) (bs := bs) hAddr hBound
    (effs := [.memRead (base + BitVec.ofNat 64 off) w.bytes]) rfl
    (Rest := ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ?_ hCont
  have hMint := arm64EmitLeak_traced_unbounded_mint (.memRead (base + BitVec.ofNat 64 off) w) rfl
  change (ptsTo base dq bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
    (arm64V4Arch.emitLeak .traced (.memRead (base + BitVec.ofNat 64 off) w) ∗ ptsTo base dq bs ∗
      ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest)
  exact Entails.trans
    (Entails.trans (by sep_perm)
      (sepConj_mono hMint (Entails.refl (ptsTo base dq bs ∗ Rest))))
    (by sep_perm)

/-- Step a slice `Op.store` into `ptsTo base .full bs` at offset `off`, consuming `w.bytes` from
    `memCredits (w.bytes + restCred)` and appending `[.memWrite (base + off) w.bytes]` to `tr`. -/
theorem arm64WpTracedOps_store_slice_credits {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off restCred : Nat} {v : Val} {Rest : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base .full (bs.take off ++ Val.encodeLE w v ++ bs.drop (off + w.bytes)) ∗
        memCredits restCred ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest env
        (tr ++ [.memWrite (base + BitVec.ofNat 64 off) w.bytes]) k) :
    (ptsTo base .full bs ∗ memCredits (w.bytes + restCred) ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
        (.store w addrVar valVar :: rest) env tr k := by
  refine wpTracedOps_store_slice (T := arm64TracedArch) (bs := bs) hAddr hVal hBound
    (effs := [.memWrite (base + BitVec.ofNat 64 off) w.bytes]) rfl
    (Rest := memCredits restCred ∗ ditOwn .discarded true ∗ Rest) ?_ hCont
  have hSplit := arm64EmitLeak_traced_memWrite_split (base + BitVec.ofNat 64 off) w restCred
  change (ptsTo base .full bs ∗ memCredits (w.bytes + restCred) ∗ ditOwn .discarded true ∗ Rest) ⊢
    (arm64V4Arch.emitLeak .traced (.memWrite (base + BitVec.ofNat 64 off) w) ∗ ptsTo base .full bs ∗
      memCredits restCred ∗ ditOwn .discarded true ∗ Rest)
  exact Entails.trans
    (Entails.trans (by sep_perm)
      (sepConj_mono hSplit (Entails.refl (ptsTo base .full bs ∗ Rest))))
    (by sep_perm)

/-- Step a slice `Op.store` into `ptsTo base .full bs` at offset `off` under
    `ctUnboundedCtx ∗ ditOwn .discarded true`, appending `[.memWrite (base + off) w.bytes]` to `tr`. -/
theorem arm64WpTracedOps_store_slice_unbounded {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {Rest : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = v)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base .full (bs.take off ++ Val.encodeLE w v ++ bs.drop (off + w.bytes)) ∗
        ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest env
        (tr ++ [.memWrite (base + BitVec.ofNat 64 off) w.bytes]) k) :
    (ptsTo base .full bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
        (.store w addrVar valVar :: rest) env tr k := by
  refine wpTracedOps_store_slice (T := arm64TracedArch) (bs := bs) hAddr hVal hBound
    (effs := [.memWrite (base + BitVec.ofNat 64 off) w.bytes]) rfl
    (Rest := ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ?_ hCont
  have hMint := arm64EmitLeak_traced_unbounded_mint (.memWrite (base + BitVec.ofNat 64 off) w) rfl
  change (ptsTo base .full bs ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest) ⊢
    (arm64V4Arch.emitLeak .traced (.memWrite (base + BitVec.ofNat 64 off) w) ∗ ptsTo base .full bs ∗
      ctUnboundedCtx ∗ ditOwn .discarded true ∗ Rest)
  exact Entails.trans
    (Entails.trans (by sep_perm)
      (sepConj_mono hMint (Entails.refl (ptsTo base .full bs ∗ Rest))))
    (by sep_perm)

/-- Step a `.ditSafe` `Op.isaRaw` (e.g., `umulh`, `smulh`, `adc`, `sbc`, SIMD `.ditSafe`)
    with zero trace change and zero credit cost. -/
theorem arm64WpTracedOps_isaRaw_ditSafe {id : RawId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {eff : RawEffect} {retTys : List Ty} {Pre : SepProp}
    (hTbl : arm64RawTable id = some (eff, .ditSafe, retTys))
    (hCont : ∀ outs : List Val,
      arm64RawRel cfg id (envGetList env argVars) outs → outs.length = retTys.length →
      Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest
        (outs.reverse ++ env) tr k) :
    Pre ⊢ wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
      (.isaRaw id argVars :: rest) env tr k :=
  wpTracedOps_isaRaw_ditSafe (T := arm64TracedArch) (id := id) (eff := eff) (retTys := retTys)
    (by simpa [arm64V4Arch_rawTable] using hTbl) rfl
    (fun outs hRel hLen => hCont outs (by simpa [arm64V4Arch_rawRel] using hRel) hLen)

/-- Step a `.leakInputs` `Op.isaRaw` (e.g., bitwise `FMOV (general)` / non-DIT SIMD) under
    `ditOwn .discarded true`, appending `[.nonDit (arm64RawSimdLeakWords id (envGetList env argVars))]`
    to `tr`. -/
theorem arm64WpTracedOps_isaRaw_leakInputs_dit {id : RawId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {eff : RawEffect} {retTys : List Ty} {Pre : SepProp}
    (hTbl : arm64RawTable id = some (eff, .leakInputs, retTys))
    (hCont : ∀ outs : List Val,
      arm64RawRel cfg id (envGetList env argVars) outs → outs.length = retTys.length →
      (Pre ∗ ditOwn .discarded true) ⊢
        wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit rest
          (outs.reverse ++ env)
          (tr ++ [.nonDit (arm64RawSimdLeakWords id (envGetList env argVars))]) k) :
    (Pre ∗ ditOwn .discarded true) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
        (.isaRaw id argVars :: rest) env tr k := by
  refine wpTracedOps_isaRaw_leakInputs (T := arm64TracedArch) (id := id) (eff := eff) (retTys := retTys)
    (by simpa [arm64V4Arch_rawTable] using hTbl) rfl
    (effs := [.nonDit (arm64RawSimdLeakWords id (envGetList env argVars))]) rfl ?_
    (fun outs hRel hLen => hCont outs (by simpa [arm64V4Arch_rawRel] using hRel) hLen)
  refine Entails.trans (sepConj_mono_right Pre ditOwn_dup_entails) ?_
  change (Pre ∗ ditOwn .discarded true ∗ ditOwn .discarded true) ⊢
    (ditOwn .discarded true ∗ (Pre ∗ ditOwn .discarded true))
  sep_perm

/-- Any `.varTime` `Op.isaRaw` (e.g., `fdivF64`) fails closed to `⌜False⌝` in V5 traced WP. -/
theorem arm64WpTracedOps_isaRaw_varTime_failClosed {id : RawId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp}
    {eff : RawEffect} {retTys : List Ty}
    (hTbl : arm64RawTable id = some (eff, .varTime, retTys)) :
    wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit
      (.isaRaw id argVars :: rest) env tr k ⊢ ⌜False⌝ :=
  wpTracedOps_isaRaw_varTime_failClosed (T := arm64TracedArch) (id := id) (eff := eff) (retTys := retTys)
    (by simpa [arm64V4Arch_rawTable] using hTbl)

/-- Step an unconditional branch terminator `Term.br` with zero trace change. -/
theorem arm64WpTracedTerm_br {blkId tgt : BlockId} {argVars : List VarId}
    {jump : BlockId → List Val → List _root_.Arm64.Effect → SepProp}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {env : List Val} {tr : List _root_.Arm64.Effect} {Pre : SepProp}
    (hCont : Pre ⊢ jump tgt (envGetList env argVars) tr) :
    Pre ⊢ wpTracedTerm arm64TracedArch envCtx callRec callInd blkId jump post tailPost
      (.br tgt argVars) env tr :=
  wpTracedTerm_br (T := arm64TracedArch) rfl hCont

/-- Step a conditional branch terminator `Term.condBr` under `ditOwn .discarded true`, appending
    `[.pc blkId.toBitVec64, .pc (if taken then 1 else 0)]` to `tr` while preserving persistent
    `ditOwn .discarded true`. -/
theorem arm64WpTracedTerm_condBr_dit {blkId tBlk fBlk : BlockId} {condVar : VarId}
    {tArgs fArgs : List VarId}
    {jump : BlockId → List Val → List _root_.Arm64.Effect → SepProp}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {env : List Val} {tr : List _root_.Arm64.Effect} {taken : Bool} {Pre : SepProp}
    (hCond : (envGet env condVar).asBool = taken)
    (hCont : (Pre ∗ ditOwn .discarded true) ⊢
      (if taken = true then
         jump tBlk (envGetList env tArgs)
           (tr ++ [.pc (BitVec.ofNat 64 blkId), .pc (if taken then 1#64 else 0#64)])
       else
         jump fBlk (envGetList env fArgs)
           (tr ++ [.pc (BitVec.ofNat 64 blkId), .pc (if taken then 1#64 else 0#64)]))) :
    (Pre ∗ ditOwn .discarded true) ⊢
      wpTracedTerm arm64TracedArch envCtx callRec callInd blkId jump post tailPost
        (.condBr condVar tBlk tArgs fBlk fArgs) env tr := by
  refine wpTracedTerm_condBr (T := arm64TracedArch) hCond rfl rfl
    (effs := [.pc (BitVec.ofNat 64 blkId), .pc (if taken then 1#64 else 0#64)]) rfl ?_ hCont
  refine Entails.trans (sepConj_mono_right Pre ditOwn_dup_entails) ?_
  change (Pre ∗ ditOwn .discarded true ∗ ditOwn .discarded true) ⊢
    (ditOwn .discarded true ∗ (Pre ∗ ditOwn .discarded true))
  sep_perm

/-- Step a return terminator `Term.ret` with zero trace change. -/
theorem arm64WpTracedTerm_ret {blkId : BlockId} {retVars : List VarId}
    {jump : BlockId → List Val → List _root_.Arm64.Effect → SepProp}
    {post tailPost : List Val → List _root_.Arm64.Effect → SepProp}
    {env : List Val} {tr : List _root_.Arm64.Effect} {Pre : SepProp}
    (hCont : Pre ⊢ post (envGetList env retVars) tr) :
    Pre ⊢ wpTracedTerm arm64TracedArch envCtx callRec callInd blkId jump post tailPost
      (.ret retVars) env tr :=
  wpTracedTerm_ret (T := arm64TracedArch) rfl hCont

end Arm64TracedSteps

/-! ## 3. Sound, Inhabited Traced Lowering Certificate (`Arm64FnLowerSoundTraced`) -/

/-- Sound, inhabited trace-threaded lowering certificate for a V4/V5 function `fn` compiled to
    AArch64 machine code at `entry` under ABI signature `sig` and persistent context `ctx`.

    `ReachesEff` explicitly owns exclusive `ctTraceOwn ct0` and persistent `ditOwn .discarded true`
    in its precondition and produces `∃ₛ delta, ctTraceOwn (ct0 ++ hwTrace delta) ∗
    ditOwn .discarded true ∗ (post ... delta ∨ₛ tailPost ... delta)` in its postcondition, where
    `delta` is the exact IR-level `List Effect` accumulated by `wpTracedFn` starting from `[]` and
    `hwTrace` is a pure, secret-independent compiler from IR trace deltas to hardware AArch64
    trace deltas. -/
@[expose] def Arm64FnLowerSoundTraced
    (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (ctx : SepProp) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (callRec : TracedCallHandler SepProp AsmCore.RegWidth)
    (callInd : TracedCallIndEnv SepProp AsmCore.RegWidth)
    (entry : BitVec 64) (sig : CallSig)
    (abPred : (AllocaId → BitVec 64) → Prop)
    (hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect)
    (fn : V4Fn) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat) (ct0 : List _root_.Arm64.Effect)
    (P : SepProp)
    (post tailPost : List Val → List _root_.Arm64.Effect → SepProp),
    rb.sp.toNat % 16 = 0 →
    sig.stackNeed ≤ cap →
    (∀ ab : AllocaId → BitVec 64, abPred ab →
      (ctx ∗ ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ P) ⊢
        wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab
          (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ post rets delta))
          (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ tailPost rets delta))
          onExit ((sig.readArgs rb).map ctAbiValToV4Val) []) →
    ReachesEff onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ P)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor sig.flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ∃ₛ delta : List _root_.Arm64.Effect,
            ctTraceOwn (ct0 ++ hwTrace delta) ∗
            ditOwn .discarded true ∗
            (post ((sig.readRets rb').map ctAbiValToV4Val) delta ∨ₛ
              tailPost ((sig.readRets rb').map ctAbiValToV4Val) delta))

/-- Strengthen the persistent context assumed by `Arm64FnLowerSoundTraced` (`ctx2 ⊢ ctx1`). -/
theorem Arm64FnLowerSoundTraced.weaken_ctx
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx1 ctx2 : SepProp} [SepPersistent ctx2]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn}
    (hCtx : ctx2 ⊢ ctx1)
    (hLo : Arm64FnLowerSoundTraced onExit ctx1 envCtx cfg callRec callInd entry sig abPred hwTrace fn) :
    Arm64FnLowerSoundTraced onExit ctx2 envCtx cfg callRec callInd entry sig abPred hwTrace fn := by
  intro rb cap ct0 P post tailPost hsp hcap hWp
  have hReach := hLo rb cap ct0 (ctx2 ∗ P) post tailPost hsp hcap fun ab hab =>
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_elim_right ctx1 _) (hWp ab hab))
  have hDup : ctx2 ⊢ (ctx1 ∗ ctx2) :=
    Entails.trans (Entails.of_eq (pers_dup ctx2)) (sepConj_mono hCtx (Entails.refl ctx2))
  exact ReachesEff.conseq
    (Entails.trans (sepConj_mono hDup (Entails.refl _)) (by sep_perm))
    hReach (fun _ => Entails.refl _)

/-! ## 4. Multi-Function V5 Traced Program Linking (`Arm64ProgLinkedTraced`, `prog_link_sound_traced`) -/

/-- Lift a `V4TracedCallSpec` at starting hardware trace `ct0` to an ABI V2 `CallSpec` owning
    `ctTraceOwn ct0 ∗ ditOwn .discarded true` in precondition and producing
    `∃ₛ delta, ctTraceOwn (ct0 ++ delta) ∗ ditOwn .discarded true ∗ spec.post ... delta` in post. -/
@[expose] def v4TracedCallSpecToCallSpec (sig : CallSig) (ct0 : List _root_.Arm64.Effect)
    (spec : V4TracedCallSpec SepProp AsmCore.RegWidth) : CallSpec where
  sig := sig
  pre := fun args =>
    ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ spec.pre (args.map ctAbiValToV4Val)
  post := fun args rets =>
    ∃ₛ delta : List _root_.Arm64.Effect,
      ctTraceOwn (ct0 ++ delta) ∗ ditOwn .discarded true ∗
      spec.post (args.map ctAbiValToV4Val) (rets.map ctAbiValToV4Val) delta

/-- Machine-level trace-threaded call handler linking `wpTracedProgCall` to `ReachesEff`.
    At any hardware trace `ctCur`, calling `sym` advances `ctTraceOwn ctCur` by the exact
    hardware delta `deltaHw` produced by `sym` (satisfying the per-symbol shape invariant
    `traceInv sym deltaHw`) and passes `tr ++ deltaHw` to continuation `k`. -/
@[expose] def machCallWpTraced
    (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx)
    (stackOf : SymId → Nat) (flavor : AbiFlavor)
    (traceInv : SymId → List _root_.Arm64.Effect → Prop := fun _ _ => True) :
    TracedCallHandler SepProp AsmCore.RegWidth :=
  fun sym ccId args tr k =>
    ∃ₛ P_pre : SepProp,
      ⌜∀ (cc : CallConv Arm64Loc) (sig : CallSig),
        ext.callConvs.lookup ccId = some cc →
        callConvToCallSig? cc (stackOf sym) flavor = some sig →
        ∀ (rb : MachineRegs) (cap : Nat) (ctCur : List _root_.Arm64.Effect),
          rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap →
          (sig.readArgs rb).map ctAbiValToV4Val = args →
          ReachesEff onExit (ext.symAddr sym)
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ P_pre)
            (fun pc' =>
              ⌜pc' = rb.x30⌝ ∗
              ∃ₛ rb' : MachineRegs,
                ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb.sp cap ∗
                ∃ₛ deltaHw : List _root_.Arm64.Effect,
                  ⌜traceInv sym deltaHw⌝ ∗
                  ctTraceOwn (ctCur ++ deltaHw) ∗
                  ditOwn .discarded true ∗
                  k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw))⌝ ∗
      P_pre

section TracedProgLinkHelpers

variable {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
  {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
  {traceInv : SymId → List _root_.Arm64.Effect → Prop}

/-- Monotonicity of `machCallWpTraced` in its continuation. -/
theorem machCallWpTraced_mono :
    TracedCallHandlerMono arm64V4Arch.logic
      (machCallWpTraced onExit ctx ext stackOf flavor traceInv) := by
  intro sym ccId args tr k1 k2 hk
  unfold machCallWpTraced
  refine sepExists_elim fun P_pre => pure_sepConj_elim_left fun hReach => ?_
  refine Entails.trans ?_ (sepExists_intro _ P_pre)
  refine pure_sepConj_intro_left (fun cc sig hL hS rb cap ctCur hsp hcap hArgs => ?_) (Entails.refl P_pre)
  refine ReachesEff.conseq (Entails.refl _) (hReach cc sig hL hS rb cap ctCur hsp hcap hArgs) (fun pc' => ?_)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepExists_mono fun deltaHw => ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hk _ _)))

private theorem machCallWpTraced_intro {sym : SymId} {ccId : CallConvId} {args : List Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp}
    (P_pre : SepProp)
    (h : ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ∀ (rb : MachineRegs) (cap : Nat) (ctCur : List _root_.Arm64.Effect),
        rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap →
        (sig.readArgs rb).map ctAbiValToV4Val = args →
        ReachesEff onExit (ext.symAddr sym)
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ P_pre)
          (fun pc' =>
            ⌜pc' = rb.x30⌝ ∗
            ∃ₛ rb' : MachineRegs,
              ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗
              ∃ₛ deltaHw : List _root_.Arm64.Effect,
                ⌜traceInv sym deltaHw⌝ ∗
                ctTraceOwn (ctCur ++ deltaHw) ∗
                ditOwn .discarded true ∗
                k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw))) :
    P_pre ⊢ machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k := by
  unfold machCallWpTraced
  refine Entails.trans ?_ (sepExists_intro _ P_pre)
  exact pure_sepConj_intro_left h (Entails.refl P_pre)

/-- Unpack `machCallWpTraced` into a concrete `ReachesEff` machine call at `ext.symAddr sym`. -/
theorem reachesEff_of_machCallWpTraced {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp}
    {rb : MachineRegs} {cap : Nat} {ctCur : List _root_.Arm64.Effect}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    ReachesEff onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
        machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId
          ((sig.readArgs rb).map ctAbiValToV4Val) tr k)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ∃ₛ deltaHw : List _root_.Arm64.Effect,
            ⌜traceInv sym deltaHw⌝ ∗
            ctTraceOwn (ctCur ++ deltaHw) ∗
            ditOwn .discarded true ∗
            k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw)) := by
  unfold machCallWpTraced
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
        ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ P_pre)) := by
    intro Φ
    have hAssoc :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) =
        ((∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true)) := by
      sep_perm
    rw [hAssoc, sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre)
    sep_perm
  exact ReachesEff.conseq (hPull _)
    (ReachesEff.exists_left fun _ => ReachesEff.pure_left fun hR =>
      hR cc sig hLookup hSig rb cap ctCur hsp hcap rfl)
    (fun _ => Entails.refl _)

private theorem machCallWpTraced_bupd (sym : SymId) (ccId : CallConvId) (args : List Val)
    (tr : List _root_.Arm64.Effect) (k : List Val → List _root_.Arm64.Effect → SepProp) :
    |==> machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k ⊢
      machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k :=
  machCallWpTraced_intro _ fun cc sig hLookup hSig rb cap ctCur hsp hcap hArgs => by
    have hPush :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          |==> machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k) ⊢
        |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k) := by
      let Pref : SepProp := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true
      have h1 : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          |==> machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k) ⊢
          (Pref ∗ |==> machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k) := by
        dsimp only [Pref]; sep_perm
      refine Entails.trans h1 (Entails.trans (AtomSep.bupd_frame_l Pref _) (AtomSep.bupd_mono ?_))
      dsimp only [Pref]; sep_perm
    refine ReachesEff.bupd_left hPush ?_
    rw [← hArgs]
    exact reachesEff_of_machCallWpTraced hLookup hSig hsp hcap

private theorem machCallWpTraced_elim_uninit (sym : SymId) (ccId : CallConvId) (args : List Val)
    (tr : List _root_.Arm64.Effect) (k : List Val → List _root_.Arm64.Effect → SepProp)
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k) :
    (ptsToUninit addr len ∗ R) ⊢
      machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k :=
  machCallWpTraced_intro (ptsToUninit addr len ∗ R) fun cc sig hLookup hSig rb cap ctCur hsp hcap hArgs => by
    refine ReachesEff.conseq (by sep_perm :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          (ptsToUninit addr len ∗ R)) ⊢
        (ptsToUninit addr len ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ R)))
      ?_ (fun _ => Entails.refl _)
    refine reachesEff_materialize_uninit addr len fun bs hbs => ?_
    refine ReachesEff.conseq (by sep_perm :
        (ptsTo addr .full bs ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ R)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ctCur ∗ ditOwn .discarded true ∗
          (ptsTo addr .full bs ∗ R)))
      ?_ (fun _ => Entails.refl _)
    refine ReachesEff.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (h bs hbs))))))
      ?_ (fun _ => Entails.refl _)
    rw [← hArgs]
    exact reachesEff_of_machCallWpTraced hLookup hSig hsp hcap

private theorem ext_step_to_machCallWpTraced [SepPersistent ctx]
    {sym : SymId} {ccId : CallConvId} {args : List Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp}
    {spec : V4TracedCallSpec SepProp AsmCore.RegWidth}
    (hExtFn : ∀ (cc : CallConv Arm64Loc) (sig : CallSig) (ctCur : List _root_.Arm64.Effect),
      ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecEffAt onExit (ext.symAddr sym) (v4TracedCallSpecToCallSpec sig ctCur spec))
    (hExtInv : ∀ rets delta, spec.post args rets delta ⊢ ⌜traceInv sym delta⌝ ∗ spec.post args rets delta) :
    (spec.pre args ∗
      ∀ₛ rets : List Val, ∀ₛ delta : List _root_.Arm64.Effect,
        spec.post args rets delta -∗ k rets (tr ++ delta)) ⊢
      machCallWpTraced onExit ctx ext stackOf flavor traceInv sym ccId args tr k :=
  machCallWpTraced_intro _ fun cc sig hLookup hSig rb cap ctCur hsp hcap hArgs => by
    have hFlav := callConvToCallSig?_flavor_traced hSig
    have hStackEq := callConvToCallSig?_stackNeed_traced hSig
    have hCall := fnSpecEffAt_elim (onExit := onExit) (entry := ext.symAddr sym)
      (spec := v4TracedCallSpecToCallSpec sig ctCur spec) rb cap hsp
      (by dsimp only [v4TracedCallSpecToCallSpec]; simpa [hStackEq] using hcap)
    have hWithCtx : ReachesEff onExit (ext.symAddr sym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ctTraceOwn ctCur ∗ ditOwn .discarded true ∗ spec.pre ((sig.readArgs rb).map ctAbiValToV4Val))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor sig.flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            ∃ₛ delta : List _root_.Arm64.Effect,
              ctTraceOwn (ctCur ++ delta) ∗ ditOwn .discarded true ∗
              spec.post ((sig.readArgs rb).map ctAbiValToV4Val)
                ((sig.readRets rb').map ctAbiValToV4Val) delta) :=
      ReachesEff.conseq
        (sepConj_mono_left _ (hExtFn cc sig ctCur hLookup hSig))
        hCall (fun _ => Entails.refl _)
    rw [hFlav, hArgs] at hWithCtx
    let W : SepProp := ∀ₛ rets : List Val, ∀ₛ delta : List _root_.Arm64.Effect,
      spec.post args rets delta -∗ k rets (tr ++ delta)
    have hFramed := ReachesEff.frame W hWithCtx
    refine ReachesEff.conseq (by sep_perm) hFramed (fun pc' => ?_)
    have hStep1 :
        ((⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            ∃ₛ delta : List _root_.Arm64.Effect,
              ctTraceOwn (ctCur ++ delta) ∗ ditOwn .discarded true ∗
              spec.post args ((sig.readRets rb').map ctAbiValToV4Val) delta) ∗ W) ⊢
        (⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            ∃ₛ deltaHw : List _root_.Arm64.Effect,
              ⌜traceInv sym deltaHw⌝ ∗
              ctTraceOwn (ctCur ++ deltaHw) ∗ ditOwn .discarded true ∗
              k ((sig.readRets rb').map ctAbiValToV4Val) (tr ++ deltaHw)) := by
      rw [sepConj_assoc]
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun delta => Entails.trans ?_ (sepExists_intro _ delta)
      refine Entails.trans (sepConj_mono_left W
        (sepConj_mono_right _ (sepConj_mono_right _ (hExtInv ((sig.readRets rb').map ctAbiValToV4Val) delta)))) ?_
      refine Entails.trans (by sep_perm :
          ((ctTraceOwn (ctCur ++ delta) ∗ ditOwn .discarded true ∗
              ⌜traceInv sym delta⌝ ∗ spec.post args ((sig.readRets rb').map ctAbiValToV4Val) delta) ∗ W) ⊢
          (⌜traceInv sym delta⌝ ∗ ctTraceOwn (ctCur ++ delta) ∗ ditOwn .discarded true ∗
            (spec.post args ((sig.readRets rb').map ctAbiValToV4Val) delta ∗ W))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans
        (sepConj_mono_right _
          (Entails.trans (sepForall_elim _ ((sig.readRets rb').map ctAbiValToV4Val))
            (sepForall_elim _ delta))) ?_
      exact sepImp_mp_symm _ _
    exact hStep1

end TracedProgLinkHelpers

/-- Whole-program trace-threaded machine linking witness for a multi-function `MidProg`.
    Connects external `extCalls` to `FnSpecEffAt` and every internal `MidFn` to an inhabited
    `Arm64FnLowerSoundTraced` certificate parameterized by `machCallWpTraced`, with an optional
    per-symbol hardware trace shape invariant `traceInv` enabling multi-call sequential `BL`
    trace compilation.

    **Scope notes**:
    - Indirect calls (`extInd`) are passed through to each function's `Arm64FnLowerSoundTraced`
      without additional program-level linking; callers using indirect calls must discharge them
      within `fnLower` (for pure direct-call programs, `extInd := TracedCallIndEnv.empty`).
    - Syscalls emit `.svcObs nr args` at the IR level, whereas hardware `SVC` instructions also
      emit full kernel-boundary effects beyond `.svcObs`; any function invoking syscalls must
      account for the exact hardware trace delta inside its `hwCompileOf` and `fnLower` proof. -/
structure Arm64ProgLinkedTraced
    (onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop)
    (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg)
    (hwCompileOf : SymId → List _root_.Arm64.Effect → List _root_.Arm64.Effect)
    (envCtx : Arm64EnvCtx)
    (extCalls : TracedCallEnv SepProp AsmCore.RegWidth)
    (extInd : TracedCallIndEnv SepProp AsmCore.RegWidth)
    (cfg : Arm64CallCfg)
    (stackOf : SymId → Nat)
    (flavor : AbiFlavor := .sysv)
    (traceInv : SymId → List _root_.Arm64.Effect → Prop := fun _ _ => True) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig)
      (spec : V4TracedCallSpec SepProp AsmCore.RegWidth) (ctCur : List _root_.Arm64.Effect),
      P.fns sym = none → extCalls sym ccId spec →
      envCtx.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecEffAt onExit (envCtx.symAddr sym) (v4TracedCallSpecToCallSpec sig ctCur spec)
  extTraceInv :
    ∀ (sym : SymId) (ccId : CallConvId) (spec : V4TracedCallSpec SepProp AsmCore.RegWidth)
      (args rets : List Val) (delta : List _root_.Arm64.Effect),
      P.fns sym = none → extCalls sym ccId spec →
      spec.post args rets delta ⊢ ⌜traceInv sym delta⌝ ∗ spec.post args rets delta
  fnTraceInv :
    ∀ (sym : SymId) (mf : MidFn) (delta : List _root_.Arm64.Effect),
      P.fns sym = some mf → traceInv sym (hwCompileOf sym delta)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (sig : CallSig),
      P.fns sym = some mf →
      envCtx.callConvs.lookup mf.cc = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      Arm64FnLowerSoundTraced onExit ctx envCtx cfg
        (machCallWpTraced onExit ctx envCtx stackOf flavor traceInv) extInd
        (envCtx.symAddr sym) sig mf.abPred (hwCompileOf sym) mf.fn

/-- Multi-function trace-threaded program linking soundness theorem:
    every `wpTracedProgCall` proof over a linked `MidProg` lowers soundly to `machCallWpTraced`
    (and hence `ReachesEff` with exact `ctTraceOwn` advancement). -/
theorem prog_link_sound_traced
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg}
    {hwCompileOf : SymId → List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {envCtx : Arm64EnvCtx}
    {extCalls : TracedCallEnv SepProp AsmCore.RegWidth}
    {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {cfg : Arm64CallCfg}
    {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {traceInv : SymId → List _root_.Arm64.Effect → Prop}
    (hLinked : Arm64ProgLinkedTraced onExit ctx P hwCompileOf envCtx extCalls extInd cfg stackOf flavor traceInv) :
    TracedCallHandlerLe arm64V4Arch.logic
      (wpTracedProgCall arm64TracedArch P hwCompileOf envCtx extCalls extInd cfg onExit)
      (machCallWpTraced onExit ctx envCtx stackOf flavor traceInv) := by
  refine wpTracedProgCall_ind (T := arm64TracedArch)
    (machCallWpTraced onExit ctx envCtx stackOf flavor traceInv)
    machCallWpTraced_mono fun sym ccId args tr k => ?_
  change wpTracedProgCallStep arm64TracedArch P hwCompileOf envCtx extCalls extInd cfg onExit
      (machCallWpTraced onExit ctx envCtx stackOf flavor traceInv) sym ccId args tr k ⊢
    machCallWpTraced onExit ctx envCtx stackOf flavor traceInv sym ccId args tr k
  unfold wpTracedProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_
    (machCallWpTraced_bupd sym ccId args tr k)
    (machCallWpTraced_elim_uninit sym ccId args tr k)
  cases hF : P.fns sym with
  | none =>
      unfold extTracedCallHandler
      refine sepExists_elim fun spec => pure_sepConj_elim_left fun hExt => ?_
      exact ext_step_to_machCallWpTraced
        (fun cc sig ctCur hL hS => hLinked.extSound sym ccId cc sig spec ctCur hF hExt hL hS)
        (fun rets delta => hLinked.extTraceInv sym ccId spec args rets delta hF hExt)
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_
      subst hCcEq
      refine machCallWpTraced_intro _ fun cc sig hLookup hSig rb cap ctCur hsp hcap hArgs => ?_
      have hFlav := callConvToCallSig?_flavor_traced hSig
      have hStackEq : sig.stackNeed = stackOf sym := by
        unfold callConvToCallSig? at hSig
        cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
          cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
          simp [hA, hR, callConvToCallSigAux] at hSig
        subst hSig; rfl
      have hLo := hLinked.fnLower sym mf cc sig hF hLookup hSig
      let tr' : List _root_.Arm64.Effect := tr
      have hReach := hLo rb cap ctCur
        (∀ₛ ab : AllocaId → BitVec 64,
          ⌜mf.abPred ab⌝ -∗
            midAllocaRes arm64V4Arch.logic mf.fn.allocas ab -∗
              wpTracedFn arm64TracedArch envCtx cfg
                (machCallWpTraced onExit ctx envCtx stackOf flavor traceInv) extInd mf.fn ab
                (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab ∗
                  k rets (tr' ++ hwCompileOf sym delta)))
                (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab ∗
                  k rets (tr' ++ hwCompileOf sym delta)))
                onExit args [])
        (fun rets delta => k rets (tr' ++ hwCompileOf sym delta))
        (fun rets delta => k rets (tr' ++ hwCompileOf sym delta))
        hsp (by simpa [hStackEq] using hcap)
        (fun ab hab => by
          rw [hArgs]
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          refine Entails.trans (sepConj_elim_right (ditOwn .discarded true) _) ?_
          refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ ab)) ?_
          refine Entails.trans (sepConj_mono_right _
            (Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) (sepImp_mp_symm _ _))) ?_
          exact sepImp_mp_symm _ _)
      rw [hFlav] at hReach
      refine ReachesEff.conseq (Entails.refl _) hReach (fun pc' => ?_)
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun delta => Entails.trans ?_ (sepExists_intro _ (hwCompileOf sym delta))
      refine pure_sepConj_intro_left (hLinked.fnTraceInv sym mf delta hF) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-! ## 5. 1-Line Exports to `FnSpecEffAt`, `CtFnSpecAt`, `Arm64CtWitness`, & Whole-ELF Adequacy -/

/-- Lift a single-function trace-threaded `wpTracedFn` proof together with an inhabited
    `Arm64FnLowerSoundTraced` certificate directly to `FnSpecEffAt` with `CallSpec.withCt`. -/
theorem fnSpecEffAt_of_wpTracedFn
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn} {spec : CallSpec}
    {ct0 irDelta : List _root_.Arm64.Effect}
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry spec.sig abPred hwTrace fn)
    (hWp : ∀ (args : List AbiVal) (ab : AllocaId → BitVec 64),
      args.length = spec.sig.argLocs.length → abPred ab →
      (ctx ∗ ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ spec.pre args) ⊢
        wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab
          (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
            ⌜delta = irDelta⌝ ∗ spec.post args (rets.map ctV4ValToAbiVal)))
          (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
            ⌜delta = irDelta⌝ ∗ spec.post args (rets.map ctV4ValToAbiVal)))
          onExit (args.map ctAbiValToV4Val) []) :
    ctx ⊢ FnSpecEffAt onExit entry (CallSpec.withCt spec ct0 (hwTrace irDelta)) := by
  apply fnSpecEffAt_intro
  intro rb cap hsp hcap
  dsimp only [CallSpec.withCt]
  have hReach := hLower rb cap ct0 (spec.pre (spec.sig.readArgs rb))
    (fun rets delta => ⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal))
    (fun rets delta => ⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal))
    hsp hcap (fun ab hab => hWp (spec.sig.readArgs rb) ab (by simp) hab)
  have hMapId : ∀ rb' : MachineRegs,
      ((spec.sig.readRets rb').map ctAbiValToV4Val).map ctV4ValToAbiVal =
        spec.sig.readRets rb' := fun rb' => by
    simp [List.map_map, Function.comp_def]
  refine ReachesEff.conseq (by sep_perm) hReach (fun pc' => ?_)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepExists_elim fun delta => ?_
  have hOr :
      ((⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb)
          (((spec.sig.readRets rb').map ctAbiValToV4Val).map ctV4ValToAbiVal)) ∨ₛ
        (⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb)
          (((spec.sig.readRets rb').map ctAbiValToV4Val).map ctV4ValToAbiVal))) ⊢
      (⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')) := by
    rw [hMapId rb']
    exact sepOr_elim (Entails.refl _) (Entails.refl _)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hOr)) ?_
  have hPerm :
      (ctTraceOwn (ct0 ++ hwTrace delta) ∗ ditOwn .discarded true ∗
        ⌜delta = irDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')) ⊢
      (⌜delta = irDelta⌝ ∗
        (spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗
          ctTraceOwn (ct0 ++ hwTrace delta) ∗ ditOwn .discarded true)) := by
    sep_perm
  refine Entails.trans hPerm (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  exact Entails.refl _

/-- Lift a single-function existential family of trace-threaded `wpTracedFn` proofs
    (`∀ pub, ∃ irDelta, ∀ sec, ...`) directly to `CtFnSpecAt`. -/
theorem ctFnSpecAt_of_wpTracedFn {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp AsmCore.RegWidth}
    {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {entry : BitVec 64} {sig : CallSig}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {fn : V4Fn} {spec : Pub → Sec → CallSpec}
    (hSig : ∀ pub sec, (spec pub sec).sig = sig)
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry sig abPred hwTrace fn)
    (hWp : ∀ pub : Pub, ∃ irDelta : List _root_.Arm64.Effect,
      ∀ (sec : Sec) (args : List AbiVal) (ab : AllocaId → BitVec 64),
        args.length = sig.argLocs.length → abPred ab →
        (ctx ∗ ditOwn .discarded true ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
          (spec pub sec).pre args) ⊢
          wpTracedFn arm64TracedArch envCtx cfg callRec callInd fn ab
            (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              ⌜delta = irDelta⌝ ∗ (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
            (fun rets delta => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              ⌜delta = irDelta⌝ ∗ (spec pub sec).post args (rets.map ctV4ValToAbiVal)))
            onExit (args.map ctAbiValToV4Val) []) :
    ctx ⊢ CtFnSpecAt onExit entry (fun pub sec ct0 ctDelta => CallSpec.withCt (spec pub sec) ct0 ctDelta) := by
  apply ctFnSpecAt_intro
  intro pub
  obtain ⟨irDelta, hPub⟩ := hWp pub
  refine ⟨hwTrace irDelta, fun sec ct0 => ?_⟩
  have hSigEq := hSig pub sec
  exact fnSpecEffAt_of_wpTracedFn (hSigEq ▸ hLower)
    (fun args ab hlen hab => hPub sec args ab (by simpa [hSigEq] using hlen) hab)

/-- Lift a multi-function `wpTracedProgCall` proof over `Arm64ProgLinkedTraced` (with `ctx` in
    precondition) directly to `FnSpecEffAt` with `CallSpec.withCt`. -/
theorem fnSpecEffAt_of_wpTracedProgCall_ctx
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg}
    {hwCompileOf : SymId → List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {envCtx : Arm64EnvCtx}
    {extCalls : TracedCallEnv SepProp AsmCore.RegWidth}
    {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {cfg : Arm64CallCfg} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {traceInv : SymId → List _root_.Arm64.Effect → Prop}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {spec : CallSpec} {ct0 ctDelta : List _root_.Arm64.Effect}
    (hLinked : Arm64ProgLinkedTraced onExit ctx P hwCompileOf envCtx extCalls extInd cfg stackOf flavor traceInv)
    (hLookup : envCtx.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some spec.sig)
    (hWp : ∀ args : List AbiVal, args.length = spec.sig.argLocs.length →
      (ctx ∗ ditOwn .discarded true ∗ spec.pre args) ⊢
        wpTracedProgCall arm64TracedArch P hwCompileOf envCtx extCalls extInd cfg onExit
          sym ccId (args.map ctAbiValToV4Val) []
          (fun rets delta => ⌜delta = ctDelta⌝ ∗ spec.post args (rets.map ctV4ValToAbiVal))) :
    ctx ⊢ FnSpecEffAt onExit (envCtx.symAddr sym) (CallSpec.withCt spec ct0 ctDelta) := by
  have hFlav := callConvToCallSig?_flavor_traced hSig
  have hStackEq := callConvToCallSig?_stackNeed_traced hSig
  have hMapId : ∀ rb' : MachineRegs,
      ((spec.sig.readRets rb').map ctAbiValToV4Val).map ctV4ValToAbiVal =
        spec.sig.readRets rb' := fun rb' => by
    simp [List.map_map, Function.comp_def]
  apply fnSpecEffAt_intro
  intro rb cap hsp hcap
  dsimp only [CallSpec.withCt] at hcap ⊢
  have hReach := reachesEff_of_machCallWpTraced (onExit := onExit) (ctx := ctx)
    (ext := envCtx) (stackOf := stackOf) (flavor := flavor) (traceInv := traceInv) (sym := sym) (ccId := ccId)
    (tr := []) (k := fun rets delta => ⌜delta = ctDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal))
    (rb := rb) (cap := cap) (ctCur := ct0) hLookup hSig hsp (by simpa [hStackEq] using hcap)
  have hCtxDup : ctx ⊢ (ctx ∗ ctx) := Entails.of_eq (pers_dup ctx)
  have hPre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (spec.pre (spec.sig.readArgs rb) ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
        machCallWpTraced onExit ctx envCtx stackOf flavor traceInv sym ccId
          ((spec.sig.readArgs rb).map ctAbiValToV4Val) []
          (fun rets delta => ⌜delta = ctDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (rets.map ctV4ValToAbiVal))) := by
    have hPre1 :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (spec.pre (spec.sig.readArgs rb) ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true)) ⊢
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (spec.pre (spec.sig.readArgs rb) ∗ ctTraceOwn ct0 ∗ (ditOwn .discarded true ∗ ditOwn .discarded true))) :=
      sepConj_mono hCtxDup
        (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ ditOwn_dup_entails))))
    refine Entails.trans hPre1 (Entails.trans (by sep_perm :
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (spec.pre (spec.sig.readArgs rb) ∗ ctTraceOwn ct0 ∗ (ditOwn .discarded true ∗ ditOwn .discarded true))) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗
          (ctx ∗ ditOwn .discarded true ∗ spec.pre (spec.sig.readArgs rb)))) ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    exact Entails.trans (hWp (spec.sig.readArgs rb) (by simp))
      (prog_link_sound_traced hLinked sym ccId _ [] _)
  refine ReachesEff.conseq hPre hReach (fun pc' => ?_)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  rw [hFlav]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepExists_elim fun deltaHw => pure_sepConj_elim_left fun _ => ?_
  simp only [List.nil_append, hMapId rb']
  have hPerm :
      (ctTraceOwn (ct0 ++ deltaHw) ∗ ditOwn .discarded true ∗
        ⌜deltaHw = ctDelta⌝ ∗ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')) ⊢
      (⌜deltaHw = ctDelta⌝ ∗
        (spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗
          ctTraceOwn (ct0 ++ deltaHw) ∗ ditOwn .discarded true)) := by
    sep_perm
  refine Entails.trans hPerm (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  exact Entails.refl _

/-- Lift an existential family of multi-function `wpTracedProgCall` proofs (`∀ pub, ∃ ctDelta,
    ∀ sec, ...`, with `ctx` in precondition) directly to `CtFnSpecAt`. -/
theorem ctFnSpecAt_of_wpTracedProgCall_ctx {Pub Sec : Type}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg}
    {hwCompileOf : SymId → List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    {envCtx : Arm64EnvCtx}
    {extCalls : TracedCallEnv SepProp AsmCore.RegWidth}
    {extInd : TracedCallIndEnv SepProp AsmCore.RegWidth}
    {cfg : Arm64CallCfg} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {traceInv : SymId → List _root_.Arm64.Effect → Prop}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : Pub → Sec → CallSpec}
    (hSigSpec : ∀ pub sec, (spec pub sec).sig = sig)
    (hLinked : Arm64ProgLinkedTraced onExit ctx P hwCompileOf envCtx extCalls extInd cfg stackOf flavor traceInv)
    (hLookup : envCtx.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ pub : Pub, ∃ ctDelta : List _root_.Arm64.Effect,
      ∀ (sec : Sec) (args : List AbiVal), args.length = sig.argLocs.length →
        (ctx ∗ ditOwn .discarded true ∗ (spec pub sec).pre args) ⊢
          wpTracedProgCall arm64TracedArch P hwCompileOf envCtx extCalls extInd cfg onExit
            sym ccId (args.map ctAbiValToV4Val) []
            (fun rets delta => ⌜delta = ctDelta⌝ ∗ (spec pub sec).post args (rets.map ctV4ValToAbiVal))) :
    ctx ⊢ CtFnSpecAt onExit (envCtx.symAddr sym)
      (fun pub sec ct0 ctDelta => CallSpec.withCt (spec pub sec) ct0 ctDelta) := by
  apply ctFnSpecAt_intro
  intro pub
  obtain ⟨ctDelta, hPub⟩ := hWp pub
  refine ⟨ctDelta, fun sec ct0 => ?_⟩
  have hSigEq := hSigSpec pub sec
  exact fnSpecEffAt_of_wpTracedProgCall_ctx hLinked hLookup (by simpa [hSigEq] using hSig)
    (fun args hlen => hPub sec args (by simpa [hSigEq] using hlen))

/-- Construct an `Arm64CtWitness` directly from a V5 pure public trace schedule `ctDeltaOf`
    with exact memory cost `AsmCore.memAccessBytes (ctDeltaOf pub)` (zero Shallow V4 dependencies). -/
@[expose] def Arm64CtWitness.ofV5Trace {Pub Sec : Type}
    (ctDeltaOf : Pub → List _root_.Arm64.Effect)
    (hClean : ∀ pub, ∃ t, AsmCore.ctTrace? (ctDeltaOf pub) = some t) :
    Arm64CtWitness Pub Sec where
  summary :=
    { summary := fun pub _ =>
        { params := []
          pre := fun _ _ _ => True
          post := fun _ _ _ _ _ _ => True
          consumed := []
          ctDelta := some (ctDeltaOf pub) }
      ctDelta := ctDeltaOf
      ctDelta_eq := fun _ _ => rfl
      ctDelta_clean := hClean }
  memCost := fun pub => AsmCore.memAccessBytes (ctDeltaOf pub)
  memCost_bound := fun _ => Nat.le_refl _

/-- Whole-ELF `ElfRunsTo (memAccessBytes tr = B inputs)` adequacy bridge for V5 traced proofs
    under `ctModeCtx`. -/
theorem elfRunsTo_memExact_of_v5_traced
    {elfBytes : List (BitVec 8)} {valid : AsmCore.Process.ProcessInputs → Prop}
    {post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop}
    {B : AsmCore.Process.ProcessInputs → Nat} {img : AsmCore.Process.ElfImage}
    (hparse : AsmCore.Process.ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ _root_.Arm64.USER_VA_LIMIT)
    (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
    (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, valid inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗
        (ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗
          memBoundCap (B inputs) ∗ memCredits (B inputs))) ⊢
        ExecAtEff
          (fun out tr => post inputs out ∧ AsmCore.memAccessBytes tr = B inputs)
          img.entry) :
    _root_.Arm64.Process.ElfRunsTo elfBytes valid post (fun _ _ => False) _root_.Arm64.Program.pureMem
      (fun inputs _ tr => AsmCore.memAccessBytes tr = B inputs) :=
  elfRunsTo_memExact_of_v4_traced hparse htop hrlim hload_ex hexec

end

end ProofLib.Arm64.V5
