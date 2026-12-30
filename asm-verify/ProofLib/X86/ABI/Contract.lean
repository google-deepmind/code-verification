/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.SysV
public import ProofLib.Core.V5.MidProg.Semantics
import ProofLib.X86.SymExec.StepShapes

/-!
# Canonical x86-64 Subroutine Contract & Uniform Lowering Judgment (`ProofLib.X86.ABI.Contract`)

- **Layer / Role**: Untrusted x86-64 ABI contract layer (`ProofLib.X86:Proof`, zero `Iris` and
  zero `Arm64` imports).
- **Design**:
  1. **ONE** canonical subroutine contract (`FnSpec`) backed directly by `V4CallSpec X86.SepProp`,
     `CallConv X86Loc`, and `stackNeed`, uniformly parameterized by `lm : LeakModel` and
     `tls : Option (BitVec 64)`;
  2. **ONE** address/placement-indexed machine soundness judgment (`FnSpecAt`) over `X86.Reaches`;
  3. **ONE** uniform lowering soundness judgment (`LowerCert`) connecting any `V4Fn` to machine
     execution at `entryAddr` under `envCtx`, `lm`, and `tls`;
  4. Compositional rules (`FnSpec.of_wpFnTerm`, `FnSpec.weaken`, `FnSpec.frame`, `FnSpec.bupd_pre`,
     and machine-level `call rel32` soundness `FnSpecAt.call_rel`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.ABI

open _root_.X86 (Reg64 X86Regs)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.Core.V5
open scoped X86.SepNotation

/-! ## 1. Canonical Subroutine Contract (`FnSpec`, `FnSpecAt`) -/

/-- Canonical x86-64 subroutine contract backed directly by `V4CallSpec X86.SepProp`,
    uniformly parameterized by `lm : LeakModel` and `tls : Option (BitVec 64)`. -/
structure FnSpec where
  cc        : CallConv X86Loc
  spec      : V4CallSpec X86.SepProp
  stackNeed : Nat
  lm        : LeakModel := .erased
  tls       : Option (BitVec 64) := none

/-- Frame an invariant `F` onto both precondition and postcondition of a `FnSpec`. -/
@[expose] def FnSpec.withFrame (s : FnSpec) (F : X86.SepProp) : FnSpec :=
  { s with
    spec :=
      { cc := s.spec.cc
        pre := fun args => s.spec.pre args ∗ F
        post := fun args rets => s.spec.post args rets ∗ F } }

/-- Replace the pre/post assertions (and optionally raise `stackNeed`) of a `FnSpec`. -/
@[expose] def FnSpec.withPrePost (s : FnSpec)
    (pre' : List Val → X86.SepProp) (post' : List Val → List Val → X86.SepProp)
    (stackNeed' : Nat := s.stackNeed) : FnSpec :=
  { s with
    stackNeed := stackNeed'
    spec := { cc := s.spec.cc, pre := pre', post := post' } }

/-- Raise the declared stack budget of a `FnSpec`. -/
@[expose] def FnSpec.withStackNeed (s : FnSpec) (stackNeed' : Nat) : FnSpec :=
  { s with stackNeed := stackNeed' }

/-- Placement/address-indexed machine soundness of `fnSpec` at `entryAddr` under code/data
    context `ctx` and execution configuration `runCfg`. -/
@[expose] def FnSpecAt (runCfg : X86.RunCfg) (entryAddr : BitVec 64)
    (ctx : X86.SepProp) (fnSpec : FnSpec) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    fnSpec.stackNeed ≤ cap →
    X86.Reaches runCfg entryAddr
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved fnSpec.cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))

/-! ## 2. Uniform Lowering Soundness Judgment (`LowerCert`) -/

/-- Single uniform lowering soundness judgment for an internal `V4Fn` at `entryAddr`:
    for any SysV entry state (`rsp % 16 = 8`, `df = false`, `stackNeed ≤ cap`), there exists an
    alloca base assignment `ab` satisfying `abPred ab` such that machine execution at `entryAddr`
    refines `wpFnTerm x86V4Arch lm envCtx (mkCallCfg tls) fn ab` with automatic alloca setup and
    reclamation. -/
@[expose] def LowerCert
    (runCfg : X86.RunCfg) (entryAddr : BitVec 64) (ctx : X86.SepProp)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (cc : CallConv X86Loc) (stackNeed : Nat)
    (lm : LeakModel) (tls : Option (BitVec 64))
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (post tailPost : List Val → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64, abPred ab ∧
      X86.Reaches runCfg entryAddr
        (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (midAllocaRes x86V4Arch.logic fn.allocas ab -∗
            uninitBupd x86V4Arch.logic
              (wpFnTerm x86V4Arch lm envCtx (mkCallCfg tls) fn ab
                (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ post rets))
                (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ tailPost rets))
                (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb))))
        (fun pc' =>
          ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Alias for `LowerCert` when reading specs as lowering soundness propositions. -/
abbrev LowerSound := @LowerCert

namespace LowerCert

theorem mono_stackNeed {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cc : CallConv X86Loc} {sn₁ sn₂ : Nat}
    {lm : LeakModel} {tls : Option (BitVec 64)}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hle : sn₁ ≤ sn₂)
    (h : LowerCert runCfg entryAddr ctx envCtx cc sn₁ lm tls abPred fn) :
    LowerCert runCfg entryAddr ctx envCtx cc sn₂ lm tls abPred fn :=
  fun rb retAddr cap post tailPost hsp hdf hcap =>
    h rb retAddr cap post tailPost hsp hdf (Nat.le_trans hle hcap)

theorem mono_ctx {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx ctx' : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cc : CallConv X86Loc} {stackNeed : Nat}
    {lm : LeakModel} {tls : Option (BitVec 64)}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hctx : ctx' ⊢ ctx)
    (h : LowerCert runCfg entryAddr ctx envCtx cc stackNeed lm tls abPred fn) :
    LowerCert runCfg entryAddr ctx' envCtx cc stackNeed lm tls abPred fn :=
  fun rb retAddr cap post tailPost hsp hdf hcap => by
    obtain ⟨ab, hab, hReach⟩ := h rb retAddr cap post tailPost hsp hdf hcap
    exact ⟨ab, hab, X86.Reaches.mono_pre (X86.sepConj_mono_left _ hctx) hReach⟩

theorem weaken_abPred {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cc : CallConv X86Loc} {stackNeed : Nat}
    {lm : LeakModel} {tls : Option (BitVec 64)}
    {abPred₁ abPred₂ : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (himp : ∀ ab, abPred₁ ab → abPred₂ ab)
    (h : LowerCert runCfg entryAddr ctx envCtx cc stackNeed lm tls abPred₁ fn) :
    LowerCert runCfg entryAddr ctx envCtx cc stackNeed lm tls abPred₂ fn :=
  fun rb retAddr cap post tailPost hsp hdf hcap => by
    obtain ⟨ab, hab, hReach⟩ := h rb retAddr cap post tailPost hsp hdf hcap
    exact ⟨ab, himp ab hab, hReach⟩

/-- Pull back a `ProofLib.X86.V4.X86EnvCtx` along `(symMap, ccMap)` for symbol relocation. -/
@[expose] def pullbackV4EnvCtx (envHi : ProofLib.X86.V4.X86EnvCtx)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId) :
    ProofLib.X86.V4.X86EnvCtx where
  symAddr s := envHi.symAddr (symMap s)
  calls s c spec := envHi.calls (symMap s) (ccMap c) spec
  callsInd tgt c spec := envHi.callsInd tgt (ccMap c) spec

/-- Relocate a `LowerCert` across symbol and calling-convention ID remapping. -/
theorem remapSyms {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envHi : ProofLib.X86.V4.X86EnvCtx} {cc : CallConv X86Loc} {stackNeed : Nat}
    {lm : LeakModel} {tls : Option (BitVec 64)}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (h : LowerCert runCfg entryAddr ctx (pullbackV4EnvCtx envHi symMap ccMap)
      cc stackNeed lm tls abPred fn) :
    LowerCert runCfg entryAddr ctx envHi cc stackNeed lm tls abPred
      (remapV4Fn symMap ccMap fn) :=
  fun rb retAddr cap post tailPost hsp hdf hcap => by
    obtain ⟨ab, hab, hReach⟩ := h rb retAddr cap post tailPost hsp hdf hcap
    refine ⟨ab, hab, X86.Reaches.mono_pre ?_ hReach⟩
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    refine X86.sepImp_intro (X86.Entails.trans (X86.sepImp_mp _ _) ?_)
    exact uninitBupd_mono x86V4Arch.logic
      (wpFnTerm_remapSyms x86V4Arch lm symMap ccMap envHi
        (pullbackV4EnvCtx envHi symMap ccMap) (mkCallCfg tls) fn ab _ _
        (fun o _ => runCfg.onExit o) (fun _ => rfl) (fun _ _ _ hC => hC)
        (fun _ _ _ hI => hI) (readCallConvArgs cc rb))

end LowerCert

/-! ## 3. Core `FnSpec` Soundness & Composition Rules -/

/-- Discharge `FnSpecAt` directly from a `LowerCert` and a `wpFnTerm` proof. -/
theorem FnSpec.of_wpFnTerm {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {fnSpec : FnSpec}
    (hCert : LowerCert runCfg entryAddr ctx envCtx fnSpec.cc fnSpec.stackNeed
      fnSpec.lm fnSpec.tls abPred fn)
    (hWp : ∀ (ab : AllocaId → BitVec 64) (args : List Val), abPred ab →
      (fnSpec.spec.pre args ∗ midAllocaRes x86V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm x86V4Arch fnSpec.lm envCtx (mkCallCfg fnSpec.tls) fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post args rets))
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post args rets))
          (fun o _ => runCfg.onExit o) args) :
    FnSpecAt runCfg entryAddr ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ :=
    hCert rb retAddr cap (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
      (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
  refine X86.Reaches.conseq ?_ ?_ hReach
  · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    exact X86.sepImp_intro
      (X86.Entails.trans (hWp ab (readCallConvArgs fnSpec.cc rb) hab)
        (uninitBupd_intro x86V4Arch.logic _))
  · intro pc'
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    exact X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl

/-- Variant of `FnSpec.of_wpFnTerm` supplying persistent `ctx` to the WP proof. -/
theorem FnSpec.of_wpFnTerm_ctx {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {fnSpec : FnSpec}
    (hCert : LowerCert runCfg entryAddr ctx envCtx fnSpec.cc fnSpec.stackNeed
      fnSpec.lm fnSpec.tls abPred fn)
    (hWp : ∀ (ab : AllocaId → BitVec 64) (args : List Val), abPred ab →
      (ctx ∗ fnSpec.spec.pre args ∗ midAllocaRes x86V4Arch.logic fn.allocas ab) ⊢
        wpFnTerm x86V4Arch fnSpec.lm envCtx (mkCallCfg fnSpec.tls) fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post args rets))
          (fun rets => |==> (midAllocaRes x86V4Arch.logic fn.allocas ab ∗ fnSpec.spec.post args rets))
          (fun o _ => runCfg.onExit o) args) :
    FnSpecAt runCfg entryAddr ctx fnSpec := by
  intro rb retAddr cap hsp hdf hcap
  obtain ⟨ab, hab, hReach⟩ :=
    hCert rb retAddr cap (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb))
      (fnSpec.spec.post (readCallConvArgs fnSpec.cc rb)) hsp hdf hcap
  refine X86.Reaches.conseq ?_ ?_ hReach
  · have hdup : ctx ⊢ (ctx ∗ ctx) := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
    refine X86.Entails.trans (by sep_perm :
      ((ctx ∗ ctx) ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ⊢
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        (ctx ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    refine X86.sepImp_intro ?_
    exact X86.Entails.trans (by sep_perm)
      (X86.Entails.trans (hWp ab (readCallConvArgs fnSpec.cc rb) hab)
        (uninitBupd_intro x86V4Arch.logic _))
  · intro pc'
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    exact X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl

/-- Consequence rule for `FnSpecAt`: strengthen precondition, weaken postcondition, and optionally
    raise `stackNeed`. -/
theorem FnSpec.weaken {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} {pre' : List Val → X86.SepProp} {post' : List Val → List Val → X86.SepProp}
    {stackNeed' : Nat}
    (hStack : s.stackNeed ≤ stackNeed')
    (hPre : ∀ args, pre' args ⊢ s.spec.pre args)
    (hPost : ∀ args rets, s.spec.post args rets ⊢ post' args rets)
    (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx (s.withPrePost pre' post' stackNeed') := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.conseq ?_ ?_ (hOk rb retAddr cap hsp hdf (Nat.le_trans hStack hcap))
  · exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hPre _))))))
  · intro pc'
    exact X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (hPost _ _)))))

/-- Frame an arbitrary resource `F : X86.SepProp` across a `FnSpecAt` contract. -/
theorem FnSpec.frame {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} (F : X86.SepProp) (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx (s.withFrame F) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [FnSpec.withFrame]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame F (hOk rb retAddr cap hsp hdf hcap))
  rw [X86.sepConj_comm _ F, ← X86.sepConj_assoc, X86.sepConj_comm F (⌜pc' = retAddr⌝),
      X86.sepConj_assoc]
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepConj_comm F, X86.sepExists_sepConj_left]
  exact X86.sepExists_mono fun rb' => by sep_perm

/-- Strengthen the persistent context `ctx` of a `FnSpecAt`. -/
theorem FnSpecAt.mono_ctx {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx ctx' : X86.SepProp}
    {s : FnSpec} (hctx : ctx' ⊢ ctx) (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx' s :=
  fun rb retAddr cap hsp hdf hcap =>
    X86.Reaches.mono_pre (X86.sepConj_mono_left _ hctx) (hOk rb retAddr cap hsp hdf hcap)

/-- Absorb a basic update modality `|==>` in a `FnSpecAt` precondition. -/
theorem FnSpecAt.bupd_pre {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx
      { s with spec := { s.spec with pre := fun args => |==> s.spec.pre args } } := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only
  refine X86.Reaches.bupd_left ?_ (hOk rb retAddr cap hsp hdf hcap)
  refine X86.Entails.trans
    (by sep_perm :
      _ ⊢ ((ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap) ∗
        |==> s.spec.pre (readCallConvArgs s.cc rb)))
    (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm)))

/-! ## 4. Machine-Level Relative `call` Composition (`FnSpecAt.call_rel`) -/

/-- Execute a relative `call rel32` instruction to a verified callee `FnSpecAt`, automatically
    carving the 8-byte return-address slot from `stackBytes` before entry and reclaiming it via
    `|==>` after `ret`. -/
theorem FnSpecAt.call_rel {runCfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callRel disp, bs.length))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pc + BitVec.ofNat 64 bs.length + disp) ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  -- Extract `cap ≤ 2 ^ 64` from `stackBytes` so callers need no manual bound.
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ hlen)))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  -- Carve the 8-byte return slot `[rsp - 8, rsp)` from `stackBytes`.
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ hSplit)))))) (by sep_perm)) ?_
  -- Step `call rel32`, pushing `nextRip` to `retSlot (rsp - 8) nextRip`.
  have hStep := X86.step_call_rel (cfg := runCfg) (pc := pc) (disp := disp) (bs := bs) (rb := rb)
    hext hpos hle15 hdec
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = nextRip + disp⌝ ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      change (((⌜pc1 = nextRip + disp⌝ ∗ X86.regsOwn rbEntry ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗ _) ⊢ _)
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  -- Invoke the callee contract at `nextRip + disp`.
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega)
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hCall)
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_))
    (X86.bupd_frame_l _ _)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr := hPres.rsp_eq
    rw [hRspEntry, BitVec.sub_add_cancel] at hr
    exact hr
  have hRejoin :
      (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ⊢
      |==> X86.stackBytes (rb.readReg64 .rsp) cap :=
    X86.retSlot_pop_join h8 h264
  refine X86.Entails.trans
    (by sep_perm :
      (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ⊢
      ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
        (X86.regsOwn rb' ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)

end ProofLib.X86.ABI

end
