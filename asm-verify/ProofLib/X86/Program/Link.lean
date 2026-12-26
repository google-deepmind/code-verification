/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.Core.V5.MidProg.Rules

/-!
# Direct ProofLib V5 Program Linking for x86-64 (`ProofLib.X86.Program.Link`)

- **Layer / Role**: Untrusted x86-64 V5 program linking layer (`ProofLib.X86:Proof`, zero `Iris`
  and zero `Arm64` imports).
- **Design**: One uniform `ProofLib.Core.V5.MidProg` linking layer directly targeting
  `ProofLib.X86.ABI.FnSpec` / `FnSpecAt`, uniformly parameterized over both `lm : LeakModel`
  (`.erased` and `.traced` constant-time) and `tls : Option (BitVec 64)`:
  1. `X86EnvCtx`: program environment holding symbol addresses, external call specs, calling
     conventions (`x86CallConvTable`), persistent code/data invariants `ctx`, stack budgets,
     and optional `FS` TLS base;
  2. `machCallWp` & `machEnvCtx`: machine-execution `CallHandler` over `X86.Reaches`;
  3. `X86LowerCert`: single uniform lowering soundness judgment for an internal `MidFn`;
  4. `X86ProgLinked` & `progLink_sound` (proved via `ProofLib.Core.V5.wpProgCall_ind`);
  5. `fnSpec_of_wpProgCall` / `fnSpec_of_wpProgCall_ctx` directly exporting verified `MidProg`
     functions as `ABI.FnSpecAt`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Program

open _root_.X86 (Reg64 X86Regs)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.Core.V5
open ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Program Environment (`X86EnvCtx`) -/

/-- Program-level x86-64 linking environment combining symbol addresses, external callee specs,
    calling-convention table, persistent code/data invariants `ctx`, per-symbol stack budgets,
    and optional `FS` TLS base `tls`. -/
structure X86EnvCtx where
  symAddr   : SymId → BitVec 64
  calls     : SymId → CallConvId → V4CallSpec X86.SepProp → Prop
  callsInd  : BitVec 64 → CallConvId → V4CallSpec X86.SepProp → Prop
  callConvs : CallConvTable X86Loc := x86CallConvTable
  ctx       : X86.SepProp
  ctxPers   : X86.SepPersistent ctx
  stackOf   : SymId → Nat
  tls       : Option (BitVec 64) := none

instance instSepPersistentEnvCtx (env : X86EnvCtx) : X86.SepPersistent env.ctx :=
  env.ctxPers

namespace X86EnvCtx

/-- Project `X86EnvCtx` to the underlying `ProofLib.X86.V4.X86EnvCtx` expected by `x86V4Arch`. -/
@[expose] def toV4 (env : X86EnvCtx) : ProofLib.X86.V4.X86EnvCtx where
  symAddr := env.symAddr
  calls := env.calls
  callsInd := env.callsInd

/-- Runtime `X86CallCfg` determined by `env.tls`. -/
@[expose] def callCfg (env : X86EnvCtx) : X86CallCfg :=
  mkCallCfg env.tls

/-- Package a `V4CallSpec` for symbol `sym` and convention `cc` into a canonical `ABI.FnSpec`. -/
@[expose] def mkFnSpec (env : X86EnvCtx) (lm : LeakModel) (sym : SymId)
    (cc : CallConv X86Loc) (spec : V4CallSpec X86.SepProp) : FnSpec where
  cc := cc
  spec := spec
  stackNeed := env.stackOf sym
  lm := lm
  tls := env.tls

/-- Extend `env` with one additional external callee contract. -/
@[expose] def withCall (env : X86EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec X86.SepProp) : X86EnvCtx :=
  { env with calls := fun s c sp => (s = sym ∧ c = cc ∧ sp = spec) ∨ env.calls s c sp }

@[simp] theorem withCall_self (env : X86EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec X86.SepProp) :
    (env.withCall sym cc spec).calls sym cc spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem withCall_prev {env : X86EnvCtx} {sym s : SymId} {cc c : CallConvId}
    {spec sp : V4CallSpec X86.SepProp} (h : env.calls s c sp) :
    (env.withCall sym cc spec).calls s c sp :=
  Or.inr h

end X86EnvCtx

/-! ## 2. Machine Call Handler (`machCallWp`, `machEnvCtx`) -/

/-- Machine-execution `CallHandler` over `X86.Reaches`, uniformly parameterized by `runCfg`,
    `lm : LeakModel`, and `env : X86EnvCtx` (including `env.tls` and `env.ctx`). -/
@[expose] def machCallWp (runCfg : X86.RunCfg) (lm : LeakModel) (env : X86EnvCtx) :
    CallHandler X86.SepProp :=
  fun sym ccId args k =>
    ∃ₛ P_pre : X86.SepProp,
      ⌜∀ (cc : CallConv X86Loc),
        env.callConvs.lookup ccId = some cc →
        ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
          X86.rspAlignedEntry (rb.readReg64 .rsp) →
          rb.rflags.df = false →
          env.stackOf sym ≤ cap →
          readCallConvArgs cc rb = args →
          X86.Reaches runCfg (env.symAddr sym)
            (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
              X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ P_pre)
            (fun pc' =>
              ⌜pc' = retAddr⌝ ∗
              ∃ₛ rb' : X86Regs,
                ⌜SysvPreserved cc rb rb'⌝ ∗
                X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap ∗
                k (readCallConvRets cc rb'))⌝ ∗
      P_pre

/-- Callee V4 environment backed directly by `machCallWp`. -/
@[expose] def machEnvCtx (runCfg : X86.RunCfg) (lm : LeakModel) (env : X86EnvCtx) :
    ProofLib.X86.V4.X86EnvCtx where
  symAddr := env.symAddr
  calls sym ccId spec :=
    ∀ args, spec.pre args ⊢ machCallWp runCfg lm env sym ccId args (spec.post args)
  callsInd := env.callsInd

section MachCallHelpers

variable {runCfg : X86.RunCfg} {lm : LeakModel} {env : X86EnvCtx}

private theorem machCallWp_intro {sym : SymId} {ccId : CallConvId} {args : List Val}
    {k : List Val → X86.SepProp} (P_pre : X86.SepProp)
    (h : ∀ (cc : CallConv X86Loc),
      env.callConvs.lookup ccId = some cc →
      ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
        X86.rspAlignedEntry (rb.readReg64 .rsp) →
        rb.rflags.df = false →
        env.stackOf sym ≤ cap →
        readCallConvArgs cc rb = args →
        X86.Reaches runCfg (env.symAddr sym)
          (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ P_pre)
          (fun pc' =>
            ⌜pc' = retAddr⌝ ∗
            ∃ₛ rb' : X86Regs,
              ⌜SysvPreserved cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗
              k (readCallConvRets cc rb'))) :
    P_pre ⊢ machCallWp runCfg lm env sym ccId args k := by
  unfold machCallWp
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ P_pre)
  exact X86.pure_sepConj_intro_left h (X86.Entails.refl P_pre)

private theorem reaches_of_machCallWp {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {k : List Val → X86.SepProp} {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : env.stackOf sym ≤ cap) :
    X86.Reaches runCfg (env.symAddr sym)
      (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        machCallWp runCfg lm env sym ccId (readCallConvArgs cc rb) k)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : X86.SepProp → Prop),
      (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ∃ₛ P_pre : X86.SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : X86.SepProp, ⌜Φ P_pre⌝ ∗
        (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ P_pre)) := fun Φ => by
    have hAssoc :
        (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ∃ₛ P_pre : X86.SepProp, ⌜Φ P_pre⌝ ∗ P_pre) =
        ((∃ₛ P_pre : X86.SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ∗
          (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap)) := by
      sep_perm
    rw [hAssoc, X86.sepExists_sepConj_left]
    exact X86.sepExists_mono fun _ => by sep_perm
  exact X86.Reaches.mono_pre (hPull _)
    (X86.Reaches.exists_left fun _ =>
      X86.Reaches.pure_left fun hR => hR cc hLookup rb retAddr cap hsp hdf hcap rfl)

private theorem machCallWp_bupd (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → X86.SepProp) :
    (|==> machCallWp runCfg lm env sym ccId args k) ⊢ machCallWp runCfg lm env sym ccId args k :=
  machCallWp_intro _ fun cc hLookup rb retAddr cap hsp hdf hcap hArgs => by
    subst hArgs
    refine X86.Reaches.bupd_left ?_ (reaches_of_machCallWp (lm := lm) hLookup hsp hdf hcap)
    refine X86.Entails.trans
      (by sep_perm :
        _ ⊢ ((env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap) ∗
          |==> machCallWp runCfg lm env sym ccId (readCallConvArgs cc rb) k))
      (X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm)))

private theorem machCallWp_elim_uninit (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → X86.SepProp) (addr : BitVec 64) (len : Nat) (R : X86.SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (X86.ptsTo addr .full bs ∗ R) ⊢ machCallWp runCfg lm env sym ccId args k) :
    (X86.ptsToUninit addr len ∗ R) ⊢ machCallWp runCfg lm env sym ccId args k :=
  machCallWp_intro (X86.ptsToUninit addr len ∗ R) fun cc hLookup rb retAddr cap hsp hdf hcap hArgs => by
    refine X86.Reaches.mono_pre
      (by sep_perm :
        _ ⊢ (X86.ptsToUninit addr len ∗
          (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ R))) ?_
    refine X86.Reaches.materialize_uninit addr len fun bs hbs => ?_
    refine X86.Reaches.mono_pre
      (by sep_perm :
        _ ⊢ (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ (X86.ptsTo addr .full bs ∗ R))) ?_
    refine X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (h bs hbs))))))) ?_
    rw [← hArgs]
    exact reaches_of_machCallWp hLookup hsp hdf hcap

/-- Any call registered in `machEnvCtx` satisfies `ABI.FnSpecAt` directly. -/
theorem machEnvCtx_fnSpecAt {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {spec : V4CallSpec X86.SepProp}
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hCall : (machEnvCtx runCfg lm env).calls sym ccId spec) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [X86EnvCtx.mkFnSpec]
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (hCall _))))))) ?_
  exact reaches_of_machCallWp hLookup hsp hdf hcap

private theorem ext_step_to_machCallWp {sym : SymId} {ccId : CallConvId} {args : List Val}
    {k : List Val → X86.SepProp} {spec : V4CallSpec X86.SepProp}
    (hExtFn : ∀ (cc : CallConv X86Loc),
      env.callConvs.lookup ccId = some cc →
      FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec)) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢
      machCallWp runCfg lm env sym ccId args k :=
  machCallWp_intro _ fun cc hLookup rb retAddr cap hsp hdf hcap hArgs => by
    have hReach := hExtFn cc hLookup rb retAddr cap hsp hdf hcap
    dsimp only [X86EnvCtx.mkFnSpec] at hReach
    rw [hArgs] at hReach
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame (∀ₛ rets, spec.post args rets -∗ k rets) hReach)
    rw [X86.sepConj_comm _ (X86.sepForall _), ← X86.sepConj_assoc,
        X86.sepConj_comm (X86.sepForall _) (⌜pc' = retAddr⌝), X86.sepConj_assoc]
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepConj_comm (X86.sepForall _), X86.sepExists_sepConj_left]
    refine X86.sepExists_mono fun rb' => ?_
    have hMp :
        (spec.post args (readCallConvRets cc rb') ∗ (∀ₛ rets, spec.post args rets -∗ k rets)) ⊢
          k (readCallConvRets cc rb') :=
      X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepForall_elim _ (readCallConvRets cc rb')))
        (X86.sepImp_mp_symm _ _)
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ hMp))))

private theorem midFn_preStep {mf : MidFn} {cc : CallConv X86Loc} {rb : X86Regs}
    {args : List Val} {k : List Val → X86.SepProp} {ab : AllocaId → BitVec 64}
    (hab : mf.abPred ab) (hArgs : readCallConvArgs cc rb = args) :
    (∀ₛ ab' : AllocaId → BitVec 64, ⌜mf.abPred ab'⌝ -∗
      midAllocaRes x86V4Arch.logic mf.fn.allocas ab' -∗
        uninitBupd x86V4Arch.logic
          (wpFnTerm (midArch x86V4Arch (machCallWp runCfg lm env)) lm env.toV4 env.callCfg mf.fn ab'
            (fun rets => |==> (midAllocaRes x86V4Arch.logic mf.fn.allocas ab' ∗ k rets))
            (fun rets => |==> (midAllocaRes x86V4Arch.logic mf.fn.allocas ab' ∗ k rets))
            (fun o _ => runCfg.onExit o) args)) ⊢
    (midAllocaRes x86V4Arch.logic mf.fn.allocas ab -∗
      uninitBupd x86V4Arch.logic
        (wpFnTerm x86V4Arch lm (machEnvCtx runCfg lm env) env.callCfg mf.fn ab
          (fun rets => |==> (midAllocaRes x86V4Arch.logic mf.fn.allocas ab ∗ k rets))
          (fun rets => |==> (midAllocaRes x86V4Arch.logic mf.fn.allocas ab ∗ k rets))
          (fun o _ => runCfg.onExit o) (readCallConvArgs cc rb))) := by
  refine X86.Entails.trans (X86.sepForall_elim _ ab)
    (X86.Entails.trans (X86.pure_sepConj_intro_left hab (X86.Entails.refl _))
      (X86.Entails.trans (X86.sepImp_mp_symm _ _) ?_))
  rw [hArgs]
  refine X86.sepImp_intro (X86.Entails.trans (X86.sepImp_mp _ _) ?_)
  exact uninitBupd_mono x86V4Arch.logic
    (wpFnTerm_midArch_to_env x86V4Arch lm (machCallWp runCfg lm env) env.toV4
      (machEnvCtx runCfg lm env) env.callCfg mf.fn ab _ _ (fun o _ => runCfg.onExit o)
      rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args)

end MachCallHelpers

/-! ## 3. Uniform Lowering Judgment & Whole-Program Linking (`X86LowerCert`, `X86ProgLinked`) -/

/-- Single uniform lowering soundness judgment for an internal `MidFn` at `entryAddr`. -/
@[expose] def X86LowerCert
    (runCfg : X86.RunCfg) (entryAddr : BitVec 64) (ctx : X86.SepProp)
    (envCtx : ProofLib.X86.V4.X86EnvCtx) (cc : CallConv X86Loc) (stackNeed : Nat)
    (lm : LeakModel) (tls : Option (BitVec 64)) (mf : MidFn) : Prop :=
  LowerCert runCfg entryAddr ctx envCtx cc stackNeed lm tls mf.abPred mf.fn

/-- Whole-program x86-64 linking witness for a `MidProg` `P` and external environment `env`,
    uniformly parameterized over `lm : LeakModel` (`.erased` and `.traced` CT) and `env.tls`. -/
structure X86ProgLinked (runCfg : X86.RunCfg) (lm : LeakModel)
    (P : MidProg) (env : X86EnvCtx) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
      P.fns sym = none →
      env.calls sym ccId spec →
      env.callConvs.lookup ccId = some cc →
      FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv X86Loc)
      (envCtx : ProofLib.X86.V4.X86EnvCtx),
      P.fns sym = some mf →
      env.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = env.symAddr →
      envCtx.callsInd = env.callsInd →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv X86Loc) (spec : V4CallSpec X86.SepProp),
        env.callConvs.lookup cId = some c →
        envCtx.calls s cId spec →
        FnSpecAt runCfg (env.symAddr s) env.ctx (env.mkFnSpec lm s c spec)) →
      X86LowerCert runCfg (env.symAddr sym) env.ctx envCtx cc (env.stackOf sym) lm env.tls mf

/-! ## 4. Soundness of `MidProg` Linking (`progLink_sound`) & `FnSpec` Exports -/

/-- Fundamental whole-program V5 linking soundness theorem for x86-64 (uniform across
    `lm : LeakModel` and `env.tls : Option (BitVec 64)`), proved directly via `wpProgCall_ind`. -/
theorem progLink_sound {runCfg : X86.RunCfg} {lm : LeakModel} {P : MidProg} {env : X86EnvCtx}
    (hLinked : X86ProgLinked runCfg lm P env) :
    CallHandlerLe x86V4Arch.logic
      (wpProgCall x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      (machCallWp runCfg lm env) := by
  refine wpProgCall_ind x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    (machCallWp runCfg lm env) fun sym ccId args k => ?_
  change wpProgCallStep x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      (machCallWp runCfg lm env) sym ccId args k ⊢ machCallWp runCfg lm env sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim x86V4Arch.logic ?_
    (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact X86.sepExists_elim fun spec =>
        X86.pure_sepConj_elim_left fun hExt =>
          ext_step_to_machCallWp fun cc hL => hLinked.extSound sym ccId cc spec hF hExt hL
  | some mf =>
      refine X86.pure_sepConj_elim_left fun hCcEq => ?_
      subst hCcEq
      refine machCallWp_intro _ fun cc hLookup rb retAddr cap hsp hdf hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ :=
        hLinked.fnLower sym mf cc (machEnvCtx runCfg lm env) hF hLookup rfl rfl
          (fun _ _ _ _ hL hC => machEnvCtx_fnSpecAt hL hC) rb retAddr cap k k hsp hdf hcap
      refine X86.Reaches.conseq
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (midFn_preStep hab hArgs)))))))
        (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
          X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl))))))
        hReach

/-- Directly export a verified `wpProgCall` function (using persistent `env.ctx`) as an
    `ABI.FnSpecAt`. -/
theorem fnSpec_of_wpProgCall_ctx {runCfg : X86.RunCfg} {lm : LeakModel} {P : MidProg}
    {env : X86EnvCtx} {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg lm P env)
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, (env.ctx ∗ spec.pre args) ⊢
      wpProgCall x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
        sym ccId args (spec.post args)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [X86EnvCtx.mkFnSpec]
  have hDup : env.ctx ⊢ (env.ctx ∗ env.ctx) := X86.Entails.of_eq (X86.pers_dup env.ctx)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm :
      ((env.ctx ∗ env.ctx) ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
      (env.ctx ∗ tlsRes env.tls ∗ x86V4Arch.ditInv lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ (env.ctx ∗ spec.pre (readCallConvArgs cc rb))))) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.Entails.trans (hWp _) (progLink_sound hLinked sym ccId _ _)))))))) ?_
  exact reaches_of_machCallWp hLookup hsp hdf hcap

/-- Directly export a verified `wpProgCall` function as an `ABI.FnSpecAt`. -/
theorem fnSpec_of_wpProgCall {runCfg : X86.RunCfg} {lm : LeakModel} {P : MidProg}
    {env : X86EnvCtx} {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg lm P env)
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
        sym ccId args (spec.post args)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec) :=
  fnSpec_of_wpProgCall_ctx hLinked hLookup fun args =>
    X86.Entails.trans (X86.sepConj_elim_right env.ctx _) (hWp args)

/-- Single-function `X86ProgLinked` builder for a `MidProg` containing one internal function
    `mf` at `sym` plus arbitrary external callees in `env`. -/
theorem x86ProgLinked_single {runCfg : X86.RunCfg} {lm : LeakModel} {env : X86EnvCtx}
    {sym : SymId} {cc : CallConv X86Loc} {mf : MidFn}
    (hExt : ∀ s cId c sp, env.calls s cId sp → env.callConvs.lookup cId = some c →
      FnSpecAt runCfg (env.symAddr s) env.ctx (env.mkFnSpec lm s c sp))
    (hCc : env.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : ProofLib.X86.V4.X86EnvCtx),
      envCtx.symAddr = env.symAddr → envCtx.callsInd = env.callsInd →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv X86Loc) (sp : V4CallSpec X86.SepProp),
        env.callConvs.lookup cId = some c → envCtx.calls s cId sp →
        FnSpecAt runCfg (env.symAddr s) env.ctx (env.mkFnSpec lm s c sp)) →
      X86LowerCert runCfg (env.symAddr sym) env.ctx envCtx cc (env.stackOf sym) lm env.tls mf) :
    X86ProgLinked runCfg lm (MidProg.add MidProg.empty sym mf) env where
  extSound s cId c sp _ hCall hLk := hExt s cId c sp hCall hLk
  fnLower s mf' c envCtx hLookup hC hSym hInd hEnv := by
    by_cases hEq : s = sym
    · subst hEq
      rw [MidProg.lookup_add_eq] at hLookup
      cases hLookup
      rw [hCc] at hC
      cases hC
      exact hLower envCtx hSym hInd hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup
      cases hLookup

end ProofLib.X86.Program

end
