/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Effects.Hoare

/-!
# ProofLib V5 Helpers for `VerifiedLibraries.Mallocng` (`VerifiedLibraries.Mallocng.Proofs.V5Helpers`)

- **Layer / Role**: Untrusted internal proof infrastructure (`Role::Proof`, `0 TCB`).
- **Purpose**: Supplements `ProofLib.Arm64.V5` (`MidProg` / `wpProgCall` / `wpProgCallN` /
  `Arm64Bridge`) with the `mallocng`-specific erased-mode helpers not in generic `Arm64Bridge`:
  1. `errnoOwn_dup_tpidr` and `reaches_intro_effErased`,
  2. `MidProg` entry bridges for LL/SC (`exclFuel`) and `SYS_BRK` (`effErased` + `tpidrOwn`),
  3. `midArch arm64V4Arch Φ` op steppers (uniform across `progArch` and `progArchN`) for
     32-bit LL/SC (`LDAXR` / `STLXR`), `SYS_BRK` query/grow, and uninit `.w128`/`.w8`-`bupd` stores,
  4. Pure dead-veneer placement transport lemmas (`codeAtomRealizes{Words,Slice}_congr`) for
     the `v4_mode = "synth"` lower-soundness certificates,
  5. Static LL/SC monitor bridge (`opsStaticMonCheck`, `fnStaticMonOk`,
     `wpFnTerm_to_wpFnTermM_of_staticMon`, `arm64AbiLowerSoundTermNoTpidrWith_of_mon`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.V5Helpers

open Arm64 Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust

private theorem reaches_of_machCallWp_aux {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ machCallWp onExit ctx ext stackOf flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _) (Reaches.exists_left fun _ => Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hsp hcap rfl)

private theorem sepConj_sepExists_pull_aux {α : Type _} (P : SepProp) (Q : α → SepProp) :
    (P ∗ ∃ₛ x, Q x) ⊢ ∃ₛ x, P ∗ Q x := by
  rw [sepConj_comm, sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

public section

/-! ## 1. `ErrnoOwn` & `effErased` Utilities -/

/-- Duplicate the persistent `tpidrOwn .discarded tp` token inside `ErrnoOwn` while keeping
    `ErrnoOwn` intact. -/
theorem errnoOwn_dup_tpidr :
    ErrnoOwn ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ErrnoOwn := by
  unfold ErrnoOwn
  apply sepExists_elim; intro tp
  apply sepExists_elim; intro errnoVal
  refine Entails.trans ?_ (sepExists_intro _ tp)
  have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  refine Entails.trans
    (Q := tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tp))
  refine Entails.trans ?_ (sepExists_intro _ errnoVal)
  exact Entails.refl _

/-- Introduce persistent `effErased` into any `Reaches` goal at zero precondition cost. -/
theorem reaches_intro_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post := by
  rw [Reaches.iff_execAt] at h ⊢
  refine Entails.trans (Q := effErased -∗ ExecAt onExit pc) ?_ effErased_elim_execAt
  exact sepImp_intro (Entails.trans (by sep_perm) h)

/-! ## 2. V5 `MidProg` Entry Bridges (`exclFuel` & `effErased`) -/

/-- Export `AbiCallOk` from `wpProgCall` with `exclFuel fuel` introduced via
    `Reaches.intro_exclFuel` (for LL/SC `a_cas` retry loops such as `__libc_free`). -/
theorem abiCallOk_of_wpProgCall_exclFuel_ctx
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (fuel : Nat) (args : List Val), (exclFuel fuel ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.intro_exclFuel fun fuel => ?_
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))))
      (by sep_perm :
        (exclFuel fuel ∗ (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel fuel ∗ ctx ∗ spec.pre (readCallConvArgs cc rb))))) ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp fuel _) (prog_link_sound hLinked sym ccId _ _))))) ?_
  exact reaches_of_machCallWp_aux hLookup hSig hsp hcap

theorem abiCallOk_of_wpProgCall_exclFuel
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (fuel : Nat) (args : List Val), (exclFuel fuel ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_exclFuel_ctx hLinked hLookup hSig fun fuel args =>
    Entails.trans (Entails.trans (by sep_perm) (sepConj_elim_right ctx _)) (hWp fuel args)

/-- Export `AbiCallOk` from depth-indexed `wpProgCallN` with `exclFuel fuel` introduced via
    `Reaches.intro_exclFuel` (for self-recursive LL/SC functions: `alloc_slot`, `nontrivial_free`). -/
theorem abiCallOk_of_wpProgCallN_exclFuel_ctx
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : Nat → SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    (maxD : Nat)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ (fuel : Nat) (args : List Val), (exclFuel fuel ∗ ctx ∗ spec.pre args) ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.intro_exclFuel fun fuel => ?_
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hMach := Entails.trans (hWp fuel (readCallConvArgs cc rb))
    (prog_link_depth_sound (tp := tp) hLinked maxD sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDup))
      (Entails.trans (by sep_perm :
          exclFuel fuel ∗ (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb) ⊢
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel fuel ∗ ctx ∗ spec.pre (readCallConvArgs cc rb)))
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

theorem abiCallOk_of_wpProgCallN_exclFuel
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : Nat → SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    (maxD : Nat)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ (fuel : Nat) (args : List Val), (exclFuel fuel ∗ spec.pre args) ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor :=
  abiCallOk_of_wpProgCallN_exclFuel_ctx hLinked maxD hLookup hSig fun fuel args =>
    Entails.trans (Entails.trans (by sep_perm) (sepConj_elim_right ctx _)) (hWp fuel args)

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` exposing persistent `effErased`
    for non-exiting `SVC #0` syscalls (`SYS_BRK` in `__malloc_alloc_meta`). -/
theorem abiCallOk_of_wpProgCall_withTpidr_eff
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (effErased ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_intro_effErased ?_
  have hPull : (effErased ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (effErased ∗ ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)) ?_
    exact Entails.trans (sepConj_sepExists_pull_aux _ _) (sepExists_mono fun _ => by sep_perm)
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

/-! ## 3. `midArch arm64V4Arch Φ` Op Steppers (LL/SC, `SYS_BRK`, Uninit Stores) -/

section MidArchSteppers

variable {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-- Step a 32-bit `LDAXR` (`Op.loadAtm .w32`) over `ptsToU32 addr dq v` in `midArch` (`progArch` / `progArchN`). -/
theorem wpMidOps_loadAtm_w32 {ord : AtomOrd} {addrVar : VarId}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU32 addr dq v ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToU32 addr dq v ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.loadAtm .w32 ord addrVar :: rest) env k := by
  change (ptsToU32 addr dq v ∗ P) ⊢
    wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.loadAtm .w32 ord addrVar) env
      (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_loadAtm_erased_eq (midArch arm64V4Arch Φ) envCtx cfg ab onExit .w32 ord addrVar env]
  dsimp only [midArch, arm64V4Arch]
  rw [hAddr]
  unfold ptsToU32 at *
  have hLen : (leBytes32 v).length = MemW.w32.bytes := AtomSep.Pure.leBytes32_length v
  refine Entails.trans
    (Q := ptsTo addr dq (leBytes32 v) ∗ (ptsTo addr dq (leBytes32 v) -∗
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (Val.decodeLE .w32 (leBytes32 v) :: env) k))
    (sepConj_mono_right _ (sepImp_intro ?_)) ?_
  · have hDec : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v := by
      simp only [Val.decodeLE, AtomSep.Pure.word32OfBytesLE_leBytes32]
    rw [hDec]
    exact Entails.trans (by sep_perm) hCont
  · refine Entails.trans ?_ (sepExists_intro _ dq)
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 v))
    refine pure_sepConj_intro_left hLen (Entails.refl _)

/-- Step a 32-bit `STLXR` (`Op.storeExcl .w32`) over `exclFuel fuel ∗ ptsToU32 addr .full oldV`
    in `midArch` (`progArch` / `progArchN`). -/
theorem wpMidOps_storeExcl_w32 {ord : AtomOrd} {addrVar valVar : VarId}
    {fuel : Nat} {addr : BitVec 64} {oldV newV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w32 (envGet env valVar) = leBytes32 newV)
    (hSucc : (ptsToU32 addr .full newV ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.bool true :: env) k)
    (hFail : 0 < fuel → (exclFuel (fuel - 1) ∗ ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.bool false :: env) k) :
    (exclFuel fuel ∗ ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.storeExcl .w32 ord addrVar valVar :: rest) env k := by
  change (exclFuel fuel ∗ ptsToU32 addr .full oldV ∗ P) ⊢
    wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.storeExcl .w32 ord addrVar valVar) env
      (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  unfold ptsToU32 at *
  have hIntro := wpOp_storeExcl_intro_init (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
    .w32 ord addrVar valVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
    fuel (leBytes32 oldV) (AtomSep.Pure.leBytes32_length oldV) (P := P)
    (by
      change (P ∗ ptsTo (envGet env addrVar).as64 .full (Val.encodeLE .w32 (envGet env valVar))) ⊢ _
      rw [hAddr, hVal]; exact Entails.trans (by sep_perm) hSucc)
    (fun hPos => by
      change (P ∗ exclFuel (fuel - 1) ∗ ptsTo (envGet env addrVar).as64 .full (leBytes32 oldV)) ⊢ _
      rw [hAddr]; exact Entails.trans (by sep_perm) (hFail hPos))
  refine Entails.trans ?_ hIntro
  dsimp only [V4Arch.stepLeak, midArch, arm64V4Arch, arm64EmitLeak]
  rw [hAddr]
  change (exclFuel fuel ∗ ptsTo addr .full (leBytes32 oldV) ∗ P) ⊢
    (exclFuel fuel ∗ emp ∗ ptsTo addr .full (leBytes32 oldV) ∗ P)
  sep_perm

/-- Step a 128-bit store into `ptsToUninit addr 16` (e.g. `STP xzr, xzr`) in `midArch`. -/
theorem wpMidOps_store_uninit_w128 {addrVar valVar : VarId}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w128 (envGet env valVar) = bs)
    (hCont : (ptsTo addr .full bs ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 16 ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  change (ptsToUninit addr 16 ∗ P) ⊢
    wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.store .w128 addrVar valVar) env
      (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  have hIntro := wpOp_store_intro_uninit (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
    .w128 addrVar valVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
    (P := P) (by
      change (P ∗ ptsTo (envGet env addrVar).as64 .full (Val.encodeLE .w128 (envGet env valVar))) ⊢ _
      rw [hAddr, hVal]; exact Entails.trans (by sep_perm) hCont)
  refine Entails.trans ?_ hIntro
  dsimp only [midArch, arm64V4Arch, arm64EmitLeak, MemW.bytes]
  rw [hAddr]
  change (ptsToUninit addr 16 ∗ P) ⊢ (emp ∗ ptsToUninit addr 16 ∗ P)
  sep_perm

/-- Step an 8-bit store into `|==> ptsToUninit addr 1` (ghost-updated uninit cell) in `midArch`. -/
theorem wpMidOps_store_uninit_w8_bupd {addrVar valVar : VarId}
    {addr : BitVec 64} {newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [newV])
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    ((|==> ptsToUninit addr 1) ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have h1 := wpOp_store_bupd_intro (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit .w8 addrVar valVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
    (P := (|==> ptsToUninit addr 1) ∗ P)
    (by
      rw [hAddr]
      refine Entails.trans (bupd_frame_r _ P) (bupd_mono ?_)
      refine sepConj_mono
        (by unfold wpWritable; change ptsToUninit addr 1 ⊢ ptsToUninit addr 1 ∨ₛ _; exact sepOr_intro_left _ _)
        (sepImp_intro ?_)
      rw [hVal]
      change (P ∗ ptsToU8 addr .full newV) ⊢ _
      exact Entails.trans (by sep_perm) hCont)
  change (emp ∗ ((|==> ptsToUninit addr 1) ∗ P)) ⊢ _ at h1
  exact Entails.trans (by sep_perm) h1

/-- General non-exiting erased-mode syscall stepper in `midArch`. -/
private theorem wpMidOps_syscall_erased {nrVar : VarId} {argVars : List VarId} {sc : SyscallId}
    (hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc) (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : MachineRegs) (dq : Dfrac),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env argVars) rb →
        ∃ (retVal : BitVec 64),
          ReachesEffAt onExit' pc (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase) (pc + 4#64)
            (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := retVal } ∗
              wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 retVal :: env) k)) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars) env _
  rw [wpOp_syscall_erased_eq (midArch arm64V4Arch Φ) envCtx cfg ab onExit nrVar argVars env _]
  dsimp only [midArch]
  refine arm64V4Arch_wpSyscall_of_reachesEffAt hWl hNonExit fun onExit' hSub pc rb dq tr hAl hMatch => ?_
  obtain ⟨retVal, hStep⟩ := hReach onExit' hSub pc rb dq hAl hMatch
  exact ⟨retVal, tr, ReachesEffAt.conseq (by simp only [arm64SyscallLeakRes_erased]; sep_perm) hStep
    (by simp only [arm64DitInv, arm64SyscallLeakRes_erased]; sep_perm)⟩

/-- Disjunctive non-exiting erased-mode syscall stepper (for `SYS_brk` growth/failure) in `midArch`. -/
private theorem wpMidOps_syscall_erased_disj {nrVar : VarId} {argVars : List VarId} {sc : SyscallId}
    (hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc) (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : MachineRegs) (dq : Dfrac),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env argVars) rb →
        ReachesEff onExit' pc (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase)
          (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ tpidrOwn dq cfg.tlsBase ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k)) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar argVars) env _
  rw [wpOp_syscall_erased_eq (midArch arm64V4Arch Φ) envCtx cfg ab onExit nrVar argVars env _]
  dsimp only [midArch, arm64V4Arch, arm64WpSyscall]
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte, arm64SyscallLeakRes_erased, arm64DitInv]
  refine sepForall_intro fun pc => sepForall_intro fun rb => sepForall_intro fun dq => sepForall_intro fun tr => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hAl, hMatch⟩ => sepImp_intro (sepForall_intro fun onExit' => sepImp_intro ?_)
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hSub => ?_
  have hWp := wpAtEff_of_reachesEff (hReach onExit' hSub pc rb dq hAl hMatch)
  refine Entails.trans (by sep_perm) (Entails.trans hWp (wpAtEff_mono fun pc' => ?_))
  refine Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗ emp ∗ tpidrOwn dq cfg.tlsBase ∗
    (∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_mono fun r => ?_)))
  exact Entails.trans (by sep_perm) (sepExists_intro _ tr)

/-- Erased-mode `SYS_brk` query (`reqBrk = 0` or `reqBrk < brkStart`) returning `curBrk` in `midArch`. -/
theorem wpMidOps_syscall_brk_query {nrVar x0Var : VarId} {restArgs : List VarId}
    {reqBrk brkStart curBrk : BitVec 64}
    (hNr : (envGet env nrVar).as64 = SYS_BRK)
    (hX0 : (envGet env x0Var).as64 = reqBrk)
    (hQuery : reqBrk = 0#64 ∨ reqBrk.ult brkStart = true)
    (hCont : (effErased ∗ brkOwn brkStart curBrk ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 curBrk :: env) k) :
    (effErased ∗ brkOwn brkStart curBrk ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar (x0Var :: restArgs) :: rest) env k := by
  refine wpMidOps_syscall_erased (sc := .brk) (by rw [hNr]; decide) rfl fun onExit' _ pc rb dq hAl hMatch => ?_
  have hRb8 : rb.x8 = SYS_BRK := by rw [arm64SyscallRegsMatch_x8 hMatch, hNr]
  have hRb0 : rb.x0 = reqBrk := by
    have h0 := arm64SyscallRegsMatch_x0 hMatch (v := envGet env x0Var) rfl
    rw [h0, hX0]
  have hStep := step_sys_brk_query_eff (onExit := onExit') (pc := pc) (rb := rb)
    (brkStart := brkStart) (curBrk := curBrk) hAl hRb8 (by rw [hRb0]; exact hQuery)
  have hDup : effErased ⊢ effErased ∗ effErased := Entails.of_eq (pers_dup effErased)
  refine ⟨curBrk, ReachesEffAt.conseq ?_ (ReachesEffAt.frame (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P) hStep) ?_⟩
  · unfold arm64SyscallSite
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans
      (Q := (codeAt pc (leBytes32 svc0InstrWord) ∗ effErased ∗ (regsOwn rb ∗ brkOwn brkStart curBrk)) ∗
        (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ effErased_to_channels))
  · refine Entails.trans
      (Q := (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := curBrk } ∗
          (effErased ∗ brkOwn brkStart curBrk ∗ P)) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded))
      (by sep_perm) ?_
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepConj_mono_right _ hCont))

/-- Erased-mode disjunctive `SYS_brk` grow/same-page at VA granularity `g` in `midArch`. -/
theorem wpMidOps_syscall_brk_at (g : VaGranularity) {nrVar x0Var : VarId} {restArgs : List VarId}
    {reqBrk brkStart curBrk : BitVec 64}
    (hNr : (envGet env nrVar).as64 = SYS_BRK)
    (hX0 : (envGet env x0Var).as64 = reqBrk)
    (hne0 : reqBrk ≠ 0#64)
    (hge_start : reqBrk.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp reqBrk.toNat)
    (hgrow_slot : Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes)
    (hOk : let oldPage := Arm64.pageAlignUp curBrk.toNat
           let growBytes := Arm64.pageAlignUp reqBrk.toNat - oldPage
           (effErased ∗ brkOwn brkStart reqBrk ∗
             ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
             anonRange (BitVec.ofNat 64 oldPage) growBytes ∗ P) ⊢
             wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 reqBrk :: env) k)
    (hFail : let growBytes := Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat
             (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P) ⊢
               wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 curBrk :: env) k) :
    let growBytes := Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat
    (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.syscall nrVar (x0Var :: restArgs) :: rest) env k := by
  refine wpMidOps_syscall_erased_disj (sc := .brk) (by rw [hNr]; decide) rfl fun onExit' _ pc rb dq hAl hMatch => ?_
  have hRb8 : rb.x8 = SYS_BRK := by rw [arm64SyscallRegsMatch_x8 hMatch, hNr]
  have hRb0 : rb.x0 = reqBrk := by
    have h0 := arm64SyscallRegsMatch_x0 hMatch (v := envGet env x0Var) rfl
    rw [h0, hX0]
  have hStep := step_sys_brk_at_eff g (onExit := onExit') (pc := pc) (rb := rb)
    (brkStart := brkStart) (curBrk := curBrk) hAl hRb8
    (by rw [hRb0]; exact hne0) (by rw [hRb0]; exact hge_start)
    (by rw [hRb0]; exact hnosh) (by rw [hRb0]; exact hgrow_slot)
  rw [hRb0] at hStep
  have hDup : effErased ⊢ effErased ∗ effErased := Entails.of_eq (pers_dup effErased)
  refine ReachesEffAt.conseq ?_ (ReachesEffAt.frame (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P) hStep) ?_
  · unfold arm64SyscallSite
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans
      (Q := (codeAt pc (leBytes32 svc0InstrWord) ∗ effErased ∗
          (regsOwn rb ∗ brkOwn brkStart curBrk ∗
            physMem (Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat) ∗
            vaSlotsAt g 2)) ∗
        (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ effErased_to_channels))
  · let oldPage := Arm64.pageAlignUp curBrk.toNat
    let growBytes := Arm64.pageAlignUp reqBrk.toNat - oldPage
    have hRbEq : { rb with x0 := reqBrk } = rb := by rw [← hRb0]
    refine Entails.trans
      (Q := (tpidrOwn dq cfg.tlsBase ∗
        (((regsOwn rb ∗ brkOwn brkStart reqBrk ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
          (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
            physMem growBytes ∗ vaSlotsAt g 2)) ∗ (effErased ∗ P))) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ ?_)
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · refine Entails.trans ?_ (sepExists_intro _ reqBrk)
      rw [hRbEq]
      exact Entails.trans
        (Q := regsOwn rb ∗
          (effErased ∗ brkOwn brkStart reqBrk ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes ∗ P))
        (by sep_perm) (sepConj_mono_right _ hOk)
    · refine Entails.trans ?_ (sepExists_intro _ curBrk)
      exact Entails.trans
        (Q := regsOwn { rb with x0 := curBrk } ∗
          (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P))
        (by sep_perm) (sepConj_mono_right _ hFail)

end MidArchSteppers

/-! ## 4. Dead-Veneer Placement Transport Helpers -/

theorem relocSiteAt_some_mem_off {rs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt rs off = some r) : r ∈ rs ∧ r.offset = off := by
  induction rs with
  | nil => simp [relocSiteAt] at h
  | cons x xs ih =>
    simp only [relocSiteAt, List.find?] at h
    cases hx : (x.offset == off) with
    | true =>
      simp only [hx, Option.some.injEq] at h
      subst h
      exact ⟨List.Mem.head _, beq_iff_eq.mp hx⟩
    | false =>
      simp only [hx] at h
      have ⟨hm, ho⟩ := ih h
      exact ⟨List.Mem.tail _ hm, ho⟩

theorem codeAtomRealizesWords_congr (a1 a2 : CodeAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64)
    (hAdrp : ∀ off, relaxableAdrpAddAt a1 off = relaxableAdrpAddAt a2 off)
    (hGot : ∀ off, relaxableGotPairAt a1 off = relaxableGotPairAt a2 off)
    (hTls : ∀ off, relaxableTlsIePairAt a1 off = relaxableTlsIePairAt a2 off)
    (hAdrpPl : ∀ off rd r1, relaxableAdrpAddAt a1 off = some (rd, r1) →
      pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r1.target r1.addend)
    (hGotPl : ∀ off rd r1, relaxableGotPairAt a1 off = some (rd, r1) →
      pl1.targetBase r1.target = pl2.targetBase r1.target ∧
      pl1.gotSlot r1.target = pl2.gotSlot r1.target)
    (hTlsPl : ∀ off rd r1, relaxableTlsIePairAt a1 off = some (rd, r1) →
      pl1.targetBase r1.target = pl2.targetBase r1.target ∧
      pl1.gotSlot r1.target = pl2.gotSlot r1.target)
    (hSingle : ∀ pc off w0 wElf,
      (match relocSiteAt a1.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a1.id pl1 pc off w0 wElf r) =
      (match relocSiteAt a2.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a2.id pl2 pc off w0 wElf r))
    (n : Nat) : ∀ (off : Nat) (bs1 bs2 : List (BitVec 8)),
    codeAtomRealizesWords a1 pl1 base n off bs1 bs2 =
    codeAtomRealizesWords a2 pl2 base n off bs1 bs2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off bs1 bs2
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      exact hSingle _ _ _ _
    | k + 2 =>
      simp only [codeAtomRealizesWords, ← hAdrp off, ← hGot off, ← hTls off]
      cases hA : relaxableAdrpAddAt a1 off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        simp only [hAdrpPl off rd r1 hA, ih k (by omega)]
      | none =>
        cases hG : relaxableGotPairAt a1 off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨h1, h2⟩ := hGotPl off rd r1 hG
          simp only [h1, h2, ih k (by omega)]
        | none =>
          cases hT : relaxableTlsIePairAt a1 off with
          | some p =>
            rcases p with ⟨rd, r1⟩
            obtain ⟨h1, h2⟩ := hTlsPl off rd r1 hT
            simp only [h1, h2, ih k (by omega)]
          | none =>
            dsimp only
            congr 1
            · exact hSingle _ _ _ _
            · exact ih (k + 1) (by omega) _ _ _

theorem codeAtomRealizesSlice_congr (a1 a2 : CodeAtom) (pl1 pl2 : LinkPlacement)
    (slice : List (BitVec 8))
    (hBytes : a1.bytes = a2.bytes) (hAlign : a1.align = a2.align)
    (hAddr : pl1.atomAddr a1.id = pl2.atomAddr a2.id)
    (hAll : a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
            a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)))
    (hWords : codeAtomRealizesWords a1 pl1 (pl2.atomAddr a2.id) (a2.bytes.length / 4) 0 a2.bytes slice =
              codeAtomRealizesWords a2 pl2 (pl2.atomAddr a2.id) (a2.bytes.length / 4) 0 a2.bytes slice) :
    codeAtomRealizesSlice a1 pl1 slice = codeAtomRealizesSlice a2 pl2 slice := by
  unfold codeAtomRealizesSlice
  dsimp only
  rw [hAddr, hBytes, hAlign, hAll, hWords]

/-! ## 5. Static LL/SC Monitor Bridge (`ProofLib.Arm64.V4.*` re-exports) -/

abbrev shiftMonSpec := ProofLib.Arm64.V4.shiftMonSpec
abbrev evalMonSpec := ProofLib.Arm64.V4.evalMonSpec
abbrev opsStaticMonCheck := ProofLib.Arm64.V4.opsStaticMonCheck
abbrev termEdges := ProofLib.Arm64.V4.termEdges
abbrev edgeMonOk := ProofLib.Arm64.V4.edgeMonOk
abbrev inferBlockEntryMonAux := ProofLib.Arm64.V4.inferBlockEntryMonAux
abbrev inferEntryMonList := ProofLib.Arm64.V4.inferEntryMonList
abbrev fnStaticMonOkAux := ProofLib.Arm64.V4.fnStaticMonOkAux
abbrev fnStaticMonOk := ProofLib.Arm64.V4.fnStaticMonOk

theorem wpFnTerm_to_wpFnTermM_of_staticMon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {entryMon : BlockId → Option (VarId × MemW)}
    (hMon : ProofLib.Arm64.V4.fnStaticMonOk fn entryMon = true) (entryArgs : List Val) :
    wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit entryArgs ⊢
      wpFnTermM arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit entryArgs :=
  ProofLib.Arm64.V4.wpFnTerm_to_wpFnTermM_of_staticMon hMon entryArgs

theorem arm64AbiLowerSoundTermNoTpidrWith_of_mon
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (entryMon : BlockId → Option (VarId × MemW))
    (hMon : ProofLib.Arm64.V4.fnStaticMonOk fn entryMon = true)
    (hLower : Arm64AbiLowerSoundTermMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn :=
  ProofLib.Arm64.V4.arm64AbiLowerSoundTermNoTpidrWith_of_mon entryMon hMon hLower

end

end VerifiedLibraries.Mallocng.V5Helpers
