/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec
import ProofLib.VDec.Extract.MonadicRefines
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# VDec `mprog_call` & Ergonomics Regression Tests (`ProofLib.Testing.VDec.ErgonomicsTests`)

Regression tests exercising:
1. **`mprog_call`** across void (`rc = 0`), 1-return (`rc = 1`), 2-return (`rc = 2`), `x8` `sret`,
   pure-augmented preconditions, multi-call framed chains, auto-inferred local `hasCall`,
   leading `let`-hoisting, standalone `MProg.doCall`, and `MProg.tailCall`.
2. **`AbiBridge` upgrades**: `calleeAbiEnv_5..8`, `callee_abi_env [...]` (arbitrary arity),
   `calleeEntryOk_abi*_atOffsets`, and `@[simp]` `abiCallPost*` / `abiCallPostSret*`.
3. **Symbolic `maxCalleeStack` + `sp+0` `alloca`**: `liftFnAtom_monadic_sret_void_sound_withMaxCalleeStack_alloca`
   and `liftFnAtom_monadic_sound_withMaxCalleeStack_alloca_bounds` with symbolic `144 + allocStack`.
4. **`MProgOk` sep-logic & return combinators**: `mprog_pure_left_sep`, `mprog_exists_left_sep`,
   `mprog_or_left_sep`, `mprog_ret_noalloca`, `mprog_ret_alloca`, `mprog_ret_frame`, and
   `tailReclaim`-polymorphic `doCall0_frame_bind` / `doCall1_frame_bind`.
5. **`VDec.IR.Tactics` upgrades**: `ir_steps` storing `.X64` / `.W32` / `.H16` / `.B8` directly
   into `ptsToUninit`, plus destructuring `rcasesPat` in `ir_pure_left` / `ir_exists`.
6. **SIMD/table-driven `evalMProgPure` & `readStateMem16` helpers**: single-region RW/RO stepping,
   multi-table `.discarded` `.rodata` `rwRegionsOwn_regionsOwn_readStateMem16`, and
   `VDec.IR.evalSimdTblVal_eq_carbon`.
-/

set_option autoImplicit false

namespace VDec.Testing.Ergonomics

open Arm64 Arm64.Process Carbon Carbon.ObjLink VDec.IR VDec.Lift VDec.Extract

/-! ## 1. `mprog_call` + `mprog_*_sep` + `mprog_ret_*` End-to-End Tests -/

@[expose] public def voidWriteSpec (oldV : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full oldV
  post rb _ := ptsToU64 rb.x0 .full (rb.x1 + 1#64)

@[expose] public def ret1PureSpec (n : Nat) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜n < 64⌝ ∗ ptsToU64 rb.x0 .full (BitVec.ofNat 64 n)
  post rb rb' := ⌜rb'.x0 = rb.x1 + BitVec.ofNat 64 n⌝ ∗ ptsToU64 rb.x0 .full (BitVec.ofNat 64 n)

@[expose] public def ret2Spec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' :=
    (∃ₛ w : BitVec 64, ⌜rb'.x0 = w ∧ rb'.x1 = v + w⌝ ∗ ptsToU64 rb.x0 .full w)

@[expose] public def sretInitSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToUninit rb.x8 8 ∗ ptsToU64 rb.x0 .full v
  post rb _ := ptsToU64 rb.x8 .full (v ^^^ rb.x1) ∗ ptsToU64 rb.x0 .full v

@[expose] public def tailDoneSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ptsToU64 rb.x0 .full v
  post rb rb' := ptsToU64 rb.x0 .full (v + rb'.x0)

@[expose] public def demoCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl [] [
    fun s => ∃ oldV, s = abiCallSpec 2 0 (voidWriteSpec oldV),
    fun s => ∃ n, s = abiCallSpec 2 1 (ret1PureSpec n),
    fun s => ∃ v, s = abiCallSpec 1 2 (ret2Spec v),
    fun s => ∃ v, s = abiCallSpecSret 2 0 (sretInitSpec v),
    fun s => ∃ v, s = abiCallSpec 1 1 (tailDoneSpec v)
  ]

/-- Chained void + `sret` + 1-ret (with pure precondition conjunct) + 2-ret calls stepped in one
    line each via `mprog_call`, interleaved with `mprog_pure_left_sep`, `mprog_exists_left_sep`,
    `mprog_or_left_sep`, and finished with `mprog_ret_noalloca`. -/
public theorem mprog_call_chain_test (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (p q sretPtr x0 v0 : BitVec 64) (n : Nat) (hn : n < 64) (tr : SepProp) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (do
        let tag := x0 + 3#64
        let _ ← MProg.doCall 0 [.i64 p, .i64 tag] 0
        let _ ← MProg.doCall 3 [.i64 sretPtr, .i64 p, .i64 x0] 0
        let rv1 ← MProg.doCall 1 [.i64 q, .i64 tag] 1
        let rv2 ← MProg.doCall 2 [.i64 sretPtr] 2
        MProg.ret (rv1 ++ rv2))
      []
      (ptsToUninit sretPtr 8 ∗ ptsToU64 q .full (BitVec.ofNat 64 n) ∗
        ptsToU64 p .full v0 ∗ (⌜True⌝ ∨ₛ ⌜1 = 1⌝))
      (fun rv _ =>
        (∃ₛ w : BitVec 64,
          ⌜rv = [.i64 ((x0 + 3#64) + BitVec.ofNat 64 n), .i64 w, .i64 (((x0 + 3#64 + 1#64) ^^^ x0) + w)]⌝ ∗
          ptsToU64 sretPtr .full w ∗ ptsToU64 p .full (x0 + 3#64 + 1#64) ∗
          ptsToU64 q .full (BitVec.ofNat 64 n)) ∗ allocasUninit ab [] 0)
      (some tr) := by
  mprog_call (voidWriteSpec v0)
  mprog_call (sretInitSpec (tag + 1#64))
  mprog_call (ret1PureSpec n) with r0
  refine mprog_pure_left_sep fun hr0 => ?_
  mprog_call (ret2Spec ((tag + 1#64) ^^^ x0)) with a b
  refine mprog_exists_left_sep fun w => ?_
  refine mprog_pure_left_sep fun ⟨ha, hb⟩ => ?_
  refine MProgOk.conseq_pre (P' := (⌜True⌝ ∨ₛ ⌜1 = 1⌝) ∗
      (ptsToU64 sretPtr .full w ∗ ptsToU64 q .full (BitVec.ofNat 64 n) ∗
        ptsToU64 p .full (tag + 1#64))) (by sep_perm) ?_
  refine mprog_or_left_sep ?_ ?_
  · refine MProgOk.pure_left fun _ => ?_
    refine mprog_ret_noalloca ?_
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact pure_sepConj_intro_left (by simp [hr0, ha, hb, tag]) (by sep_perm)
  · refine MProgOk.pure_left fun _ => ?_
    refine mprog_ret_noalloca ?_
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact pure_sepConj_intro_left (by simp [hr0, ha, hb, tag]) (by sep_perm)

/-- `mprog_call` auto-discovers a local `hasCall` witness with zero arguments and handles
    standalone `MProg.doCall` (no trailing bind) as well as `mprog_ret_alloca`. -/
public theorem mprog_call_auto_and_alloca_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p v : BitVec 64) (hcall : callees.hasCall 0 (abiCallSpec 2 0 (voidWriteSpec v))) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.doCall 0 [.i64 p, .i64 41#64] 0)
      [RWRegion.uninit (ab 0) 16]
      (ptsToU64 p .full v)
      (fun rv _ => (⌜rv = []⌝ ∗ ptsToU64 p .full 42#64) ∗ allocasUninit ab [16] 0)
      (allocaTailReclaim ab [16]) := by
  mprog_call
  refine mprog_ret_alloca (allocas := [16]) (post := fun rv => ⌜rv = []⌝ ∗ ptsToU64 p .full 42#64)
    ⟨rfl, by simp, trivial⟩ ?_
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- `mprog_call` steps `MProg.tailCall` and auto-closes the tail postcondition via `sep_perm`. -/
public theorem mprog_call_tailCall_test (pl : LinkPlacement) (p q v w : BitVec 64) :
    MProgOk (demoCallees pl) []
      (fun rv => abiCallPost (tailDoneSpec v) [.i64 p] 1 rv ∗ ptsToU64 q .full w)
      (MProg.tailCall 4 [.i64 p] : MProg (List Val))
      []
      (ptsToU64 q .full w ∗ ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) none := by
  mprog_call (tailDoneSpec v)

/-- `mprog_call` steps `MProg.tailCall` with non-empty `ro` and `rw` (`tailReclaim = none`),
    auto-framing `P`, forwarding `rwRegionsOwn rw ∗ regionsOwn ro`, and auto-closing via `sep_perm`. -/
public theorem mprog_call_tailCall_ro_rw_test (pl : LinkPlacement)
    (roBase rwBase p q v w : BitVec 64) (roBs rwBuf : List (BitVec 8)) :
    MProgOk (demoCallees pl) [(roBase, .discarded, roBs)]
      (fun rv => abiCallPost (tailDoneSpec v) [.i64 p] 1 rv ∗
        rwRegionsOwn [RWRegion.init rwBase rwBuf] ∗
        regionsOwn [(roBase, .discarded, roBs)] ∗
        ptsToU64 q .full w)
      (MProg.tailCall 4 [.i64 p] : MProg (List Val))
      [RWRegion.init rwBase rwBuf]
      (ptsToU64 q .full w ∗ ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) none := by
  mprog_call (tailDoneSpec v)

/-- `mprog_call` on `MProg.tailCall` leaves a concrete, reduced `hret` goal when the tail
    postcondition needs a custom entailment (no raw `IRCallSpec.post` or `?R` metavariable). -/
public theorem mprog_call_tailCall_custom_post_test (pl : LinkPlacement) (p q v w : BitVec 64) :
    MProgOk (demoCallees pl) []
      (fun rv => ⌜True⌝ ∗ abiCallPost (tailDoneSpec v) [.i64 p] 1 rv ∗ ptsToU64 q .full w)
      (MProg.tailCall 4 [.i64 p] : MProg (List Val))
      []
      (ptsToU64 q .full w ∗ ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) none := by
  mprog_call (tailDoneSpec v)
  intro rv
  exact pure_sepConj_intro_left trivial Entails.rfl

/-- `MProgOk.doCall0_frame_bind` and `MProgOk.doCall1_frame_bind` are polymorphic over `tailReclaim`. -/
public theorem doCall_frame_bind_tailReclaim_test
    (callees : CalleeEnv) (spec0 spec1 : IRCallSpec) (P0 P1 Q1 tr : SepProp)
    (hcall0 : callees.hasCall 0 spec0) (hcall1 : callees.hasCall 1 spec1)
    (hpre0 : P0 ⊢ spec0.pre []) (hpost0 : spec0.post [] [] ⊢ P1)
    (hpre1 : P1 ⊢ spec1.pre [.i64 1#64])
    (hpost1 : ∀ r0, spec1.post [.i64 1#64] [.i64 r0] ⊢ Q1) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      ((doCall0 0 []).bind fun _ => (doCall1 1 [.i64 1#64]).bind fun _ => .ret ())
      [] (P0 ∗ emp) (fun _ _ => Q1 ∗ emp) (some tr) := by
  refine MProgOk.doCall0_frame_bind hcall0 (Entails.trans hpre0 (bupd_intro _))
    (Entails.trans hpost0 (bupd_intro _)) ?_
  refine MProgOk.doCall1_frame_bind hcall1 (Entails.trans hpre1 (bupd_intro _))
    (fun r0 => Entails.trans (hpost1 r0) (bupd_intro _)) fun _ => ?_
  exact mprog_ret_frame Entails.rfl

/-! ## 2. `AbiBridge` Upgrades (`calleeAbiEnv_5..8`, `callee_abi_env`, `@[simp]`, `atOffsets`) -/

public theorem abiCallPost_simp_test (s : AbiSpec) (sret a0 a1 r0 r1 : BitVec 64) :
    abiCallPost s [.i64 a0] 0 [] = s.post (regsOfArgs [.i64 a0]) {} ∧
    abiCallPost s [.i64 a0] 1 [.i64 r0] = s.post (regsOfArgs [.i64 a0]) { x0 := r0 } ∧
    abiCallPost s [.i64 a0, .i64 a1] 2 [.i64 r0, .i64 r1] =
      s.post (regsOfArgs [.i64 a0, .i64 a1]) { x0 := r0, x1 := r1 } ∧
    abiCallPostSret s [.i64 sret, .i64 a0] 0 [] = s.post (regsOfArgsSret [.i64 sret, .i64 a0]) {} ∧
    abiCallPostSret s [.i64 sret, .i64 a0] 1 [.i64 r0] =
      s.post (regsOfArgsSret [.i64 sret, .i64 a0]) { x0 := r0 } ∧
    abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] 2 [.i64 r0, .i64 r1] =
      s.post (regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1]) { x0 := r0, x1 := r1 } := by
  simp

public theorem abiCallPost_0_nil_alias_test (s : AbiSpec) (args : List Val) :
    abiCallPost s args 0 [] = s.post (regsOfArgs args) {} ∧
    abiCallPostSret s args 0 [] = s.post (regsOfArgsSret args) {} :=
  ⟨abiCallPost_0_nil s args, abiCallPostSret_0_nil s args⟩

public theorem calleeAbiEnv_5_to_8_and_macro_test
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) (symSigs : List (TargetRef × Nat × Nat)) :
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs
        [fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False]) ∧
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs
        [fun _ => False, fun _ => False, fun _ => False, fun _ => False,
         fun _ => False, fun _ => False]) ∧
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs
        [fun _ => False, fun _ => False, fun _ => False, fun _ => False,
         fun _ => False, fun _ => False, fun _ => False]) ∧
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs
        [fun _ => False, fun _ => False, fun _ => False, fun _ => False,
         fun _ => False, fun _ => False, fun _ => False, fun _ => False]) ∧
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs
        [fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
         fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False]) :=
  ⟨calleeAbiEnv_5 calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
     calleeEntryOk_data,
   calleeAbiEnv_6 calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
     calleeEntryOk_data calleeEntryOk_data,
   calleeAbiEnv_7 calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
     calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data,
   calleeAbiEnv_8 calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
     calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data,
   callee_abi_env [calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
     calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data, calleeEntryOk_data,
     calleeEntryOk_data, calleeEntryOk_data]⟩

@[expose] public def multiSiteAtom : CodeAtom :=
  { id := ⟨"multi_site", 1⟩, debugName := ".text.multi_site", align := 4, bytes := []
    relocs := [
      { offset := 0x84, kind := .call26, target := .sym "foo" false, addend := 0 },
      { offset := 0xc4, kind := .call26, target := .sym "foo" false, addend := 0 },
      { offset := 0xe4, kind := .jump26, target := .sym "bar" false, addend := 0 }
    ] }

public theorem calleeEntryOk_abi_atOffsets_test
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) (mcs : Nat)
    (hven84 : pl.veneerAt multiSiteAtom.id 0x84 = none)
    (hvenC4 : pl.veneerAt multiSiteAtom.id 0xc4 = none)
    (hFoo : ∀ oldV, AbiCallOk onExit (pl.symAddr "foo") ctx (voidWriteSpec oldV)) :
    CalleeEntryOk onExit multiSiteAtom pl ctx mcs
      [(.sym "foo" false, 2, 0)] 0
      (fun s => ∃ oldV, s = abiCallSpec 2 0 (voidWriteSpec oldV)) [] := by
  refine calleeEntryOk_abi_atOffsets [0x84, 0xc4] rfl ?_ ?_
  · intro off hoff
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl <;> assumption
  · rintro _ ⟨oldV, rfl⟩
    exact ⟨voidWriteSpec oldV, rfl, {}, Nat.zero_le mcs, hFoo oldV⟩

/-! ## 3. Symbolic `maxCalleeStack` + `sp+0` `alloca` (`allAllocasNonNull`) -/

@[expose] public def sp0AllocaHints : FnHints :=
  { layout := {
      frameSize := 32
      maxCalleeStack := 0
      regions := [.alloca 0 0 16, .slot 0 16 8, .slot 1 24 8]
    }
    blockIns := []
    retRegs := abiRetRegs 0 }

public theorem symbolic_mcs_sp0_alloca_sret_void_test
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint) (allocStack : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m sp0AllocaHints fn = true)
    (hall64 : sp0AllocaHints.allBlockIn64 = true)
    (hentryBin : sp0AllocaHints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret 2)
    (hstack : abiSpec.stackNeed = 32 + (144 + allocStack))
    (honly : OnlyArgsRetsSret 2 0 abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx (144 + allocStack) m.symSigs callees m.sretSyms)
    (hcallAddr : CalleeAddrOk onExit ctx (144 + allocStack) callees.hasCallAddr)
    (hpre : ∀ rb, abiSpec.pre rb ⊢ |==> (rwRegionsOwn [] ∗ regionsOwn [] ∗ emp))
    (hmprog : ∀ rb ab, AllocaBaseOk fn.allocas ab → CallerRWDisjointAlloca [] fn.allocas ab →
      MProgOk callees []
        (allocaTailPost ab fn.allocas (abiCallPostSret abiSpec (readCallArgValsSret rb 2) 0))
        (evalMonadicFuel fn callees.symAddr ab 1 fn.entry (readCallArgValsSret rb 2))
        (allocasToRWRegions ab fn.allocas 0 ++ []) emp
        (fun rv _ => abiCallPostSret abiSpec (readCallArgValsSret rb 2) 0 rv ∗ allocasUninit ab fn.allocas 0)
        (allocaTailReclaim ab fn.allocas)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec :=
  liftFnAtom_monadic_sret_void_sound_withMaxCalleeStack_alloca
    atom m sp0AllocaHints fn callees abiSpec 2 (144 + allocStack)
    (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 1)
    hctx hdec hall64 hentryBin hlocs rfl hstack honly hcallees hpre hmprog (hcallAddr := hcallAddr)

/-! ## 4. `VDec.IR.Tactics` Upgrades (`ir_steps` into `ptsToUninit` + `ir_pure_left ⟨a, b⟩`) -/

public theorem ir_steps_uninit_stores_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p64 p32 p16 p8 v64 : BitVec 64) (v32 : BitVec 32) :
    wpOps callees ab
      [.store .X64 0 4, .store .W32 1 5, .store .H16 2 4, .store .B8 3 4]
      [.i64 p64, .i64 p32, .i64 p16, .i64 p8, .i64 v64, .i32 v32]
      (ptsToUninit p64 8 ∗ ptsToUninit p32 4 ∗ ptsToUninit p16 2 ∗ ptsToUninit p8 1)
      (fun _ P => P ⊢
        ptsToU64 p64 .full v64 ∗ ptsToU32 p32 .full v32 ∗
        ptsToU16 p16 .full (v64.truncate 16) ∗ ptsToU8 p8 .full (v64.truncate 8)) := by
  ir_steps
  sep_perm

public theorem ir_pure_left_destructure_test (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (a b : Nat) (P : SepProp) :
    wpOps callees ab [] []
      ((⌜a = 1 ∧ b = 2⌝ ∗ (∃ₛ x : Nat × Nat, ⌜x.1 = a ∧ x.2 = b⌝ ∗ P)))
      (fun _ Q => Q ⊢ ⌜a + b = 3⌝ ∗ P) := by
  ir_pure_left ⟨ha, hb⟩
  ir_exists ⟨x, y⟩
  ir_pure_left ⟨hx, hy⟩
  apply wpOps.nil
  exact pure_sepConj_intro_left (by omega) Entails.rfl

/-! ## 5. SIMD / `.rodata` `evalMProgPure`, `readStateMem16`, & `evalSimdTblVal` -/

public theorem evalMProgPure_singleton_rw_ro_test
    (roBase rwBase : BitVec 64) (roBs rwBuf : List (BitVec 8))
    (hroLen : 16 ≤ roBs.length) (hrwLen : 32 ≤ rwBuf.length)
    (hmiss : ¬ ((roBase - rwBase).toNat + 16 ≤ rwBuf.length)) :
    evalMProgPure [(roBase, roBs)]
      (do
        let tbl ← MProg.load16 roBase
        let cur ← MProg.load16 rwBase
        MProg.store (rwBase + 16#64) tbl
        MProg.ret (tbl, cur))
      [RWRegion.init rwBase rwBuf] =
      some ((Carbon.Pure.readSlice roBs 0 16, (rwBuf.drop 0).take 16),
        [RWRegion.init rwBase
          (rwBuf.take 16 ++ Carbon.Pure.readSlice roBs 0 16 ++ rwBuf.drop 32)]) := by
  have hro : readMemRegions16 [(roBase, roBs)] roBase = some (Carbon.Pure.readSlice roBs 0 16) := by
    simp [readMemRegions16, hroLen]
  rw [evalMProgPure_load16_do_ro_singleton_rw _ rwBase roBase rwBuf _ _ hmiss hro]
  rw [evalMProgPure_load16_do_rw_singleton _ rwBase rwBase rwBuf _ (by simp; omega)]
  have hsub : (rwBase + 16#64 - rwBase).toNat = 16 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  have htblLen : (Carbon.Pure.readSlice roBs 0 16).length = 16 := by
    simp [Carbon.Pure.readSlice, List.length_take]; omega
  rw [evalMProgPure_store_do_rw_singleton _ rwBase (rwBase + 16#64) rwBuf _ _ (by rw [hsub, htblLen]; omega)]
  simp [hsub, htblLen, evalMProgPure]

/-- Multi-table `.discarded` `.rodata` + mutable `RWRegion.init` `readStateMem16` extraction via
    `MProgOk.extract_ro_readStateMem16` (zero `ptsTo_split_slice` / `ptsTo_agree` boilerplate). -/
public theorem multi_rodata_readStateMem16_test
    (callees : CalleeEnv) (t0 t1 rwBase : BitVec 64)
    (bs0 bs1 rwBuf : List (BitVec 8)) (off1 : Nat) (hoff1 : off1 + 16 ≤ bs1.length) :
    MProgOk callees [(t0, .discarded, bs0), (t1, .discarded, bs1)] (fun _ => ⌜False⌝)
      (do
        let bs ← MProg.load16 (t1 + BitVec.ofNat 64 off1)
        MProg.ret bs)
      [RWRegion.init rwBase rwBuf] emp
      (fun res _ => ⌜res = Carbon.Pure.readSlice bs1 off1 16⌝ ∗
        rwRegionsOwn [RWRegion.init rwBase rwBuf] ∗
        regionsOwn [(t0, .discarded, bs0), (t1, .discarded, bs1)]) := by
  refine MProgOk.extract_ro_readStateMem16 fun hro => ?_
  mprog_step
  refine MProgOk.readMem16 (hro t1 .discarded bs1 (by simp) off1 hoff1) ?_
  refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
  exact pure_sepConj_intro_left rfl (by sep_perm)

public theorem evalSimdTblVal_eq_carbon_test (q : Bool) (len : BitVec 2) (isTbx : Bool)
    (t0 t1 t2 t3 idxV vd : BitVec 128) :
    VDec.IR.evalSimdTblVal q len isTbx t0 t1 t2 t3 idxV vd =
      Carbon.evalSimdTblVal q len isTbx t0 t1 t2 t3 idxV vd := by
  simp

/-! ## 7. Negative `#guard_msgs` Regression Tests -/

private opaque opaqueCalleeSpec (v : BitVec 64) : AbiSpec := voidWriteSpec v

/--
error: mprog_call: expected an `MProgOk` goal
-/
#guard_msgs (substring := true) in
example : True := by
  mprog_call

/--
error: mprog_call: expected `MProg.call`, `MProg.doCall`, or `MProg.tailCall` at head of `MProgOk`
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret ()) [] emp (fun _ _ => emp) none := by
  mprog_call

/--
error: mprog_call: could not auto-infer callee spec for symbol
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (p : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.doCall 0 [.i64 p] 0) [] emp
      (fun _ _ => emp) none := by
  mprog_call

/--
error: mprog_call: too many `with` return binders (1) for call with return count 0
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (p v : BitVec 64) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (MProg.doCall 0 [.i64 p, .i64 1#64] 0) [] (ptsToU64 p .full v)
      (fun _ _ => emp) none := by
  mprog_call (voidWriteSpec v) with r0

/--
error: mprog_call: too many `with` return binders (2) for call with return count 1
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (p : BitVec 64) (n : Nat) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (MProg.doCall 1 [.i64 p, .i64 1#64] 1) [] (ptsToU64 p .full (BitVec.ofNat 64 n))
      (fun _ _ => emp) none := by
  mprog_call (ret1PureSpec n) with r0 r1

/--
error: mprog_call: tail calls do not return to a continuation and cannot take `with` return binders
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (p v : BitVec 64) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (MProg.tailCall 4 [.i64 p] : MProg (List Val)) [] (ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) none := by
  mprog_call (tailDoneSpec v) with r0

/--
error: mprog_call: tail call with non-empty `tailReclaim`
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (p v : BitVec 64) (tr : SepProp) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (MProg.tailCall 4 [.i64 p] : MProg (List Val)) [] (ptsToU64 p .full v)
      (fun _ _ => ⌜False⌝) (some tr) := by
  mprog_call (tailDoneSpec v)

/--
error: mprog_call: could not frame callee precondition
-/
#guard_msgs (substring := true) in
example (pl : LinkPlacement) (p q v : BitVec 64) :
    MProgOk (demoCallees pl) [] (fun _ => ⌜False⌝)
      (MProg.doCall 0 [.i64 p, .i64 1#64] 0) [] (ptsToU64 q .full v)
      (fun _ _ => emp) none := by
  mprog_call (voidWriteSpec v)

/--
has no exported body in this `module`; mark `def
-/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (p v : BitVec 64)
    (hcall : callees.hasCall 0 (abiCallSpec 2 0 (opaqueCalleeSpec v))) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.doCall 0 [.i64 p, .i64 1#64] 0) [] (ptsToU64 p .full v)
      (fun _ _ => emp) none := by
  mprog_call

/--
error: Application type mismatch: The argument
  calleeEntriesOk_nil
-/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) (symSigs : List (TargetRef × Nat × Nat)) :
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs [fun _ => False, fun _ => False]) :=
  callee_abi_env [calleeEntryOk_data]

-- Strict 3-axiom pins on headline regression theorems.
/--
info: 'VDec.Testing.Ergonomics.mprog_call_chain_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mprog_call_chain_test

/--
info: 'VDec.Testing.Ergonomics.multi_rodata_readStateMem16_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms multi_rodata_readStateMem16_test

/--
info: 'VDec.Testing.Ergonomics.ir_steps_uninit_stores_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ir_steps_uninit_stores_test

end VDec.Testing.Ergonomics
