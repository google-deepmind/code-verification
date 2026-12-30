/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortMainAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain1A1Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain2A2Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain4A4Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain8A4Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain8A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain16A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain32A8Decomp
import VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain64A16Decomp

/-!
# Universal Power-of-2 `driftsort_main` ProofLib V5 Templates

Verifies all 8 power-of-2 universal comparator- and type-agnostic AArch64 monomorphizations of
Rust 1.98.1 `core::slice::sort::stable::driftsort_main` (`1A1`, `2A2`, `4A4`, `8A4`, `8A8`,
`16A8`, `32A8`, `64A16`) via ProofLib V5 Tier 0 (`wpFnTerm`) and
`arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers` (reclaiming the 4096-byte
stack scratch buffer before tail-calling `__rust_dealloc` with arbitrary `deallocStackNeed`).

For each layout `<L>`, exports:
1. `ruststd_driftsort_main_<L>_fnSpecAt` / `ruststd_driftsort_main_<L>_abi_ok` — full stack+heap
   `driftsortMainSpec` against any `DriftsortAllocOps` and abstract `drift::sort` contract.
2. `ruststd_driftsort_main_<L>_stack_only_fnSpecAt` / `ruststd_driftsort_main_<L>_stack_only_abi_ok`
   — stack-only `driftsortMainStackOnlySpec` (`len.toNat ≤ driftsortStackCap elemSize`) requiring
   zero allocator capabilities or heap pool state.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain1A1Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain2A2Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain4A4Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain8A4Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain8A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain16A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain32A8Decomp
open VerifiedLibraries.RustStd.Generated.Sort.DriftsortMain64A16Decomp

/-! ## 1. Shared V5 Tail-Alloca Bridge, `FnSpecAt` `|==>` Helper, & `wpOps`/`wpTerm` Call Helpers -/

private theorem fnSpecAt_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (hok : ctx ⊢ FnSpecAt onExit entry spec) :
    ctx ⊢ FnSpecAt onExit entry { spec with pre := fun args => |==> spec.pre args } := by
  refine fnSpecAt_of_abiCallOk ?_
  have hAbi := abiCallOk_of_fnSpecAt hok
  rw [AbiCallOk.def_iff] at hAbi ⊢
  intro rb cap hsp hle
  refine Reaches.bupd_left ?_ (hAbi rb cap hsp hle)
  dsimp only [CallSpec.toAbiSpec]
  exact Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ |==> spec.pre (spec.sig.readArgs rb))
    (Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (by sep_perm)))

private theorem driftsortMain_l2_lowerSound_tailAlloca
    {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fnL1 fnL2 : V4Fn}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {maxCalleeStack : Nat} {calleeStack : Arm64AtomCalleeDesc → Nat}
    (hL2 : fnL2 = L2.raiseFn .erased fnL1 {})
    (hcc : ccTable.lookup fnL1.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fnL1 = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fnL1 = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fnL1.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fnL1.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fnL1.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hDataRefs : hints.dataRefs = [] := by decide)
    (hIndCalls : hints.indCalls = [] := by decide)
    (hGotRefs : hints.gotRefs = [] := by decide)
    (hSyms : hints.syms = [] := by decide)
    (hIndCallees : hints.indCallees = [] := by decide)
    (hGotPairs : hints.gotPairs = [] := by decide)
    (hTlsDescRefs : hints.tlsDescRefs = [] := by decide)
    (hNoTailAlloc : hints.tailAllocCallees = [] := by decide)
    (hNoIndExt : hints.indCalleesExt = [] := by decide)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by decide)
    (hJumpTables : hints.jumpTablesExt = [] := by decide)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fnL1 = true := by decide) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fnL2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
    onExit atom pl ctx ccTable cc hints fnL1 envCtx maxCalleeStack calleeStack
    (hcc := hcc) (hPres := hPres) (hNoTls := hNoTls) (hCode := hCode)
    (hVen := Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    (hChk := hChk)
    (hStackLe := fun d hd _ => hStackLe d hd)
    (hTailStackLe := fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (hIndStackLe := fun d hd => by rw [hIndCalls] at hd; cases hd)
    (hCalls := hCalls)
    (hTailCalls := hTailCalls)
    (hDataRefs := fun _ d _ hd => by rw [hDataRefs] at hd; cases hd)
    (hIndCalls := fun _ d _ _ _ _ hd => by rw [hIndCalls] at hd; cases hd)
    (hGotRefs := fun _ d _ hd => by rw [hGotRefs] at hd; cases hd)
    (hSyms := fun _ d _ hd => by rw [hSyms] at hd; cases hd)
    (hIndCalleesLe := fun d hd => by rw [hIndCallees] at hd; cases hd)
    (hTailIndCalleesLe := fun d hd => by rw [hIndCallees] at hd; cases hd)
    (hCallsInd := fun _ d _ _ _ _ _ hd => by rw [hIndCallees] at hd; cases hd)
    (hGotPairs := fun _ d _ hd => by rw [hGotPairs] at hd; cases hd)
    (hTlsDescRefs := fun _ d _ hd => by rw [hTlsDescRefs] at hd; cases hd)
    (hNoTailAlloc := fun d hd => by rw [hNoTailAlloc] at hd; cases hd)
    (hNoIndExt := fun d hd => by rw [hNoIndExt] at hd; cases hd)
    (hNoTailInd := fun d hd => by rw [hNoTailInd] at hd; cases hd)
    (hJumpTablesExt := fun _ d _ hd => by rw [hJumpTables] at hd; cases hd)
    (hNoStxr := hNoStxr)
  have hEmpPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    ⟨SepPersistent.persistent (P := emp)⟩
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hEmpPers fnL2 fnL1 := by
    rw [hL2]
    exact L2.raiseFn_refines_term arm64V4Arch .erased emp hEmpPers fnL1 {}
      (by simp [L2.RodataCtxOk]) (by intro _ _ h; cases h)
  have hAlloc : fnL2.allocas = fnL1.allocas := by
    rw [hL2]; exact (L2.raiseFn_meta .erased fnL1 {}).2.2
  exact hL1.of_refines hAlloc (affine_elim ctx) hRef

private theorem arm64_wpOps_call_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.call sym cc argVars :: rest) env k := by
  show Pre ⊢ ∃ₛ s : V4CallSpec SepProp,
    ⌜envCtx.calls sym cc s⌝ ∗
    s.pre (envGetList env argVars) ∗
    (∀ₛ rets : List Val,
      s.post (envGetList env argVars) rets -∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)
  refine Entails.trans hPre ?_
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  refine sepConj_mono (Entails.refl _) ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  exact Entails.trans (by sep_perm) (hCont rets)

private theorem arm64_wpTerm_tailCall_erased
    {envCtx : Arm64EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {env : List Val} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
      (.tailCall sym cc argVars) env := by
  show Pre ⊢ ∃ₛ s : V4CallSpec SepProp,
    ⌜envCtx.calls sym cc s⌝ ∗
    s.pre (envGetList env argVars) ∗
    (∀ₛ rets : List Val, s.post (envGetList env argVars) rets -∗ tailPost rets)
  refine Entails.trans hPre ?_
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  refine sepConj_mono (Entails.refl _) ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  exact Entails.trans (by sep_perm) (hCont rets)

private theorem allocaRes_4096_eq (align : Nat) (ab : AllocaId → BitVec 64) :
    allocaRes [{ size := 4096, align := align }] ab =
      (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp) :=
  allocaRes_singleton { size := 4096, align := align } ab

private theorem probe_to_allocaRes_4096 (align : Nat) (ab : AllocaId → BitVec 64) :
    (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗
     ptsToUninit (ab 0 + 8#64) 4088 ∗
     ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝) ⊢
      |==> allocaRes [{ size := 4096, align := align }] ab := by
  rw [allocaRes_4096_eq]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗
      ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes (ab 0) 0#64)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

private theorem matchGprList3_elim {args : List Val} {f : List (BitVec 64) → SepProp} {R Q : SepProp}
    (h : ∀ a0 a1 a2 : BitVec 64, args = [.int .w64 a0, .int .w64 a1, .int .w64 a2] →
      (f [a0, a1, a2] ∗ R) ⊢ Q) :
    (matchGprList 3 args f ∗ R) ⊢ Q := by
  have hFalse : (⌜False⌝ ∗ R) ⊢ Q := pure_sepConj_elim_left False.elim
  rcases args with _ | ⟨v0, rest0⟩
  · exact hFalse
  · cases v0 with
    | int w0 a0 =>
      cases w0 <;> try exact hFalse
      rcases rest0 with _ | ⟨v1, rest1⟩
      · exact hFalse
      · cases v1 with
        | int w1 a1 =>
          cases w1 <;> try exact hFalse
          rcases rest1 with _ | ⟨v2, rest2⟩
          · exact hFalse
          · cases v2 with
            | int w2 a2 =>
              cases w2 <;> try exact hFalse
              rcases rest2 with _ | ⟨_, _⟩
              · exact h a0 a1 a2 rfl
              · exact hFalse
            | _ => exact hFalse
        | _ => exact hFalse
    | _ => exact hFalse

private theorem matchGprList1_elim {args : List Val} {f : List (BitVec 64) → SepProp} {R Q : SepProp}
    (h : ∀ r0 : BitVec 64, args = [.int .w64 r0] → (f [r0] ∗ R) ⊢ Q) :
    (matchGprList 1 args f ∗ R) ⊢ Q := by
  have hFalse : (⌜False⌝ ∗ R) ⊢ Q := pure_sepConj_elim_left False.elim
  rcases args with _ | ⟨v0, rest0⟩
  · exact hFalse
  · cases v0 with
    | int w0 r0 =>
      cases w0 <;> try exact hFalse
      rcases rest0 with _ | ⟨_, _⟩
      · exact h r0 rfl
      · exact hFalse
    | _ => exact hFalse

private theorem matchGprList0_elim {args : List Val} {f : List (BitVec 64) → SepProp} {R Q : SepProp}
    (h : args = [] → (f [] ∗ R) ⊢ Q) :
    (matchGprList 0 args f ∗ R) ⊢ Q := by
  rcases args with _ | _
  · exact h rfl
  · exact pure_sepConj_elim_left False.elim

/-! ## 2. Shared V4 Call Specs & Environments for `driftsort_main` -/

private def driftSortV4Spec (elemSize : Nat)
    (ptr len scratchPtr scratchCap : BitVec 64) (eager : Bool) (cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat) : V4CallSpec SepProp :=
  let cs := driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap eager cmpPtr P Q driftStackNeed
  V4CallSpec.ofCallSpecExact 1 6 0 { cs with pre := fun args => |==> cs.pre args }

private def noAllocShimV4Spec : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 2 0 0 driftsortNoAllocShimCallSpec

private def allocV4Spec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : DriftsortAllocOps B onExit pl) (b : B) (req elemAlign : Nat) : V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 3 2 1
    (driftsortAllocCallSpec ops.Pool ops.Block ops.ValidAlloc ops.afterAlloc b req elemAlign
      ops.allocStackNeed)

private def deallocRealV4Spec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : DriftsortAllocOps B onExit pl) (b : B) (p : BitVec 64) (req elemAlign : Nat) :
    V4CallSpec SepProp :=
  V4CallSpec.ofCallSpecExact 4 3 0
    (driftsortDeallocCallSpec ops.Pool ops.Block ops.afterDealloc b p req elemAlign
      ops.deallocStackNeed)

private def deallocTailV4Spec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (ops : DriftsortAllocOps B onExit pl)
    (b : B) (p : BitVec 64) (req elemAlign : Nat) : V4CallSpec SepProp :=
  let real := deallocRealV4Spec ops b p req elemAlign
  { real with
    pre := fun args =>
      (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗
       ptsToUninit (ab 0 + 8#64) 4088 ∗
       ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝) ∗ real.pre args }

private def driftsortMainEnvCtx {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : DriftsortAllocOps B onExit pl) (elemSize elemAlign : Nat)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ scratchPtr scratchCap,
      spec = driftSortV4Spec elemSize ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed) ∨
    (sym = 1 ∧ cc = 2 ∧ spec = noAllocShimV4Spec) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ req, ops.CanAlloc b req elemAlign ∧
      spec = allocV4Spec ops b req elemAlign) ∨
    (sym = 3 ∧ cc = 4 ∧ ∃ p req, ops.ValidAlloc p req elemAlign ∧
      ops.CanDealloc (ops.afterAlloc b req) req elemAlign ∧
      spec = deallocTailV4Spec ab ops (ops.afterAlloc b req) p req elemAlign)
  callsInd := fun _ _ _ => False

private def driftsortMainStackOnlyEnvCtx (elemSize : Nat)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (_ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = 1 ∧ ∃ scratchPtr scratchCap,
      spec = driftSortV4Spec elemSize ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed
  callsInd := fun _ _ _ => False

/-! ## 3. Shared Pure BitVector Arithmetic for Power-of-2 `driftsort_main` -/

private theorem bv64_sub_ushr1_toNat (len : BitVec 64) :
    (len - len >>> 1).toNat = len.toNat - len.toNat / 2 := by
  have h1 : (len >>> 1).toNat = len.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hle : (len >>> 1).toNat ≤ len.toNat := by omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), h1]

private theorem bv64_ult_eq_decide (a b : BitVec 64) :
    a.ult b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem bv64_c1_toNat (len : BitVec 64) (maxHeap : Nat) (hMax : maxHeap < 2 ^ 64) :
    (if len.ult (BitVec.ofNat 64 maxHeap) = true then len else BitVec.ofNat 64 maxHeap).toNat =
      min len.toNat maxHeap := by
  rw [bv64_ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax]
  split <;> rename_i h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMax]; omega

private theorem bv64_c2_toNat (len : BitVec 64) (maxHeap : Nat) (hMax : maxHeap < 2 ^ 64) :
    let c1 := if len.ult (BitVec.ofNat 64 maxHeap) = true then len else BitVec.ofNat 64 maxHeap
    (if (len - len >>> 1).ult c1 = true then c1 else len - len >>> 1).toNat =
      max (min len.toNat maxHeap) (len.toNat - len.toNat / 2) := by
  intro c1
  have hc1 : c1.toNat = min len.toNat maxHeap := bv64_c1_toNat len maxHeap hMax
  have hh : (len - len >>> 1).toNat = len.toNat - len.toNat / 2 := bv64_sub_ushr1_toNat len
  rw [bv64_ult_eq_decide]
  split <;> rename_i h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

private theorem bv64_sc_toNat (len : BitVec 64) (elemSize : Nat)
    (hMax : 8000000 / elemSize < 2 ^ 64) :
    let c1 := if len.ult (BitVec.ofNat 64 (8000000 / elemSize)) = true then len
              else BitVec.ofNat 64 (8000000 / elemSize)
    let c2 := if (len - len >>> 1).ult c1 = true then c1 else len - len >>> 1
    (if (48#64).ult c2 = true then c2 else 48#64).toNat = driftsortScratchCap elemSize len.toNat := by
  intro c1 c2
  have hc2 : c2.toNat = max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) :=
    bv64_c2_toNat len (8000000 / elemSize) hMax
  rw [bv64_ult_eq_decide]
  unfold driftsortScratchCap
  split <;> rename_i h
  · simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega
  · simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h; simp; omega

private theorem bv64_c2_ult_hi_iff (len : BitVec 64) (elemSize : Nat)
    (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    let c1 := if len.ult (BitVec.ofNat 64 (8000000 / elemSize)) = true then len
              else BitVec.ofNat 64 (8000000 / elemSize)
    let c2 := if (len - len >>> 1).ult c1 = true then c1 else len - len >>> 1
    ((BitVec.ofNat 64 (driftsortStackCap elemSize)).ult c2 = true) ↔
      driftsortStackCap elemSize < len.toNat := by
  intro c1 c2
  have hc2 : c2.toNat = max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) :=
    bv64_c2_toNat len (8000000 / elemSize) (by have := Nat.div_le_self 8000000 elemSize; omega)
  have hcap : driftsortStackCap elemSize < 2 ^ 64 := by
    unfold driftsortStackCap; have := Nat.div_le_self 4096 elemSize; omega
  rw [bv64_ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap, hc2]
  have hiff := driftsort_use_stack_iff (len := len.toNat) hpos hle
  simp only [decide_eq_true_eq]
  omega

private theorem bv64_c2_ule_hs_iff (len : BitVec 64) (elemSize : Nat)
    (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    let c1 := if len.ult (BitVec.ofNat 64 (8000000 / elemSize)) = true then len
              else BitVec.ofNat 64 (8000000 / elemSize)
    let c2 := if (len - len >>> 1).ult c1 = true then c1 else len - len >>> 1
    ((BitVec.ofNat 64 (driftsortStackCap elemSize + 1)).ule c2 = true) ↔
      driftsortStackCap elemSize < len.toNat := by
  intro c1 c2
  have hc2 : c2.toNat = max (min len.toNat (8000000 / elemSize)) (len.toNat - len.toNat / 2) :=
    bv64_c2_toNat len (8000000 / elemSize) (by have := Nat.div_le_self 8000000 elemSize; omega)
  have hcap : driftsortStackCap elemSize + 1 < 2 ^ 64 := by
    unfold driftsortStackCap; have := Nat.div_le_self 4096 elemSize; omega
  have hule : (BitVec.ofNat 64 (driftsortStackCap elemSize + 1)).ule c2 =
      decide ((BitVec.ofNat 64 (driftsortStackCap elemSize + 1)).toNat ≤ c2.toNat) := by
    simp [BitVec.ule]
  rw [hule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap, hc2]
  have hiff := driftsort_use_stack_iff (len := len.toNat) hpos hle
  simp only [decide_eq_true_eq]
  omega

private theorem bv64_ult_false_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    a.ult b = false := by
  rw [bv64_ult_eq_decide]
  have : ¬ a.toNat < b.toNat := by omega
  simp [this]

private theorem bv64_shift_left_toNat {x : BitVec 64} {s : Nat}
    (hBound : x.toNat * 2 ^ s < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hBound]

private theorem bv64_ushr_eq_zero_of_lt {x : BitVec 64} {s : Nat}
    (hLt : x.toNat < 2 ^ s) :
    x >>> s = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hLt]
  rfl

private theorem bv64_cset_lo_65_eq (len : BitVec 64) :
    (if len.ult 65#64 = true then 1#64 else 0#64) =
      if decide (len.toNat < 65) then 1#64 else 0#64 := by
  rw [bv64_ult_eq_decide]; simp

private theorem bv64_zext_cset_lo_65_eq (len : BitVec 64) :
    BitVec.zeroExtend 64 (if (65#64).ule len = true then 0#32 else 1#32) =
      if decide (len.toNat < 65) then 1#64 else 0#64 := by
  have h : (65#64).ule len = decide (65 ≤ len.toNat) := by simp [BitVec.ule]
  rw [h]
  by_cases hlt : len.toNat < 65
  · have hnot : ¬ (65 ≤ len.toNat) := by omega
    simp [hlt, hnot]
  · have hge : 65 ≤ len.toNat := by omega
    simp [hlt, hge]

private theorem bv64_bit63_eq_zero {x : BitVec 64} (hLt : x.toNat < 2 ^ 63) :
    (x &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change x.toNat &&& 2 ^ 63 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : 63 = i
  · subst hi
    rw [Nat.testBit_lt_two_pow hLt]; rfl
  · simp [hi]

/-! ## 4. Shared Canonical Linking Helpers (Full & Stack-Only) -/

private theorem driftsortMain_canon_full_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl plReal : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit plReal)
    (canonAtom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fnL1 fnL2 : V4Fn)
    (elemSize elemAlign : Nat)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hL2 : fnL2 = L2.raiseFn .erased fnL1 {})
    (hcc : ccTable.lookup fnL1.cc = some cc)
    (hccEq : cc = aapcs64CallConv 3 0 0 0 false)
    (hNoTls : fnUsesTlsBase fnL1 = false)
    (hFrame : hints.frameSize = 4176)
    (hAllocas : fnL1.allocas = [{ size := 4096, align := 16 }])
    (hOnlyDeallocTail : fnL1.blocks.all (fun blk =>
      match blk.term with | .tailCall sym _ _ => sym == 3 | _ => true) = true)
    (hCallees : hints.callees.map (fun d => (d.sym, d.ccId, d.target, d.addend, d.flavor)) =
      [(0, 1, .sym driftSymSort false, 0, .sysv),
       (1, 2, .sym driftSymNoAllocShim false, 0, .sysv),
       (2, 3, .sym driftSymAlloc false, 0, .sysv),
       (3, 4, .sym driftSymDealloc false, 0, .sysv)])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hCc2 : ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false))
    (hCc3 : ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false))
    (hCc4 : ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false))
    (hDataRefs : hints.dataRefs = [] := by decide)
    (hIndCalls : hints.indCalls = [] := by decide)
    (hGotRefs : hints.gotRefs = [] := by decide)
    (hSyms : hints.syms = [] := by decide)
    (hIndCallees : hints.indCallees = [] := by decide)
    (hGotPairs : hints.gotPairs = [] := by decide)
    (hTlsDescRefs : hints.tlsDescRefs = [] := by decide)
    (hNoTailAlloc : hints.tailAllocCallees = [] := by decide)
    (hNoIndExt : hints.indCalleesExt = [] := by decide)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by decide)
    (hJumpTables : hints.jumpTablesExt = [] := by decide)
    (hChk : checkArm64Atom canonAtom ccTable hints fnL1 = true)
    (hCode : ctx ⊢ CodeAtomLoaded canonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded canonAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocAddr : pl.resolveTarget (.sym driftSymNoAllocShim false) 0 = plReal.symAddr ops.noAllocSym)
    (hAllocAddr : pl.resolveTarget (.sym driftSymAlloc false) 0 = plReal.symAddr ops.allocSym)
    (hDeallocAddr : pl.resolveTarget (.sym driftSymDealloc false) 0 = plReal.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed))
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((V4CallSpec.ofCallSpecExact 0 3 0
          (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
        allocaRes fnL2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased
          (driftsortMainEnvCtx ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed ab)
          { tlsBase := 0#64 } fnL2 ab
          (fun rets => |==> (allocaRes fnL2.allocas ab ∗
            (V4CallSpec.ofCallSpecExact 0 3 0
              (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed)).post args rets))
          (fun rets => |==>
            (V4CallSpec.ofCallSpecExact 0 3 0
              (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed)).post args rets)
          (fun out _ => onExit out) args)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fnL1 = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr canonAtom.id)
      (driftsortMainSpec ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed) := by
  let maxCS := max driftStackNeed (max ops.allocStackNeed ops.deallocStackNeed)
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then driftStackNeed
    else if d.sym == 1 then 0
    else if d.sym == 2 then ops.allocStackNeed
    else ops.deallocStackNeed
  have hMemInfo : ∀ d ∈ hints.callees,
      (d.sym = 0 ∧ d.ccId = 1 ∧ d.target = .sym driftSymSort false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.ccId = 2 ∧ d.target = .sym driftSymNoAllocShim false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.ccId = 3 ∧ d.target = .sym driftSymAlloc false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 3 ∧ d.ccId = 4 ∧ d.target = .sym driftSymDealloc false ∧ d.addend = 0 ∧ d.flavor = .sysv) := by
    intro d hd
    have hmem : (d.sym, d.ccId, d.target, d.addend, d.flavor) ∈
        hints.callees.map (fun d => (d.sym, d.ccId, d.target, d.addend, d.flavor)) :=
      List.mem_map_of_mem hd
    rw [hCallees] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    exact hmem
  have hNoTailOther : ∀ sym ccId, sym ≠ 3 →
      ¬ (∃ blk ∈ fnL1.blocks, ∃ argVars, blk.term = .tailCall sym ccId argVars) := by
    intro sym ccId hne ⟨blk, hblk, argVars, hterm⟩
    have h := List.all_eq_true.mp hOnlyDeallocTail blk hblk
    rw [hterm] at h
    simp only [beq_iff_eq] at h
    exact hne h
  have hLower := driftsortMain_l2_lowerSound_tailAlloca
    (onExit := onExit) (atom := canonAtom) (pl := pl) (ctx := ctx)
    (ccTable := ccTable) (cc := cc) (hints := hints) (fnL1 := fnL1) (fnL2 := fnL2)
    (envCtx := driftsortMainEnvCtx ops elemSize elemAlign b ptr len cmpPtr P Q driftStackNeed)
    (maxCalleeStack := maxCS) (calleeStack := cStack)
    hL2 hcc (by rw [hccEq]; exact fun _ h => h) hNoTls hCode hVen hChk
    (by
      intro d hd
      rcases hMemInfo d hd with ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _, _⟩ | ⟨hs, _, _, _, _⟩ <;>
        simp [cStack, maxCS, hs] <;> omega)
    (by
      intro ab desc calleeCc sig spec _ _ hd hLk hSig hCall
      rcases hMemInfo desc hd with ⟨hs, hc, ht, ha, hf⟩ | ⟨hs, hc, ht, ha, hf⟩ |
        ⟨hs, hc, ht, ha, hf⟩ | ⟨hs, hc, ht, ha, hf⟩
      · simp only [hs, hc, ht, ha, hf] at hLk hSig hCall ⊢
        simp only [driftsortMainEnvCtx] at hCall
        rcases hCall with ⟨_, _, scPtr, scCap, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · rw [hCc1] at hLk; cases hLk
          simp only [cStack, hs, beq_self_eq_true, ↓reduceIte] at hSig
          have hSigEq : sig = CallSig.c 6 0 driftStackNeed .sysv := by
            change some (CallSig.c 6 0 driftStackNeed .sysv) = some sig at hSig
            exact (Option.some.inj hSig).symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
            (fnSpecAt_bupd_pre (hDriftSort scPtr scCap))
        · cases h0
        · cases h0
        · cases h0
      · simp only [hs, hc, ht, ha, hf] at hLk hSig hCall ⊢
        simp only [driftsortMainEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · cases h0
        · rw [hCc2] at hLk; cases hLk
          simp only [cStack, hs] at hSig
          have hSigEq : sig = CallSig.c 0 0 0 .sysv := by
            change some (CallSig.c 0 0 0 .sysv) = some sig at hSig
            exact (Option.some.inj hSig).symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [hNoAllocAddr]
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
            (Entails.trans hOpsCtx ops.no_alloc_shim_fnSpecAt)
        · cases h0
        · cases h0
      · simp only [hs, hc, ht, ha, hf] at hLk hSig hCall ⊢
        simp only [driftsortMainEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, req, hcan, rfl⟩ | ⟨h0, _⟩
        · cases h0
        · cases h0
        · rw [hCc3] at hLk; cases hLk
          simp only [cStack, hs] at hSig
          have hSigEq : sig = CallSig.c 2 1 ops.allocStackNeed .sysv := by
            change some (CallSig.c 2 1 ops.allocStackNeed .sysv) = some sig at hSig
            exact (Option.some.inj hSig).symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [hAllocAddr]
          exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
            (Entails.trans hOpsCtx (ops.rust_alloc_fnSpecAt b req elemAlign hcan))
        · cases h0
      · simp only [hs, hc, ht, ha, hf] at hLk hSig hCall ⊢
        simp only [driftsortMainEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, req, hval, hcan, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · rw [hCc4] at hLk; cases hLk
          simp only [cStack, hs] at hSig
          have hSigEq : sig = CallSig.c 3 0 ops.deallocStackNeed .sysv := by
            change some (CallSig.c 3 0 ops.deallocStackNeed .sysv) = some sig at hSig
            exact (Option.some.inj hSig).symm
          subst hSigEq
          refine ⟨rfl, ?_⟩
          rw [hDeallocAddr]
          have hDealloc := fnSpecAt_ofCallSpecExact (ccId := 4) rfl (Nat.le_refl _)
            (Entails.trans hOpsCtx (ops.rust_dealloc_fnSpecAt (ops.afterAlloc b req) p req elemAlign hval hcan))
          refine Entails.trans hDealloc (fnSpecAt_mono ?_ (fun _ _ => Entails.rfl) (Nat.le_refl _))
          intro _
          exact sepConj_elim_right _ _)
    (by
      intro ab desc calleeCc sig spec _ hHasTail hd hLk hSig hCall
      rcases hMemInfo desc hd with ⟨hs, hc, ht, ha, hf⟩ | ⟨hs, hc, ht, ha, hf⟩ |
        ⟨hs, hc, ht, ha, hf⟩ | ⟨hs, hc, ht, ha, hf⟩
      · exact False.elim (hNoTailOther desc.sym desc.ccId (by rw [hs]; decide) hHasTail)
      · exact False.elim (hNoTailOther desc.sym desc.ccId (by rw [hs]; decide) hHasTail)
      · exact False.elim (hNoTailOther desc.sym desc.ccId (by rw [hs]; decide) hHasTail)
      · simp only [hs, hc, ht, ha, hf] at hLk hSig hCall ⊢
        simp only [driftsortMainEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, p, req, hval, hcan, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · rw [hCc4] at hLk; cases hLk
          simp only [cStack, hs] at hSig
          have hSigEq : sig = CallSig.c 3 0 ops.deallocStackNeed .sysv := by
            change some (CallSig.c 3 0 ops.deallocStackNeed .sysv) = some sig at hSig
            exact (Option.some.inj hSig).symm
          subst hSigEq
          refine ⟨deallocRealV4Spec ops (ops.afterAlloc b req) p req elemAlign,
            ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
          · intro args
            rw [hAllocas]
            refine Entails.trans (sepConj_mono_left _ (probe_to_allocaRes_4096 16 ab)) ?_
            exact AtomSep.bupd_frame_r _ _
          · rw [hDeallocAddr]
            exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
              (Entails.trans hOpsCtx
                (ops.rust_dealloc_fnSpecAt (ops.afterAlloc b req) p req elemAlign hval hcan)))
    hDataRefs hIndCalls hGotRefs hSyms hIndCallees hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTables (hNoStxr := hNoStxr)
  have hMainStack : hints.frameSize + maxCS =
      driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed := by
    rw [hFrame]; rfl
  rw [hMainStack, hccEq] at hLower
  have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower (fun args ab _ => hWp args ab)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl _) hAbi

private theorem driftsortMain_canon_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (canonAtom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fnL1 fnL2 : V4Fn)
    (elemSize : Nat)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hL2 : fnL2 = L2.raiseFn .erased fnL1 {})
    (hcc : ccTable.lookup fnL1.cc = some cc)
    (hccEq : cc = aapcs64CallConv 3 0 0 0 false)
    (hNoTls : fnUsesTlsBase fnL1 = false)
    (hFrame : hints.frameSize = 4176)
    (hOnlyDeallocTail : fnL1.blocks.all (fun blk =>
      match blk.term with | .tailCall sym _ _ => sym == 3 | _ => true) = true)
    (hCallees : hints.callees.map (fun d => (d.sym, d.ccId, d.target, d.addend, d.flavor)) =
      [(0, 1, .sym driftSymSort false, 0, .sysv),
       (1, 2, .sym driftSymNoAllocShim false, 0, .sysv),
       (2, 3, .sym driftSymAlloc false, 0, .sysv),
       (3, 4, .sym driftSymDealloc false, 0, .sysv)])
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hDataRefs : hints.dataRefs = [] := by decide)
    (hIndCalls : hints.indCalls = [] := by decide)
    (hGotRefs : hints.gotRefs = [] := by decide)
    (hSyms : hints.syms = [] := by decide)
    (hIndCallees : hints.indCallees = [] := by decide)
    (hGotPairs : hints.gotPairs = [] := by decide)
    (hTlsDescRefs : hints.tlsDescRefs = [] := by decide)
    (hNoTailAlloc : hints.tailAllocCallees = [] := by decide)
    (hNoIndExt : hints.indCalleesExt = [] := by decide)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by decide)
    (hJumpTables : hints.jumpTablesExt = [] := by decide)
    (hChk : checkArm64Atom canonAtom ccTable hints fnL1 = true)
    (hCode : ctx ⊢ CodeAtomLoaded canonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded canonAtom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortAbstractSpec elemSize ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed))
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((V4CallSpec.ofCallSpecExact 0 3 0
          (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed)).pre args ∗
        allocaRes fnL2.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased
          (driftsortMainStackOnlyEnvCtx elemSize ptr len cmpPtr P Q driftStackNeed ab)
          { tlsBase := 0#64 } fnL2 ab
          (fun rets => |==> (allocaRes fnL2.allocas ab ∗
            (V4CallSpec.ofCallSpecExact 0 3 0
              (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed)).post args rets))
          (fun rets => |==>
            (V4CallSpec.ofCallSpecExact 0 3 0
              (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed)).post args rets)
          (fun out _ => onExit out) args)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl fnL1 = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr canonAtom.id)
      (driftsortMainStackOnlySpec elemSize ptr len cmpPtr P Q driftStackNeed) := by
  have hMemInfo : ∀ d ∈ hints.callees,
      (d.sym = 0 ∧ d.ccId = 1 ∧ d.target = .sym driftSymSort false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.ccId = 2 ∧ d.target = .sym driftSymNoAllocShim false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.ccId = 3 ∧ d.target = .sym driftSymAlloc false ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
      (d.sym = 3 ∧ d.ccId = 4 ∧ d.target = .sym driftSymDealloc false ∧ d.addend = 0 ∧ d.flavor = .sysv) := by
    intro d hd
    have hmem : (d.sym, d.ccId, d.target, d.addend, d.flavor) ∈
        hints.callees.map (fun d => (d.sym, d.ccId, d.target, d.addend, d.flavor)) :=
      List.mem_map_of_mem hd
    rw [hCallees] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    exact hmem
  have hLower := driftsortMain_l2_lowerSound_tailAlloca
    (onExit := onExit) (atom := canonAtom) (pl := pl) (ctx := ctx)
    (ccTable := ccTable) (cc := cc) (hints := hints) (fnL1 := fnL1) (fnL2 := fnL2)
    (envCtx := driftsortMainStackOnlyEnvCtx elemSize ptr len cmpPtr P Q driftStackNeed)
    (maxCalleeStack := driftStackNeed) (calleeStack := fun _ => driftStackNeed)
    hL2 hcc (by rw [hccEq]; exact fun _ h => h) hNoTls hCode hVen hChk
    (fun _ _ => Nat.le_refl _)
    (by
      intro ab desc calleeCc sig spec _ _ hd hLk hSig hCall
      rcases hCall with ⟨hs, hc, scPtr, scCap, rfl⟩
      rcases hMemInfo desc hd with ⟨_, _, ht, ha, hf⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · simp only [hc, ht, ha, hf] at hLk hSig ⊢
        rw [hCc1] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 6 0 driftStackNeed .sysv := by
          change some (CallSig.c 6 0 driftStackNeed .sysv) = some sig at hSig
          exact (Option.some.inj hSig).symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
          (fnSpecAt_bupd_pre (hDriftSort scPtr scCap))
      · rw [hs] at h1; cases h1
      · rw [hs] at h2; cases h2
      · rw [hs] at h3; cases h3)
    (by
      intro ab desc calleeCc sig spec _ hHasTail _ _ _ hCall
      rcases hCall with ⟨hs, _, _, _, _⟩
      rcases hHasTail with ⟨blk, hblk, argVars, hterm⟩
      have h := List.all_eq_true.mp hOnlyDeallocTail blk hblk
      rw [hterm, hs] at h
      cases h)
    hDataRefs hIndCalls hGotRefs hSyms hIndCallees hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTables (hNoStxr := hNoStxr)
  have hMainStack : hints.frameSize + driftStackNeed = driftsortMainStackOnlyNeed driftStackNeed := by
    rw [hFrame]; rfl
  rw [hMainStack, hccEq] at hLower
  have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower (fun args ab _ => hWp args ab)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl _) hAbi

private theorem driftsortMainTargets_symMap_sort (t : DriftsortMainTargets) :
    t.symMap driftSymSort = t.driftSortTarget := by
  simp [DriftsortMainTargets.symMap]

private theorem driftsortMainTargets_symMap_noAlloc (t : DriftsortMainTargets) :
    t.symMap driftSymNoAllocShim = t.noAllocShimTarget := by
  simp [DriftsortMainTargets.symMap, driftSymNoAllocShim, driftSymSort]

private theorem driftsortMainTargets_symMap_alloc (t : DriftsortMainTargets) :
    t.symMap driftSymAlloc = t.allocTarget := by
  simp [DriftsortMainTargets.symMap, driftSymAlloc, driftSymNoAllocShim, driftSymSort]

private theorem driftsortMainTargets_symMap_dealloc (t : DriftsortMainTargets) :
    t.symMap driftSymDealloc = t.deallocTarget := by
  simp [DriftsortMainTargets.symMap, driftSymDealloc, driftSymAlloc, driftSymNoAllocShim,
    driftSymSort]

local macro "dsimp_v4call" : tactic =>
  `(tactic| (
    try dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD,
      driftSortV4Spec, noAllocShimV4Spec, allocV4Spec, deallocTailV4Spec, deallocRealV4Spec,
      V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      driftSortAbstractSpec, driftsortNoAllocShimCallSpec, driftsortAllocCallSpec,
      driftsortDeallocCallSpec, CallSpec.fn0_void, CallSpec.fn2, CallSpec.fn3_void,
      CallSpec.fn6_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    try dsimp only [matchGprList]
    try dsimp only [List.map, CallSpec.listGetD, AbiVal.as64]))

/-! ## 5. Layout `1A1` (`elemSize = 1, elemAlign = 1`) -/

private theorem driftsort_dealloc_tail_pack {ab : AllocaId → BitVec 64} {Q B1 U1 P1 : SepProp}
    {Ppure : Prop} (hAbBound : (ab 0).toNat + 4096 ≤ 2 ^ 64) (hPure : Ppure) :
    ((Q ∗ U1) ∗ ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗
      ptsToUninit (ab 0 + 8#64) 4088 ∗ B1 ∗ P1) ⊢
      (((ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
          ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝) ∗
        ⌜Ppure⌝ ∗ B1 ∗ U1 ∗ P1) ∗ Q) := by
  have h1 : (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ⊢
      (ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088 ∗
        ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝) := by
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro hAbBound)) ?_
    sep_perm
  have h2 : (B1 ∗ U1 ∗ P1) ⊢ (⌜Ppure⌝ ∗ B1 ∗ U1 ∗ P1) :=
    pure_sepConj_intro_left hPure Entails.rfl
  exact Entails.trans (by sep_perm) (sepConj_mono_left Q (sepConj_mono h1 h2))

private theorem driftsortMain1A1_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 1 1 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain1A1_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 1 1 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain1A1_l2 ab
        (fun rets => |==> (allocaRes driftsortMain1A1_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 1 1 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 1 1 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  refine matchGprList3_elim fun a0 a1 a2 hArgs => ?_
  subst hArgs
  dsimp only [driftsortMainSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    List.map]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hpre => ?_
  rcases hpre with ⟨h0, h1, h2, _, _, hBound, hCanSort⟩
  subst h0; subst h1; subst h2
  have hAllocEq : driftsortMain1A1_l2.allocas = [{ size := 4096, align := 16 }] := by decide
  rw [hAllocEq, allocaRes_4096_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
      (P ∗ ops.Pool b ∗ ptsToUninit (ab 0) 4096)) (pure_sepConj_elim_left fun hAbBound => ?_)
  have hSplit : ptsToUninit (ab 0) 4096 = ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4088 := by
    simpa only [show 8 + 4088 = 4096 from rfl] using ptsToUninit_split (ab 0) 8 4088 (by omega)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq hSplit))) ?_
  prog_enter
  prog_steps
  let c1 : BitVec 64 := if a1.ult 8000000#64 = true then a1 else 8000000#64
  let c2 : BitVec 64 := if (a1 - a1 >>> 1).ult c1 = true then c1 else a1 - a1 >>> 1
  let sc : BitVec 64 := if (48#64).ult c2 = true then c2 else 48#64
  have hBrIff : ((4096#64).ult c2 = true) ↔ driftsortStackCap 1 < a1.toNat :=
    bv64_c2_ult_hi_iff a1 1 (by omega) (by omega)
  have hScNat : sc.toNat = driftsortScratchCap 1 a1.toNat :=
    bv64_sc_toNat a1 1 (by omega)
  by_cases hStack : a1.toNat ≤ driftsortStackCap 1
  · -- Stack path
    have hCond : ((4096#64).ult c2) = false := by
      cases hc : (4096#64).ult c2
      · rfl
      · exfalso; have := hBrIff.mp hc; omega
    change _ ⊢ if (4096#64).ult c2 = true then _ else _
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine arm64_wpOps_call_erased
      (spec := driftSortV4Spec 1 a0 a1 (ab 0) 4096#64 (decide (a1.toNat < 65)) a2 P Q driftStackNeed)
      (F := ops.Pool b)
      (Or.inl ⟨rfl, rfl, ab 0, 4096#64, rfl⟩) ?_ ?_
    · dsimp_v4call
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗ P) ∗
          ops.Pool b) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes (ab 0) 0#64)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl,
         by unfold driftsortStackCap at hStack; simp; omega, by simp⟩ ?_
      simp only [BitVec.toNat_ofNat, Nat.one_mul]
      sep_perm
    · intro rets
      dsimp_v4call
      refine matchGprList0_elim fun hRets => ?_
      subst hRets
      prog_steps
      dsimp only [matchGprList]
      have hAfter : ops.afterSort b 1 a1.toNat = b := by
        simp [DriftsortAllocOps.afterSort, hStack]
      rw [hAfter]
      refine Entails.trans ?_ (bupd_intro _)
      simp only [BitVec.toNat_ofNat, Nat.one_mul]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbBound Entails.rfl))
      sep_perm
  · -- Heap path
    have hGt : driftsortStackCap 1 < a1.toNat := by omega
    have hCond : ((4096#64).ult c2) = true := hBrIff.mpr hGt
    change _ ⊢ if (4096#64).ult c2 = true then _ else _
    simp only [hCond, ↓reduceIte]
    prog_steps
    obtain ⟨_, _, hScLeLen⟩ := driftsortScratchCap_of_gt_stackCap (len := a1.toNat) (by omega) (by omega) hGt
    have hScLt63 : sc.toNat < 2 ^ 63 := by omega
    have hBit63 : (sc &&& 0x8000000000000000#64) = 0#64 := bv64_bit63_eq_zero hScLt63
    change _ ⊢ if ((sc &&& 0x8000000000000000#64) == 0#64) = true then _ else _
    simp only [hBit63, beq_self_eq_true, ↓reduceIte]
    prog_steps
    obtain ⟨hCanAlloc, hCanDealloc⟩ := hCanSort hGt
    -- 1. Call `__rust_no_alloc_shim`
    refine arm64_wpOps_call_erased (spec := noAllocShimV4Spec)
      (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ P ∗ ops.Pool b ∗
        ptsToUninit (ab 0 + 8#64) 4088)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_
    · dsimp_v4call
      sep_perm
    · intro rets0
      dsimp_v4call
      refine matchGprList0_elim fun hRets0 => ?_
      subst hRets0
      prog_steps
      -- 2. Call `__rust_alloc(sc, 1)`
      refine arm64_wpOps_call_erased
        (spec := allocV4Spec ops b (1 * driftsortScratchCap 1 a1.toNat) 1)
        (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ P ∗
          ptsToUninit (ab 0 + 8#64) 4088)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, 1 * driftsortScratchCap 1 a1.toNat, hCanAlloc, rfl⟩))) ?_ ?_
      · dsimp_v4call
        have hScBv : sc = BitVec.ofNat 64 (1 * driftsortScratchCap 1 a1.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [hScNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        refine Entails.trans (by sep_perm : _ ⊢ ops.Pool b ∗ _) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hScBv, rfl⟩ Entails.rfl)
      · intro rets1
        dsimp_v4call
        refine matchGprList1_elim fun p hRets1 => ?_
        subst hRets1
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hValidP => ?_
        have hPne : p ≠ 0#64 := (ops.validAlloc_basic p (1 * driftsortScratchCap 1 a1.toNat) 1 hValidP).1
        prog_steps
        simp only [beq_iff_eq, hPne, ↓reduceIte]
        prog_steps
        -- 3. Call `drift::sort(ptr, len, p, sc, eager, cmpPtr)`
        refine arm64_wpOps_call_erased
          (spec := driftSortV4Spec 1 a0 a1 p sc (decide (a1.toNat < 65)) a2 P Q driftStackNeed)
          (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
            ptsToUninit (ab 0 + 8#64) 4088 ∗
            ops.Block p (1 * driftsortScratchCap 1 a1.toNat) ∗
            ops.Pool (ops.afterAlloc b (1 * driftsortScratchCap 1 a1.toNat)))
          (Or.inl ⟨rfl, rfl, p, sc, rfl⟩) ?_ ?_
        · dsimp_v4call
          have hGe48 := driftsortScratchCap_ge_48 1 a1.toNat
          have hGeHalf := driftsortScratchCap_ge_half 1 a1.toNat
          refine Entails.trans (by sep_perm :
            _ ⊢ (P ∗ ptsToUninit p (1 * driftsortScratchCap 1 a1.toNat)) ∗
              (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                ptsToUninit (ab 0 + 8#64) 4088 ∗
                ops.Block p (1 * driftsortScratchCap 1 a1.toNat) ∗
                ops.Pool (ops.afterAlloc b (1 * driftsortScratchCap 1 a1.toNat)))) ?_
          refine sepConj_mono_left _ ?_
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl, by omega, by omega⟩ ?_
          rw [hScNat]
          exact Entails.rfl
        · intro rets2
          dsimp_v4call
          refine matchGprList0_elim fun hRets2 => ?_
          subst hRets2
          prog_steps
          -- 4. Tail-call `__rust_dealloc(p, sc, 1)` reclaiming `ab 0`
          refine arm64_wpTerm_tailCall_erased
            (spec := deallocTailV4Spec ab ops (ops.afterAlloc b (1 * driftsortScratchCap 1 a1.toNat))
              p (1 * driftsortScratchCap 1 a1.toNat) 1)
            (F := Q)
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, p, 1 * driftsortScratchCap 1 a1.toNat, hValidP, hCanDealloc, rfl⟩)))
            ?_ ?_
          · dsimp_v4call
            have hScBv : sc = BitVec.ofNat 64 (1 * driftsortScratchCap 1 a1.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [hScNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hScNat]
            exact driftsort_dealloc_tail_pack hAbBound ⟨rfl, hScBv, rfl⟩
          · intro rets3
            dsimp_v4call
            refine matchGprList0_elim fun hRets3 => ?_
            subst hRets3
            dsimp only [matchGprList]
            have hAfter : ops.afterSort b 1 a1.toNat =
                ops.afterDealloc (ops.afterAlloc b (1 * driftsortScratchCap 1 a1.toNat))
                  (1 * driftsortScratchCap 1 a1.toNat) := by
              have hnot : ¬ a1.toNat ≤ driftsortStackCap 1 := by omega
              simp [DriftsortAllocOps.afterSort, hnot]
            rw [hAfter]
            exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem driftsortMain1A1_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 1 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain1A1_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 1 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain1A1_l2 ab
        (fun rets => |==> (allocaRes driftsortMain1A1_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 1 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 1 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  refine matchGprList3_elim fun a0 a1 a2 hArgs => ?_
  subst hArgs
  dsimp only [driftsortMainStackOnlySpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
    AbiVal.as64, List.map]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hpre => ?_
  rcases hpre with ⟨h0, h1, h2, _, _, hStack⟩
  subst h0; subst h1; subst h2
  have hAllocEq : driftsortMain1A1_l2.allocas = [{ size := 4096, align := 16 }] := by decide
  rw [hAllocEq, allocaRes_4096_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
      (P ∗ ptsToUninit (ab 0) 4096)) (pure_sepConj_elim_left fun hAbBound => ?_)
  have hSplit : ptsToUninit (ab 0) 4096 = ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4088 := by
    simpa only [show 8 + 4088 = 4096 from rfl] using ptsToUninit_split (ab 0) 8 4088 (by omega)
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hSplit)) ?_
  prog_enter
  prog_steps
  let c1 : BitVec 64 := if a1.ult 8000000#64 = true then a1 else 8000000#64
  let c2 : BitVec 64 := if (a1 - a1 >>> 1).ult c1 = true then c1 else a1 - a1 >>> 1
  have hBrIff : ((4096#64).ult c2 = true) ↔ driftsortStackCap 1 < a1.toNat :=
    bv64_c2_ult_hi_iff a1 1 (by omega) (by omega)
  have hCond : ((4096#64).ult c2) = false := by
    cases hc : (4096#64).ult c2
    · rfl
    · exfalso; have := hBrIff.mp hc; omega
  change _ ⊢ if (4096#64).ult c2 = true then _ else _
  simp only [hCond, Bool.false_eq_true, ↓reduceIte]
  prog_steps
  refine arm64_wpOps_call_erased
    (spec := driftSortV4Spec 1 a0 a1 (ab 0) 4096#64 (decide (a1.toNat < 65)) a2 P Q driftStackNeed)
    (F := emp)
    ⟨rfl, rfl, ab 0, 4096#64, rfl⟩ ?_ ?_
  · dsimp_v4call
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗ P) ∗ emp) ?_
    refine sepConj_mono_left _ ?_
    refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes (ab 0) 0#64)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
    refine pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl,
       by unfold driftsortStackCap at hStack; simp; omega, by simp⟩ ?_
    simp only [BitVec.toNat_ofNat, Nat.one_mul]
    sep_perm
  · intro rets
    dsimp_v4call
    refine matchGprList0_elim fun hRets => ?_
    subst hRets
    prog_steps
    dsimp only [matchGprList]
    refine Entails.trans ?_ (bupd_intro _)
    simp only [BitVec.toNat_ofNat, Nat.one_mul]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbBound Entails.rfl))
    sep_perm

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`1A1`, 1B / align 1). -/
public theorem ruststd_driftsort_main_1a1_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain1A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 1 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 1 1 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain1A1AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain1A1CanonAtom driftsortMain1A1_ccTable driftsortMain1A1_cc
    driftsortMain1A1_hints driftsortMain1A1_l1 driftsortMain1A1_l2
    1 1 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain1A1_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain1A1Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain1A1Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain1A1_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain1A1CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain1A1AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`1A1`, 1B / align 1). -/
public theorem ruststd_driftsort_main_1a1_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain1A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 1 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 1 1 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_1a1_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`1A1`, `len ≤ 4096`, zero allocator). -/
public theorem ruststd_driftsort_main_1a1_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain1A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 1 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 1 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain1A1AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain1A1CanonAtom driftsortMain1A1_ccTable driftsortMain1A1_cc
    driftsortMain1A1_hints driftsortMain1A1_l1 driftsortMain1A1_l2
    1 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain1A1_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain1A1Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain1A1Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain1A1_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain1A1CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain1A1AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`1A1`, `len ≤ 4096`, zero allocator). -/
public theorem ruststd_driftsort_main_1a1_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain1A1Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 1 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 1 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_1a1_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 6. Layout `2A2` (`elemSize = 2, elemAlign = 2`) -/

private theorem driftsortMain2A2_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 2 2 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain2A2_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 2 2 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain2A2_l2 ab
        (fun rets => |==> (allocaRes driftsortMain2A2_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 2 2 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 2 2 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
  refine matchGprList3_elim fun a0 a1 a2 hArgs => ?_
  subst hArgs
  dsimp only [driftsortMainSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    List.map]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hpre => ?_
  rcases hpre with ⟨h0, h1, h2, _, _, hBound, hCanSort⟩
  subst h0; subst h1; subst h2
  have hAllocEq : driftsortMain2A2_l2.allocas = [{ size := 4096, align := 16 }] := by decide
  rw [hAllocEq, allocaRes_4096_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
      (P ∗ ops.Pool b ∗ ptsToUninit (ab 0) 4096)) (pure_sepConj_elim_left fun hAbBound => ?_)
  have hSplit : ptsToUninit (ab 0) 4096 = ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4088 := by
    simpa only [show 8 + 4088 = 4096 from rfl] using ptsToUninit_split (ab 0) 8 4088 (by omega)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq hSplit))) ?_
  prog_enter
  prog_steps
  let c1 : BitVec 64 := if a1.ult 4000000#64 = true then a1 else 4000000#64
  let c2 : BitVec 64 := if (a1 - a1 >>> 1).ult c1 = true then c1 else a1 - a1 >>> 1
  let sc : BitVec 64 := if (48#64).ult c2 = true then c2 else 48#64
  have hBrIff : ((2049#64).ule c2 = true) ↔ driftsortStackCap 2 < a1.toNat :=
    bv64_c2_ule_hs_iff a1 2 (by omega) (by omega)
  have hScNat : sc.toNat = driftsortScratchCap 2 a1.toNat :=
    bv64_sc_toNat a1 2 (by omega)
  by_cases hStack : a1.toNat ≤ driftsortStackCap 2
  · have hCond : ((2049#64).ule c2) = false := by
      cases hc : (2049#64).ule c2
      · rfl
      · exfalso; have := hBrIff.mp hc; omega
    change _ ⊢ if (2049#64).ule c2 = true then _ else _
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine arm64_wpOps_call_erased
      (spec := driftSortV4Spec 2 a0 a1 (ab 0) 2048#64 (decide (a1.toNat < 65)) a2 P Q driftStackNeed)
      (F := ops.Pool b)
      (Or.inl ⟨rfl, rfl, ab 0, 2048#64, rfl⟩) ?_ ?_
    · dsimp_v4call
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo (ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗ P) ∗
          ops.Pool b) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes (ab 0) 0#64)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl,
         by unfold driftsortStackCap at hStack; simp; omega, by simp⟩ ?_
      simp only [BitVec.toNat_ofNat]
      sep_perm
    · intro rets
      dsimp_v4call
      refine matchGprList0_elim fun hRets => ?_
      subst hRets
      prog_steps
      dsimp only [matchGprList]
      have hAfter : ops.afterSort b 2 a1.toNat = b := by
        simp [DriftsortAllocOps.afterSort, hStack]
      rw [hAfter]
      refine Entails.trans ?_ (bupd_intro _)
      simp only [BitVec.toNat_ofNat]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbBound Entails.rfl))
      sep_perm
  · have hGt : driftsortStackCap 2 < a1.toNat := by omega
    have hCond : ((2049#64).ule c2) = true := hBrIff.mpr hGt
    change _ ⊢ if (2049#64).ule c2 = true then _ else _
    simp only [hCond, ↓reduceIte]
    prog_steps
    obtain ⟨_, _, hScLeLen⟩ := driftsortScratchCap_of_gt_stackCap (len := a1.toNat) (by omega) (by omega) hGt
    have hScLt63 : sc.toNat < 2 ^ 63 := by omega
    have hBit63 : (sc &&& 0x8000000000000000#64) = 0#64 := bv64_bit63_eq_zero hScLt63
    have hReqNat : (sc <<< 1).toNat = 2 * driftsortScratchCap 2 a1.toNat := by
      have := bv64_shift_left_toNat (x := sc) (s := 1) (by omega)
      omega
    have hReqNoOvf : (0x7ffffffffffffffe#64).ult (sc <<< 1) = false :=
      bv64_ult_false_of_le (by simp only [BitVec.toNat_ofNat]; omega)
    have hBit63Ne : ((sc &&& 0x8000000000000000#64) != 0#64) = false := by simp [hBit63]
    change _ ⊢ if ((sc &&& 0x8000000000000000#64) != 0#64) = true then _ else _
    simp only [hBit63Ne, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    change _ ⊢ if (0x7ffffffffffffffe#64).ult (sc <<< 1) = true then _ else _
    simp only [hReqNoOvf, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    obtain ⟨hCanAlloc, hCanDealloc⟩ := hCanSort hGt
    refine arm64_wpOps_call_erased (spec := noAllocShimV4Spec)
      (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ P ∗ ops.Pool b ∗
        ptsToUninit (ab 0 + 8#64) 4088)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_
    · dsimp_v4call; sep_perm
    · intro rets0
      dsimp_v4call
      refine matchGprList0_elim fun hRets0 => ?_
      subst hRets0
      prog_steps
      have hReqBv : sc <<< 1 = BitVec.ofNat 64 (2 * driftsortScratchCap 2 a1.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hReqNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine arm64_wpOps_call_erased
        (spec := allocV4Spec ops b (2 * driftsortScratchCap 2 a1.toNat) 2)
        (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ P ∗
          ptsToUninit (ab 0 + 8#64) 4088)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, 2 * driftsortScratchCap 2 a1.toNat, hCanAlloc, rfl⟩))) ?_ ?_
      · dsimp_v4call
        refine Entails.trans (by sep_perm : _ ⊢ ops.Pool b ∗ _) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hReqBv, rfl⟩ Entails.rfl)
      · intro rets1
        dsimp_v4call
        refine matchGprList1_elim fun p hRets1 => ?_
        subst hRets1
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hValidP => ?_
        have hPne : p ≠ 0#64 := (ops.validAlloc_basic p (2 * driftsortScratchCap 2 a1.toNat) 2 hValidP).1
        prog_steps
        simp only [beq_iff_eq, hPne, ↓reduceIte]
        prog_steps
        refine arm64_wpOps_call_erased
          (spec := driftSortV4Spec 2 a0 a1 p sc (decide (a1.toNat < 65)) a2 P Q driftStackNeed)
          (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
            ptsToUninit (ab 0 + 8#64) 4088 ∗
            ops.Block p (2 * driftsortScratchCap 2 a1.toNat) ∗
            ops.Pool (ops.afterAlloc b (2 * driftsortScratchCap 2 a1.toNat)))
          (Or.inl ⟨rfl, rfl, p, sc, rfl⟩) ?_ ?_
        · dsimp_v4call
          have hGe48 := driftsortScratchCap_ge_48 2 a1.toNat
          have hGeHalf := driftsortScratchCap_ge_half 2 a1.toNat
          refine Entails.trans (by sep_perm :
            _ ⊢ (P ∗ ptsToUninit p (2 * driftsortScratchCap 2 a1.toNat)) ∗
              (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                ptsToUninit (ab 0 + 8#64) 4088 ∗
                ops.Block p (2 * driftsortScratchCap 2 a1.toNat) ∗
                ops.Pool (ops.afterAlloc b (2 * driftsortScratchCap 2 a1.toNat)))) ?_
          refine sepConj_mono_left _ ?_
          refine Entails.trans ?_ (bupd_intro _)
          refine pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl, by omega, by omega⟩ ?_
          rw [hScNat]
          exact Entails.rfl
        · intro rets2
          dsimp_v4call
          refine matchGprList0_elim fun hRets2 => ?_
          subst hRets2
          prog_steps
          refine arm64_wpTerm_tailCall_erased
            (spec := deallocTailV4Spec ab ops (ops.afterAlloc b (2 * driftsortScratchCap 2 a1.toNat))
              p (2 * driftsortScratchCap 2 a1.toNat) 2)
            (F := Q)
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, p, 2 * driftsortScratchCap 2 a1.toNat, hValidP, hCanDealloc, rfl⟩)))
            ?_ ?_
          · dsimp_v4call
            rw [hScNat]
            exact driftsort_dealloc_tail_pack hAbBound ⟨rfl, hReqBv, rfl⟩
          · intro rets3
            dsimp_v4call
            refine matchGprList0_elim fun hRets3 => ?_
            subst hRets3
            dsimp only [matchGprList]
            have hAfter : ops.afterSort b 2 a1.toNat =
                ops.afterDealloc (ops.afterAlloc b (2 * driftsortScratchCap 2 a1.toNat))
                  (2 * driftsortScratchCap 2 a1.toNat) := by
              have hnot : ¬ a1.toNat ≤ driftsortStackCap 2 := by omega
              simp [DriftsortAllocOps.afterSort, hnot]
            rw [hAfter]
            exact Entails.trans (by sep_perm) (bupd_intro _)

/-! ## 7. Shared Tactic Macros for Power-of-2 Shift Layouts (`4A4`, `8A4`, `8A8`, `16A8`, `32A8`, `64A16`) -/

local macro "driftsort_shift_full_proof"
    elemSize:term "," elemAlign:term "," shift:term ","
    maxHeapBv:term "," stackCapBv:term "," stackCapP1Bv:term ","
    maxReqBv:term "," fnL2:ident ","
    ops:ident "," b:ident "," P:ident "," Q:ident "," driftStackNeed:ident "," ab:ident : tactic =>
  `(tactic| (
    dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList3_elim fun a0 a1 a2 hArgs => ?_
    subst hArgs
    dsimp only [driftsortMainSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      List.map]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpre => ?_
    rcases hpre with ⟨h0, h1, h2, _, _, hBound, hCanSort⟩
    subst h0; subst h1; subst h2
    have hAllocEq : ($fnL2).allocas = [{ size := 4096, align := 16 }] := by decide
    rw [hAllocEq, allocaRes_4096_eq]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜($ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
        ($P ∗ ($ops).Pool $b ∗ ptsToUninit ($ab 0) 4096)) (pure_sepConj_elim_left fun hAbBound => ?_)
    have hSplit : ptsToUninit ($ab 0) 4096 = ptsToUninit ($ab 0) 8 ∗ ptsToUninit ($ab 0 + 8#64) 4088 := by
      simpa only [show 8 + 4088 = 4096 from rfl] using ptsToUninit_split ($ab 0) 8 4088 (by omega)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq hSplit))) ?_
    prog_enter
    prog_steps
    let c1 : BitVec 64 := if a1.ult $maxHeapBv = true then a1 else $maxHeapBv
    let c2 : BitVec 64 := if (a1 - a1 >>> 1).ult c1 = true then c1 else a1 - a1 >>> 1
    let sc : BitVec 64 := if (48#64).ult c2 = true then c2 else 48#64
    have hBrIff : (($stackCapP1Bv).ule c2 = true) ↔ driftsortStackCap $elemSize < a1.toNat :=
      bv64_c2_ule_hs_iff a1 $elemSize (by omega) (by omega)
    have hScNat : sc.toNat = driftsortScratchCap $elemSize a1.toNat :=
      bv64_sc_toNat a1 $elemSize (by omega)
    by_cases hStack : a1.toNat ≤ driftsortStackCap $elemSize
    · have hCond : (($stackCapP1Bv).ule c2) = false := by
        cases hc : ($stackCapP1Bv).ule c2
        · rfl
        · exfalso; have := hBrIff.mp hc; omega
      change _ ⊢ if ($stackCapP1Bv).ule c2 = true then _ else _
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine arm64_wpOps_call_erased
        (spec := driftSortV4Spec $elemSize a0 a1 ($ab 0) $stackCapBv (decide (a1.toNat < 65)) a2 $P $Q $driftStackNeed)
        (F := ($ops).Pool $b)
        (Or.inl ⟨rfl, rfl, $ab 0, $stackCapBv, rfl⟩) ?_ ?_
      · dsimp_v4call
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsTo ($ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit ($ab 0 + 8#64) 4088) ∗ $P) ∗
            ($ops).Pool $b) ?_
        refine sepConj_mono_left _ ?_
        refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes ($ab 0) 0#64)) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
        refine pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl,
           by unfold driftsortStackCap at hStack; simp; omega, by simp⟩ ?_
        simp only [BitVec.toNat_ofNat]
        sep_perm
      · intro rets
        dsimp_v4call
        refine matchGprList0_elim fun hRets => ?_
        subst hRets
        prog_steps
        dsimp only [matchGprList]
        have hAfter : ($ops).afterSort $b $elemSize a1.toNat = $b := by
          simp [DriftsortAllocOps.afterSort, hStack]
        rw [hAfter]
        refine Entails.trans ?_ (bupd_intro _)
        simp only [BitVec.toNat_ofNat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbBound Entails.rfl))
        sep_perm
    · have hGt : driftsortStackCap $elemSize < a1.toNat := by omega
      have hCond : (($stackCapP1Bv).ule c2) = true := hBrIff.mpr hGt
      change _ ⊢ if ($stackCapP1Bv).ule c2 = true then _ else _
      simp only [hCond, ↓reduceIte]
      prog_steps
      obtain ⟨_, _, hScLeLen⟩ := driftsortScratchCap_of_gt_stackCap (len := a1.toNat) (by omega) (by omega) hGt
      have hHalfNat : (a1 - a1 >>> 1).toNat = a1.toNat - a1.toNat / 2 := bv64_sub_ushr1_toNat a1
      have hHalfZero : ((a1 - a1 >>> 1) >>> (64 - $shift)) = 0#64 :=
        bv64_ushr_eq_zero_of_lt (by omega)
      have hReqNat : (sc <<< $shift).toNat = $elemSize * driftsortScratchCap $elemSize a1.toNat := by
        have := bv64_shift_left_toNat (x := sc) (s := $shift) (by omega)
        omega
      have hReqNoOvf : ($maxReqBv).ult (sc <<< $shift) = false :=
        bv64_ult_false_of_le (by simp only [BitVec.toNat_ofNat]; omega)
      have hHalfNe : (((a1 - a1 >>> 1) >>> (64 - $shift)) != 0#64) = false := by simp [hHalfZero]
      change _ ⊢ if (((a1 - a1 >>> 1) >>> (64 - $shift)) != 0#64) = true then _ else _
      simp only [hHalfNe, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      change _ ⊢ if ($maxReqBv).ult (sc <<< $shift) = true then _ else _
      simp only [hReqNoOvf, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      obtain ⟨hCanAlloc, hCanDealloc⟩ := hCanSort hGt
      refine arm64_wpOps_call_erased (spec := noAllocShimV4Spec)
        (F := ptsTo ($ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ $P ∗ ($ops).Pool $b ∗
          ptsToUninit ($ab 0 + 8#64) 4088)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_
      · dsimp_v4call; sep_perm
      · intro rets0
        dsimp_v4call
        refine matchGprList0_elim fun hRets0 => ?_
        subst hRets0
        prog_steps
        have hReqBv : sc <<< $shift = BitVec.ofNat 64 ($elemSize * driftsortScratchCap $elemSize a1.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [hReqNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine arm64_wpOps_call_erased
          (spec := allocV4Spec $ops $b ($elemSize * driftsortScratchCap $elemSize a1.toNat) $elemAlign)
          (F := ptsTo ($ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ $P ∗
            ptsToUninit ($ab 0 + 8#64) 4088)
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, $elemSize * driftsortScratchCap $elemSize a1.toNat, hCanAlloc, rfl⟩))) ?_ ?_
        · dsimp_v4call
          refine Entails.trans (by sep_perm : _ ⊢ ($ops).Pool $b ∗ _) ?_
          refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hReqBv, rfl⟩ Entails.rfl)
        · intro rets1
          dsimp_v4call
          refine matchGprList1_elim fun p hRets1 => ?_
          subst hRets1
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hValidP => ?_
          have hPne : p ≠ 0#64 :=
            (($ops).validAlloc_basic p ($elemSize * driftsortScratchCap $elemSize a1.toNat) $elemAlign hValidP).1
          prog_steps
          simp only [beq_iff_eq, hPne, ↓reduceIte]
          prog_steps
          refine arm64_wpOps_call_erased
            (spec := driftSortV4Spec $elemSize a0 a1 p sc (decide (a1.toNat < 65)) a2 $P $Q $driftStackNeed)
            (F := ptsTo ($ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
              ptsToUninit ($ab 0 + 8#64) 4088 ∗
              ($ops).Block p ($elemSize * driftsortScratchCap $elemSize a1.toNat) ∗
              ($ops).Pool (($ops).afterAlloc $b ($elemSize * driftsortScratchCap $elemSize a1.toNat)))
            (Or.inl ⟨rfl, rfl, p, sc, rfl⟩) ?_ ?_
          · dsimp_v4call
            have hGe48 := driftsortScratchCap_ge_48 $elemSize a1.toNat
            have hGeHalf := driftsortScratchCap_ge_half $elemSize a1.toNat
            refine Entails.trans (by sep_perm :
              _ ⊢ ($P ∗ ptsToUninit p ($elemSize * driftsortScratchCap $elemSize a1.toNat)) ∗
                (ptsTo ($ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                  ptsToUninit ($ab 0 + 8#64) 4088 ∗
                  ($ops).Block p ($elemSize * driftsortScratchCap $elemSize a1.toNat) ∗
                  ($ops).Pool (($ops).afterAlloc $b ($elemSize * driftsortScratchCap $elemSize a1.toNat)))) ?_
            refine sepConj_mono_left _ ?_
            refine Entails.trans ?_ (bupd_intro _)
            refine pure_sepConj_intro_left
              ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl, by omega, by omega⟩ ?_
            rw [hScNat]
            exact Entails.rfl
          · intro rets2
            dsimp_v4call
            refine matchGprList0_elim fun hRets2 => ?_
            subst hRets2
            prog_steps
            refine arm64_wpTerm_tailCall_erased
              (spec := deallocTailV4Spec $ab $ops (($ops).afterAlloc $b ($elemSize * driftsortScratchCap $elemSize a1.toNat))
                p ($elemSize * driftsortScratchCap $elemSize a1.toNat) $elemAlign)
              (F := $Q)
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, p, $elemSize * driftsortScratchCap $elemSize a1.toNat, hValidP, hCanDealloc, rfl⟩)))
              ?_ ?_
            · dsimp_v4call
              rw [hScNat]
              exact driftsort_dealloc_tail_pack hAbBound ⟨rfl, hReqBv, rfl⟩
            · intro rets3
              dsimp_v4call
              refine matchGprList0_elim fun hRets3 => ?_
              subst hRets3
              dsimp only [matchGprList]
              have hAfter : ($ops).afterSort $b $elemSize a1.toNat =
                  ($ops).afterDealloc (($ops).afterAlloc $b ($elemSize * driftsortScratchCap $elemSize a1.toNat))
                    ($elemSize * driftsortScratchCap $elemSize a1.toNat) := by
                have hnot : ¬ a1.toNat ≤ driftsortStackCap $elemSize := by omega
                simp [DriftsortAllocOps.afterSort, hnot]
              rw [hAfter]
              exact Entails.trans (by sep_perm) (bupd_intro _)))

local macro "driftsort_hs_stack_only_proof"
    elemSize:term "," maxHeapBv:term "," stackCapBv:term "," stackCapP1Bv:term ","
    fnL2:ident "," P:ident "," Q:ident "," driftStackNeed:ident "," ab:ident : tactic =>
  `(tactic| (
    dsimp only [V4CallSpec.ofCallSpecExact, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine matchGprList3_elim fun a0 a1 a2 hArgs => ?_
    subst hArgs
    dsimp only [driftsortMainStackOnlySpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpre => ?_
    rcases hpre with ⟨h0, h1, h2, _, _, hStack⟩
    subst h0; subst h1; subst h2
    have hAllocEq : ($fnL2).allocas = [{ size := 4096, align := 16 }] := by decide
    rw [hAllocEq, allocaRes_4096_eq]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜($ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
        ($P ∗ ptsToUninit ($ab 0) 4096)) (pure_sepConj_elim_left fun hAbBound => ?_)
    have hSplit : ptsToUninit ($ab 0) 4096 = ptsToUninit ($ab 0) 8 ∗ ptsToUninit ($ab 0 + 8#64) 4088 := by
      simpa only [show 8 + 4088 = 4096 from rfl] using ptsToUninit_split ($ab 0) 8 4088 (by omega)
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hSplit)) ?_
    prog_enter
    prog_steps
    let c1 : BitVec 64 := if a1.ult $maxHeapBv = true then a1 else $maxHeapBv
    let c2 : BitVec 64 := if (a1 - a1 >>> 1).ult c1 = true then c1 else a1 - a1 >>> 1
    have hBrIff : (($stackCapP1Bv).ule c2 = true) ↔ driftsortStackCap $elemSize < a1.toNat :=
      bv64_c2_ule_hs_iff a1 $elemSize (by omega) (by omega)
    have hCond : (($stackCapP1Bv).ule c2) = false := by
      cases hc : ($stackCapP1Bv).ule c2
      · rfl
      · exfalso; have := hBrIff.mp hc; omega
    change _ ⊢ if ($stackCapP1Bv).ule c2 = true then _ else _
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    refine arm64_wpOps_call_erased
      (spec := driftSortV4Spec $elemSize a0 a1 ($ab 0) $stackCapBv (decide (a1.toNat < 65)) a2 $P $Q $driftStackNeed)
      (F := emp)
      ⟨rfl, rfl, $ab 0, $stackCapBv, rfl⟩ ?_ ?_
    · dsimp_v4call
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo ($ab 0) .full (Arm64.leBytes64 0#64) ∗ ptsToUninit ($ab 0 + 8#64) 4088) ∗ $P) ∗ emp) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToUninit_4096_of_probe_bytes ($ab 0) 0#64)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, bv64_zext_cset_lo_65_eq a1, rfl,
         by unfold driftsortStackCap at hStack; simp; omega, by simp⟩ ?_
      simp only [BitVec.toNat_ofNat]
      sep_perm
    · intro rets
      dsimp_v4call
      refine matchGprList0_elim fun hRets => ?_
      subst hRets
      prog_steps
      dsimp only [matchGprList]
      refine Entails.trans ?_ (bupd_intro _)
      simp only [BitVec.toNat_ofNat]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hAbBound Entails.rfl))
      sep_perm))

private theorem driftsortMain2A2_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain2A2_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 2 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain2A2_l2 ab
        (fun rets => |==> (allocaRes driftsortMain2A2_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 2, 4000000#64, 2048#64, 2049#64, driftsortMain2A2_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`2A2`, 2B / align 2). -/
public theorem ruststd_driftsort_main_2a2_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A2Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 2 2 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain2A2AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain2A2CanonAtom driftsortMain2A2_ccTable driftsortMain2A2_cc
    driftsortMain2A2_hints driftsortMain2A2_l1 driftsortMain2A2_l2
    2 2 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain2A2_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain2A2Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain2A2Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain2A2_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain2A2CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain2A2AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`2A2`, 2B / align 2). -/
public theorem ruststd_driftsort_main_2a2_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A2Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 2 2 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_2a2_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`2A2`, `len ≤ 2048`, zero allocator). -/
public theorem ruststd_driftsort_main_2a2_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A2Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain2A2AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain2A2CanonAtom driftsortMain2A2_ccTable driftsortMain2A2_cc
    driftsortMain2A2_hints driftsortMain2A2_l1 driftsortMain2A2_l2
    2 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain2A2_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain2A2Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain2A2Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain2A2_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain2A2CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain2A2AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`2A2`, `len ≤ 2048`, zero allocator). -/
public theorem ruststd_driftsort_main_2a2_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain2A2Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 2 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 2 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_2a2_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 8. Layout `4A4` (`elemSize = 4, elemAlign = 4`) -/

private theorem driftsortMain4A4_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 4 4 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain4A4_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 4 4 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain4A4_l2 ab
        (fun rets => |==> (allocaRes driftsortMain4A4_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 4 4 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 4 4 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 4, 4, 2, 2000000#64, 1024#64, 1025#64, 0x7ffffffffffffffc#64,
    driftsortMain4A4_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain4A4_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 4 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain4A4_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 4 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain4A4_l2 ab
        (fun rets => |==> (allocaRes driftsortMain4A4_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 4 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 4 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 4, 2000000#64, 1024#64, 1025#64, driftsortMain4A4_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`4A4`, 4B / align 4). -/
public theorem ruststd_driftsort_main_4a4_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain4A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 4 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 4 4 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain4A4AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain4A4CanonAtom driftsortMain4A4_ccTable driftsortMain4A4_cc
    driftsortMain4A4_hints driftsortMain4A4_l1 driftsortMain4A4_l2
    4 4 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain4A4_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain4A4Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain4A4Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain4A4_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain4A4CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain4A4AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`4A4`, 4B / align 4). -/
public theorem ruststd_driftsort_main_4a4_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain4A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 4 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 4 4 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_4a4_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`4A4`, `len ≤ 1024`, zero allocator). -/
public theorem ruststd_driftsort_main_4a4_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain4A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 4 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 4 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain4A4AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain4A4CanonAtom driftsortMain4A4_ccTable driftsortMain4A4_cc
    driftsortMain4A4_hints driftsortMain4A4_l1 driftsortMain4A4_l2
    4 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain4A4_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain4A4Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain4A4Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain4A4_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain4A4CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain4A4AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`4A4`, `len ≤ 1024`, zero allocator). -/
public theorem ruststd_driftsort_main_4a4_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain4A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 4 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 4 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_4a4_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 9. Layout `8A4` (`elemSize = 8, elemAlign = 4`) -/

private theorem driftsortMain8A4_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 8 4 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain8A4_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 8 4 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain8A4_l2 ab
        (fun rets => |==> (allocaRes driftsortMain8A4_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 8 4 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 8 4 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 8, 4, 3, 1000000#64, 512#64, 513#64, 0x7ffffffffffffffc#64,
    driftsortMain8A4_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain8A4_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain8A4_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 8 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain8A4_l2 ab
        (fun rets => |==> (allocaRes driftsortMain8A4_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 8, 1000000#64, 512#64, 513#64, driftsortMain8A4_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`8A4`, 8B / align 4). -/
public theorem ruststd_driftsort_main_8a4_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 8 4 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain8A4AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain8A4CanonAtom driftsortMain8A4_ccTable driftsortMain8A4_cc
    driftsortMain8A4_hints driftsortMain8A4_l1 driftsortMain8A4_l2
    8 4 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain8A4_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain8A4Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain8A4Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain8A4_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain8A4CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain8A4AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`8A4`, 8B / align 4). -/
public theorem ruststd_driftsort_main_8a4_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 8 4 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_8a4_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`8A4`, `len ≤ 512`, zero allocator). -/
public theorem ruststd_driftsort_main_8a4_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain8A4AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain8A4CanonAtom driftsortMain8A4_ccTable driftsortMain8A4_cc
    driftsortMain8A4_hints driftsortMain8A4_l1 driftsortMain8A4_l2
    8 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain8A4_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain8A4Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain8A4Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain8A4_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain8A4CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain8A4AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`8A4`, `len ≤ 512`, zero allocator). -/
public theorem ruststd_driftsort_main_8a4_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A4Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_8a4_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 10. Layout `8A8` (`elemSize = 8, elemAlign = 8`) -/

private theorem driftsortMain8A8_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 8 8 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain8A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 8 8 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain8A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain8A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 8 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 8 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 8, 8, 3, 1000000#64, 512#64, 513#64, 0x7ffffffffffffff8#64,
    driftsortMain8A8_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain8A8_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain8A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 8 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain8A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain8A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 8, 1000000#64, 512#64, 513#64, driftsortMain8A8_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`8A8`, 8B / align 8). -/
public theorem ruststd_driftsort_main_8a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 8 8 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain8A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain8A8CanonAtom driftsortMain8A8_ccTable driftsortMain8A8_cc
    driftsortMain8A8_hints driftsortMain8A8_l1 driftsortMain8A8_l2
    8 8 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain8A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain8A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain8A8Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain8A8_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain8A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain8A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`8A8`, 8B / align 8). -/
public theorem ruststd_driftsort_main_8a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 8 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_8a8_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`8A8`, `len ≤ 512`, zero allocator). -/
public theorem ruststd_driftsort_main_8a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain8A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain8A8CanonAtom driftsortMain8A8_ccTable driftsortMain8A8_cc
    driftsortMain8A8_hints driftsortMain8A8_l1 driftsortMain8A8_l2
    8 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain8A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain8A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain8A8Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain8A8_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain8A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain8A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`8A8`, `len ≤ 512`, zero allocator). -/
public theorem ruststd_driftsort_main_8a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain8A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 8 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 8 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_8a8_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 11. Layout `16A8` (`elemSize = 16, elemAlign = 8`) -/

private theorem driftsortMain16A8_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 16 8 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain16A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 16 8 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain16A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain16A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 16 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 16 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 16, 8, 4, 500000#64, 256#64, 257#64, 0x7ffffffffffffff8#64,
    driftsortMain16A8_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain16A8_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 16 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain16A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 16 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain16A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain16A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 16 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 16 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 16, 500000#64, 256#64, 257#64, driftsortMain16A8_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`16A8`, 16B / align 8). -/
public theorem ruststd_driftsort_main_16a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain16A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 16 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 16 8 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain16A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain16A8CanonAtom driftsortMain16A8_ccTable driftsortMain16A8_cc
    driftsortMain16A8_hints driftsortMain16A8_l1 driftsortMain16A8_l2
    16 8 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain16A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain16A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain16A8Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain16A8_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain16A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain16A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`16A8`, 16B / align 8). -/
public theorem ruststd_driftsort_main_16a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain16A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 16 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 16 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_16a8_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`16A8`, `len ≤ 256`, zero allocator). -/
public theorem ruststd_driftsort_main_16a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain16A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 16 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 16 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain16A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain16A8CanonAtom driftsortMain16A8_ccTable driftsortMain16A8_cc
    driftsortMain16A8_hints driftsortMain16A8_l1 driftsortMain16A8_l2
    16 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain16A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain16A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain16A8Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain16A8_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain16A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain16A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`16A8`, `len ≤ 256`, zero allocator). -/
public theorem ruststd_driftsort_main_16a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain16A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 16 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 16 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_16a8_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 12. Layout `32A8` (`elemSize = 32, elemAlign = 8`) -/

private theorem driftsortMain32A8_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 32 8 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain32A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 32 8 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain32A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain32A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 32 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 32 8 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 32, 8, 5, 250000#64, 128#64, 129#64, 0x7ffffffffffffff8#64,
    driftsortMain32A8_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain32A8_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 32 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain32A8_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 32 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain32A8_l2 ab
        (fun rets => |==> (allocaRes driftsortMain32A8_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 32 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 32 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 32, 250000#64, 128#64, 129#64, driftsortMain32A8_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`32A8`, 32B / align 8). -/
public theorem ruststd_driftsort_main_32a8_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain32A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 32 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 32 8 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain32A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain32A8CanonAtom driftsortMain32A8_ccTable driftsortMain32A8_cc
    driftsortMain32A8_hints driftsortMain32A8_l1 driftsortMain32A8_l2
    32 8 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain32A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain32A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain32A8Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain32A8_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain32A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain32A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`32A8`, 32B / align 8). -/
public theorem ruststd_driftsort_main_32a8_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain32A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 32 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 32 8 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_32a8_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`32A8`, `len ≤ 128`, zero allocator). -/
public theorem ruststd_driftsort_main_32a8_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain32A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 32 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 32 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain32A8AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain32A8CanonAtom driftsortMain32A8_ccTable driftsortMain32A8_cc
    driftsortMain32A8_hints driftsortMain32A8_l1 driftsortMain32A8_l2
    32 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain32A8_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain32A8Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain32A8Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain32A8_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain32A8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain32A8AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`32A8`, `len ≤ 128`, zero allocator). -/
public theorem ruststd_driftsort_main_32a8_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain32A8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 32 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 32 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_32a8_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

/-! ## 13. Layout `64A16` (`elemSize = 64, elemAlign = 16`) -/

private theorem driftsortMain64A16_wp_full {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainSpec ops 64 16 b ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain64A16_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainEnvCtx ops 64 16 b ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain64A16_l2 ab
        (fun rets => |==> (allocaRes driftsortMain64A16_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 64 16 b ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainSpec ops 64 16 b ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_shift_full_proof 64, 16, 6, 125000#64, 64#64, 65#64, 0x7ffffffffffffff0#64,
    driftsortMain64A16_l2, ops, b, P, Q, driftStackNeed, ab

private theorem driftsortMain64A16_wp_stack_only {onExit : ProcessOutcome → Prop}
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 3 0
        (driftsortMainStackOnlySpec 64 ptr len cmpPtr P Q driftStackNeed)).pre args ∗
      allocaRes driftsortMain64A16_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (driftsortMainStackOnlyEnvCtx 64 ptr len cmpPtr P Q driftStackNeed ab)
        { tlsBase := 0#64 } driftsortMain64A16_l2 ab
        (fun rets => |==> (allocaRes driftsortMain64A16_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 64 ptr len cmpPtr P Q driftStackNeed)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 3 0
            (driftsortMainStackOnlySpec 64 ptr len cmpPtr P Q driftStackNeed)).post args rets)
        (fun out _ => onExit out) args := by
  driftsort_hs_stack_only_proof 64, 125000#64, 64#64, 65#64, driftsortMain64A16_l2, P, Q, driftStackNeed, ab

/-- Universal placement-generic `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`64A16`, 64B / align 16). -/
public theorem ruststd_driftsort_main_64a16_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain64A16Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 64 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainSpec ops 64 16 b ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain64A16AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_full_fnSpecAt (pl := pl') (plReal := pl) ops
    driftsortMain64A16CanonAtom driftsortMain64A16_ccTable driftsortMain64A16_cc
    driftsortMain64A16_hints driftsortMain64A16_l1 driftsortMain64A16_l2
    64 16 b ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hChk := driftsortMain64A16_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain64A16Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain64A16Atom hMatch))
    (hOpsCtx := hOpsCtx)
    (hNoAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_noAlloc]
        using hNoAllocTgt)
    (hAllocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_alloc]
        using hAllocTgt)
    (hDeallocAddr := by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_dealloc]
        using hDeallocTgt)
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain64A16_wp_full ops b ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain64A16CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain64A16AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Universal placement-generic `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`64A16`, 64B / align 16). -/
public theorem ruststd_driftsort_main_64a16_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (b : B) (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain64A16Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.resolveTarget t.noAllocShimTarget 0 = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.resolveTarget t.allocTarget 0 = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.resolveTarget t.deallocTarget 0 = pl.symAddr ops.deallocSym)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 64 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainSpec ops 64 16 b ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_64a16_fnSpecAt ops atom t b ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hOpsCtx hNoAllocTgt hAllocTgt hDeallocTgt hDriftSort)

/-- Stack-only `FnSpecAt` for Rust 1.98.1 `driftsort_main` (`64A16`, `len ≤ 64`, zero allocator). -/
public theorem ruststd_driftsort_main_64a16_stack_only_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain64A16Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 64 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftsortMainStackOnlySpec 64 ptr len cmpPtr P Q driftStackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftsortMain64A16AtomId atom.id t.symMap
  have hRes := driftsortMain_canon_stack_only_fnSpecAt (pl := pl')
    driftsortMain64A16CanonAtom driftsortMain64A16_ccTable driftsortMain64A16_cc
    driftsortMain64A16_hints driftsortMain64A16_l1 driftsortMain64A16_l2
    64 ptr len cmpPtr P Q driftStackNeed
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (hChk := driftsortMain64A16_atom_ok)
    (hCode := Entails.trans hCode (codeAtomLoaded_of_isDriftsortMain64A16Atom hMatch))
    (hVen := Entails.trans hVen (atomVeneersLoaded_of_isDriftsortMain64A16Atom hMatch))
    (hDriftSort := fun scPtr scCap => by
      simpa [pl', driftPullPlacementTarget_resolveTarget_sym, driftsortMainTargets_symMap_sort]
        using hDriftSort scPtr scCap)
    (hWp := driftsortMain64A16_wp_stack_only ptr len cmpPtr P Q driftStackNeed)
  have hId : pl'.atomAddr driftsortMain64A16CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonDriftsortMain64A16AtomId atom.id t.symMap
  rwa [hId] at hRes

/-- Stack-only `AbiCallOk` for Rust 1.98.1 `driftsort_main` (`64A16`, `len ≤ 64`, zero allocator). -/
public theorem ruststd_driftsort_main_64a16_stack_only_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftsortMainTargets)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat)
    (hMatch : isDriftsortMain64A16Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hDriftSort : ∀ (scratchPtr scratchCap : BitVec 64),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.driftSortTarget 0)
        (driftSortAbstractSpec 64 ptr len scratchPtr scratchCap (decide (len.toNat < 65)) cmpPtr P Q driftStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftsortMainStackOnlySpec 64 ptr len cmpPtr P Q driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_main_64a16_stack_only_fnSpecAt atom t ptr len cmpPtr P Q driftStackNeed
      hMatch hCode hVen hDriftSort)

end VerifiedLibraries.RustStd.Sort
