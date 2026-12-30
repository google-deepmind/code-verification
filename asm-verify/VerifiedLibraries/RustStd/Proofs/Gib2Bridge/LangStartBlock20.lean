/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartAt
import VerifiedLibraries.RustStd.Proofs.Rt.CleanupV4
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
import VerifiedLibraries.RustStd.Proofs.Sync.Once
import VerifiedLibraries.RustStd.Generated.Rt.CleanupV4

/-!
# Relational V5 WP Proof of `lang_start_internal` Main-Call & Cleanup Tail (`BLK 20 → 31 → 21 → 22`)

- **Layer / Role**: Untrusted proof leaf (`Role::Proof`, `0` TCB).
- **Purpose**: Generalizes `RtV4.langStart_wpBlock20` over an existential outcome witness
  `a : α` (carrying e.g. `(exitByte, outBytes, stdoutInit, endPhys, endSlots)`) returned by
  `main`, allowing the `Once::call` cleanup contract `onceSpec a` and cleanup pre/post states to
  depend on `a` (unifying initialized and uninitialized `STDOUT` cleanup paths) while reclaiming
  `[ab 0 .. ab 0 + 160)` via `|==>` at `Term.ret`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Gib2Bridge

open Arm64
open AsmCore.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Process
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.RtV4

private theorem cleanup_align_mask {a : BitVec 64} (hal : a.toNat % 4 = 0) :
    (a &&& 3#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]
  simpa using hal

private theorem shl32_ashr32_eq_signExtend (v : BitVec 64) :
    (v <<< (32#64).toNat).sshiftRight (32#64).toNat = (v.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
    BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.toNat_ofNat, BitVec.msb_eq_getLsbD_last]
  have h32 : 32 % 2 ^ 64 = 32 := rfl
  rw [h32]
  by_cases hlt : i < 32
  · have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h3 : 32 + i - 32 = i := by omega
    have h4 : ¬ (64 ≤ i) := by omega
    simp [hlt, hi, h1, h2, h3, h4]
  · have h1 : ¬ (32 + i < 64) := by omega
    have h4 : ¬ (64 ≤ i) := by omega
    simp [hlt, hi, h1, h4]

private theorem split_stack_for_cleanup {a : BitVec 64} {actBs : List (BitVec 8)}
    (hlen : actBs.length = 152) :
    (ptsTo a .full actBs ∗ ptsToUninit (a + 152#64) 8) ⊢
      (ptsTo a .full (actBs.take 8) ∗
       ptsTo (a + 8#64) .full (actBs.drop 8) ∗
       ptsToUninit (a + 152#64) 4 ∗
       ptsToUninit (a + 156#64) 1 ∗
       ptsToUninit (a + 157#64) 3) := by
  have hAct : actBs = actBs.take 8 ++ actBs.drop 8 := (List.take_append_drop 8 actBs).symm
  have hLen1 : (actBs.take 8).length = 8 := by simp [hlen]
  have hLen2 : (actBs.drop 8).length = 144 := by simp [hlen]
  have hP1 : ptsTo a .full actBs =
      (ptsTo a .full (actBs.take 8) ∗ ptsTo (a + 8#64) .full (actBs.drop 8)) := by
    have h := ptsTo_append (addr := a) (dq := .full) (bs1 := actBs.take 8) (bs2 := actBs.drop 8)
      (by rw [hLen1, hLen2]; omega)
    rw [← hAct, hLen1] at h; exact h
  have hU1 : ptsToUninit (a + 152#64) 8 =
      (ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 4) := by
    have h := ptsToUninit_add (addr := a + 152#64) (m := 4) (n := 4) (by omega)
    have hadd : a + 152#64 + BitVec.ofNat 64 4 = a + 156#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hU2 : ptsToUninit (a + 156#64) 4 =
      (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3) := by
    have h := ptsToUninit_add (addr := a + 156#64) (m := 1) (n := 3) (by omega)
    have hadd : a + 156#64 + BitVec.ofNat 64 1 = a + 157#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  rw [hP1, hU1, hU2]
  sep_perm

private theorem reclaim_stack_after_cleanup {a : BitVec 64} {bs0 bs8 : List (BitVec 8)}
    {b156 : BitVec 8}
    (hl0 : bs0.length = 8) (hl8 : bs8.length = 144) (hnw : a.toNat + 160 ≤ 2 ^ 64) :
    (ptsTo a .full bs0 ∗ ptsTo (a + 8#64) .full bs8 ∗
     ptsToUninit (a + 152#64) 4 ∗ ptsTo (a + 156#64) .full [b156] ∗
     ptsToUninit (a + 157#64) 3) ⊢
      |==> allocaRes langStart_l2.allocas (fun _ => a) := by
  have hu0 : ptsTo a .full bs0 ⊢ |==> ptsToUninit a 8 := by
    rw [← hl0]; exact ptsTo_uninit_of_full a bs0
  have hu8 : ptsTo (a + 8#64) .full bs8 ⊢ |==> ptsToUninit (a + 8#64) 144 := by
    rw [← hl8]; exact ptsTo_uninit_of_full (a + 8#64) bs8
  have hu156 : ptsTo (a + 156#64) .full [b156] ⊢ |==> ptsToUninit (a + 156#64) 1 :=
    ptsTo_uninit_of_full (a + 156#64) [b156]
  have hStep :
      (ptsTo a .full bs0 ∗ ptsTo (a + 8#64) .full bs8 ∗
       ptsToUninit (a + 152#64) 4 ∗ ptsTo (a + 156#64) .full [b156] ∗
       ptsToUninit (a + 157#64) 3) ⊢
        |==> (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144 ∗
              ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 1 ∗
              ptsToUninit (a + 157#64) 3) := by
    refine Entails.trans (sepConj_mono hu0 (sepConj_mono hu8
      (sepConj_mono Entails.rfl (sepConj_mono hu156 Entails.rfl)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (bupd_frame_r _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact bupd_sepConj _ _
  refine Entails.trans hStep (bupd_mono ?_)
  have hM1 : (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3) =
      ptsToUninit (a + 156#64) 4 := by
    have h := (ptsToUninit_add (addr := a + 156#64) (m := 1) (n := 3) (by omega)).symm
    have hadd : a + 156#64 + BitVec.ofNat 64 1 = a + 157#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hM2 : (ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 4) =
      ptsToUninit (a + 152#64) 8 := by
    have h := (ptsToUninit_add (addr := a + 152#64) (m := 4) (n := 4) (by omega)).symm
    have hadd : a + 152#64 + BitVec.ofNat 64 4 = a + 156#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hM3 : (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144) =
      ptsToUninit a 152 := by
    exact (ptsToUninit_add (addr := a) (m := 8) (n := 144) (by omega)).symm
  have hM4 : (ptsToUninit a 152 ∗ ptsToUninit (a + 152#64) 8) =
      ptsToUninit a 160 := by
    exact (ptsToUninit_add (addr := a) (m := 152) (n := 8) (by omega)).symm
  have hAlloca : allocaRes langStart_l2.allocas (fun _ => a) =
      (⌜a.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit a 160 ∗ emp) := by
    change allocaRes [{ size := 160, align := 16 }] (fun _ => a) = _
    exact allocaRes_singleton _ _
  rw [hAlloca]
  refine Entails.trans (Q := (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144) ∗
      (ptsToUninit (a + 152#64) 4 ∗ (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3)))
      (by sep_perm) ?_
  rw [hM1, hM2, hM3, hM4]
  refine pure_sepConj_intro_left hnw ?_
  exact Entails.of_eq (sepConj_emp _).symm

private theorem wpOps_callInd_eq
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (tgt : BitVec 64) (spec : V4CallSpec SepProp) (argVals : List Val)
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post argVals retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre argVals ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.callInd tgtVar cc argVars :: rest) env k := by
  exact wpOps_callInd_mid (A := arm64V4Arch) (spec := spec) (F := P)
    (hInd := by change envCtx.callsInd (envGet env tgtVar).as64 cc spec; rw [hTgt]; exact hCall)
    (hPre := by rw [arm64V4Arch_logic_sepConj, hArgs]; exact Entails.rfl)
    (hCont := fun retVals => by
      rw [arm64V4Arch_logic_sepConj, hArgs]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) (hRest retVals))

private theorem bitvec_add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; exact BitVec.add_zero x

local macro "v4_skip_pure" : tactic =>
  `(tactic| (
    refine wpOps_skipPure_eq rfl ?_
    dsimp only [stepPurePrefix, evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    try simp only [Val.asInt_int, bitvec_add_ofInt_zero]))

public section

/-- Relational V5 WP theorem for the main-call + cleanup tail (`BLK 20 → 31 → 21 → 22`) of
    `langStart_l2`. Parameterized by an arbitrary existential witness `a : α` returned by `main`
    so the return code `retCode a`, `Once::call` contract `onceSpec a`, and cleanup pre/post states
    can depend on `a` (e.g. `(exitByte, outBytes, stdoutInit, endPhys, endSlots)`). Reclaims
    `[ab 0 .. ab 0 + 160)` via `|==>` at `Term.ret`. -/
theorem langStart_wpBlock20_rel {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {unixBase cleanupAddr cleanupVtabAddr cleanupPanicLocAddr : BitVec 64}
    {mainDataPtr argvVal vtablePtr argcVal mainFnAddr errnoPtr : BitVec 64}
    {retCode : α → BitVec 32} {dqVt : Dfrac} {actBs : List (BitVec 8)}
    {mainPre mainFrame errnoPre errnoPost casPre casPost frame : SepProp}
    {mainPost cleanupPre cleanupPost onceFrame postCleanupFrame : α → SepProp}
    {mainSpec errnoSpec cas8AcqSpec : V4CallSpec SepProp}
    {onceSpec : α → V4CallSpec SepProp}
    (hSym11 : envCtx.symAddr 11 = unixBase)
    (hSym13 : envCtx.symAddr 13 = cleanupAddr)
    (hSym14 : envCtx.symAddr 14 = cleanupVtabAddr)
    (hSym15 : envCtx.symAddr 15 = cleanupPanicLocAddr)
    (hCleanupAl : cleanupAddr.toNat % 4 = 0)
    (hActLen : actBs.length = 152)
    (hAbNw : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hMainCall : envCtx.callsInd mainFnAddr 6 mainSpec)
    (hMainPre :
      (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗ mainPre) ⊢
      mainSpec.pre [.int .w64 mainDataPtr] ∗ mainFrame)
    (hMainPost : ∀ retVals, mainSpec.post [.int .w64 mainDataPtr] retVals ⊢
      ∃ₛ (r : BitVec 64) (a : α),
        ⌜retVals = [.int .w64 r] ∧ r.truncate 32 = retCode a⌝ ∗ mainPost a)
    (hMainToCleanup : ∀ a : α, (mainPost a ∗ mainFrame) ⊢
      ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
      ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
      ptsTo cleanupAddr .full (leBytes32 3#32) ∗ cleanupPre a)
    (hOnceCall : ∀ a : α, envCtx.calls 6 25 (onceSpec a))
    (hOncePre : ∀ a : α,
      (ptsTo cleanupAddr .full (leBytes32 3#32) ∗
       ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
       ptsTo (ab 0 + 156#64) .full [1#8] ∗
       cleanupPre a) ⊢
      (onceSpec a).pre [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                        .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] ∗ onceFrame a)
    (hOncePost : ∀ (a : α) (retVals : List Val),
      (onceSpec a).post [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                         .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] retVals ⊢
      ⌜retVals = []⌝ ∗
        ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
        ptsTo (ab 0 + 156#64) .full [0#8] ∗
        cleanupPost a)
    (hCleanupToErrno : ∀ a : α, (cleanupPost a ∗ onceFrame a) ⊢ errnoPre ∗ casPre ∗ postCleanupFrame a)
    (hErrnoCall : envCtx.calls 7 1 errnoSpec)
    (hErrnoPre : errnoPre ⊢ errnoSpec.pre [])
    (hErrnoPost : ∀ retVals, errnoSpec.post [] retVals ⊢
      ⌜retVals = [.int .w64 errnoPtr]⌝ ∗ errnoPost)
    (hCasCall : envCtx.calls 8 16 cas8AcqSpec)
    (hCasPre : (ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗ casPre) ⊢
      cas8AcqSpec.pre [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)])
    (hCasPost : ∀ retVals,
      cas8AcqSpec.post [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] retVals ⊢
      ⌜retVals = [.int .w64 0#64]⌝ ∗ casPost)
    (hFinalPost : ∀ a : α,
      (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
       ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
       errnoPost ∗ casPost ∗ postCleanupFrame a ∗ frame) ⊢
      post [.int .w64 ((retCode a).signExtend 64)]) :
    (ptsTo (ab 0) .full actBs ∗
     ptsToUninit (ab 0 + 152#64) 8 ∗
     ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗
     ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
     mainPre ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg langStart_l2 ab
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ tailPost rets))
        onExit 20
        [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
         .int .w64 argcVal, .int .w64 (ab 0 + 160#64)] := by
  have hAllocaEq : allocaRes langStart_l2.allocas ab = allocaRes langStart_l2.allocas (fun _ => ab 0) := by
    change allocaRes [{ size := 160, align := 16 }] ab =
      allocaRes [{ size := 160, align := 16 }] (fun _ => ab 0)
    simp only [allocaRes_singleton]
  refine Entails.trans
    (Q := (ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8) ∗
      (ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗
       ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗
       ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
       mainPre ∗ frame)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (split_stack_for_cleanup hActLen) Entails.rfl) ?_
  -- Step BLK 20
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 20 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure; rw [hSym11]
  refine Entails.trans (Q := ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 24#64) (leBytes64 0#64) (leBytes64 argcVal)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  v4_skip_pure
  refine Entails.trans (Q := ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 32#64) (leBytes64 0#64) (leBytes64 argvVal)
    (by change unixBase + 24#64 + 8#64 = unixBase + 32#64; rw [BitVec.add_assoc]; rfl)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  v4_skip_pure
  refine Entails.trans (Q := ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) (.int .w64 mainFnAddr)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  v4_skip_pure; rw [BitVec.zero_or]
  -- Indirect call to `main`
  refine Entails.trans (Q := mainSpec.pre [.int .w64 mainDataPtr] ∗ mainFrame ∗ _)
    (Entails.trans
      (Q := (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
             ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗ mainPre) ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono hMainPre Entails.rfl) (by sep_perm))) ?_
  refine wpOps_callInd_eq mainFnAddr mainSpec [.int .w64 mainDataPtr]
    (by rfl) (by rfl) hMainCall ?_
  intro retMain
  refine Entails.trans (Q := mainSpec.post [.int .w64 mainDataPtr] retMain ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hMainPost retMain) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rMain => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun a => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetMainEq, hTruncMain⟩ => ?_
  subst hRetMainEq
  refine Entails.trans (Q := (mainPost a ∗ mainFrame) ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hMainToCleanup a) Entails.rfl) ?_
  v4_skip_pure; rw [hSym13]
  refine wpOps_assert_erased (A := arm64V4Arch)
    (by simp [envGet, Val.asBool, cleanup_align_mask hCleanupAl]) ?_
  refine Entails.trans (Q := ptsTo cleanupAddr .full (leBytes32 3#32) ∗ _) (by sep_perm) ?_
  refine wpOps_loadAtm_eq cleanupAddr .full (leBytes32 3#32) (.int .w32 3#32)
    (by rfl) (by rfl) (decodeLE_w32 _) ?_
  v4_skip_pure
  dsimp only [wpOps]
  have hSextEq : (rMain <<< ((32#64).toNat % W.w64.bits)).sshiftRight ((32#64).toNat % W.w64.bits) =
      (retCode a).signExtend 64 := by
    change (rMain <<< (32#64).toNat).sshiftRight (32#64).toNat = (retCode a).signExtend 64
    rw [shl32_ashr32_eq_signExtend, hTruncMain]
  refine wpTerm_condBr_true [.int .w64 ((retCode a).signExtend 64), .int .w64 (ab 0 + 160#64)]
    (by rfl) (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]; rw [hSextEq]) ?_
  -- Step BLK 31 (`Once::call` with `onceSpec a`)
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 31 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure
  refine Entails.trans (Q := ptsToUninit (ab 0 + 156#64) 1 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w8) (ab 0 + 156#64) [1#8]
    (by
      change ab 0 + 160#64 + 0xfffffffffffffffc#64 = ab 0 + 156#64
      rw [BitVec.add_assoc]; congr 1)
    (by simp [envGet, encodeLE_w8]) ?_
  v4_skip_pure
  refine Entails.trans (Q := ptsTo (ab 0) .full (actBs.take 8) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0) (actBs.take 8) (leBytes64 (ab 0 + 156#64))
    (by rfl) (by simp [hActLen])
    (by
      have hSub : ab 0 + 160#64 - 4#64 = ab 0 + 156#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      simp [envGet, encodeLE_w64, hSub]) ?_
  v4_skip_pure; rw [hSym13, hSym14, hSym15]
  refine Entails.trans
    (Q := (onceSpec a).pre [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                            .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] ∗ onceFrame a ∗ _)
    (Entails.trans
      (Q := (ptsTo cleanupAddr .full (leBytes32 3#32) ∗
             ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
             ptsTo (ab 0 + 156#64) .full [1#8] ∗
             cleanupPre a) ∗ _)
      (by sep_perm) (Entails.trans (sepConj_mono (hOncePre a) Entails.rfl) (by sep_perm))) ?_
  refine wpOps_call_eq (onceSpec a) _ (by simp [envGetList, envGet]) (hOnceCall a) ?_
  intro retOnce
  refine Entails.trans
    (Q := (onceSpec a).post [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                             .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] retOnce ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hOncePost a retOnce) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetOnceEq => ?_
  subst hRetOnceEq
  refine Entails.trans (Q := (cleanupPost a ∗ onceFrame a) ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hCleanupToErrno a) Entails.rfl) ?_
  dsimp only [wpOps]
  refine wpTerm_br_eq [.int .w64 ((retCode a).signExtend 64)] (by rfl) ?_
  -- Step BLK 21 (`__errno_location` + `__aarch64_cas8_acq`)
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 21 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine Entails.trans (Q := errnoSpec.pre [] ∗ _)
    (Entails.trans (Q := errnoPre ∗ _) (by sep_perm) (sepConj_mono hErrnoPre Entails.rfl)) ?_
  refine wpOps_call_eq errnoSpec [] (by rfl) hErrnoCall ?_
  intro retErrno
  refine Entails.trans (Q := errnoSpec.post [] retErrno ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hErrnoPost retErrno) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetErrnoEq => ?_
  subst hRetErrnoEq
  v4_skip_pure; rw [hSym11, BitVec.zero_or]
  refine Entails.trans
    (Q := cas8AcqSpec.pre [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] ∗ _)
    (Entails.trans
      (Q := (ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗ casPre) ∗ _)
      (by sep_perm) (sepConj_mono hCasPre Entails.rfl)) ?_
  refine wpOps_call_eq cas8AcqSpec _ (by simp [envGetList, envGet]) hCasCall ?_
  intro retCas
  refine Entails.trans
    (Q := cas8AcqSpec.post [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] retCas ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hCasPost retCas) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetCasEq => ?_
  subst hRetCasEq
  v4_skip_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false [.int .w64 ((retCode a).signExtend 64)]
    (by rfl) (by rfl) ?_
  -- Step BLK 22 (`ret`)
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 22 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure; rw [BitVec.zero_or]
  dsimp only [wpOps]
  refine wpTerm_ret_eq [.int .w64 ((retCode a).signExtend 64)] (by rfl) ?_
  rw [hAllocaEq]
  refine Entails.trans
    (Q := (ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
           ptsTo (ab 0 + 8#64) .full (actBs.drop 8) ∗
           ptsToUninit (ab 0 + 152#64) 4 ∗
           ptsTo (ab 0 + 156#64) .full [0#8] ∗
           ptsToUninit (ab 0 + 157#64) 3) ∗
          (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
           ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
           ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
           errnoPost ∗ casPost ∗ postCleanupFrame a ∗ frame))
    (by sep_perm) ?_
  refine Entails.trans
    (sepConj_mono (reclaim_stack_after_cleanup (by rfl) (by simp [hActLen]) hAbNw) (hFinalPost a)) ?_
  exact bupd_frame_r _ _

private theorem rtCleanupUninit_ab_facts {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout 96
      [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved] ab) :
    ab 0 + 32#64 + 0x1c#64 = ab 1 + 4#64 ∧ ab 1 + 4#64 ≠ 0#64 := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have h0 : frameChunksAb sp0 96
      [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved] 0 =
      sp0 + BitVec.ofInt 64 (-96) := rfl
  have h1 : frameChunksAb sp0 96
      [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved] 1 =
      sp0 + BitVec.ofInt 64 (-40) := rfl
  rw [h0, h1]
  refine ⟨by rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1, ?_⟩
  intro hEq
  have hN : (sp0 + BitVec.ofInt 64 (-40) + 4#64).toNat = 0 := by rw [hEq]; rfl
  have hSum : sp0 + BitVec.ofInt 64 (-40) + 4#64 = sp0 + 0xffffffffffffffdc#64 := by
    rw [BitVec.add_assoc]; congr 1
  rw [hSum, BitVec.toNat_add] at hN
  have hc : (0xffffffffffffffdc#64 : BitVec 64).toNat = 2 ^ 64 - 36 := by decide
  rw [hc] at hN
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  omega

private theorem split_uninit8_at4 (a : BitVec 64) :
    ptsToUninit a 8 =
      (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 1 ∗ ptsToUninit (a + 5#64) 3) := by
  have h1 : ptsToUninit a 8 = (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 4) :=
    ptsToUninit_add (addr := a) (m := 4) (n := 4) (by omega)
  have h2 : ptsToUninit (a + 4#64) 4 = (ptsToUninit (a + 4#64) 1 ∗ ptsToUninit (a + 5#64) 3) := by
    have h := ptsToUninit_add (addr := a + 4#64) (m := 1) (n := 3) (by omega)
    have hadd : a + 4#64 + BitVec.ofNat 64 1 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  rw [h1, h2]

private theorem base_add_4096_ne_zero_rel {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) :
    base + 4096#64 ≠ 0#64 := by
  intro heq
  have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin
  have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h0
  omega

/-- V5 proof of `rtCleanupClosureAtom` on the uninitialized `STDOUT` path using the non-null
    `onceLockStdoutCleanupInitNonnullSpec` (discharging `flagPtr ≠ 0#64` directly from the
    16-byte-aligned stack frame layout of `rtCleanupClosureUninit_lower_l2`). -/
private theorem rt_cleanup_closure_uninit_nonnull_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dropPre dropPost : SepProp)
    (hlk : StdoutCleanupUninitLinked pl)
    (hclCode : ctx ⊢ langStartCleanupCodeCtx pl)
    (hstCode : ctx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec handlerVal 304 dropPre dropPost)) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec closurePtr (96 + Nat.max 160 304)
        (rtCleanupUninitPre pl closurePtr optPtr handlerVal .full .full
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl)
          dropPre)
        (rtCleanupUninitPost pl closurePtr optPtr handlerVal .full .full
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl)
          dropPost)) := by
  have hInit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag) :=
    stdout_cleanup_initialize_nonnull_atom_ok dqLse lseFlag hlk hclCode hstCode hlse
  let initV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 1 0) 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 ≠ 0#64⌝ ∗ ptsToU8 x0 .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [x0] => ptsToU8 x0 .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl
        | _ => ⌜False⌝)
  let dropV4Spec : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 1 0) 1 0
      (fun xs => match xs with | [x0] => ⌜x0 = handlerVal⌝ ∗ dropPre | _ => ⌜False⌝)
      (fun _ _ => dropPost)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => match s with
        | 0 => stdoutGlobalAddr pl
        | 1 => unixGlobalsAddr pl
        | _ => 0#64
      calls := fun s cc spec =>
        (s = 0 ∧ cc = ccId_gpr 1 0 ∧ spec = initV4Spec) ∨
        (s = 1 ∧ cc = ccId_gpr 1 0 ∧ spec = dropV4Spec)
      callsInd := fun _ _ _ => False }
  have hCodeCl : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl := by
    refine Entails.trans hclCode ?_; unfold langStartCleanupCodeCtx; sep_frame
  have hLower := rtCleanupClosureUninit_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) 160 304 hCodeCl hlk.ven_cl_1bc hlk.ven_cl_18c rfl rfl
    (fun spec h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
      · exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 0) (stackNeed := 160) (Nat.le_refl _)
          (fun rb => by dsimp only [onceLockStdoutCleanupInitNonnullSpec, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [onceLockStdoutCleanupInitNonnullSpec, aapcs64GprVals]; exact Entails.rfl)
          hInit
      · cases h01)
    (fun spec h => by
      rcases h with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
      · cases h10
      · exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 0) (stackNeed := 304) (Nat.le_refl _)
          (fun rb => by dsimp only [dropHandlerCallSpec, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [dropHandlerCallSpec, aapcs64GprVals]; exact Entails.rfl)
          hdrop)
  let v4TopSpec : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 1 0) 1 0
      (fun xs => match xs with
        | [x0] => ⌜x0 = closurePtr⌝ ∗
            rtCleanupUninitPre pl closurePtr optPtr handlerVal .full .full
              (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadZero pl)
              dropPre
        | _ => ⌜False⌝)
      (fun _ _ =>
        rtCleanupUninitPost pl closurePtr optPtr handlerVal .full .full
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ StdoutPayloadDummy pl)
          dropPost)
  have hStdAl : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 :=
    stdoutGlobal_once_align hlk.stdout_align hlk.stdout_bound48
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := v4TopSpec)
    (by dsimp only [onceClosureSpec]; omega)
    (fun rb => by
      have hA : readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := rfl
      rw [hA]
      dsimp only [onceClosureSpec, v4TopSpec, mkV4GprSpec, matchGprList]
      exact Entails.rfl)
    (fun rb rb' => by
      have hA : readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] := rfl
      have hR : readCallConvRets cc1_0 rb' = [] := rfl
      rw [hA, hR]
      dsimp only [onceClosureSpec, v4TopSpec, mkV4GprSpec, matchGprList]
      exact Entails.rfl)
    hLower ?_
  intro args ab hLay
  rcases rtCleanupUninit_ab_facts hLay with ⟨hFlagEq, hFlagNe⟩
  refine matchGprList_sep_elim 1 args _ (allocaRes rtCleanupClosureUninit_l2.allocas ab)
    (fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } rtCleanupClosureUninit_l2 ab
      (fun rets => |==> (allocaRes rtCleanupClosureUninit_l2.allocas ab ∗ v4TopSpec.post a rets))
      (fun rets => |==> (allocaRes rtCleanupClosureUninit_l2.allocas ab ∗ v4TopSpec.post a rets))
      (fun out _ => onExit out) a)
    fun xs hxs => ?_
  rcases xs with _ | ⟨x0, _ | _⟩ <;> try (simp at hxs)
  dsimp only [List.map]
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hEqCl => ?_
  subst x0
  have hAllocaEq : allocaRes rtCleanupClosureUninit_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗
       (⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp)) := by
    change allocaRes [{ size := 32, align := 8 }, { size := 8, align := 8 }] ab = _; rfl
  rw [hAllocaEq]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hNw0 => ?_
  refine pure_sepConj_elim_left fun hNw1 => ?_
  rw [split_uninit8_at4 (ab 1)]
  dsimp only [rtCleanupUninitPre, ptsToU64, ptsToU32, ptsToU8]
  -- Enter BLK 0
  dsimp only [wpFnTerm]
  refine wpBlockTerm_step_erased _ _ rtCleanupClosureUninit_l2 ab _ _ _ 0 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure
  refine Entails.trans (Q := ptsTo closurePtr .full (leBytes64 optPtr) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq closurePtr .full (leBytes64 optPtr) (.int .w64 optPtr)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  refine Entails.trans (Q := ptsTo optPtr .full [1#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq optPtr .full [1#8] (.int .w8 1#8)
    (by rfl) (by rfl) (decodeLE_w8 _) ?_
  v4_skip_pure
  refine Entails.trans (Q := ptsTo optPtr .full [1#8] ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq optPtr [1#8] [0#8]
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w8]) ?_
  v4_skip_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false [.int .w64 (ab 0 + 32#64)] (by rfl) (by rfl) ?_
  -- BLK 1
  refine wpBlockTerm_step_erased _ _ rtCleanupClosureUninit_l2 ab _ _ _ 1 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure
  refine Entails.trans (Q := ptsToUninit (ab 1 + 4#64) 1 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w8) (ab 1 + 4#64) [0#8]
    (by simpa [envGet] using hFlagEq) (by simp [envGet, encodeLE_w8]) ?_
  v4_skip_pure
  refine wpOps_assert_erased (A := arm64V4Arch)
    (by simp [envGet, envCtx, Val.asBool, cleanup_align_mask hStdAl]) ?_
  refine Entails.trans (Q := ptsTo (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) ∗ _)
    (by sep_perm) ?_
  refine wpOps_loadAtm_eq (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) (.int .w32 3#32)
    (by rfl) (by rfl) (decodeLE_w32 _) ?_
  v4_skip_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_true [.int .w64 (ab 0 + 32#64)] (by rfl) (by rfl) ?_
  -- BLK 6 (`OnceLock<Stdout>::initialize`)
  refine wpBlockTerm_step_erased _ _ rtCleanupClosureUninit_l2 ab _ _ _ 6 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure
  refine Entails.trans (Q := initV4Spec.pre [.int .w64 (ab 1 + 4#64)] ∗ _)
    (by
      dsimp only [initV4Spec, mkV4GprSpec, matchGprList, ptsToU8, ptsToU32]
      refine Entails.trans (Q := (ptsTo (ab 1 + 4#64) .full [0#8] ∗
        ptsTo (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) ∗
        ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
        StdoutPayloadZero pl) ∗ _) (by sep_perm) ?_
      refine sepConj_mono (pure_sepConj_intro_left hFlagNe Entails.rfl) Entails.rfl) ?_
  refine wpOps_call_eq initV4Spec [.int .w64 (ab 1 + 4#64)]
    (by simp [envGetList, envGet, hFlagEq]) (Or.inl ⟨rfl, rfl, rfl⟩) ?_
  intro retInit
  refine Entails.trans (Q := initV4Spec.post [.int .w64 (ab 1 + 4#64)] retInit ∗ _) (by sep_perm) ?_
  dsimp only [initV4Spec, mkV4GprSpec, matchGprList, ptsToU8, ptsToU32]
  refine Entails.trans (sepConj_mono matchGprList_0_elim Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetInit => ?_
  subst hRetInit; v4_skip_pure
  refine Entails.trans (Q := ptsTo (ab 1 + 4#64) .full [1#8] ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (ab 1 + 4#64) .full [1#8] (.int .w8 1#8)
    (by simpa [envGet] using hFlagEq) (by rfl) (decodeLE_w8 _) ?_
  v4_skip_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false [] (by rfl) (by rfl) ?_
  -- BLK 7 → BLK 4 (`drop_handler`)
  refine wpBlockTerm_step_erased _ _ rtCleanupClosureUninit_l2 ab _ _ _ 7 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, wpOps]
  refine wpTerm_br_eq [] (by rfl) ?_
  refine wpBlockTerm_step_erased _ _ rtCleanupClosureUninit_l2 ab _ _ _ 4 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  v4_skip_pure
  have hPg : ((unixGlobalsAddr pl + 80#64) &&& 0xfffffffffffff000#64) +
      ((unixGlobalsAddr pl + 80#64) &&& 0x0000000000000fff#64) = unixGlobalsAddr pl + 80#64 :=
    bv_page_lo12_add _
  refine Entails.trans (Q := ptsTo (unixGlobalsAddr pl + 80#64) .full (leBytes64 handlerVal) ∗ _)
    (by sep_perm) ?_
  refine wpOps_load_eq (unixGlobalsAddr pl + 80#64) .full (leBytes64 handlerVal)
    (.int .w64 handlerVal) (by simpa [envGet, envCtx] using hPg) (by rfl) (decodeLE_w64 _) ?_
  refine Entails.trans (Q := dropV4Spec.pre [.int .w64 handlerVal] ∗ _)
    (by
      dsimp only [dropV4Spec, mkV4GprSpec, matchGprList]
      refine Entails.trans (Q := dropPre ∗ _) (by sep_perm) ?_
      refine sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) Entails.rfl) ?_
  refine wpOps_call_eq dropV4Spec [.int .w64 handlerVal]
    (by simp [envGetList, envGet]) (Or.inr ⟨rfl, rfl, rfl⟩) ?_
  intro retDrop
  refine Entails.trans (Q := dropV4Spec.post [.int .w64 handlerVal] retDrop ∗ _) (by sep_perm) ?_
  dsimp only [dropV4Spec, mkV4GprSpec, matchGprList, wpOps]
  refine Entails.trans (sepConj_mono matchGprList_0_elim Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetDrop => ?_
  subst hRetDrop
  refine wpTerm_ret_eq [] (by rfl) ?_
  -- Reclaim `ab 1 + 4` and reassemble `allocaRes` + `v4TopSpec.post`
  have hRec : ptsTo (ab 1 + 4#64) .full [1#8] ⊢ |==> ptsToUninit (ab 1 + 4#64) 1 :=
    ptsTo_uninit_of_full (ab 1 + 4#64) [1#8]
  refine Entails.trans (Q := ptsTo (ab 1 + 4#64) .full [1#8] ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hRec Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [v4TopSpec, mkV4GprSpec, matchGprList, rtCleanupUninitPost, ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans
    (Q := ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (Q := _ ∗ emp) (Entails.of_eq (sepConj_emp _).symm) ?_
  sep_perm

/-- `Once::call` cleanup contract for `lang_start_internal` when `STDOUT` was never initialized
    (`Once = 3#32`), proved purely in ProofLib V5 via `rtCleanupClosureUninit_lower_l2` and
    `stdout_cleanup_initialize_nonnull_atom_ok`. -/
theorem lang_start_once_uninit_nonnull_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (ab0 tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqPanic dqRoot dqPoison dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hlk : StdoutCleanupUninitLinked pl)
    (hclCode : ctx ⊢ langStartCleanupCodeCtx pl)
    (hstCode : ctx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hab0_al : ab0.toNat % 8 = 0)
    (hbase_min : MMAP_MIN_ADDR ≤ base.toNat) (hbase_pg : base.toNat % PAGE_SIZE = 0)
    (hbase_lim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") ctx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") ctx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max 160 304)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ StdoutPayloadZero pl ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ altStackInstalled base auxPairs ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ StdoutPayloadDummy pl ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
  have hcas4_dq : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag 0#32) :=
    AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_cas4_acq_sym_ok (dfracHalf (dfracHalf dqLse)) lseFlag 0#32 hlk.sym_cas4_acq)
  have hcas4_incomp : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag Pure.ONCE_INCOMPLETE) :=
    AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_cas4_acq_sym_ok (dfracHalf dqLse) lseFlag Pure.ONCE_INCOMPLETE hlk.sym_cas4_acq)
  have hcas8_dq : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") ctx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag 0#64) :=
    AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_cas8_acq_sym_ok (dfracHalf (dfracHalf dqLse)) lseFlag 0#64 hlk.sym_cas8_acq)
  have hswp4_dq : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag 1#32) :=
    AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_swp4_rel_sym_ok (dfracHalf (dfracHalf dqLse)) lseFlag 1#32 hlk.sym_swp4_rel)
  have hswp4_run : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag Pure.ONCE_RUNNING) :=
    AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_swp4_rel_sym_ok (dfracHalf dqLse) lseFlag Pure.ONCE_RUNNING hlk.sym_swp4_rel)
  have hdrop_raw := drop_handler_active_ok_of_deps onExit pl ctx
    tp (pl.symAddr "__libc") auxvPtr base (dfracHalf (dfracHalf dqLse)) dqPanic dqRoot dqPoison .full dqLibc dqAuxv
    lseFlag auxPairs hgetauxval hsas_disable hmunmap herrno hcas4_dq hcas8_dq hswp4_dq
    hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68 hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4
  have hdrop_atoms : ctx ⊢
      (CodeAtomLoaded dropHandlerAtom pl ∗
       GotSlotFrozen pl (.sym globalPanicCountSym false)) := by
    exact Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame)
  have hdrop_ctx : ctx ⊢
      (CodeAtomLoaded dropHandlerAtom pl ∗
       GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (Entails.trans (sepConj_mono hdrop_atoms Entails.rfl) (by sep_perm))
  have hdrop := drop_handler_active_call_ok tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf (dfracHalf dqLse)) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx hdrop_ctx hdrop_raw)
  have hclos := rt_cleanup_closure_uninit_nonnull_ok ab0 (ab0 + 156#64) (base + 4096#64)
    (dfracHalf (dfracHalf dqLse)) lseFlag _ _ hlk hclCode hstCode hlse hdrop
  have honce := once_call_incomplete_sym_ok (pl := pl) (ctx := ctx)
    (pl.symAddr "__aarch64_have_lse_atomics") (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl)
    (pl.atomAddr rtCleanupClosureAtom.id) (dfracHalf dqLse) dqCleanupVtab lseFlag
    (96 + Nat.max 160 304) _ _
    hlk.sym_once_call
    (Entails.trans hclCode (by unfold langStartCleanupCodeCtx; sep_frame))
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124
    hcas4_incomp hswp4_run hclos
  have hbase_ne : base + 4096#64 ≠ 0#64 := base_add_4096_ne_zero_rel hbase_min hbase_lim
  have hunix96 : (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 := Nat.le_trans (by omega) hlk.unix_bound
  have hunix88 : (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 := Nat.le_trans (by omega) hlk.unix_bound
  refine abiCallOk_bupd_pre (hOk := honce) (by dsimp only [onceCallIncompleteSpec]; omega) (fun rb => ?_) (fun rb rb' => ?_)
  · dsimp only [onceCallIncompleteSpec, rtCleanupUninitPre, dropHandlerActiveCallPre,
      dropHandlerMutexSep, langStartThreadInfoGlobals, altStackInstalled]
    refine Entails.trans (Q := anonRange base (altStackTotalPgLen auxPairs) ∗ _) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono (anonRange_drop _ _) Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [emp_sepConj]
    refine pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans
      (Q := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ _)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono
      (Entails.of_eq (ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag))
      Entails.rfl) ?_
    have hP1 : ab0.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
      ⟨hab0_al, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, hunix88⟩
    have hP2 : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨hbase_ne, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, hunix96, haux_51, haux_nz, haux_bnd⟩
    refine Entails.trans (pure_sepConj_intro_left hP1 Entails.rfl) ?_
    refine Entails.trans (pure_sepConj_intro_left hP2 Entails.rfl) ?_
    sep_perm
  · dsimp only [onceCallIncompleteSpec, rtCleanupUninitPost, dropHandlerActiveCallPost,
      dropHandlerMutexSep, langStartThreadInfoGlobals]
    have hJoin : (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag) =
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag :=
      (ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag).symm
    refine Entails.trans (Q := (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf (dfracHalf dqLse)) lseFlag) ∗ _)
      (by sep_perm) ?_
    rw [hJoin]
    sep_perm

/-! ## V5 `AbiCallOk` & `sigaction` Lifters -/

theorem abiCallOk_exists_pre {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat}
    {pre : α → MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (h : ∀ x : α, AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := pre x, post := post }) :
    AbiCallOk onExit entry ctx { stackNeed := stackNeed, pre := fun rb => ∃ₛ x : α, pre x rb, post := post } := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only
  refine Reaches.mono_pre (P' := (∃ₛ x : α, pre x rb) ∗ _) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) ((AbiCallOk.def_iff.mp (h x)) rb cap hsp hcap)

theorem abiCallOk_pure_pre {P : Prop} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec}
    (h : P → AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { stackNeed := spec.stackNeed, pre := fun rb => ⌜P⌝ ∗ spec.pre rb, post := spec.post } := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only
  refine Reaches.mono_pre (P' := ⌜P⌝ ∗ _) (by sep_perm) ?_
  exact Reaches.assert_pure (φ := P) (by sep_frame) fun hP =>
    Reaches.mono_pre (by sep_perm) ((AbiCallOk.def_iff.mp (h hP)) rb cap hsp hcap)

theorem abiCallOk_conseq_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {pre' : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec) (hpre : ∀ rb, pre' rb ⊢ spec.pre rb) :
    AbiCallOk onExit entry ctx { spec with pre := pre' } :=
  AbiCallOk.conseq (spec := spec) (spec' := { spec with pre := pre' })
    (Nat.le_refl _) hpre (fun _ _ => Entails.rfl) hok

theorem v4Post1_eq {retVals : List Val} {v0 : BitVec 64} {f : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ rv, f [rv] ⊢ ⌜rv = v0⌝ ∗ Q) :
    matchGprList 1 retVals f ⊢ ⌜retVals = [.int .w64 v0]⌝ ∗ Q :=
  Entails.trans matchGprList_1_elim (sepExists_elim fun rv => pure_sepConj_elim_left fun hRet =>
    Entails.trans (h rv) (pure_sepConj_elim_left fun hrv => by
      subst hRet hrv; exact pure_sepConj_intro_left rfl Entails.rfl))

@[expose] def v4SigactionQuerySpec (signum : BitVec 64)
    (Pacts : (BitVec 32 → SigAction) → Prop) (R : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 3 1) 3 1
    (fun xs => match xs with
      | [sig, act, oldact] => ⌜sig = signum ∧ act = 0#64 ∧ oldact ≠ 0#64 ∧ oldact.toNat + 152 ≤ 2 ^ 64⌝ ∗
          (∃ₛ bs : List (BitVec 8), ⌜bs.length = 152⌝ ∗ ptsTo oldact .full bs) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts ∧ acts (signum.truncate 32) = {}⌝ ∗ sigActionsOwn acts) ∗ R
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, _, oldact], [rv] => ⌜rv = 0#64⌝ ∗
          (∃ₛ (mid fl tail : List (BitVec 8)), ⌜mid.length = 128 ∧ fl.length = 4 ∧ tail.length = 12⌝ ∗
            ptsTo oldact .full (leBytes64 0#64) ∗ ptsTo (oldact + 8#64) .full mid ∗
            ptsTo (oldact + 136#64) .full fl ∗ ptsTo (oldact + 140#64) .full tail) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗ R
      | _, _ => ⌜False⌝)

@[expose] def v4SigactionSetSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (signum : BitVec 64) (Pacts Pacts' : (BitVec 32 → SigAction) → Prop) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 3 1) 3 1
    (fun xs => match xs with
      | [sig, act, oldact] => ⌜sig = signum ∧ oldact = 0#64 ∧ act ≠ 0#64 ∧ act.toNat + 152 ≤ 2 ^ 64⌝ ∗
          (∃ₛ (mid tail : List (BitVec 8)), ⌜mid.length = 128 ∧ tail.length = 12⌝ ∗
            ptsTo act .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid ++ leBytes32 0x08000004#32 ++ tail)) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, act, _], [rv] => ⌜rv = 0#64⌝ ∗
          (∃ₛ bs : List (BitVec 8), ⌜bs.length = 152⌝ ∗ ptsTo act .full bs) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts' acts⌝ ∗ sigActionsOwn acts) ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _, _ => ⌜False⌝)

private theorem sigaction_split_152 (a : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 152) :
    ptsTo a .full bs ⊢
      |==> (ptsToUninit a 16 ∗ ptsTo (a + 16#64) .full ((bs.drop 16).take 120) ∗
            ptsToUninit (a + 0x88#64) 4 ∗ ptsTo (a + 140#64) .full (bs.drop 140)) := by
  have hl1 : (bs.take 16).length = 16 := by simp [hlen]
  have hl2 : ((bs.drop 16).take 120).length = 120 := by simp [hlen]
  have hl3 : (((bs.drop 16).drop 120).take 4).length = 4 := by simp [hlen]
  have hP1 : ptsTo a .full bs = (ptsTo a .full (bs.take 16) ∗ ptsTo (a + 16#64) .full (bs.drop 16)) := by
    have h := ptsTo_append (addr := a) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [hlen])
    rw [List.take_append_drop, hl1] at h; exact h
  have hP2 : ptsTo (a + 16#64) .full (bs.drop 16) =
      (ptsTo (a + 16#64) .full ((bs.drop 16).take 120) ∗ ptsTo (a + 0x88#64) .full ((bs.drop 16).drop 120)) := by
    have h := ptsTo_append (addr := a + 16#64) (dq := .full) (bs1 := (bs.drop 16).take 120)
      (bs2 := (bs.drop 16).drop 120) (by simp [hlen])
    have hadd : a + 16#64 + BitVec.ofNat 64 120 = a + 0x88#64 := by rw [BitVec.add_assoc]; rfl
    rw [List.take_append_drop, hl2, hadd] at h; exact h
  have hP3 : ptsTo (a + 0x88#64) .full ((bs.drop 16).drop 120) =
      (ptsTo (a + 0x88#64) .full (((bs.drop 16).drop 120).take 4) ∗ ptsTo (a + 140#64) .full (bs.drop 140)) := by
    have h := ptsTo_append (addr := a + 0x88#64) (dq := .full) (bs1 := ((bs.drop 16).drop 120).take 4)
      (bs2 := ((bs.drop 16).drop 120).drop 4) (by simp [hlen])
    have hadd : a + 0x88#64 + BitVec.ofNat 64 4 = a + 140#64 := by rw [BitVec.add_assoc]; rfl
    have hd : ((bs.drop 16).drop 120).drop 4 = bs.drop 140 := by simp [List.drop_drop]
    rw [List.take_append_drop, hl3, hadd, hd] at h; exact h
  rw [hP1, hP2, hP3]
  have hu1 : ptsTo a .full (bs.take 16) ⊢ |==> ptsToUninit a 16 := by
    have h := ptsTo_uninit_of_full a (bs.take 16); rw [hl1] at h; exact h
  have hu3 : ptsTo (a + 0x88#64) .full (((bs.drop 16).drop 120).take 4) ⊢ |==> ptsToUninit (a + 0x88#64) 4 := by
    have h := ptsTo_uninit_of_full (a + 0x88#64) (((bs.drop 16).drop 120).take 4); rw [hl3] at h; exact h
  exact Entails.trans (sepConj_mono hu1 (sepConj_mono Entails.rfl (sepConj_mono hu3 Entails.rfl)))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_frame_r _ _)))
      (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_l _ _)) (bupd_sepConj _ _)))

theorem fnSpecAt_sigactionQuery {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (signum : BitVec 64) (Pacts : (BitVec 32 → SigAction) → Prop) (R : SepProp)
    (hValid : ValidMuslSignum (signum.truncate 32))
    (hSaQuery : ∀ acts : BitVec 32 → SigAction,
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionQueryOldOwnUninitSpec acts)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv) (v4SigactionQuerySpec signum Pacts R)) := by
  let qPost (rb rb' : MachineRegs) : SepProp :=
    ⌜rb'.x0 = 0#64⌝ ∗
    (∃ₛ (mid fl tail : List (BitVec 8)), ⌜mid.length = 128 ∧ fl.length = 4 ∧ tail.length = 12⌝ ∗
      ptsTo rb.x2 .full (leBytes64 0#64) ∗ ptsTo (rb.x2 + 8#64) .full mid ∗
      ptsTo (rb.x2 + 136#64) .full fl ∗ ptsTo (rb.x2 + 140#64) .full tail) ∗
    (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts⌝ ∗ sigActionsOwn acts)
  have hInner : AbiCallOk onExit (pl.symAddr "sigaction") ctx
      { stackNeed := 224
        pre := fun rb => ∃ₛ (p : List (BitVec 8) × (BitVec 32 → SigAction)),
          ⌜rb.x0 = signum ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
            p.1.length = 152 ∧ Pacts p.2 ∧ p.2 (signum.truncate 32) = {}⌝ ∗
          ptsTo rb.x2 .full p.1 ∗ sigActionsOwn p.2
        post := qPost } := by
    refine abiCallOk_exists_pre fun ⟨bs, acts⟩ => ?_
    have hPure : AbiCallOk onExit (pl.symAddr "sigaction") ctx
        { stackNeed := 224
          pre := fun rb =>
            ⌜rb.x0 = signum ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
              bs.length = 152 ∧ Pacts acts ∧ acts (signum.truncate 32) = {}⌝ ∗
            (ptsToUninit rb.x2 16 ∗ ptsTo (rb.x2 + 16#64) .full ((bs.drop 16).take 120) ∗
             ptsToUninit (rb.x2 + 0x88#64) 4 ∗ ptsTo (rb.x2 + 140#64) .full (bs.drop 140)) ∗
            sigActionsOwn acts
          post := qPost } := by
      rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only
      refine Reaches.mono_pre (P' := ⌜rb.x0 = signum ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧
        rb.x2.toNat + 152 ≤ 2 ^ 64 ∧ bs.length = 152 ∧ Pacts acts ∧ acts (signum.truncate 32) = {}⌝ ∗ _)
        (by sep_perm) ?_
      refine Reaches.assert_pure (φ := rb.x0 = signum ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧
        rb.x2.toNat + 152 ≤ 2 ^ 64 ∧ bs.length = 152 ∧ Pacts acts ∧ acts (signum.truncate 32) = {})
        (by sep_frame) fun ⟨h0, h1, h2ne, h2nw, hlen, hp, ha⟩ => ?_
      let frame := ptsTo (rb.x2 + 16#64) .full ((bs.drop 16).take 120) ∗ ptsTo (rb.x2 + 140#64) .full (bs.drop 140)
      have hStep := (AbiCallOk.def_iff.mp (AbiCallOk.frame frame (hSaQuery acts))) rb cap hsp hcap
      refine Reaches.mono_pre (P' := _) ?_ (Reaches.mono_post ?_ hStep)
      · dsimp only [AbiSpec.frame, sigactionQueryOldOwnUninitSpec, libcSigactionQueryOldOwnUninitSpec, frame]
        have hPrePure : ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧
            rb.x2.toNat + 152 ≤ 2 ^ 64 := ⟨by rw [h0]; exact hValid, h1, h2ne, h2nw⟩
        refine Entails.trans (Q := (ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4 ∗
          sigActionsOwn acts) ∗ _) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl) (by sep_perm)
      · intro pc'; refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        dsimp only [AbiSpec.frame, sigactionQueryOldOwnUninitSpec, libcSigactionQueryOldOwnUninitSpec, frame, qPost]
        refine Entails.trans (Q := ⌜rb'.x0 = 0#64⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hrv => ?_)
        rw [h0, ha]
        have hSplit16 : ptsTo rb.x2 .full (leBytes64 0#64 ++ leBytes64 0#64) =
            (ptsTo rb.x2 .full (leBytes64 0#64) ∗ ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64)) :=
          ptsTo_append (addr := rb.x2) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
        have hMerge128 : (ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64) ∗
            ptsTo (rb.x2 + 16#64) .full ((bs.drop 16).take 120)) =
            ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64 ++ (bs.drop 16).take 120) := by
          have h := (ptsTo_append (addr := rb.x2 + 8#64) (dq := .full)
            (bs1 := leBytes64 0#64) (bs2 := (bs.drop 16).take 120) (by simp [hlen])).symm
          have hadd : rb.x2 + 8#64 + BitVec.ofNat 64 (leBytes64 0#64).length = rb.x2 + 16#64 := by
            change rb.x2 + 8#64 + 8#64 = rb.x2 + 16#64; rw [BitVec.add_assoc]; rfl
          rw [hadd] at h; exact h
        refine Entails.trans (Q := (ptsTo rb.x2 .full (leBytes64 0#64) ∗
          (ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64) ∗ ptsTo (rb.x2 + 16#64) .full ((bs.drop 16).take 120)) ∗
          ptsTo (rb.x2 + 136#64) .full (leBytes32 ((0#64 : BitVec 64).truncate 32)) ∗
          ptsTo (rb.x2 + 140#64) .full (bs.drop 140) ∗ sigActionsOwn acts) ∗ _)
          (by rw [hSplit16]; sep_perm) ?_
        rw [hMerge128]
        have hCore : (ptsTo rb.x2 .full (leBytes64 0#64) ∗
            ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64 ++ (bs.drop 16).take 120) ∗
            ptsTo (rb.x2 + 136#64) .full (leBytes32 ((0#64 : BitVec 64).truncate 32)) ∗
            ptsTo (rb.x2 + 140#64) .full (bs.drop 140) ∗ sigActionsOwn acts) ⊢ qPost rb rb' := by
          dsimp only [qPost]; refine pure_sepConj_intro_left hrv ?_
          refine Entails.trans (Q := (ptsTo rb.x2 .full (leBytes64 0#64) ∗
            ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64 ++ (bs.drop 16).take 120) ∗
            ptsTo (rb.x2 + 136#64) .full (leBytes32 ((0#64 : BitVec 64).truncate 32)) ∗
            ptsTo (rb.x2 + 140#64) .full (bs.drop 140)) ∗ sigActionsOwn acts) (by sep_perm) ?_
          refine sepConj_mono ?_ (Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
            (sepExists_intro (fun acts' => ⌜Pacts acts'⌝ ∗ sigActionsOwn acts') acts))
          refine Entails.trans ?_ (sepExists_intro _ (leBytes64 0#64 ++ (bs.drop 16).take 120))
          refine Entails.trans ?_ (sepExists_intro _ (leBytes32 ((0#64 : BitVec 64).truncate 32)))
          refine Entails.trans ?_ (sepExists_intro _ (bs.drop 140))
          exact pure_sepConj_intro_left ⟨by simp [hlen, leBytes64], rfl, by simp [hlen]⟩ (by sep_perm)
        exact Entails.trans (sepConj_mono hCore Entails.rfl) (by dsimp only [qPost]; sep_perm)
    refine abiCallOk_conseq_pre (ProofLib.Arm64.V5.abiCallOk_bupd_pre hPure) fun rb => ?_
    dsimp only; refine pure_sepConj_elim_left fun ⟨h0, h1, h2ne, h2nw, hlen, hp, ha⟩ => ?_
    exact Entails.trans (sepConj_mono (sigaction_split_152 rb.x2 bs hlen) Entails.rfl)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (pure_sepConj_intro_left ⟨h0, h1, h2ne, h2nw, hlen, hp, ha⟩ Entails.rfl)))
  have hEx : AbiCallOk onExit (pl.symAddr "sigaction") ctx
      { stackNeed := 224
        pre := fun rb => ⌜rb.x0 = signum ∧ rb.x1 = 0#64 ∧ rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
          (∃ₛ bs : List (BitVec 8), ⌜bs.length = 152⌝ ∗ ptsTo rb.x2 .full bs) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts ∧ acts (signum.truncate 32) = {}⌝ ∗ sigActionsOwn acts)
        post := qPost } := by
    refine abiCallOk_conseq_pre hInner fun rb => pure_sepConj_elim_left fun h1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hlen => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun acts => ?_
    refine Entails.trans (Q := ⌜Pacts acts ∧ acts (signum.truncate 32) = {}⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hp, ha⟩ => Entails.trans ?_ (sepExists_intro _ (bs, acts))
    exact pure_sepConj_intro_left ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hlen, hp, ha⟩ (by sep_perm)
  exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 224) (Nat.le_refl _)
    (fun rb => by have hG : aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] := rfl; rw [hG]; dsimp only [AbiSpec.frame]; sep_perm)
    (fun rb rb' => by
      have hG1 : aapcs64GprVals 3 rb = [rb.x0, rb.x1, rb.x2] := rfl
      have hG2 : aapcs64GprVals 1 rb' = [rb'.x0] := rfl
      rw [hG1, hG2]; dsimp only [AbiSpec.frame, qPost]; sep_perm)
    (AbiCallOk.frame R hEx)

theorem fnSpecAt_sigactionSet {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqThr : Dfrac) (thrByte : BitVec 8) (signum : BitVec 64)
    (Pacts Pacts' : (BitVec 32 → SigAction) → Prop)
    (hValid : ValidMuslSignum (signum.truncate 32))
    (hSigOr : signum.truncate 32 = LINUX_SIGSEGV ∨ signum.truncate 32 = LINUX_SIGBUS)
    (hPres : ∀ acts sa, Pacts acts → Pacts' (updateSigActions acts (signum.truncate 32) sa))
    (hSaSet : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv)
        (v4SigactionSetSpec pl dqThr thrByte signum Pacts Pacts')) := by
  let sPost (rb rb' : MachineRegs) : SepProp :=
    ⌜rb'.x0 = 0#64⌝ ∗
    (∃ₛ bs : List (BitVec 8), ⌜bs.length = 152⌝ ∗ ptsTo rb.x1 .full bs) ∗
    (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts' acts⌝ ∗ sigActionsOwn acts) ∗
    sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
  have hInner : AbiCallOk onExit (pl.symAddr "sigaction") ctx
      { stackNeed := 224
        pre := fun rb => ∃ₛ (p : List (BitVec 8) × List (BitVec 8) × (BitVec 32 → SigAction)),
          ⌜rb.x0 = signum ∧ rb.x2 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
            p.1.length = 128 ∧ p.2.1.length = 12 ∧ Pacts p.2.2⌝ ∗
          ptsTo rb.x1 .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ p.1 ++
            leBytes32 0x08000004#32 ++ p.2.1) ∗
          sigActionsOwn p.2.2 ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
        post := sPost } := by
    refine abiCallOk_exists_pre fun ⟨mid, tail, acts⟩ => ?_
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only
    refine Reaches.mono_pre (P' := ⌜rb.x0 = signum ∧ rb.x2 = 0#64 ∧ rb.x1 ≠ 0#64 ∧
      rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ mid.length = 128 ∧ tail.length = 12 ∧ Pacts acts⌝ ∗ _)
      (by sep_perm) ?_
    refine Reaches.assert_pure (φ := rb.x0 = signum ∧ rb.x2 = 0#64 ∧ rb.x1 ≠ 0#64 ∧
      rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ mid.length = 128 ∧ tail.length = 12 ∧ Pacts acts)
      (by sep_frame) fun ⟨h0, h2, h1ne, h1nw, hm, ht, hp⟩ => ?_
    let bs := leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid ++ leBytes32 0x08000004#32 ++ tail
    have hlen : bs.length = 152 := by simp [bs, leBytes64, leBytes32, hm, ht]
    have hStep := (AbiCallOk.def_iff.mp (hSaSet acts bs)) rb cap hsp hcap
    refine Reaches.mono_pre (P' := _) ?_ (Reaches.mono_post ?_ hStep)
    · dsimp only [sigactionSetNullSpec, libcSigactionSetNullSpec]
      have hPrePure : rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ rb.x2 = 0#64 ∧
          ValidMuslSigactionSet (rb.x0.truncate 32) bs :=
        ⟨h1ne, h1nw, h2, by rw [h0]; exact ⟨hlen, hValid, Or.inr (Or.inr hSigOr)⟩⟩
      refine Entails.trans (Q := (ptsTo rb.x1 .full bs ∗ sigActionsOwn acts ∗
        sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]) ∗ _)
        (by sep_perm) ?_
      exact Entails.trans (sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl) (by sep_perm)
    · intro pc'; refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      dsimp only [sigactionSetNullSpec, libcSigactionSetNullSpec, sPost]
      refine Entails.trans (Q := ⌜rb'.x0 = 0#64⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hrv => ?_)
      refine Entails.trans (Q := (∃ₛ newSa, sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗ _)
        (by sep_perm) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newSa => ?_
      have hBs : ptsTo rb.x1 .full bs ⊢ (∃ₛ bs' : List (BitVec 8), ⌜bs'.length = 152⌝ ∗ ptsTo rb.x1 .full bs') :=
        Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
          (sepExists_intro (fun bs' => ⌜bs'.length = 152⌝ ∗ ptsTo rb.x1 .full bs') bs)
      have hActs : sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa) ⊢
          (∃ₛ acts' : BitVec 32 → SigAction, ⌜Pacts' acts'⌝ ∗ sigActionsOwn acts') := by
        rw [h0]
        exact Entails.trans (pure_sepConj_intro_left (hPres acts newSa hp) Entails.rfl)
          (sepExists_intro (fun acts' => ⌜Pacts' acts'⌝ ∗ sigActionsOwn acts')
            (updateSigActions acts (signum.truncate 32) newSa))
      refine Entails.trans (Q := (ptsTo rb.x1 .full bs ∗ sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono (sepConj_mono hBs hActs) Entails.rfl) ?_
      refine Entails.trans (Q := ((∃ₛ bs' : List (BitVec 8), ⌜bs'.length = 152⌝ ∗ ptsTo rb.x1 .full bs') ∗
        (∃ₛ acts' : BitVec 32 → SigAction, ⌜Pacts' acts'⌝ ∗ sigActionsOwn acts') ∗
        sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]) ∗ _)
        (by sep_perm) ?_
      exact Entails.trans (sepConj_mono (pure_sepConj_intro_left hrv Entails.rfl) Entails.rfl) (by sep_perm)
  have hEx : AbiCallOk onExit (pl.symAddr "sigaction") ctx
      { stackNeed := 224
        pre := fun rb => ⌜rb.x0 = signum ∧ rb.x2 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64⌝ ∗
          (∃ₛ (mid tail : List (BitVec 8)), ⌜mid.length = 128 ∧ tail.length = 12⌝ ∗
            ptsTo rb.x1 .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid ++
              leBytes32 0x08000004#32 ++ tail)) ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
        post := sPost } := by
    refine abiCallOk_conseq_pre hInner fun rb => pure_sepConj_elim_left fun h1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun mid => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hm, ht⟩ => ?_
    refine Entails.trans (Q := (∃ₛ acts, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗ _) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun acts => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ (mid, tail, acts))
    exact pure_sepConj_intro_left ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hm, ht, hp⟩ (by sep_perm)
  exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 224) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hEx

end

end VerifiedLibraries.RustStd.Gib2Bridge
