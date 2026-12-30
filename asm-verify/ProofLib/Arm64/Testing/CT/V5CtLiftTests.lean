/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert1
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Automatic CT-Lifting Evaluation (`ProofLib.Arm64.V5.CtLift`)

Standalone apples-to-apples evaluation of automatic CT lifting (`checkV4FnCt`,
`bufReaches_to_wpTracedFn_ct`, `ctFnSpecAt_of_bufReaches_ct`, `wpFnTerm_to_wpTracedFn_ct`,
`ctFnSpecAt_of_wpFnTerm_ct`) on `fieldFromBytesCt_l1` (Tier-1 `BufReaches` lift) and
`fieldSqrDitLoop_l1` (`.erased` `wpFnTerm` loop lift) from `CtCert1`, with zero manual
`irDelta`, `loopTrace`, or `wpTracedBlock` body proofs.
-/

set_option autoImplicit false
set_option maxRecDepth 4512

namespace ProofLib.Arm64.Testing.CT.V5CtLiftTests

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5 ProofLib.Arm64.Testing.V4.Pilots.Ct

/-! ## 1. Generic Helpers (Alloca-Free Trace Independence & `.erased` Pure/UMULH Steppers) -/

private def opNoAllocaAddr : Op → Bool | .pure (.allocaAddr _ _) _ => false | _ => true
private def fnNoAllocaAddr (fn : V4Fn) : Bool := fn.blocks.all (fun blk => blk.ops.all opNoAllocaAddr)
private def isErasedPureOrUmulh : Op → Bool
  | .pure (.bin bop _) _ => !bop.isDiv | .pure _ _ => true | .isaRaw 10 _ => true | _ => false
private def stepTenvFast (tenv : List Bool) : Op → List Bool
  | .pure _ args => tenvAllPub tenv args :: tenv | .isaRaw 10 _ => false :: tenv | _ => tenv
private theorem arm64V4Arch_rawTable_10 : arm64V4Arch.rawTable 10 = some (.pureDet, .ditSafe, [.int .w64]) := by
  rw [arm64V4Arch_rawTable]; decide
private theorem val_asInt64_int (x : BitVec 64) : Val.asInt .w64 (.int .w64 x) = x := rfl
private theorem isErasedPureOrUmulh_isaRaw {id args} (h : isErasedPureOrUmulh (.isaRaw id args) = true) : id = 10 := by
  match id with | 10 => rfl | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 11 => simp [isErasedPureOrUmulh] at h

private theorem evalPubOps_ab_indep (s : SymId → BitVec 64) (ab₁ ab₂ : AllocaId → BitVec 64) (t : BitVec 64)
    (ops : List Op) (penv : List (Option Val)) (hNo : ops.all opNoAllocaAddr = true) :
    evalPubOps s ab₁ t ops penv = evalPubOps s ab₂ t ops penv := by
  induction ops generalizing penv with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hNo
      have hOp : evalPubOp s ab₁ t penv op = evalPubOp s ab₂ t penv op := by
        cases op with
        | pure pop args =>
            simp only [evalPubOp]; cases penvGetList penv args with
            | none => rfl
            | some av => dsimp only; rw [show evalCorePureOp s ab₁ t pop av = evalCorePureOp s ab₂ t pop av by cases pop <;> first | rfl | simp [opNoAllocaAddr] at hNo]
        | _ => rfl
      simp only [evalPubOps, hOp]; cases evalPubOp s ab₂ t penv op with | none => rfl | some r => dsimp only; rw [ih r.1 hNo.2]

private theorem canonicalV4IrDelta_ab_indep_of_trace {fn : V4Fn} (s : SymId → BitVec 64)
    (ab₁ ab₂ : AllocaId → BitVec 64) (t : BitVec 64) (pargs : List (Option Val))
    (hNo : fnNoAllocaAddr fn = true) (hTr : ∃ d, V4PubBlockTrace fn s ab₁ t fn.entry pargs d) :
    canonicalV4IrDelta fn s ab₁ t pargs = canonicalV4IrDelta fn s ab₂ t pargs := by
  have hInv : ∀ {bid pvs d}, V4PubBlockTrace fn s ab₁ t bid pvs d → V4PubBlockTrace fn s ab₂ t bid pvs d := by
    intro bid pvs d h; induction h with
    | ret hB hO hT => rw [evalPubOps_ab_indep s _ ab₂ t _ _ (List.all_eq_true.mp hNo _ (List.mem_of_getElem? hB))] at hO; exact .ret hB hO hT
    | jump hB hO hT _ ih => rw [evalPubOps_ab_indep s _ ab₂ t _ _ (List.all_eq_true.mp hNo _ (List.mem_of_getElem? hB))] at hO; exact .jump hB hO hT ih
  rcases hTr with ⟨d, hd⟩; rw [← canonicalV4IrDelta_eq hd, ← canonicalV4IrDelta_eq (hInv hd)]

private theorem checkV4Ops_pureOrUmulh (ops : List Op) (hOk : ops.all isErasedPureOrUmulh = true)
    (tenv : List Bool) : checkV4Ops false ops tenv = some (ops.foldl stepTenvFast tenv) := by
  induction ops generalizing tenv with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hOk
      have hStep : checkV4Op false tenv op = some (stepTenvFast tenv op) := by
        cases op with
        | pure pop _ => cases pop with
          | bin bop _ => simp [checkV4Op, stepTenvFast, show bop.isDiv = false by simpa [isErasedPureOrUmulh] using hOk.1]
          | _ => rfl
        | isaRaw id _ => rw [isErasedPureOrUmulh_isaRaw hOk.1]; simp [checkV4Op, stepTenvFast, arm64V4Arch_rawTable_10]
        | _ => simp [isErasedPureOrUmulh] at hOk
      simp only [checkV4Ops, hStep, List.foldl_cons]; exact ih hOk.2 _

private theorem evalPubOps_cons_some {s ab t op rest p p1 p2 e1 e2}
    (h1 : evalPubOp s ab t p op = some (p1, e1)) (h2 : evalPubOps s ab t rest p1 = some (p2, e2)) :
    evalPubOps s ab t (op :: rest) p = some (p2, e1 ++ e2) := by simp [evalPubOps, h1, h2]

private theorem evalPubOps_pureOrUmulh_append (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (ops₁ ops₂ : List Op) (hOk : ops₁.all isErasedPureOrUmulh = true) (penv : List (Option Val)) :
    ∃ pxs : List (Option Val), pxs.length = ops₁.length ∧
      evalPubOps s ab t (ops₁ ++ ops₂) penv = evalPubOps s ab t ops₂ (pxs ++ penv) := by
  induction ops₁ generalizing penv with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hOk
      have hStep : ∃ px : Option Val, evalPubOp s ab t penv op = some (px :: penv, []) := by
        cases op with
        | pure pop args => cases pop with
          | bin bop _ => have hNd : bop.isDiv = false := by simpa [isErasedPureOrUmulh] using hOk.1
                         cases hG : penvGetList penv args <;> simp [evalPubOp, hG, hNd]
          | _ => cases hG : penvGetList penv args <;> simp [evalPubOp, hG]
        | isaRaw id _ => rw [isErasedPureOrUmulh_isaRaw hOk.1]; exact ⟨none, by simp [evalPubOp, arm64V4Arch_rawTable_10]⟩
        | _ => simp [isErasedPureOrUmulh] at hOk
      rcases hStep with ⟨px, hPx⟩; rcases ih hOk.2 (px :: penv) with ⟨pxs, hLen, hRestEq⟩
      refine ⟨pxs ++ [px], by simp [hLen], ?_⟩
      simp only [List.cons_append, evalPubOps, hPx, hRestEq, List.append_assoc, List.nil_append]
      cases evalPubOps s ab t ops₂ (pxs ++ px :: penv) <;> rfl

private theorem wpOps_erased_pureOrUmulh_append {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop} {P : SepProp}
    (ops₁ ops₂ : List Op) (hOk : ops₁.all isErasedPureOrUmulh = true) (env : List Val) (k : List Val → SepProp)
    (hCont : ∀ vals : List Val, vals.length = ops₁.length →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops₂ (vals ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops₁ ++ ops₂) env k := by
  induction ops₁ generalizing env with
  | nil => simpa using hCont [] rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hOk; simp only [List.cons_append, wpOps]
      cases op with
      | pure pop args =>
          have hStep : wpOp arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args) env
              (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit (rest ++ ops₂) env' k) =
              wpOps arm64V4Arch .erased envCtx cfg ab onExit (rest ++ ops₂)
                (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args) :: env) k := by
            cases pop with | bin bop _ => simp [wpOp, arm64V4Arch, show bop.isDiv = false by simpa [isErasedPureOrUmulh] using hOk.1] | _ => rfl
          rw [hStep]; exact ih hOk.2 _ fun vals hL => by
            simpa [List.append_assoc] using hCont (vals ++ [evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env args)]) (by simp [hL])
      | isaRaw id args =>
          rw [isErasedPureOrUmulh_isaRaw hOk.1]; simp only [wpOp, arm64V4Arch_rawTable_10]
          change P ⊢ emp ∗ (∀ₛ outs : List Val, ⌜arm64V4Arch.rawRel cfg 10 (envGetList env args) outs ∧ outs.length = 1⌝ -∗
            wpOps arm64V4Arch .erased envCtx cfg ab onExit (rest ++ ops₂) (outs.reverse ++ env) k)
          refine Entails.trans (Entails.of_eq (emp_sepConj P).symm) (sepConj_mono_right emp
            (sepForall_intro fun outs => sepImp_intro (pure_sepConj_elim_right fun ⟨_, hOutLen⟩ => ?_)))
          rcases outs with _ | ⟨v, _ | _⟩ <;> try (simp at hOutLen; done)
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
          exact ih hOk.2 _ fun vals hL => by simpa [List.append_assoc] using hCont (vals ++ [v]) (by simp [hL])
      | _ => simp [isErasedPureOrUmulh] at hOk

/-! ## 2. `fieldFromBytesCt_l1` (Tier-1 `BufReaches` → `bufReaches_to_wpTracedFn_ct` & `ctFnSpecAt_of_bufReaches_ct`) -/

/-- Masked 32-byte specification output of `fieldFromBytesCt`: copies bytes `0..30` and clears bit 255. -/
@[expose] public def fieldFromBytesSpec (srcBs : List (BitVec 8)) : List (BitVec 8) :=
  leBytes128 (word128OfBytesLE (srcBs.take 16) 0) ++ leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0) ++
  leBytes64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64)

/-- Public parameters `(dst, src, dq)` and secret buffers `(dst0, srcBs)` for `fieldFromBytesCt`. -/
public abbrev FieldPub := BitVec 64 × BitVec 64 × Dfrac
public abbrev FieldSec := List (BitVec 8) × List (BitVec 8)

/-- Automatic decidable CT taint certificate for `fieldFromBytesCt_l1`. -/
public theorem fieldFromBytesCt_l1_ct_ok : checkV4FnCt fieldFromBytesCt_l1 [true, true] true = true := by decide
private theorem fieldFromBytesCt_l1_noAlloca : fnNoAllocaAddr fieldFromBytesCt_l1 = true := by decide

private theorem updateBytes_16_8_8 (dst0 a b c : List (BitVec 8))
    (hd : dst0.length = 32) (ha : a.length = 16) (hb : b.length = 8) (hc : c.length = 8) :
    updateBytes (updateBytes (updateBytes dst0 0 a) 16 b) 24 c = a ++ b ++ c := by
  simp only [updateBytes, List.take_zero, List.nil_append, Nat.zero_add, ha, hb, hc]
  have hT16 : (a ++ dst0.drop 16).take 16 = a := by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hT24 : (a ++ b ++ (a ++ dst0.drop 16).drop 24).take 24 = a ++ b := by
    rw [List.take_append_of_le_length (by simp [ha, hb]), List.take_of_length_le (by simp [ha, hb])]
  have hD32 : (a ++ b ++ (a ++ dst0.drop 16).drop 24).drop 32 = [] := by rw [List.drop_eq_nil_iff]; simp [ha, hb, hd]
  rw [hT16, hT24, hD32, List.append_nil]

private theorem off16_24_toNat (base : BitVec 64) : (base + 16#64 - base).toNat = 16 ∧ (base + 16#64 + 8#64 - base).toNat = 24 :=
  ⟨by rw [show base + 16#64 - base = 16#64 by bv_omega]; rfl, by rw [show base + 16#64 + 8#64 - base = 24#64 by bv_omega]; rfl⟩

private theorem fieldFromBytesCt_l1_bufReaches_vals (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (v0 v1 : Val) (dst src : BitVec 64) (hv0 : v0.asInt .w64 = dst ∧ v0.as64 = dst)
    (hv1 : v1.asInt .w64 = src ∧ v1.as64 = src) (dq : Dfrac) (dst0 srcBs : List (BitVec 8))
    (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) :
    BufReaches (promoteFn fieldFromBytesCt_l1 Mem2RegPlan.empty) s ab t
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init dst .full (fieldFromBytesSpec srcBs), .init src dq srcBs])
      0 [v0, v1] (initRegs Mem2RegPlan.empty) [.init dst .full dst0, .init src dq srcBs] BufRawSem.empty := by
  refine BufReaches.step_blk_eq (blk := fieldFromBytesCt_l1.blocks[0]) rfl rfl ?_
  have ⟨hS16, hS24⟩ := off16_24_toNat src; have ⟨hD16, hD24⟩ := off16_24_toNat dst
  rw [show (promoteBlock Mem2RegPlan.empty 0 (fieldFromBytesCt_l1.blocks[0])).ops = (fieldFromBytesCt_l1.blocks[0]).ops.map .orig from rfl]
  simp only [fieldFromBytesCt_l1, List.getElem_cons_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalPromotedOps, evalPromotedTerm, evalCorePureOp, evalBinOp, envGetList, envGet, argAt, List.map, List.getD_eq_getElem?_getD,
    Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ, hv1.1, hv1.2, hv0.1, hv0.2, val_asInt64_int]
  refine BufFuncMReaches.load_at (idx := 1) (c := .init src dq srcBs) (v := Val.decodeLE .w64 ((srcBs.drop 16).take 8)) rfl (by simp [BufCell.read, hS16, hSrcLen, MemW.bytes]) ?_
  refine BufFuncMReaches.load_at (idx := 1) (c := .init src dq srcBs) (v := Val.decodeLE .w64 ((srcBs.drop 24).take 8)) rfl (by simp [BufCell.read, hS24, hSrcLen, MemW.bytes]) ?_
  refine BufFuncMReaches.load_at (idx := 1) (c := .init src dq srcBs) (v := Val.decodeLE .w128 (srcBs.take 16)) rfl (by simp [BufCell.read, hSrcLen, MemW.bytes]) ?_
  let b1 := updateBytes dst0 0 (leBytes128 (word128OfBytesLE (srcBs.take 16) 0))
  have hb1 : b1.length = 32 := by simp [b1, updateBytes, leBytes128, hDstLen]
  refine BufFuncMReaches.store_at (idx := 0) (c := .init dst .full dst0) (cs' := [.init dst .full b1]) rfl (by simp [BufCell.write, hDstLen, MemW.bytes, Val.encodeLE, Val.decodeLE, Val.as128, b1]) ?_
  let b2 := updateBytes b1 16 (leBytes64 (word64OfBytesLE ((srcBs.drop 16).take 8) 0))
  have hb2 : b2.length = 32 := by simp [b2, updateBytes, leBytes64, hb1]
  refine BufFuncMReaches.store_at (idx := 0) (c := .init dst .full b1) (cs' := [.init dst .full b2]) rfl (by simp [BufCell.write, hD16, hb1, MemW.bytes, Val.encodeLE, Val.decodeLE, Val.as64, b2]) ?_
  let b3 := updateBytes b2 24 (leBytes64 (word64OfBytesLE ((srcBs.drop 24).take 8) 0 &&& 0x7fffffffffffffff#64))
  refine BufFuncMReaches.store_at (idx := 0) (c := .init dst .full b2) (cs' := [.init dst .full b3]) rfl (by simp [BufCell.write, hD24, hb2, MemW.bytes, Val.encodeLE, Val.decodeLE, Val.as64, Val.asInt, b3]) ?_
  refine BufFuncMReaches.ret ⟨⟨initRegs Mem2RegPlan.empty, rfl⟩, ?_⟩
  simp only [BufMem.replaceAt, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero, List.singleton_append, b3, b2, b1, fieldFromBytesSpec]
  rw [updateBytes_16_8_8 dst0 _ _ _ hDstLen (by simp [leBytes128]) (by simp [leBytes64]) (by simp [leBytes64])]

/-- Pure Tier-1 `BufReaches` functional proof of `fieldFromBytesCt_l1` (zero trace plumbing). -/
public theorem fieldFromBytesCt_l1_bufReaches (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (dst src : BitVec 64) (dq : Dfrac) (dst0 srcBs : List (BitVec 8)) (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) :
    BufReaches (promoteFn fieldFromBytesCt_l1 Mem2RegPlan.empty) s ab t
      (fun out m' => (∃ nrs, out = .ret [] nrs) ∧ m' = [.init dst .full (fieldFromBytesSpec srcBs), .init src dq srcBs])
      0 [.int .w64 dst, .int .w64 src] (initRegs Mem2RegPlan.empty) [.init dst .full dst0, .init src dq srcBs] BufRawSem.empty :=
  fieldFromBytesCt_l1_bufReaches_vals s ab t (.int .w64 dst) (.int .w64 src) dst src ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ dq dst0 srcBs hDstLen hSrcLen

section LiftCtx
variable {onExit : ProcessOutcome → List _root_.Arm64.Effect → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {callRec : TracedCallHandler SepProp AsmCore.RegWidth} {callInd : TracedCallIndEnv SepProp AsmCore.RegWidth}

/-- Automatic lift of `fieldFromBytesCt_l1_bufReaches` into `wpTracedFn` via `bufReaches_to_wpTracedFn_ct`. -/
public theorem fieldFromBytesCt_l1_wpTracedFn_ct {ab : AllocaId → BitVec 64}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec)
    (dst src : BitVec 64) (dq : Dfrac) (dst0 srcBs : List (BitVec 8)) (hDstLen : dst0.length = 32) (hSrcLen : srcBs.length = 32) :
    (ctUnboundedCtx ∗ ditOwn .discarded true ∗ ptsTo dst .full dst0 ∗ ptsTo src dq srcBs) ⊢
      wpTracedFn arm64TracedArch envCtx cfg callRec callInd fieldFromBytesCt_l1 ab
        (fun rs delta => ⌜delta = canonicalV4IrDelta fieldFromBytesCt_l1 (arm64V4Arch.symAddr envCtx) ab
          (arm64V4Arch.tlsBase cfg) (projectPubVals [true, true] [.int .w64 dst, .int .w64 src])⌝ ∗
          (⌜rs = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        (fun rs delta => ⌜delta = canonicalV4IrDelta fieldFromBytesCt_l1 (arm64V4Arch.symAddr envCtx) ab
          (arm64V4Arch.tlsBase cfg) (projectPubVals [true, true] [.int .w64 dst, .int .w64 src])⌝ ∗
          (⌜rs = []⌝ ∗ ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs))
        onExit [.int .w64 dst, .int .w64 src] [] := by
  refine Entails.trans (by change _ ⊢ ctUnboundedCtx ∗ ditOwn .discarded true ∗ (ptsTo dst .full dst0 ∗ ptsTo src dq srcBs ∗ emp) ∗ emp; sep_perm) ?_
  refine bufReaches_to_wpTracedFn_ct (raw := BufRawSem.empty) (entryPub := [true, true]) (args := [.int .w64 dst, .int .w64 src])
    (rets := []) (m₀ := [.init dst .full dst0, .init src dq srcBs]) (m₁ := [.init dst .full (fieldFromBytesSpec srcBs), .init src dq srcBs])
    (F := emp) hCallMono fieldFromBytesCt_l1_ct_ok rfl (fieldFromBytesCt_l1_bufReaches _ ab _ dst src dq dst0 srcBs hDstLen hSrcLen) ?_
  change ((ptsTo dst .full (fieldFromBytesSpec srcBs) ∗ ptsTo src dq srcBs ∗ emp) ∗ emp) ⊢ _; exact pure_sepConj_intro_left rfl (by sep_perm)

private theorem ctAbiValToV4Val_asInt64 (v : AbiVal) : (ctAbiValToV4Val v).asInt .w64 = (ctAbiValToV4Val v).as64 := by cases v <;> rfl

/-- Automatic `CtFnSpecAt` lift for `fieldFromBytesCt_l1` via `ctFnSpecAt_of_bufReaches_ct`. -/
public theorem fieldFromBytesCt_l1_ctFnSpecAt {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    {abPred : (AllocaId → BitVec 64) → Prop} {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) (hCtxUnb : ctx ⊢ ctUnboundedCtx)
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry (CallSig.c 2 0 0 .sysv) abPred hwTrace fieldFromBytesCt_l1) :
    ctx ⊢ CtFnSpecAt onExit entry (fun (pub : FieldPub) (sec : FieldSec) ct0 ctDelta => CallSpec.withCt
      { sig := CallSig.c 2 0 0 .sysv
        pre := fun args => ⌜args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗ ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2
        post := fun _ _ => ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 } ct0 ctDelta) := by
  refine ctFnSpecAt_of_bufReaches_ct (sig := CallSig.c 2 0 0 .sysv) (raw := BufRawSem.empty) (entryPub := [true, true])
    hCallMono hCtxUnb (fun _ _ => rfl) hLower fieldFromBytesCt_l1_ct_ok rfl ?_ ?_ ?_
  · intro pub; refine ⟨[some (.int .w64 pub.1), some (.int .w64 pub.2.1)], fun sec args ab _ _ => ?_⟩
    refine pure_sepConj_elim_left fun ⟨hArgs, h1, h2⟩ => ?_; subst hArgs; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left ⟨rfl, h1, h2⟩ Entails.rfl)
  · intro pub; refine ⟨fun _ => 0#64, fun sec args ab _ _ => ?_⟩
    refine pure_sepConj_elim_left fun ⟨hArgs, h1, h2⟩ => ?_; subst hArgs
    have hTr : V4PubBlockTrace fieldFromBytesCt_l1 (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) 0
        (projectPubVals [true, true] ([.gpr pub.1, .gpr pub.2.1].map ctAbiValToV4Val)) _ := V4PubBlockTrace.ret (blk := fieldFromBytesCt_l1.blocks[0]) rfl rfl rfl
    exact pure_sepConj_intro_left (canonicalV4IrDelta_ab_indep_of_trace _ ab (fun _ => 0#64) _ _ fieldFromBytesCt_l1_noAlloca ⟨_, hTr⟩)
      (pure_sepConj_intro_left ⟨rfl, h1, h2⟩ Entails.rfl)
  · intro pub sec args ab hArgLen _
    have hA : midAllocaRes arm64V4Arch.logic fieldFromBytesCt_l1.allocas ab = emp := by rw [show fieldFromBytesCt_l1.allocas = [] from rfl, midAllocaRes_arm64_eq]; rfl
    by_cases hOk : args = [.gpr pub.1, .gpr pub.2.1] ∧ sec.1.length = 32 ∧ sec.2.length = 32
    · rcases hOk with ⟨hArgs, hDstLen, hSrcLen⟩; subst hArgs
      refine ⟨[], [.init pub.1 .full sec.1, .init pub.2.1 pub.2.2 sec.2], [.init pub.1 .full (fieldFromBytesSpec sec.2), .init pub.2.1 pub.2.2 sec.2], emp, ?_,
        fieldFromBytesCt_l1_bufReaches _ ab _ pub.1 pub.2.1 pub.2.2 sec.1 sec.2 hDstLen hSrcLen, ?_⟩
      · rw [hA]; refine Entails.trans (sepConj_elim_right ctx _) (Entails.trans (sepConj_elim_right emp _) (pure_sepConj_elim_left fun _ => ?_))
        change _ ⊢ (ptsTo pub.1 .full sec.1 ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ emp) ∗ emp; sep_perm
      · rw [hA]; refine Entails.trans ?_ (AtomSep.bupd_intro _); dsimp only
        change ((ptsTo pub.1 .full (fieldFromBytesSpec sec.2) ∗ ptsTo pub.2.1 pub.2.2 sec.2 ∗ emp) ∗ emp) ⊢ _; sep_perm
    · have hLen2 : args.length = 2 := hArgLen; rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (simp at hLen2; done)
      let d' := (ctAbiValToV4Val a0).as64; let s' := (ctAbiValToV4Val a1).as64; let z32 := List.replicate 32 0#8
      refine ⟨[], [.init d' .full z32, .init s' .full z32], [.init d' .full (fieldFromBytesSpec z32), .init s' .full z32], ⌜False⌝,
        Entails.trans (sepConj_elim_right ctx _) (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_elim_left fun h => False.elim (hOk h))),
        fieldFromBytesCt_l1_bufReaches_vals _ ab _ (ctAbiValToV4Val a0) (ctAbiValToV4Val a1) d' s'
          ⟨ctAbiValToV4Val_asInt64 a0, rfl⟩ ⟨ctAbiValToV4Val_asInt64 a1, rfl⟩ .full z32 z32 (by simp [z32]) (by simp [z32]),
        Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)⟩

/-! ## 3. `fieldSqrDitLoop_l1` (`.erased` `wpFnTerm` → `wpFnTerm_to_wpTracedFn_ct` & `ctFnSpecAt_of_wpFnTerm_ct`) -/

/-- Public iteration count and four secret 64-bit limbs for `fieldSqrDitLoop_l1`. -/
public abbrev SqrPub := Nat
public abbrev SqrSec := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

private theorem fieldSqrDitLoop_l1_blk1_all_ok : (fieldSqrDitLoop_l1.blocks[1]).ops.all isErasedPureOrUmulh = true := by decide
private theorem fieldSqrDitLoop_l1_noAlloca : fnNoAllocaAddr fieldSqrDitLoop_l1 = true := by decide
private theorem fieldSqrDitLoop_l1_blk1_taint_edges :
    let t' := (fieldSqrDitLoop_l1.blocks[1]).ops.foldl stepTenvFast [true, true, true, false, false, false, false]
    [27, 21, 15, 8, 6, 255, 254].map (tenvGet t') = [false, false, false, false, true, true, true] ∧
    [27, 21].map (tenvGet t') = [false, false] ∧ tenvGet t' 0 = true := by decide
private theorem inferV4Loop_step1 {f : Nat} {a : Array (Option (List Bool))} {wl : List BlockId} {m t' : List Bool}
    (hA : a[1]? = some (some m)) (hOps : checkV4Ops false (fieldSqrDitLoop_l1.blocks[1]).ops m.reverse = some t') :
    inferV4Loop false fieldSqrDitLoop_l1 (f + 1) a (1 :: wl) =
      let (i1, w1) := pushV4Edge a wl 1 ([27, 21, 15, 8, 6, 255, 254].map (tenvGet t'))
      let (i2, w2) := pushV4Edge i1 w1 2 ([27, 21].map (tenvGet t'))
      inferV4Loop false fieldSqrDitLoop_l1 f i2 w2 := by
  conv => lhs; rw [inferV4Loop]
  rw [hA, show fieldSqrDitLoop_l1.blocks[1]? = some (fieldSqrDitLoop_l1.blocks[1]) from rfl]; dsimp only; rw [hOps]; rfl

/-- Automatic CT taint certificate for `fieldSqrDitLoop_l1` (`x0..x3` secret, `n` public, 0 loads). -/
public theorem fieldSqrDitLoop_l1_ct_ok : checkV4FnCt fieldSqrDitLoop_l1 [false, false, false, false, true] false = true := by
  let m0 := [false, false, false, false, true]; let m1 := [false, false, false, false, true, true, true]
  let inv : Array (Option (List Bool)) := #[some m0, some m1, some [false, false]]
  have hB1 : checkV4Ops false (fieldSqrDitLoop_l1.blocks[1]).ops m1.reverse =
      some ((fieldSqrDitLoop_l1.blocks[1]).ops.foldl stepTenvFast [true, true, true, false, false, false, false]) :=
    checkV4Ops_pureOrUmulh _ fieldSqrDitLoop_l1_blk1_all_ok [true, true, true, false, false, false, false]
  have ⟨hE1, hE2, hE0⟩ := fieldSqrDitLoop_l1_blk1_taint_edges
  have hInf : inferV4CtInv false fieldSqrDitLoop_l1 m0 = inv := by
    change inferV4Loop false fieldSqrDitLoop_l1 42 #[some m0, some m1, none] [1] = inv
    rw [inferV4Loop_step1 rfl hB1, hE1, hE2]; rfl
  have hChk1 : checkV4Block false fieldSqrDitLoop_l1 inv 1 m1 = true := by
    unfold checkV4Block; rw [show fieldSqrDitLoop_l1.blocks[1]? = some (fieldSqrDitLoop_l1.blocks[1]) from rfl]; dsimp only
    rw [hB1, show (fieldSqrDitLoop_l1.blocks[1]).term = Term.condBr 0 1 [27, 21, 15, 8, 6, 255, 254] 2 [27, 21] from rfl]; dsimp only; rw [hE1, hE2, hE0]; rfl
  change checkV4FnCt fieldSqrDitLoop_l1 m0 false = true; unfold checkV4FnCt; rw [hInf]
  change (true && true && (checkV4Block false fieldSqrDitLoop_l1 inv 2 [false, false] &&
    (checkV4Block false fieldSqrDitLoop_l1 inv 1 m1 && (checkV4Block false fieldSqrDitLoop_l1 inv 0 m0 && true)))) = true
  rw [hChk1]; rfl

private theorem fieldSqrDitLoop_l1_blk1_prefix_ok : ((fieldSqrDitLoop_l1.blocks[1]).ops.take 246).all isErasedPureOrUmulh = true :=
  List.all_eq_true.mpr fun op h => List.all_eq_true.mp fieldSqrDitLoop_l1_blk1_all_ok op (List.mem_of_mem_take h)
private theorem fieldSqrDitLoop_l1_blk1_prefix_len : ((fieldSqrDitLoop_l1.blocks[1]).ops.take 246).length = 246 := by decide
private theorem fieldSqrDitLoop_l1_blk1_tail_eq : (fieldSqrDitLoop_l1.blocks[1]).ops.drop 246 =
    [ Op.pure (.const .w64 1#64) [], Op.pure (.bin .sub .w64) [249, 0], Op.pure (.const .w64 0#64) [],
      Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.cmp .uge .w64) [253, 4],
      Op.pure (.ovf .subS .w64) [254, 5], Op.pure .boolNot [2] ] := by decide
private theorem bv64_sub_one (k : Nat) (_hLt : k + 1 < 2 ^ 64) : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
private theorem bv64_succ_ne_zero (m : Nat) (hLt : m + 1 < 2 ^ 64) : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]; intro hEq; have h := congrArg BitVec.toNat hEq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at h

private theorem fieldSqrDitLoop_l1_blk1_pubTrace (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) :
    ∀ (n : Nat), 1 ≤ n → n < 2 ^ 64 → ∀ (p0 p1 p2 p3 p5 p6 : Option Val),
      ∃ d, V4PubBlockTrace fieldSqrDitLoop_l1 s ab t 1 [p0, p1, p2, p3, some (.int .w64 (BitVec.ofNat 64 n)), p5, p6] d := by
  intro n; induction n with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hnLt p0 p1 p2 p3 p5 p6
      let pargs : List (Option Val) := [p0, p1, p2, p3, some (.int .w64 (BitVec.ofNat 64 (k + 1))), p5, p6]
      rcases evalPubOps_pureOrUmulh_append s ab t ((fieldSqrDitLoop_l1.blocks[1]).ops.take 246)
        ((fieldSqrDitLoop_l1.blocks[1]).ops.drop 246) fieldSqrDitLoop_l1_blk1_prefix_ok pargs.reverse with ⟨pxs, hPxsLen, hSp⟩
      have hPL : pxs.length = 246 := hPxsLen.trans fieldSqrDitLoop_l1_blk1_prefix_len
      have hCnt : (some (Val.int .w64 1#64) :: (pxs ++ pargs.reverse))[249]?.join = some (.int .w64 (BitVec.ofNat 64 (k + 1))) := by
        simp only [pargs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_append_right (by omega : pxs.length ≤ 248), hPL]; rfl
      have hSub := bv64_sub_one k hnLt
      let e0 := some (Val.int .w64 1#64) :: (pxs ++ pargs.reverse); let e1 := some (Val.int .w64 (BitVec.ofNat 64 k)) :: e0
      let e2 := some (Val.int .w64 0#64) :: e1; let e3 := some (Val.bool (evalCmpPred .slt .w64 (BitVec.ofNat 64 k) 0#64)) :: e2
      let e4 := some (Val.bool (evalCmpPred .eq .w64 (BitVec.ofNat 64 k) 0#64)) :: e3
      let e5 := some (Val.bool (evalCmpPred .uge .w64 (BitVec.ofNat 64 (k + 1)) 1#64)) :: e4
      let e6 := some (Val.bool (evalOvfPred .subS .w64 (BitVec.ofNat 64 (k + 1)) 1#64)) :: e5; let e7 := some (Val.bool (!(BitVec.ofNat 64 k == 0#64))) :: e6
      have hPair : ∀ {p : List (Option Val)} {i j : VarId} {a b : Val}, p[i]?.join = some a → p[j]?.join = some b → penvGetList p [i, j] = some [a, b] :=
        fun hi hj => by simp [penvGetList, hi, hj]
      have hAllOps : evalPubOps s ab t (fieldSqrDitLoop_l1.blocks[1]).ops pargs.reverse = some (e7, []) := by
        rw [← List.take_append_drop 246 (fieldSqrDitLoop_l1.blocks[1]).ops, hSp, fieldSqrDitLoop_l1_blk1_tail_eq]
        exact evalPubOps_cons_some (p1 := e0) (e1 := []) rfl (evalPubOps_cons_some (p1 := e1) (e1 := [])
          (by dsimp only [evalPubOp]; rw [hPair (p := e0) hCnt rfl]; simp [evalCorePureOp, evalBinOp, argAt, BinOp.isDiv, val_asInt64_int, hSub, e1])
          (evalPubOps_cons_some (p1 := e2) (e1 := []) rfl (evalPubOps_cons_some (p1 := e3) (e1 := []) rfl (evalPubOps_cons_some (p1 := e4) (e1 := []) rfl
            (evalPubOps_cons_some (p1 := e5) (e1 := []) (by dsimp only [evalPubOp]; rw [hPair (p := e4) hCnt rfl]; simp [evalCorePureOp, argAt, val_asInt64_int, e5])
              (evalPubOps_cons_some (p1 := e6) (e1 := []) (by dsimp only [evalPubOp]; rw [hPair (p := e5) hCnt rfl]; simp [evalCorePureOp, argAt, val_asInt64_int, e6])
                (evalPubOps_cons_some (p1 := e7) (e1 := []) rfl rfl)))))))
      have hT1 : (fieldSqrDitLoop_l1.blocks[1]).term = Term.condBr 0 1 [27, 21, 15, 8, 6, 255, 254] 2 [27, 21] := rfl
      cases k with
      | zero => exact ⟨_, V4PubBlockTrace.jump (blk := fieldSqrDitLoop_l1.blocks[1]) (nextPargs := penvProject e7 [27, 21]) (eTerm := [.pc 1#64, .pc 0#64]) rfl hAllOps
          (by rw [hT1]; simp [evalPubTerm, e7, Val.asBool]) (V4PubBlockTrace.ret (blkId := 2) (blk := fieldSqrDitLoop_l1.blocks[2]) rfl rfl rfl)⟩
      | succ m =>
          rcases ih (by omega) (by omega) e0[20]?.join e0[14]?.join e0[8]?.join e0[1]?.join e0[248]?.join e0[247]?.join with ⟨dRest, hRest⟩
          exact ⟨_, V4PubBlockTrace.jump (blk := fieldSqrDitLoop_l1.blocks[1]) (eTerm := [.pc 1#64, .pc 1#64]) rfl hAllOps
            (by rw [hT1]; simp [evalPubTerm, penvProject, bv64_succ_ne_zero m (by omega), e7, e6, e5, e4, e3, e2, e1, Val.asBool]) hRest⟩

private theorem fieldSqrDitLoop_l1_blk1_erased {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hPost : ∀ rets : List Val, rets.length = 2 → emp ⊢ post rets) :
    ∀ (n : Nat), 1 ≤ n → n < 2 ^ 64 → ∀ (a0 a1 a2 a3 c38 c19 : Val),
      emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fieldSqrDitLoop_l1 ab post tailPost onExit 1
        [a0, a1, a2, a3, .int .w64 (BitVec.ofNat 64 n), c38, c19] := by
  intro n; induction n with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hnLt a0 a1 a2 a3 c38 c19
      refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := fieldSqrDitLoop_l1.blocks[1]) rfl ?_
      change emp ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (fieldSqrDitLoop_l1.blocks[1]).ops _
        (fun env' => wpTerm arm64V4Arch .erased envCtx 1 (wpBlockTerm arm64V4Arch .erased envCtx cfg fieldSqrDitLoop_l1 ab post tailPost onExit)
          post tailPost (fieldSqrDitLoop_l1.blocks[1]).term env')
      rw [← List.take_append_drop 246 (fieldSqrDitLoop_l1.blocks[1]).ops]
      refine wpOps_erased_pureOrUmulh_append _ _ fieldSqrDitLoop_l1_blk1_prefix_ok _ _ fun vals hValsLen => ?_
      have hVL : vals.length = 246 := hValsLen.trans fieldSqrDitLoop_l1_blk1_prefix_len
      rw [fieldSqrDitLoop_l1_blk1_tail_eq, show (fieldSqrDitLoop_l1.blocks[1]).term = Term.condBr 0 1 [27, 21, 15, 8, 6, 255, 254] 2 [27, 21] from rfl]
      have hCnt : envGet (.int .w64 1#64 :: (vals ++ [c19, c38, .int .w64 (BitVec.ofNat 64 (k + 1)), a3, a2, a1, a0])) 249 = .int .w64 (BitVec.ofNat 64 (k + 1)) := by
        simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_right (by omega : vals.length ≤ 248), hVL]; rfl
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, wpOps, wpOp,
        evalCorePureOp, evalBinOp, evalCmpPred, envGetList, argAt, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, hCnt]
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_asInt64_int, bv64_sub_one k hnLt, Val.asBool, wpTerm]
      cases k with
      | zero =>
          simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change emp ⊢ emp ∗ wpBlockTerm arm64V4Arch .erased envCtx cfg fieldSqrDitLoop_l1 ab post tailPost onExit 2 _
          refine Entails.trans (Entails.of_eq (emp_sepConj emp).symm) (sepConj_mono_right emp
            (ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := fieldSqrDitLoop_l1.blocks[2]) rfl ?_))
          simpa [fieldSqrDitLoop_l1, wpOps, wpTerm, envGetList] using hPost _ (by simp)
      | succ m =>
          simp only [bv64_succ_ne_zero m (by omega), Bool.not_false, ↓reduceIte]
          change emp ⊢ emp ∗ wpBlockTerm arm64V4Arch .erased envCtx cfg fieldSqrDitLoop_l1 ab post tailPost onExit 1 _
          exact Entails.trans (Entails.of_eq (emp_sepConj emp).symm) (sepConj_mono_right emp (ih (by omega) (by omega) _ _ _ _ _ _))

/-- Pure `.erased` `wpFnTerm` functional termination proof of `fieldSqrDitLoop_l1` (zero trace plumbing). -/
public theorem fieldSqrDitLoop_l1_wpFnTerm_erased {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hPost : ∀ rets : List Val, rets.length = 2 → emp ⊢ post rets) (n : Nat) (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 64) (x0 x1 x2 x3 : BitVec 64) :
    emp ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fieldSqrDitLoop_l1 ab post tailPost onExit
      [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)] := by
  refine ProofLib.V4.Tactics.wpFnTerm_enter_erased (A := arm64V4Arch) (blk := fieldSqrDitLoop_l1.blocks[0]) rfl ?_
  dsimp only [fieldSqrDitLoop_l1, List.getElem_cons_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, List.map, List.getD, Option.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
  exact fieldSqrDitLoop_l1_blk1_erased hPost n hn1 hnLt _ _ _ _ _ _

/-- Automatic lift of `fieldSqrDitLoop_l1_wpFnTerm_erased` into `wpTracedFn` via `wpFnTerm_to_wpTracedFn_ct`. -/
public theorem fieldSqrDitLoop_l1_wpTracedFn_ct {ab : AllocaId → BitVec 64}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) (n : Nat) (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 64) (x0 x1 x2 x3 : BitVec 64) :
    (ctUnboundedCtx ∗ ditOwn .discarded true) ⊢ wpTracedFn arm64TracedArch envCtx cfg callRec callInd fieldSqrDitLoop_l1 ab
      (fun rets delta => ⌜delta = canonicalV4IrDelta fieldSqrDitLoop_l1 (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        (projectPubVals [false, false, false, false, true] [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)])⌝ ∗ ⌜rets.length = 2⌝)
      (fun rets delta => ⌜delta = canonicalV4IrDelta fieldSqrDitLoop_l1 (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
        (projectPubVals [false, false, false, false, true] [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)])⌝ ∗ ⌜rets.length = 2⌝)
      onExit [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)] [] := by
  have hPre : (ctUnboundedCtx ∗ ditOwn .discarded true) ⊢ (ctUnboundedCtx ∗ ditOwn .discarded true ∗ emp) := by sep_perm
  refine Entails.trans hPre (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (fieldSqrDitLoop_l1_wpFnTerm_erased (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
      (tailPost := fun rets => ⌜rets.length = 2⌝) (fun _ hLen => pure_intro hLen) n hn1 hnLt x0 x1 x2 x3))) ?_)
  exact wpFnTerm_to_wpTracedFn_ct (entryPub := [false, false, false, false, true]) hCallMono fieldSqrDitLoop_l1_ct_ok rfl

/-- Automatic `CtFnSpecAt` lift for `fieldSqrDitLoop_l1` via `ctFnSpecAt_of_wpFnTerm_ct`. -/
public theorem fieldSqrDitLoop_l1_ctFnSpecAt {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    {abPred : (AllocaId → BitVec 64) → Prop} {hwTrace : List _root_.Arm64.Effect → List _root_.Arm64.Effect}
    (hCallMono : TracedCallHandlerMono arm64V4Arch.logic callRec) (hCtxUnb : ctx ⊢ ctUnboundedCtx)
    (hLower : Arm64FnLowerSoundTraced onExit ctx envCtx cfg callRec callInd entry (CallSig.c 5 2 0 .sysv) abPred hwTrace fieldSqrDitLoop_l1) :
    ctx ⊢ CtFnSpecAt onExit entry (fun (n : SqrPub) (sec : SqrSec) ct0 ctDelta => CallSpec.withCt
      { sig := CallSig.c 5 2 0 .sysv
        pre := fun args => ⌜1 ≤ n ∧ n < 2 ^ 64 ∧ args = [.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2, .gpr (BitVec.ofNat 64 n)]⌝
        post := fun _ rets => ⌜rets.length = 2⌝ } ct0 ctDelta) := by
  refine ctFnSpecAt_of_wpFnTerm_ct (sig := CallSig.c 5 2 0 .sysv) (entryPub := [false, false, false, false, true])
    hCallMono hCtxUnb (fun _ _ => rfl) hLower fieldSqrDitLoop_l1_ct_ok rfl ?_ ?_ ?_
  · intro n; refine ⟨[none, none, none, none, some (.int .w64 (BitVec.ofNat 64 n))], fun sec args ab _ _ => ?_⟩
    refine pure_elim fun ⟨h1, hLt, hArgs⟩ => ?_; subst hArgs; exact pure_sepConj_intro_left rfl (pure_intro ⟨h1, hLt, rfl⟩)
  · intro n; refine ⟨fun _ => 0#64, fun sec args ab _ _ => ?_⟩
    refine pure_elim fun ⟨h1, hLt, hArgs⟩ => ?_; subst hArgs
    rcases fieldSqrDitLoop_l1_blk1_pubTrace (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      n h1 hLt none none none none (some (.int .w64 38#64)) (some (.int .w64 19#64)) with ⟨d1, hd1⟩
    have hTr : V4PubBlockTrace fieldSqrDitLoop_l1 (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) 0
        (projectPubVals [false, false, false, false, true] ([.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2, .gpr (BitVec.ofNat 64 n)].map ctAbiValToV4Val))
        ([.pc 0#64] ++ [] ++ [] ++ d1) := V4PubBlockTrace.jump (blk := fieldSqrDitLoop_l1.blocks[0]) rfl rfl rfl hd1
    exact pure_sepConj_intro_left (canonicalV4IrDelta_ab_indep_of_trace _ ab (fun _ => 0#64) _ _ fieldSqrDitLoop_l1_noAlloca ⟨_, hTr⟩) (pure_intro ⟨h1, hLt, rfl⟩)
  · intro n sec args ab _ _
    rw [show midAllocaRes arm64V4Arch.logic fieldSqrDitLoop_l1.allocas ab = emp by rw [show fieldSqrDitLoop_l1.allocas = [] from rfl, midAllocaRes_arm64_eq]; rfl]
    refine Entails.trans (sepConj_elim_right ctx _) (Entails.trans (sepConj_elim_right emp _) (pure_elim fun ⟨hn1, hnLt, hArgs⟩ => ?_))
    subst hArgs
    exact fieldSqrDitLoop_l1_wpFnTerm_erased (fun rets hLen => Entails.trans (Entails.of_eq (sepConj_emp emp).symm)
      (Entails.trans (sepConj_mono_right emp (pure_intro (by simp [hLen]))) (AtomSep.bupd_intro _))) n hn1 hnLt sec.1 sec.2.1 sec.2.2.1 sec.2.2.2

end LiftCtx
end ProofLib.Arm64.Testing.CT.V5CtLiftTests
