/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert1
import ProofLib.Arm64.Testing.V4.Pilots.CtCert2
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics

/-!
# ProofLib V4 ARM64 Constant-Time (`.traced`) Pilot

End-to-end constant-time noninterference (`CtFnSpecAt`, exact `memAccessBytes = 64`) in
`LeakModel.traced` for two compiled AArch64 crypto atoms:
1. `fieldFromBytesCt` (6 insns, 1 block, 2 origins, 64B exact memory accounting).
2. `fieldSqrDitLoop` (71 insns, 3 blocks, 14 `UMULH` `.ditSafe` `Op.isaRaw` islands, 0B memory).
3. Two-call CT composition (`CtCallSummary.seq`, `Arm64CtWitness.seq`, `arm64Ct_compose_two_calls`,
   `v4_ct_call`) and whole-binary memory-bound closure (`elfRunsTo_memExact_of_v4_traced`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Pilots.CtPilot

open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.Pilots.Ct
open AtomSep AtomSep.ABI.V2 AtomSep.Effects AsmCore.Process

/-! ## Section 0: Traced WP Stepping Helpers -/

public abbrev ExitPred := ProcessOutcome → List Arm64.Effect → Prop
private theorem encodeLE_length (w : MemW) (v : Val) : (Val.encodeLE w v).length = w.bytes := by cases w <;> simp [Val.encodeLE, MemW.bytes, Val.asInt, Val.as128]
private theorem sep_dup_dit : ditOwn .discarded true ⊢ (ditOwn .discarded true ∗ ditOwn .discarded true) := Entails.of_eq (pers_dup (ditOwn .discarded true))
private theorem ipm_pers (P : SepProp) [h : SepPersistent P] : arm64V4Arch.logic.Persistent P := h

section WpSteps
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ExitPred}

private theorem wpOps_pure_step {pop : CorePureOp} {args : List VarId} {rest : List Op}
    {env : List Val} {P : SepProp} {k : List Val → SepProp} (hNonDiv : pop.isDiv = false)
    (hk : P ⊢ wpOps arm64V4Arch .traced envCtx cfg ab onExit rest
      (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args) :: env) k) :
    P ⊢ wpOps arm64V4Arch .traced envCtx cfg ab onExit (.pure pop args :: rest) env k := by
  dsimp only [wpOps]; rw [wpOp_pure_nonDiv_eq arm64V4Arch .traced envCtx cfg ab onExit pop args env _ hNonDiv]; exact hk

private theorem wpOps_load_traced_origin {st : MemState} {w : MemW} {addr : VarId} {a : BitVec 64}
    {s : Slice} {o : Origin} {rest : Nat} {ct : List Arm64.Effect}
    {ops : List Op} {env : List Val} {F : SepProp} {k : List Val → SepProp}
    (ho : st.origins[s.origin]? = some (some o)) (hres : Resolves st.origins a w.bytes s)
    (haddr : (envGet env addr).as64 = a) (hws : st.WellSized) (hlen : (st.readSlice s).length = w.bytes)
    (hk : (interp st ∗ memCredits rest ∗ ctTraceOwn (ct ++ [.memRead a w.bytes]) ∗
        ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit ops (Val.decodeLE w (st.readSlice s) :: env) k) :
    (interp st ∗ memCredits (w.bytes + rest) ∗ ctTraceOwn ct ∗ ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit (.load w addr :: ops) env k :=
  arm64_wpOps_load_traced_origin ho hres haddr hws hlen hk

private theorem wpOps_store_traced_origin {st : MemState} {w : MemW} {addr val : VarId} {a : BitVec 64}
    {s : Slice} {rest : Nat} {ct : List Arm64.Effect}
    {ops : List Op} {env : List Val} {F : SepProp} {k : List Val → SepProp}
    (hw : Writable st.origins s) (hres : Resolves st.origins a w.bytes s)
    (haddr : (envGet env addr).as64 = a) (hws : st.WellSized) (hlen : (st.readSlice s).length = w.bytes)
    (hk : (interp (st.writeSlice s (Val.encodeLE w (envGet env val))) ∗ memCredits rest ∗
        ctTraceOwn (ct ++ [.memWrite a w.bytes]) ∗ ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit ops env k) :
    (interp st ∗ memCredits (w.bytes + rest) ∗ ctTraceOwn ct ∗ ditOwn .discarded true ∗ F) ⊢
      wpOps arm64V4Arch .traced envCtx cfg ab onExit (.store w addr val :: ops) env k :=
  arm64_wpOps_store_traced_origin hw hres haddr hws hlen hk

private theorem step_emitLeakTraced_zero {ev : LeakEvent} {effs : List Arm64.Effect}
    {ct : List Arm64.Effect} {P k : SepProp}
    (hEff : arm64LeakToEffects? ev = some effs) (hZero : arm64LeakMemBytes ev = 0)
    (hk : (P ∗ ctTraceOwn (ct ++ effs) ∗ ditOwn .discarded true) ⊢ k) :
    (P ∗ ctTraceOwn ct ∗ ditOwn .discarded true) ⊢ arm64V4Arch.emitLeakTraced ev k :=
  Entails.trans (by sep_perm : (P ∗ ctTraceOwn ct ∗ ditOwn .discarded true) ⊢
      ditOwn .discarded true ∗ ctTraceOwn ct ∗ P)
    (arm64EmitLeakTraced_intro_zero hEff hZero (Entails.trans (by sep_perm) hk))

end WpSteps

/-! ## Section 1: `fieldFromBytesCt` (6 insns, 1 block, 2 Origins, 64B Exact) -/

/-- Pure specification of `fieldFromBytesCt`: preserves lower 24 bytes and clears bit 255. -/
@[expose] public def fieldMaskBytes (bs : Bytes) : Bytes :=
  bs.take 24 ++ Val.encodeLE .w64 (.int .w64 ((Val.decodeLE .w64 ((bs.drop 24).take 8)).as64 &&& 0x7fffffffffffffff#64))

public theorem fieldMaskBytes_highLimb {bs : Bytes} (h : bs.length = 32) :
    (Val.decodeLE .w64 ((fieldMaskBytes bs).drop 24)).as64 = (Val.decodeLE .w64 (bs.drop 24)).as64 &&& 0x7fffffffffffffff#64 := by
  have hDrop : (fieldMaskBytes bs).drop 24 =
      Val.encodeLE .w64 (.int .w64 ((Val.decodeLE .w64 ((bs.drop 24).take 8)).as64 &&& 0x7fffffffffffffff#64)) := by
    simp [fieldMaskBytes, show (bs.take 24).length = 24 by simp [h]]
  rw [hDrop, List.take_of_length_le (by simp [h]), Val.decodeLE_encodeLE .w64 rfl]

public abbrev FieldPub := BitVec 64 × BitVec 64
public abbrev FieldSec := Bytes × Bytes

@[expose] public def fieldMemState (pub : FieldPub) (sec : FieldSec) : MemState :=
  { origins := [some { ext := { base := pub.1, len := 32 }, kind := .mut },
                some { ext := { base := pub.2, len := 32 }, kind := .immut .discarded }]
    bytes := fun i => if i == 0 then sec.1 else if i == 1 then sec.2 else [] }

@[expose] public def fieldSlices : List Slice := [{ origin := 0, off := 0, len := 32 }, { origin := 1, off := 0, len := 32 }]

/-- Secret-independent projected CT effect trace delta for `fieldFromBytesCt` (`64` bytes exact). -/
@[expose] public def fieldFromBytesCt_ctDelta (pub : FieldPub) : List Arm64.Effect :=
  [.pc 0#64, .memRead (pub.2 + 16#64) 8, .memRead (pub.2 + 24#64) 8, .memRead pub.2 16,
   .memWrite pub.1 16, .memWrite (pub.1 + 16#64) 8, .memWrite (pub.1 + 24#64) 8]

public theorem fieldFromBytesCt_ctDelta_clean (pub : FieldPub) : AsmCore.ctTrace? (fieldFromBytesCt_ctDelta pub) = some (fieldFromBytesCt_ctDelta pub) := rfl
public theorem fieldFromBytesCt_ctDelta_memBytes (pub : FieldPub) : AsmCore.memAccessBytes (fieldFromBytesCt_ctDelta pub) = 64 := rfl
public theorem fieldMemState_publicLayout (pub : FieldPub) (sec₁ sec₂ : FieldSec) : PublicLayout (fieldMemState pub sec₁).origins (fieldMemState pub sec₂).origins := PublicLayout.refl _

/-- Public-address & leakage-event discharge via `PublicLayout` + `arm64EmitLeakTraced_mem_public_eq`. -/
public theorem fieldFromBytesCt_public_mem_discharge (pub : FieldPub) (sec₁ sec₂ : FieldSec)
    (hnw1 : pub.2.toNat + 32 ≤ 2 ^ 64) (k : SepProp) :
    arm64V4Arch.emitLeakTraced (.memRead (pub.2 + 16#64) .w64) k =
      arm64V4Arch.emitLeakTraced (.memRead (pub.2 + 16#64) .w64) k ∧
    AsmCore.ctTraceEquiv (fieldFromBytesCt_ctDelta pub) (fieldFromBytesCt_ctDelta pub) := by
  have mkRes : ∀ s : FieldSec, Resolves (fieldMemState pub s).origins (pub.2 + 16#64) MemW.w64.bytes { origin := 1, off := 16, len := 8 } :=
    fun _ => ⟨rfl, { ext := { base := pub.2, len := 32 }, kind := .immut .discarded }, rfl, hnw1, by simp, rfl⟩
  exact ⟨(arm64EmitLeakTraced_mem_public_eq (fieldMemState_publicLayout pub sec₁ sec₂) (mkRes sec₁) (mkRes sec₂) k).1,
    ctTraceEquiv_refl_of_clean ⟨_, fieldFromBytesCt_ctDelta_clean pub⟩⟩

@[expose] public def fieldFromBytesCt_ctSummary : CtCallSummary FieldPub FieldSec AsmCore.RegWidth where
  ctDelta := fieldFromBytesCt_ctDelta
  summary := fun pub _sec =>
    { params := [true, false], consumed := [], ctDelta := some (fieldFromBytesCt_ctDelta pub)
      pre := fun args _ ins => args = [.int .w64 pub.1, .int .w64 pub.2] ∧ (ins[0]?.map List.length = some 32) ∧ (ins[1]?.map List.length = some 32)
      post := fun _ _ ins rets outs fresh => rets = [] ∧ fresh = [] ∧ outs = [fieldMaskBytes (ins[1]?.getD []), []] }
  ctDelta_eq := fun _ _ => rfl; ctDelta_clean := fun pub => ⟨_, fieldFromBytesCt_ctDelta_clean pub⟩

@[expose] public def fieldFromBytesCt_witness : Arm64CtWitness FieldPub FieldSec := Arm64CtWitness.ofSummary fieldFromBytesCt_ctSummary
public theorem fieldFromBytesCt_witness_memCost (pub : FieldPub) : fieldFromBytesCt_witness.memCost pub = 64 := rfl
public theorem fieldFromBytesCt_instOk (pub : FieldPub) (sec : FieldSec) (hnw0 : pub.1.toNat + 32 ≤ 2 ^ 64) :
    InstOk (fieldMemState pub sec) (fieldFromBytesCt_ctSummary.summary pub sec) fieldSlices :=
  InstOk.of_params2_mut_immut (s0 := { origin := 0, off := 0, len := 32 }) (s1 := { origin := 1, off := 0, len := 32 })
    rfl rfl ⟨{ ext := { base := pub.1, len := 32 }, kind := .mut }, rfl, rfl, hnw0, by simp⟩ (Or.inl (by decide))

private theorem fieldFromBytesCt_writes_eq (pub : FieldPub) (dstBs srcBs : Bytes) (hdst : dstBs.length = 32) (hsrc : srcBs.length = 32) :
    let st0 := fieldMemState pub (dstBs, srcBs)
    let st3 := ((st0.writeSlice { origin := 0, off := 0, len := 16 } (Val.encodeLE .w128 (Val.decodeLE .w128 (srcBs.take 16)))).writeSlice
        { origin := 0, off := 16, len := 8 } (Val.encodeLE .w64 (Val.decodeLE .w64 ((srcBs.drop 16).take 8)))).writeSlice
        { origin := 0, off := 24, len := 8 } (Val.encodeLE .w64 (.int .w64 ((Val.decodeLE .w64 ((srcBs.drop 24).take 8)).as64 &&& 0x7fffffffffffffff#64)))
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) st3 =
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st0.applyCall [true, false] fieldSlices [fieldMaskBytes srcBs, []] [] []) := by
  intro st0 st3
  have hlen16 : (srcBs.take 16).length = 16 := by simp [hsrc]
  have hlo : Val.encodeLE .w128 (Val.decodeLE .w128 (srcBs.take 16)) = srcBs.take 16 := Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes, hsrc])
  have hm2 : Val.encodeLE .w64 (Val.decodeLE .w64 ((srcBs.drop 16).take 8)) = (srcBs.drop 16).take 8 := Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes, hsrc])
  have hBytesEq : st3.bytes 0 = fieldMaskBytes srcBs := by
    simp only [st3, st0, MemState.writeSlice, MemState.writeOrigin, fieldMemState, spliceBytes,
      beq_self_eq_true, ↓reduceIte, List.take_zero, List.nil_append, Nat.zero_add, Nat.reduceAdd]; rw [hlo, hm2]
    have h1 : (srcBs.take 16 ++ dstBs.drop 16).take 16 = srcBs.take 16 := by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (srcBs.take 16 ++ dstBs.drop 16).drop 24 = dstBs.drop 24 := by rw [List.drop_append, hlen16, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    have h3 : (srcBs.take 16 ++ (srcBs.drop 16).take 8 ++ dstBs.drop 24).take 24 = srcBs.take 24 := by
      have hlen24 : (srcBs.take 16 ++ (srcBs.drop 16).take 8).length = 24 := by simp [hsrc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; exact (List.take_add (l := srcBs) (i := 16) (j := 8)).symm
    rw [h1, h2, h3, show (srcBs.take 16 ++ (srcBs.drop 16).take 8 ++ dstBs.drop 24).drop 32 = [] from List.drop_eq_nil_of_le (by simp [hsrc, hdst]), List.append_nil]; rfl
  have hTarget0 : (st0.applyCall [true, false] fieldSlices [fieldMaskBytes srcBs, []] [] []).bytes 0 = fieldMaskBytes srcBs := by
    simp [st0, fieldSlices, MemState.applyCall, MemState.applyWrites, MemState.applyConsumed, MemState.applyFresh, MemState.writeSlice, MemState.writeOrigin, fieldMemState, spliceBytes, hdst]
  change (ptsTo pub.1 Kind.mut.dq (st3.bytes 0) ∗ ptsTo pub.2 (Kind.immut .discarded).dq (st3.bytes 1) ∗ emp) =
    (ptsTo pub.1 Kind.mut.dq ((st0.applyCall [true, false] fieldSlices [fieldMaskBytes srcBs, []] [] []).bytes 0) ∗
      ptsTo pub.2 (Kind.immut .discarded).dq ((st0.applyCall [true, false] fieldSlices [fieldMaskBytes srcBs, []] [] []).bytes 1) ∗ emp)
  rw [hBytesEq, hTarget0]; rfl

private theorem fieldFromBytesCt_l2_wp_traced (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ExitPred) (pub : FieldPub) (sec : FieldSec)
    (ct0 : List Arm64.Effect)
    (hnw0 : pub.1.toNat + 32 ≤ 2 ^ 64) (hnw1 : pub.2.toNat + 32 ≤ 2 ^ 64)
    (hdst : sec.1.length = 32) (hsrc : sec.2.length = 32) (F : SepProp) :
    let post := fun rets : List Val => ⌜rets = []⌝ ∗ interp ((fieldMemState pub sec).applyCall [true, false] fieldSlices
      [fieldMaskBytes sec.2, []] [] []) ∗ ctTraceOwn (ct0 ++ fieldFromBytesCt_ctDelta pub) ∗ ditOwn .discarded true ∗ F
    (interp (fieldMemState pub sec) ∗ memCredits 64 ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ F) ⊢
      wpFn arm64V4Arch .traced envCtx cfg fieldFromBytesCt_l2 ab post post onExit [.int .w64 pub.1, .int .w64 pub.2] := by
  intro post; refine sepForall_intro fun fuel => ?_; cases fuel with
  | zero => simp only [wpBlockFuel]; exact affine_elim _
  | succ _ =>
    dsimp only [fieldFromBytesCt_l2]
    simp only [wpBlockFuel, List.getElem?_cons_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    let st0 := fieldMemState pub sec
    refine Entails.trans (by sep_perm : (interp st0 ∗ memCredits 64 ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ F) ⊢
        (interp st0 ∗ memCredits 64 ∗ F) ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true)
      (step_emitLeakTraced_zero (ev := .blockEntry 0) (effs := [.pc 0#64]) rfl rfl ?_)
    refine Entails.trans (by sep_perm : ((interp st0 ∗ memCredits 64 ∗ F) ∗ ctTraceOwn (ct0 ++ [.pc 0#64]) ∗ ditOwn .discarded true) ⊢
        interp st0 ∗ memCredits 64 ∗ ctTraceOwn (ct0 ++ [.pc 0#64]) ∗ ditOwn .discarded true ∗ F) ?_
    have hws0 : st0.WellSized := fun i o ho => by
      match i with | 0 => simp [st0, fieldMemState] at ho; subst ho; exact hdst | 1 => simp [st0, fieldMemState] at ho; subst ho; exact hsrc | _ + 2 => simp [st0, fieldMemState] at ho
    have ho1 : st0.origins[1]? = some (some { ext := { base := pub.2, len := 32 }, kind := .immut .discarded }) := rfl
    have mkWr0 : ∀ off len : Nat, off + len ≤ 32 → Writable st0.origins { origin := 0, off, len } :=
      fun _ _ h => ⟨{ ext := { base := pub.1, len := 32 }, kind := .mut }, rfl, rfl, hnw0, h⟩
    have mkRes0 : ∀ (a : BitVec 64) (w : MemW) (off : Nat), off + w.bytes ≤ 32 → a = pub.1 + BitVec.ofNat 64 off →
        Resolves st0.origins a w.bytes { origin := 0, off, len := w.bytes } := fun _ _ _ h ha => ⟨rfl, _, rfl, hnw0, h, ha⟩
    have mkRes1 : ∀ (a : BitVec 64) (w : MemW) (off : Nat), off + w.bytes ≤ 32 → a = pub.2 + BitVec.ofNat 64 off →
        Resolves st0.origins a w.bytes { origin := 1, off, len := w.bytes } := fun _ _ _ h ha => ⟨rfl, _, ho1, hnw1, h, ha⟩
    have hws1 : ∀ b : Bytes, b.length = 16 → (st0.writeSlice { origin := 0, off := 0, len := 16 } b).WellSized :=
      fun b hb => wellSized_writeSlice hws0 hb (fun o ho => by simp [st0, fieldMemState] at ho; subst ho; simp)
    have hws2 : ∀ b1 b2 : Bytes, b1.length = 16 → b2.length = 8 →
        ((st0.writeSlice { origin := 0, off := 0, len := 16 } b1).writeSlice { origin := 0, off := 16, len := 8 } b2).WellSized :=
      fun b1 b2 hb1 hb2 => wellSized_writeSlice (hws1 b1 hb1) hb2 (fun o ho => by simp [st0, fieldMemState, MemState.writeSlice, MemState.writeOrigin] at ho; subst ho; simp)
    have hRd1 : ∀ (w : MemW) (off : Nat), off + w.bytes ≤ 32 → (st0.readSlice { origin := 1, off, len := w.bytes }).length = w.bytes :=
      fun _ _ h => by simp [st0, MemState.readSlice, fieldMemState, hsrc]; omega
    refine wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_load_traced_origin (rest := 56) ho1 (mkRes1 (pub.2 + 16#64) .w64 16 (by decide) rfl) rfl hws0 (hRd1 .w64 16 (by decide))
      (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_load_traced_origin (rest := 48) ho1 (mkRes1 (pub.2 + 16#64 + 8#64) .w64 24 (by decide) (by bv_omega)) rfl hws0 (hRd1 .w64 24 (by decide))
        (wpOps_load_traced_origin (rest := 32) ho1 (mkRes1 pub.2 .w128 0 (by decide) (by bv_omega)) rfl hws0 (hRd1 .w128 0 (by decide))
          (wpOps_store_traced_origin (w := .w128) (a := pub.1) (s := { origin := 0, off := 0, len := 16 }) (rest := 16)
            (mkWr0 0 16 (by decide)) (mkRes0 pub.1 .w128 0 (by decide) (by bv_omega)) rfl hws0 (by simp [st0, MemState.readSlice, fieldMemState, MemW.bytes, hdst])
            (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl
              (wpOps_store_traced_origin (w := .w64) (a := pub.1 + 16#64) (s := { origin := 0, off := 16, len := 8 }) (rest := 8)
                (mkWr0 16 8 (by decide)) (mkRes0 (pub.1 + 16#64) .w64 16 (by decide) rfl) rfl (hws1 _ (encodeLE_length .w128 _))
                (by simp [st0, MemState.readSlice, MemState.writeSlice, MemState.writeOrigin, fieldMemState, spliceBytes, encodeLE_length, MemW.bytes, hdst])
                (wpOps_pure_step rfl (wpOps_pure_step rfl
                  (wpOps_store_traced_origin (w := .w64) (a := pub.1 + 16#64 + 8#64) (s := { origin := 0, off := 24, len := 8 }) (rest := 0)
                    (mkWr0 24 8 (by decide)) (mkRes0 (pub.1 + 16#64 + 8#64) .w64 24 (by decide) (by bv_omega)) rfl (hws2 _ _ (encodeLE_length .w128 _) (encodeLE_length .w64 _))
                    (by simp [st0, MemState.readSlice, MemState.writeSlice, MemState.writeOrigin, fieldMemState, spliceBytes, encodeLE_length, MemW.bytes, hdst]) ?_)))))))))))))))
    simp only [wpOps, wpTerm, envGetList, memCredits_zero, post]
    have hEq := fieldFromBytesCt_writes_eq pub sec.1 sec.2 hdst hsrc
    have hAs64 : ∀ bs : Bytes, (Val.decodeLE .w64 bs).asInt .w64 = (Val.decodeLE .w64 bs).as64 := fun _ => rfl
    have hMask : Val.asInt .w64 (.int .w64 9223372036854775807#64) = 9223372036854775807#64 := rfl
    have hCtEq : ct0 ++ [.pc 0#64] ++ [.memRead (pub.2 + 16#64) 8] ++
        [.memRead (pub.2 + 16#64 + 8#64) 8] ++ [.memRead pub.2 16] ++
        [.memWrite pub.1 16] ++ [.memWrite (pub.1 + 16#64) 8] ++
        [.memWrite (pub.1 + 16#64 + 8#64) 8] =
        ct0 ++ fieldFromBytesCt_ctDelta pub := by
      have h24a : pub.2 + 16#64 + 8#64 = pub.2 + 24#64 := by bv_omega
      have h24b : pub.1 + 16#64 + 8#64 = pub.1 + 24#64 := by bv_omega
      simp only [fieldFromBytesCt_ctDelta, h24a, h24b, List.append_assoc, List.cons_append, List.nil_append]
    simp only [st0, MemState.readSlice, fieldMemState, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by decide,
      Bool.false_eq_true, List.drop_zero, evalCorePureOp, envGet, argAt, hAs64, hMask, evalBinOp, List.map,
      List.getD, Option.getD, List.getElem?_cons_zero, List.getElem?_cons_succ] at hEq ⊢
    rw [hEq, hCtEq]; exact pure_sepConj_intro_left trivial (by sep_perm)

@[expose] public def fieldFromBytesCt_baseCallSpec (pub : FieldPub) (sec : FieldSec) : CallSpec where
  sig := CallSig.c 2 0 0 .sysv
  pre := fun args => ⌜args = [.gpr pub.1, .gpr pub.2] ∧ pub.1.toNat + 32 ≤ 2 ^ 64 ∧ pub.2.toNat + 32 ≤ 2 ^ 64 ∧
      sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗ interp (fieldMemState pub sec) ∗ memCredits 64
  post := fun _ rets => ⌜rets = []⌝ ∗
    interp ((fieldMemState pub sec).applyCall [true, false] fieldSlices [fieldMaskBytes sec.2, []] [] [])

@[expose] public def fieldFromBytesCt_ctCallSpec
    (pub : FieldPub) (sec : FieldSec) (ct0 machDelta : List Arm64.Effect) : CallSpec :=
  CallSpec.withCt (fieldFromBytesCt_baseCallSpec pub sec) ct0 machDelta

/-- End-to-end `CtFnSpecAt` for `fieldFromBytesCt` via `Arm64FnLowerSoundEff.of_refines` + `ctFnSpecAt_of_wpFn_traced`. -/
public theorem fieldFromBytesCt_ctFnSpecAt {onExit : ExitPred} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {lowerCt : List Arm64.Effect → List Arm64.Effect}
    (hLowerL1 : Arm64FnLowerSoundEff ctx envCtx cfg entry (CallSig.c 2 0 0 .sysv) lowerCt fieldFromBytesCt_l1) :
    ctx ⊢ CtFnSpecAt onExit entry fieldFromBytesCt_ctCallSpec := by
  have hLowerL2 := Arm64FnLowerSoundEff.of_refines (fieldFromBytesCt_l1ToL2_refines ctx (ipm_pers ctx)) hLowerL1
  refine ctFnSpecAt_of_wpFn_traced (base := fieldFromBytesCt_baseCallSpec) (fun _ _ => rfl) hLowerL2
    fun pub => ⟨fieldFromBytesCt_ctDelta pub, fun sec ct0 args ab _ => ?_⟩
  simp only [fieldFromBytesCt_baseCallSpec]
  refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm :
      ((⌜args = [.gpr pub.1, .gpr pub.2] ∧ pub.1.toNat + 32 ≤ 2 ^ 64 ∧ pub.2.toNat + 32 ≤ 2 ^ 64 ∧
        sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗ interp (fieldMemState pub sec) ∗ memCredits 64) ∗
        ctTraceOwn ct0 ∗ ditOwn .discarded true) ⊢
      ⌜args = [.gpr pub.1, .gpr pub.2] ∧ pub.1.toNat + 32 ≤ 2 ^ 64 ∧ pub.2.toNat + 32 ≤ 2 ^ 64 ∧
        sec.1.length = 32 ∧ sec.2.length = 32⌝ ∗
        (interp (fieldMemState pub sec) ∗ memCredits 64 ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true ∗ emp)) ?_)
  refine pure_sepConj_elim_left fun ⟨hargs, hnw0, hnw1, hdst, hsrc⟩ => ?_; subst hargs
  let st' := (fieldMemState pub sec).applyCall [true, false] fieldSlices [fieldMaskBytes sec.2, []] [] []
  have hPost : ∀ rets : List Val,
      (⌜rets = []⌝ ∗ interp st' ∗ ctTraceOwn (ct0 ++ fieldFromBytesCt_ctDelta pub) ∗ ditOwn .discarded true ∗ emp) ⊢
      ((⌜rets.map ctV4ValToAbiVal = []⌝ ∗ interp st') ∗
        ctTraceOwn (ct0 ++ fieldFromBytesCt_ctDelta pub) ∗ ditOwn .discarded true) :=
    fun _ => pure_sepConj_elim_left fun hr => by
      subst hr
      refine Entails.trans (by sep_perm :
          (interp st' ∗ ctTraceOwn (ct0 ++ fieldFromBytesCt_ctDelta pub) ∗ ditOwn .discarded true ∗ emp) ⊢
          (emp ∗ interp st') ∗ ctTraceOwn (ct0 ++ fieldFromBytesCt_ctDelta pub) ∗ ditOwn .discarded true) ?_
      exact sepConj_mono (sepConj_mono (pure_intro rfl) Entails.rfl) Entails.rfl
  exact Entails.trans (fieldFromBytesCt_l2_wp_traced envCtx cfg ab onExit pub sec ct0 hnw0 hnw1 hdst hsrc emp)
    (wpFn_mono arm64V4Arch .traced envCtx cfg fieldFromBytesCt_l2 ab hPost hPost (fun _ _ h => h) _)

/-! ## Section 2: `fieldSqrDitLoop` (71 insns, 3 blocks, 14 `UMULH` `.ditSafe` Islands, 0B Mem) -/

private def umulhHints : L2Hints := L2Hints.canonical .traced [] [{ id := 10, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] }]
private theorem umulhHints_rawConsistent : RawTableConsistent arm64V4Arch (rawTableLookup umulhHints.rawTable) := by
  intro id entry h; by_cases h10 : 10 = id
  · subst h10; simp only [umulhHints, L2Hints.canonical, rawTableLookup, List.find?_cons, beq_self_eq_true, Option.some.injEq] at h
    rw [← h, arm64V4Arch_rawTable]; rfl
  · simp [umulhHints, L2Hints.canonical, rawTableLookup, beq_false_of_ne h10] at h

/-- Verified `L1 -> L2` `.traced` refinement and lowering for `fieldSqrDitLoop` via `raiseFn_refines`. -/
private def fieldSqrDitLoop_raised : V4Fn := raiseFn .traced fieldSqrDitLoop_l1 umulhHints
private theorem fieldSqrDitLoop_raised_lowerSound {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {entry : BitVec 64} {lowerCt : List Arm64.Effect → List Arm64.Effect}
    (hLowerL1 : Arm64FnLowerSoundEff ctx envCtx cfg entry (CallSig.c 5 2 0 .sysv) lowerCt fieldSqrDitLoop_l1) :
    Arm64FnLowerSoundEff ctx envCtx cfg entry (CallSig.c 5 2 0 .sysv) lowerCt fieldSqrDitLoop_raised :=
  Arm64FnLowerSoundEff.of_refines (raiseFn_refines arm64V4Arch .traced ctx (ipm_pers ctx)
    fieldSqrDitLoop_l1 umulhHints (fun _ _ h => by cases h) umulhHints_rawConsistent) hLowerL1

/-- ISA-level `.ditSafe` certification for `UMULH` (`Arm64RawId.umulh`, raw ID 10). -/
public theorem umulh_ditSafe_clean_trace {cfg : Arm64CallCfg} {insn : Arm64.Instr} {inLocs outLocs : List Arm64Loc}
    {s s' : Arm64.State} {effs : List Arm64.Effect} (hCls : arm64RawClassify insn = some (Arm64RawId.umulh.toRawId, inLocs, outLocs))
    (hStep : arm64RawStep cfg insn s s' effs) : AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec_ditSafe_ctTrace? hCls hStep rawTiming?_umulh

private def isDitSafe1Op : Op → Bool | .pure pop _ => !pop.isDiv | .isaRaw id _ => id == 10 | _ => false

private theorem wpOps_ditSafe1 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ExitPred} (ops : List Op) (hSafe : ops.all isDitSafe1Op = true)
    (env : List Val) (P : SepProp) (k : List Val → SepProp)
    (hk : ∀ vals : List Val, vals.length = ops.length → P ⊢ k (vals ++ env)) :
    P ⊢ wpOps arm64V4Arch .traced envCtx cfg ab onExit ops env k := by
  induction ops generalizing env k with
  | nil => simpa [wpOps] using hk [] rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hSafe; rcases hSafe with ⟨hOp, hRest⟩
    cases op with
    | pure pop args =>
      refine wpOps_pure_step (by simpa [isDitSafe1Op] using hOp) (ih hRest _ _ fun vals hlen => ?_)
      simpa [List.append_assoc] using hk (vals ++ [evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) pop (envGetList env args)]) (by simp [hlen])
    | isaRaw id args =>
      have hId : id = 10 := by simpa [isDitSafe1Op] using hOp
      subst hId; dsimp only [wpOps, wpOp]
      rw [show arm64V4Arch.rawTable 10 = some (.pureDet, .ditSafe, [.int .w64]) by rw [arm64V4Arch_rawTable]; rfl]
      dsimp only [arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      refine Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono Entails.rfl (sepForall_intro fun outs => sepImp_intro ?_))
      change (P ∗ ⌜_⌝) ⊢ _; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun ⟨_, hLen⟩ => ?_)
      exact ih hRest (outs.reverse ++ env) k fun vals hv => by simpa [List.append_assoc] using hk (vals ++ outs.reverse) (by simp [hv, hLen])
    | _ => simp [isDitSafe1Op] at hOp

private def isDitLoopL1Fn (fn : V4Fn) : Bool :=
  match fn.entry, fn.blocks with
  | 0, [b0, b1, b2] =>
    b0.ops.all isDitSafe1Op && (b0.ops.length == 2) && (match b0.term with | .br 1 [6, 5, 4, 3, 2, 1, 0] => true | _ => false) &&
    (8 ≤ b1.ops.length) && (b1.ops.take (b1.ops.length - 8)).all isDitSafe1Op &&
    (let k := b1.ops.length - 8
     match b1.ops.drop k with
     | [.pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [aSub, 0], .pure (.const .w64 0#64) [],
        .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [_, 4],
        .pure (.ovf .subS .w64) [_, 5], .pure .boolNot [2]] => aSub == k + 3
     | _ => false) &&
    (match b1.term with | .condBr 0 1 [_, _, _, _, 6, _, _] 2 [_, _] => true | _ => false) &&
    b2.ops.isEmpty && (match b2.term with | .ret [1, 0] => true | _ => false)
  | _, _ => false

set_option maxRecDepth 8192 in
private theorem fieldSqrDitLoop_l1_isDitLoop : isDitLoopL1Fn fieldSqrDitLoop_l1 = true := by decide

private def ditLoopDelta (n : Nat) : List Arm64.Effect :=
  (List.range (n - 1)).flatMap (fun _ => [.pc 1#64, .pc 1#64, .pc 1#64]) ++
    [.pc 1#64, .pc 1#64, .pc 0#64, .pc 2#64]

private theorem range_flatMap_const_succ {α : Type} (xs : List α) :
    ∀ k : Nat, (List.range (k + 1)).flatMap (fun _ => xs) =
      xs ++ (List.range k).flatMap (fun _ => xs)
  | 0 => by simp
  | k + 1 => by
      rw [List.range_succ, List.flatMap_append, range_flatMap_const_succ xs k, List.append_assoc]
      congr 1
      rw [← range_flatMap_const_succ xs k, List.range_succ, List.flatMap_append]
      simp

private theorem ditLoopDelta_one :
    ditLoopDelta 1 = [.pc 1#64, .pc 1#64, .pc 0#64, .pc 2#64] := rfl

private theorem ditLoopDelta_succ {n : Nat} (hn : 2 ≤ n) :
    ditLoopDelta n = [.pc 1#64, .pc 1#64, .pc 1#64] ++ ditLoopDelta (n - 1) := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  have h2 : n - 1 - 1 = n - 2 := by omega
  unfold ditLoopDelta
  rw [h2, h1, range_flatMap_const_succ, List.append_assoc]

private theorem wpBlockFuel_ditLoop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ExitPred} {fn : V4Fn} (hLoop : isDitLoopL1Fn fn = true) {post tailPost : List Val → SepProp}
    (ctFinal : List Arm64.Effect)
    (hPost : ∀ v0 v1 : Val, (ditOwn .discarded true ∗ ctTraceOwn ctFinal) ⊢ post [v0, v1]) :
    ∀ (fuel n : Nat) (ct : List Arm64.Effect),
      1 ≤ n → n < 2 ^ 64 → ct ++ ditLoopDelta n = ctFinal →
      ∀ (x0 x1 x2 x3 c0 c1 : Val),
        (ditOwn .discarded true ∗ ctTraceOwn ct) ⊢
          wpBlockFuel arm64V4Arch .traced envCtx cfg fn ab post tailPost onExit
            fuel 1 [x0, x1, x2, x3, .int .w64 (BitVec.ofNat 64 n), c0, c1] := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; simp only [wpBlockFuel]; exact affine_elim _
  | succ fuel' ih =>
    intro n ct hn1 hnLt hCtFin x0 x1 x2 x3 c0 c1; rcases fn with ⟨cc, entry, allocas, blocks⟩
    cases entry with
    | succ _ => simp [isDitLoopL1Fn] at hLoop
    | zero =>
      rcases blocks with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (simp [isDitLoopL1Fn] at hLoop; done)
      simp only [isDitLoopL1Fn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLoop
      rcases hLoop with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hLenGe⟩, hPrefSafe⟩, hDropMatch⟩, hTerm1⟩, hB2Ops⟩, hB2Term⟩
      have hB2Empty : b2.ops = [] := List.isEmpty_iff.mp hB2Ops
      dsimp only [wpBlockFuel]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      refine Entails.trans (by sep_perm : (ditOwn .discarded true ∗ ctTraceOwn ct) ⊢
          emp ∗ ctTraceOwn ct ∗ ditOwn .discarded true)
        (step_emitLeakTraced_zero (ev := .blockEntry 1) (effs := [.pc 1#64]) rfl rfl ?_)
      refine Entails.trans (by sep_perm :
          (emp ∗ ctTraceOwn (ct ++ [.pc 1#64]) ∗ ditOwn .discarded true) ⊢
          ditOwn .discarded true ∗ ctTraceOwn (ct ++ [.pc 1#64])) ?_
      rw [(List.take_append_drop (b1.ops.length - 8) b1.ops).symm, wpOps_append arm64V4Arch .traced envCtx cfg ab onExit]
      refine wpOps_ditSafe1 _ hPrefSafe _ _ _ fun vals hValsLen => ?_
      have hK : vals.length = b1.ops.length - 8 := by rw [hValsLen, List.length_take]; omega
      split at hDropMatch
      · rename_i aSub u0 o0 hDrop; rw [hDrop]; simp only [beq_iff_eq] at hDropMatch; subst hDropMatch
        refine wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl
          (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl (wpOps_pure_step rfl ?_)))))))
        dsimp only [wpOps]; let nv := BitVec.ofNat 64 n
        rw [show [x0, x1, x2, x3, .int .w64 nv, c0, c1].reverse = [c1, c0, .int .w64 nv, x3, x2, x1, x0] from rfl]
        have hEnvN : envGet (Val.int .w64 1#64 :: (vals ++ [c1, c0, .int .w64 nv, x3, x2, x1, x0])) (b1.ops.length - 8 + 3) = .int .w64 nv := by
          rw [← List.cons_append, envGet, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp; omega : (Val.int .w64 1#64 :: vals).length ≤ b1.ops.length - 8 + 3),
            show b1.ops.length - 8 + 3 - (Val.int .w64 1#64 :: vals).length = 2 by simp; omega]; rfl
        have hSub : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) (.bin .sub .w64)
            (envGetList (Val.int .w64 1#64 :: (vals ++ [c1, c0, .int .w64 nv, x3, x2, x1, x0])) [b1.ops.length - 8 + 3, 0]) = .int .w64 (nv - 1#64) := by
          simp only [evalCorePureOp, envGetList, List.map, argAt, hEnvN, List.getD_cons_zero, List.getD_cons_succ, Val.asInt, evalBinOp, ↓reduceDIte]
        have hConst : ∀ (v : BitVec 64) e, evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) (.const .w64 v) (envGetList e []) = .int .w64 v := fun _ _ => rfl
        have hEq0 : ∀ e0 e1, evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) (.cmp .eq .w64)
            (envGetList (e0 :: .int .w64 0#64 :: .int .w64 (nv - 1#64) :: e1) [2, 1]) = .bool (nv - 1#64 == 0#64) :=
          fun _ _ => by simp [evalCorePureOp, envGetList, argAt, envGet, Val.asInt, evalCmpPred]
        have hNot : ∀ e0 e1 e2, evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) .boolNot
            (envGetList (e0 :: e1 :: .bool (nv - 1#64 == 0#64) :: e2) [2]) = .bool (!(nv - 1#64 == 0#64)) := fun _ _ _ => rfl
        simp only [hConst, hSub, hEq0, hNot]; split at hTerm1
        · rename_i a0 a1 a2 a3 a5 a6 r0 r1 hT; rw [hT]; simp only [wpTerm, envGet, List.getD_cons_zero, Val.asBool]
          by_cases hEq1 : n = 1
          · subst hEq1; simp only [nv, show (!(BitVec.ofNat 64 1 - 1#64 == 0#64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
            refine Entails.trans (by sep_perm :
                (ditOwn .discarded true ∗ ctTraceOwn (ct ++ [.pc 1#64])) ⊢
                emp ∗ ctTraceOwn (ct ++ [.pc 1#64]) ∗ ditOwn .discarded true)
              (step_emitLeakTraced_zero (ev := .branch 1 false) (effs := [.pc 1#64, .pc 0#64]) rfl rfl ?_)
            cases fuel' with
            | zero => simp only [wpBlockFuel]; exact affine_elim _
            | succ _ =>
              split at hB2Term
              · rename_i hT2; dsimp only [wpBlockFuel]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hB2Empty, hT2]
                refine step_emitLeakTraced_zero (ev := .blockEntry 2) (effs := [.pc 2#64]) rfl rfl ?_
                dsimp only [wpOps, wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map]
                have hFin : ct ++ [.pc 1#64] ++ [.pc 1#64, .pc 0#64] ++ [.pc 2#64] = ctFinal := by
                  simpa [ditLoopDelta_one, List.append_assoc] using hCtFin
                rw [hFin]
                exact Entails.trans (by sep_perm) (hPost _ _)
              · cases hB2Term
          · have hSubNat : nv - 1#64 = BitVec.ofNat 64 (n - 1) := BitVec.eq_of_toNat_eq (by
              simp only [nv, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]; omega)
            have hNe : (!(nv - 1#64 == 0#64)) = true := by
              rw [hSubNat]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; intro h
              have hNat := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)] at hNat; omega
            simp only [hNe, ↓reduceIte, envGetList, List.map, envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            refine Entails.trans (by sep_perm :
                (ditOwn .discarded true ∗ ctTraceOwn (ct ++ [.pc 1#64])) ⊢
                emp ∗ ctTraceOwn (ct ++ [.pc 1#64]) ∗ ditOwn .discarded true)
              (step_emitLeakTraced_zero (ev := .branch 1 true) (effs := [.pc 1#64, .pc 1#64]) rfl rfl ?_)
            refine Entails.trans (by sep_perm :
                (emp ∗ ctTraceOwn (ct ++ [.pc 1#64] ++ [.pc 1#64, .pc 1#64]) ∗ ditOwn .discarded true) ⊢
                ditOwn .discarded true ∗ ctTraceOwn (ct ++ [.pc 1#64] ++ [.pc 1#64, .pc 1#64])) ?_
            rw [hSubNat]
            have hNextFin : (ct ++ [.pc 1#64] ++ [.pc 1#64, .pc 1#64]) ++ ditLoopDelta (n - 1) = ctFinal := by
              have hStep := ditLoopDelta_succ (by omega : 2 ≤ n)
              rw [hStep] at hCtFin
              simpa [List.append_assoc] using hCtFin
            exact ih (n - 1) (ct ++ [.pc 1#64] ++ [.pc 1#64, .pc 1#64]) (by omega) (by omega) hNextFin _ _ _ _ _ _
        · cases hTerm1
      · cases hDropMatch

public abbrev SqrPub := Nat
public abbrev SqrSec := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

@[expose] public def mkZeroMemCtWitness {Pub Sec : Type} (delta : Pub → List Arm64.Effect)
    (hclean : ∀ pub, ∃ t, AsmCore.ctTrace? (delta pub) = some t)
    (hzero : ∀ pub, AsmCore.memAccessBytes (delta pub) = 0) : Arm64CtWitness Pub Sec :=
  { summary := CtCallSummary.ofCleanTrace delta hclean (fun _ _ => { params := [], pre := fun _ _ _ => True, post := fun _ _ _ _ _ _ => True })
    memCost := fun _ => 0, memCost_bound := fun pub => by simp [CtCallSummary.ofCleanTrace, hzero pub] }

/-- Compositional `Arm64CtWitness` for `fieldSqrDitLoop` built via `Arm64CtWitness.loop` (`0`B mem). -/
@[expose] public def fieldSqrDitLoop_witness : Arm64CtWitness SqrPub SqrSec :=
  let mk (effs : List Arm64.Effect) (hc : AsmCore.ctTrace? effs = some effs) (hz : AsmCore.memAccessBytes effs = 0) :
      Arm64CtWitness SqrPub SqrSec := mkZeroMemCtWitness (fun _ => effs) (fun _ => ⟨_, hc⟩) (fun _ => hz)
  (mk [.pc 0#64] rfl rfl).seq ((Arm64CtWitness.loop (fun n => n - 1) (fun _ => mk [.pc 1#64, .pc 1#64, .pc 1#64] rfl rfl)).seq
    (mk [.pc 1#64, .pc 1#64, .pc 0#64, .pc 2#64] rfl rfl))

@[expose] public def fieldSqrDitLoop_ctDelta (n : SqrPub) : List Arm64.Effect := fieldSqrDitLoop_witness.summary.ctDelta n

private theorem fieldSqrDitLoop_ctDelta_eq (n : Nat) :
    fieldSqrDitLoop_ctDelta n = [.pc 0#64] ++ ditLoopDelta n := rfl

/-- Traced `wpFn` loop theorem for `fieldSqrDitLoop_l1`: `0` memory accesses, 14 `.ditSafe`
`UMULH` islands per iteration, secret-independent control flow parameterized strictly by `n ≥ 1`,
and real `ctTraceOwn ct0 ↦ ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n)` threading. -/
public theorem fieldSqrDitLoop_l1_wp_traced (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ExitPred) (n : Nat) (ct0 : List Arm64.Effect)
    (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 64)
    (x0 x1 x2 x3 : BitVec 64) :
    (ctTraceOwn ct0 ∗ ditOwn .discarded true) ⊢ wpFn arm64V4Arch .traced envCtx cfg fieldSqrDitLoop_l1 ab
        (fun rets => ⌜rets.length = 2⌝ ∗ ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n) ∗ ditOwn .discarded true)
        (fun rets => ⌜rets.length = 2⌝ ∗ ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n) ∗ ditOwn .discarded true)
        onExit [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 (BitVec.ofNat 64 n)] := by
  refine sepForall_intro fun fuel => ?_; have hLoop := fieldSqrDitLoop_l1_isDitLoop
  cases fuel with
  | zero => simp only [wpBlockFuel]; exact affine_elim _
  | succ fuel' =>
    generalize hFn : fieldSqrDitLoop_l1 = fn at hLoop ⊢; rcases fn with ⟨cc, entry, allocas, blocks⟩
    cases entry with
    | succ _ => simp [isDitLoopL1Fn] at hLoop
    | zero =>
      rcases blocks with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (simp [isDitLoopL1Fn] at hLoop; done)
      have hLoop' := hLoop; simp only [isDitLoopL1Fn, Bool.and_eq_true, beq_iff_eq] at hLoop
      rcases hLoop with ⟨⟨⟨⟨⟨⟨⟨⟨hB0Safe, hB0Len⟩, hB0Term⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      dsimp only [wpBlockFuel]; simp only [List.getElem?_cons_zero]
      refine Entails.trans (by sep_perm : (ctTraceOwn ct0 ∗ ditOwn .discarded true) ⊢
          emp ∗ ctTraceOwn ct0 ∗ ditOwn .discarded true)
        (step_emitLeakTraced_zero (ev := .blockEntry 0) (effs := [.pc 0#64]) rfl rfl ?_)
      refine Entails.trans (by sep_perm :
          (emp ∗ ctTraceOwn (ct0 ++ [.pc 0#64]) ∗ ditOwn .discarded true) ⊢
          ditOwn .discarded true ∗ ctTraceOwn (ct0 ++ [.pc 0#64])) ?_
      refine wpOps_ditSafe1 _ hB0Safe _ _ _ fun vals hValsLen => ?_
      split at hB0Term
      · rename_i hT0; rw [hT0]; dsimp only [wpTerm, envGetList, List.map]
        rcases vals with _ | ⟨v1, _ | ⟨v0, _ | _⟩⟩ <;> simp [hB0Len] at hValsLen
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, envGet,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine wpBlockFuel_ditLoop (post := fun rets => ⌜rets.length = 2⌝ ∗
            ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n) ∗ ditOwn .discarded true)
          hLoop' (ct0 ++ fieldSqrDitLoop_ctDelta n)
          (fun _ _ => pure_sepConj_intro_left rfl (Entails.of_eq (sepConj_comm _ _)))
          fuel' n (ct0 ++ [.pc 0#64]) hn1 hnLt ?_ _ _ _ _ _ _
        rw [fieldSqrDitLoop_ctDelta_eq, List.append_assoc]
      · cases hB0Term

public theorem fieldSqrDitLoop_witness_memCost (n : SqrPub) : fieldSqrDitLoop_witness.memCost n = 0 := by
  have hSum : ∀ xs : List Nat, (xs.map (fun _ => (0 : Nat))).sum = 0 := fun xs => by induction xs <;> simp [*]
  simp [fieldSqrDitLoop_witness, Arm64CtWitness.seq, Arm64CtWitness.loop, mkZeroMemCtWitness, hSum]

private theorem seqList_empty_params {Pub Sec DivW : Type} (p : Pub) (s : Sec) (Ss : List (CtCallSummary Pub Sec DivW))
    (h : ∀ S ∈ Ss, (S.summary p s).params = [] ∧ (S.summary p s).consumed = []) :
    ((CtCallSummary.seqList Ss).summary p s).params = [] ∧ ((CtCallSummary.seqList Ss).summary p s).consumed = [] := by
  induction Ss with
  | nil => simp [CtCallSummary.seqList, CtCallSummary.empty]
  | cons S rest ih =>
    have ⟨hp, hc⟩ := h S (List.mem_cons_self ..); have ⟨hp', hc'⟩ := ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS')
    simp [CtCallSummary.seqList, CtCallSummary.seq, hp, hc, hp', hc']

private theorem fieldSqrDitLoop_summary_params (n : SqrPub) (sec : SqrSec) :
    (fieldSqrDitLoop_witness.summary.summary n sec).params = [] ∧ (fieldSqrDitLoop_witness.summary.summary n sec).consumed = [] := by
  simp only [fieldSqrDitLoop_witness, Arm64CtWitness.seq, Arm64CtWitness.loop, CtCallSummary.loop, CtCallSummary.seq,
    mkZeroMemCtWitness, CtCallSummary.ofCleanTrace, List.nil_append, List.append_nil, List.map_nil, List.length_nil, Nat.add_zero, List.map_id']
  refine seqList_empty_params n sec _ fun S hS => ?_; rcases List.mem_map.mp hS with ⟨_, _, rfl⟩; simp

@[expose] public def fieldSqrDitLoop_baseCallSpec (n : SqrPub) (sec : SqrSec) : CallSpec where
  sig := CallSig.c 5 2 0 .sysv
  pre := fun args => ⌜args = [.gpr sec.1, .gpr sec.2.1, .gpr sec.2.2.1, .gpr sec.2.2.2, .gpr (BitVec.ofNat 64 n)] ∧
      1 ≤ n ∧ n < 2 ^ 64⌝
  post := fun _ rets => ⌜rets.length = 2⌝

@[expose] public def fieldSqrDitLoop_ctCallSpec
    (n : SqrPub) (sec : SqrSec) (ct0 machDelta : List Arm64.Effect) : CallSpec :=
  CallSpec.withCt (fieldSqrDitLoop_baseCallSpec n sec) ct0 machDelta

/-- End-to-end `CtFnSpecAt` for `fieldSqrDitLoop` lifted via `ctFnSpecAt_of_wpFn_traced`. -/
public theorem fieldSqrDitLoop_ctFnSpecAt {onExit : ExitPred} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {entry : BitVec 64}
    {lowerCt : List Arm64.Effect → List Arm64.Effect}
    (hLowerL1 : Arm64FnLowerSoundEff ctx envCtx cfg entry (CallSig.c 5 2 0 .sysv) lowerCt fieldSqrDitLoop_l1) :
    ctx ⊢ CtFnSpecAt onExit entry fieldSqrDitLoop_ctCallSpec := by
  have _ := fieldSqrDitLoop_raised_lowerSound hLowerL1
  refine ctFnSpecAt_of_wpFn_traced (base := fieldSqrDitLoop_baseCallSpec) (fun _ _ => rfl) hLowerL1
    fun n => ⟨fieldSqrDitLoop_ctDelta n, fun sec ct0 args ab _ => ?_⟩
  simp only [fieldSqrDitLoop_baseCallSpec]
  refine Entails.trans (sepConj_elim_right _ _) (pure_sepConj_elim_left fun ⟨hargs, hn1, hnLt⟩ => ?_); subst hargs
  have hPost : ∀ rets : List Val,
      (⌜rets.length = 2⌝ ∗ ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n) ∗ ditOwn .discarded true) ⊢
      (⌜(rets.map ctV4ValToAbiVal).length = 2⌝ ∗
        ctTraceOwn (ct0 ++ fieldSqrDitLoop_ctDelta n) ∗ ditOwn .discarded true) :=
    fun _ => pure_sepConj_elim_left fun hlen =>
      pure_sepConj_intro_left (by simp [hlen]) Entails.rfl
  exact Entails.trans (fieldSqrDitLoop_l1_wp_traced envCtx cfg ab onExit n ct0 hn1 hnLt sec.1 sec.2.1 sec.2.2.1 sec.2.2.2)
    (wpFn_mono arm64V4Arch .traced envCtx cfg fieldSqrDitLoop_l1 ab hPost hPost (fun _ _ h => h) _)

/-! ## Section 3: Two-Call CT Composition & Whole-Binary Exact `memAccessBytes` -/

public abbrev CombinedPub := FieldPub × SqrPub
public abbrev CombinedSec := FieldSec × SqrSec
@[expose] public def combinedCtWitness : Arm64CtWitness CombinedPub CombinedSec :=
  (fieldFromBytesCt_witness.reparam Prod.fst Prod.fst).seq (fieldSqrDitLoop_witness.reparam Prod.snd Prod.snd)
@[expose] public def combinedCtSummary : CtCallSummary CombinedPub CombinedSec AsmCore.RegWidth :=
  (fieldFromBytesCt_ctSummary.reparam Prod.fst Prod.fst).seq (fieldSqrDitLoop_witness.summary.reparam Prod.snd Prod.snd)
public theorem combinedCtWitness_memCost (pub : CombinedPub) : combinedCtWitness.memCost pub = 64 := by
  simp [combinedCtWitness, Arm64CtWitness.seq, Arm64CtWitness.reparam, fieldFromBytesCt_witness_memCost, fieldSqrDitLoop_witness_memCost]

/-- Two-call trace noninterference discharged directly by `v4_ct_call [S₁, S₂]`. -/
public theorem combined_two_call_noninterference (pub₁ : FieldPub) (sec₁a sec₁b : FieldSec) (pub₂ : SqrPub) (sec₂a sec₂b : SqrSec)
    (tr₁a tr₁b tr₂a tr₂b : List Arm64.Effect)
    (h₁a : (fieldFromBytesCt_ctSummary.summary pub₁ sec₁a).ctDelta = some tr₁a) (h₂a : (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂a).ctDelta = some tr₂a)
    (h₁b : (fieldFromBytesCt_ctSummary.summary pub₁ sec₁b).ctDelta = some tr₁b) (h₂b : (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂b).ctDelta = some tr₂b) :
    AsmCore.ctTraceEquiv (tr₁a ++ tr₂a) (tr₁b ++ tr₂b) := by
  v4_ct_call [fieldFromBytesCt_ctSummary, fieldSqrDitLoop_witness.summary]

/-- Full 2-call `CtCallStep`, `PublicLayout`, and additive `memCredits (64 + 0)` via `arm64Ct_compose_two_calls`. -/
public theorem pilot_compose_two_calls (pub₁ : FieldPub) (sec₁a sec₁b : FieldSec) (pub₂ : SqrPub) (sec₂a sec₂b : SqrSec)
    (hnw0 : pub₁.1.toNat + 32 ≤ 2 ^ 64) (pref₁ pref₂ δ₁a δ₁b δ₂a δ₂b : List Arm64.Effect) (hpref : AsmCore.ctTraceEquiv pref₁ pref₂)
    (hδ₁a : (fieldFromBytesCt_ctSummary.summary pub₁ sec₁a).ctDelta = some δ₁a) (hδ₁b : (fieldFromBytesCt_ctSummary.summary pub₁ sec₁b).ctDelta = some δ₁b)
    (hδ₂a : (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂a).ctDelta = some δ₂a) (hδ₂b : (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂b).ctDelta = some δ₂b) :
    let st₁' := (fieldMemState pub₁ sec₁a).applyCall [true, false] fieldSlices [fieldMaskBytes sec₁a.2, []] [] []
    let st₂' := (fieldMemState pub₁ sec₁b).applyCall [true, false] fieldSlices [fieldMaskBytes sec₁b.2, []] [] []
    CtCallStep (st₁'.applyCall (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂a).params [] [] (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂a).consumed [])
        (st₂'.applyCall (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂b).params [] [] (fieldSqrDitLoop_witness.summary.summary pub₂ sec₂b).consumed [])
        (pref₁ ++ δ₁a) (pref₂ ++ δ₁b) δ₂a δ₂b ∧
      AsmCore.ctTraceEquiv (pref₁ ++ (δ₁a ++ δ₂a)) (pref₂ ++ (δ₁b ++ δ₂b)) ∧ memCredits (64 + 0) = (memCredits 64 ∗ memCredits 0) := by
  have ⟨hp2a, hc2a⟩ := fieldSqrDitLoop_summary_params pub₂ sec₂a; have ⟨hp2b, hc2b⟩ := fieldSqrDitLoop_summary_params pub₂ sec₂b
  exact arm64Ct_compose_two_calls fieldFromBytesCt_ctSummary fieldSqrDitLoop_witness.summary pub₁ sec₁a sec₁b pub₂ sec₂a sec₂b
    (fieldMemState_publicLayout pub₁ sec₁a sec₁b) rfl fieldSlices (fieldFromBytesCt_instOk pub₁ sec₁a hnw0) (fieldFromBytesCt_instOk pub₁ sec₁b hnw0)
    [fieldMaskBytes sec₁a.2, []] [fieldMaskBytes sec₁b.2, []] [] [] rfl []
    (InstOk.of_all_immut (by simp [hp2a]) hc2a (by simp [hp2a])) (InstOk.of_all_immut (by simp [hp2b]) hc2b (by simp [hp2b]))
    [] [] [] [] rfl hpref hδ₁a hδ₁b hδ₂a hδ₂b 64 0

/-- Untouched read-only origin framing across `applyCall` via `v4_origin_rw` and `v4_frame`. -/
public theorem fieldFromBytesCt_src_framed (pub : FieldPub) (sec : FieldSec) :
    ((fieldMemState pub sec).applyCall [true, false] fieldSlices [fieldMaskBytes sec.2, []] [] []).readOrigin 1 = sec.2 := by
  v4_origin_rw; v4_frame

section WholeBinary
variable {elfBytes : List (BitVec 8)} {valid : ProcessInputs → Prop}
  {img : ElfImage} {entry₁ entry₂ : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {lowerCt₁ lowerCt₂ : List Arm64.Effect → List Arm64.Effect}
  (hparse : ElfImage.parse elfBytes = .ok img) (htop : ∀ inputs, valid inputs → inputs.init.stackTop.toNat ≤ Arm64.USER_VA_LIMIT)
  (hrlim : ∀ inputs, valid inputs → inputs.init.rlimits = {})
  (hload_ex : ∀ inputs, valid inputs → ∃ s0, img.loadState inputs = .ok s0)
  (hLower₁ : Arm64FnLowerSoundEff ctx envCtx cfg entry₁ (CallSig.c 2 0 0 .sysv) lowerCt₁ fieldFromBytesCt_l1)
  (hLower₂ : Arm64FnLowerSoundEff ctx envCtx cfg entry₂ (CallSig.c 5 2 0 .sysv) lowerCt₂ fieldSqrDitLoop_l1)

include hLower₁ hLower₂
private theorem pilot_both_ctFnSpecAt (onExit : ExitPred) :
    ctx ⊢ (CtFnSpecAt onExit entry₁ fieldFromBytesCt_ctCallSpec ∗ CtFnSpecAt onExit entry₂ fieldSqrDitLoop_ctCallSpec) :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono (fieldFromBytesCt_ctFnSpecAt hLower₁) (fieldSqrDitLoop_ctFnSpecAt hLower₂))

include hparse htop hrlim hload_ex
/-- Whole-binary `ElfRunsTo` (`memAccessBytes = 64` exact) via `elfRunsTo_memExact_of_v4_traced`,
discharging both pilot `CtFnSpecAt` contracts under a 64-byte credit budget. -/
public theorem pilot_memExact_64 {post : ProcessInputs → ProcessOutcome → Prop}
    (hWorldCtx : ∀ (s0 : Arm64.State), fullStateWorld s0 ⊢ (fullStateWorld s0 ∗ ctx))
    (hExec : ∀ (inputs : ProcessInputs) (s0 : Arm64.State),
      valid inputs → img.loadState inputs = .ok s0 →
      let onExit : ExitPred := fun out tr => post inputs out ∧ AsmCore.memAccessBytes tr = 64
      (fullStateWorld s0 ∗ ctModeCtx ∗ ctTraceOwn [] ∗ ditOwn .full false ∗ memBoundCap 64 ∗ memCredits 64 ∗
        CtFnSpecAt onExit entry₁ fieldFromBytesCt_ctCallSpec ∗ CtFnSpecAt onExit entry₂ fieldSqrDitLoop_ctCallSpec) ⊢ ExecAtEff onExit img.entry) :
    Arm64.Process.ElfRunsTo elfBytes valid post (fun _ _ => False) Arm64.Program.pureMem (fun _ _ tr => AsmCore.memAccessBytes tr = 64) := by
  refine elfRunsTo_memExact_of_v4_traced (B := fun _ => 64) hparse htop hrlim hload_ex fun inputs s0 hval hload => ?_
  let onExit : ExitPred := fun out tr => post inputs out ∧ AsmCore.memAccessBytes tr = 64
  exact Entails.trans (sepConj_mono (Entails.trans (hWorldCtx s0) (sepConj_mono Entails.rfl (pilot_both_ctFnSpecAt hLower₁ hLower₂ onExit))) Entails.rfl)
    (Entails.trans (by sep_perm) (hExec inputs s0 hval hload))

end WholeBinary

end ProofLib.Arm64.Testing.V4.Pilots.CtPilot
