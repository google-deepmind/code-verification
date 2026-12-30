/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs
import ProofLib.X86.Lowering.CertAvxBase
import ProofLib.X86.Lowering.CertAvxMem
import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.Lowering.CertSimd
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Logic.Core

/-!
# Normal-Instruction AVX / AVX2 / SSSE3 Certificate Lowering Soundness (`ProofLib.X86.Lowering.CertAvx`)

- **Layer / Role**: Untrusted x86-64 lowering soundness module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Proves `stepAvxInsn?_sound`, lifting legacy `SsePackedIntExt`, `vzeroupper`, and
  128/256-bit VEX/AVX2 vector moves, bitwise ops, packed integer ops, immediate shifts, immediate
  blends (`vpblendw`/`vpblendd`), integer broadcasts (`vpbroadcast{b,w,d}`), cross-lane permutes
  (`vpermd`/`vpermq`), and `vptest` over `X86.codeAt pc bs ∗ cpuRes cpu`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 XmmReg OpSize X86Regs VexWidth VexMoveKind SseBitOp SsePackedIntOp
  SsePackedIntExtOp SseShiftOp VexBlendImmOp VexBroadcastOp VexPermOp)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Shared Register-Register Binary VEX Helper -/

/-- Shared soundness for register-register binary VEX ops (`vexBitwise`, `vexPackedInt`, `vexPackedIntExt`). -/
private theorem stepVexBinaryReg_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {w : VexWidth} {rid : RawId} {dst src1 src2 : XmmReg}
    {m : SymLocs} {v1Lo v2Lo : VarId} {f128 : BitVec 128 → BitVec 128 → BitVec 128}
    {ops : List Op} {n : Nat} {m' : SymLocs}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h1Lo : m.lookup (.xmm src1) = some v1Lo) (h2Lo : m.lookup (.xmm src2) = some v2Lo)
    (hStep : (match w with
      | .w128 => some ([.isaRaw rid [v1Lo, v2Lo], .pure (.const128 0#128) []], 2,
          ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 => match m.lookup (.ymmHi src1), m.lookup (.ymmHi src2) with
          | some v1Hi, some v2Hi =>
              some ([.isaRaw rid [v1Lo, v2Lo], .isaRaw rid [v1Hi + 1, v2Hi + 1]], 2,
                ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | _, _ => none) = some (ops, n, m'))
    (hRaw : ∀ a b, x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b] [.v128 (f128 a b)])
    (hExec128 : w = .w128 → ∀ s : X86.State, cpuGuard cpu s →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeVexXmm dst (f128 (s.readXmm src1) (s.readXmm src2))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)))
    (hExec256 : w = .w256 → ∀ s : X86.State, cpuGuard cpu s →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeYmm dst
          (f128 ((X86Regs.ofState s).readYmmHi src1) ((X86Regs.ofState s).readYmmHi src2) ++
           f128 ((X86Regs.ofState s).readXmm src1) ((X86Regs.ofState s).readXmm src2))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  cases w with
  | w128 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      refine reachesWith_lift_pure_det hext hpos hle15 hdec hdet hnoHi32
        (hnoLdmxcsr := hnoLdmxcsr) fun rb env k _ hag => ?_
      let res := f128 (rb.readXmm src1) (rb.readXmm src2)
      have hG1 := hag (.xmm src1) v1Lo h1Lo
      have hG2 := hag (.xmm src2) v2Lo h2Lo
      refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: env, ?_, ?_, ?_⟩
      · obtain ⟨hT, hR⟩ := hRaw (rb.readXmm src1) (rb.readXmm src2)
        refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo, v2Lo] (.v128 res)
            [.pure (.const128 0#128) []] env k hT
            (by dsimp only [envGetList, List.map]; rw [hG1, hG2]; exact hR)) ?_
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
        exact X86.Entails.rfl
      · rw [writeVexXmm_eq_writeYmm_zero]
        exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res]) hag rfl rfl rfl
      · intro s hrun hrip hrb hGc
        have hEv := hExec128 rfl s hGc
        have hR1 : s.readXmm src1 = rb.readXmm src1 := by rw [← hrb]; rfl
        have hR2 : s.readXmm src2 = rb.readXmm src2 := by rw [← hrb]; rfl
        rw [hR1, hR2] at hEv
        simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
          hrun, hrip, true_and, and_true]
        exact regs_ofState_writeVexXmm hrb dst res
  | w256 =>
      cases h1Hi : m.lookup (.ymmHi src1) with
      | none => simp [h1Hi] at hStep
      | some v1Hi =>
          cases h2Hi : m.lookup (.ymmHi src2) with
          | none => simp [h1Hi, h2Hi] at hStep
          | some v2Hi =>
              simp only [h1Hi, h2Hi, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_pure_det hext hpos hle15 hdec hdet hnoHi32
                (hnoLdmxcsr := hnoLdmxcsr) fun rb env k _ hag => ?_
              let rLo := f128 (rb.readXmm src1) (rb.readXmm src2)
              let rHi := f128 (rb.readYmmHi src1) (rb.readYmmHi src2)
              have hG1Lo := hag (.xmm src1) v1Lo h1Lo
              have hG2Lo := hag (.xmm src2) v2Lo h2Lo
              have hG1Hi := hag (.ymmHi src1) v1Hi h1Hi
              have hG2Hi := hag (.ymmHi src2) v2Hi h2Hi
              refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: env, ?_, ?_, ?_⟩
              · obtain ⟨hT1, hR1⟩ := hRaw (rb.readXmm src1) (rb.readXmm src2)
                obtain ⟨hT2, hR2⟩ := hRaw (rb.readYmmHi src1) (rb.readYmmHi src2)
                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo, v2Lo] (.v128 rLo)
                    [.isaRaw rid [v1Hi + 1, v2Hi + 1]] env k hT1
                    (by dsimp only [envGetList, List.map]; rw [hG1Lo, hG2Lo]; exact hR1)) ?_
                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Hi + 1, v2Hi + 1] (.v128 rHi)
                    [] (.v128 rLo :: env) k hT2
                    (by dsimp only [envGetList, List.map]; rw [cert_envGet_cons_succ, cert_envGet_cons_succ, hG1Hi, hG2Hi]; exact hR2)) ?_
                rw [cert_wpOps_nil]; exact X86.Entails.rfl
              · exact cert_envAgrees_vexWrite (xs := [.v128 rHi, .v128 rLo]) hag rfl rfl rfl
              · intro s hrun hrip hrb hGc
                have hEv := hExec256 rfl s hGc
                rw [hrb] at hEv
                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                  hrun, hrip, true_and, and_true]
                exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)

/-- Helper for register-operand `vpblendw` / `vpblendd` (128/256-bit). -/
private theorem stepVexBlendImmReg_aux (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {op : VexBlendImmOp} {imm : BitVec 8}
    {rid : RawId} {immLo immHi : BitVec 64} {fLo fHi : BitVec 128 → BitVec 128 → BitVec 128}
    {dst src1 s2 : XmmReg} {m m' : SymLocs} {ops : List Op} {n : Nat}
    {v1Lo v2Lo : VarId} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexBlendImm w op dst src1 (.xmm s2) imm, bs.length))
    (h1Lo : m.lookup (.xmm src1) = some v1Lo)
    (h2Lo : m.lookup (.xmm s2) = some v2Lo)
    (hRaw : ∀ a b,
      x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b, .int .w64 immLo] [.v128 (fLo a b)] ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b, .int .w64 immHi] [.v128 (fHi a b)])
    (hStep : (match (generalizing := false) w with
      | .w128 =>
          some ([.pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + 1, v2Lo + 1, 0],
            .pure (.const128 0#128) []],
            3, ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 =>
          match m.lookup (.ymmHi src1), m.lookup (.ymmHi s2) with
          | some v1Hi, some v2Hi =>
              some ([.pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + 1, v2Lo + 1, 0],
                .pure (.const .w64 immHi) [], .isaRaw rid [v1Hi + 3, v2Hi + 3, 0]],
                4, ((m.shift 4).set (.xmm dst) 2).set (.ymmHi dst) 0)
          | _, _ => none) = some (ops, n, m'))
    (hExec128 : w = .w128 → ∀ s, cpuGuard cpu s →
      X86.execInstPure (.vexBlendImm w op dst src1 (.xmm s2) imm) bs.length s =
        .pure ((s.writeVexXmm dst (fLo (s.readXmm src1) (s.readXmm s2))).setRip (s.rip + BitVec.ofNat 64 bs.length)))
    (hExec256 : w = .w256 → ∀ s, cpuGuard cpu s →
      X86.execInstPure (.vexBlendImm w op dst src1 (.xmm s2) imm) bs.length s =
        .pure ((s.writeYmm dst (fHi ((X86Regs.ofState s).readYmmHi src1) ((X86Regs.ofState s).readYmmHi s2) ++
          fLo ((X86Regs.ofState s).readXmm src1) ((X86Regs.ofState s).readXmm s2))).setRip
          (s.rip + BitVec.ofNat 64 bs.length))) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  cases w with
  | w128 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
      let res := fLo (rb.readXmm src1) (rb.readXmm s2)
      have hG1 := hag (.xmm src1) v1Lo h1Lo
      have hG2 := hag (.xmm s2) v2Lo h2Lo
      refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .int .w64 immLo :: env, ?_, ?_, ?_⟩
      · obtain ⟨hT, hRLo, _⟩ := hRaw (rb.readXmm src1) (rb.readXmm s2)
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
        refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + 1, v2Lo + 1, 0]
            (.v128 res) [.pure (.const128 0#128) []] (.int .w64 immLo :: env) k hT
            (by dsimp only [envGetList, List.map]; rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_zero, hG1, hG2]; exact hRLo)) ?_
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
        exact X86.Entails.rfl
      · rw [writeVexXmm_eq_writeYmm_zero]
        exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res, .int .w64 immLo]) hag rfl rfl rfl
      · intro s hrun hrip hrb hGc
        have hEv := hExec128 rfl s hGc
        have hR1 : s.readXmm src1 = rb.readXmm src1 := by rw [← hrb]; rfl
        have hR2 : s.readXmm s2 = rb.readXmm s2 := by rw [← hrb]; rfl
        rw [hR1, hR2] at hEv
        simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
          hrun, hrip, true_and, and_true]
        exact regs_ofState_writeVexXmm hrb dst res
  | w256 =>
      cases h1Hi : m.lookup (.ymmHi src1) with
      | none => simp [h1Hi] at hStep
      | some v1Hi =>
          cases h2Hi : m.lookup (.ymmHi s2) with
          | none => simp [h1Hi, h2Hi] at hStep
          | some v2Hi =>
              simp only [h1Hi, h2Hi, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
              let rLo := fLo (rb.readXmm src1) (rb.readXmm s2)
              let rHi := fHi (rb.readYmmHi src1) (rb.readYmmHi s2)
              have hG1Lo := hag (.xmm src1) v1Lo h1Lo
              have hG2Lo := hag (.xmm s2) v2Lo h2Lo
              have hG1Hi := hag (.ymmHi src1) v1Hi h1Hi
              have hG2Hi := hag (.ymmHi s2) v2Hi h2Hi
              refine ⟨rb.writeYmm dst (rHi ++ rLo),
                .v128 rHi :: .int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: env, ?_, ?_, ?_⟩
              · obtain ⟨hT, hRLo, _⟩ := hRaw (rb.readXmm src1) (rb.readXmm s2)
                obtain ⟨_, _, hRHi⟩ := hRaw (rb.readYmmHi src1) (rb.readYmmHi s2)
                simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + 1, v2Lo + 1, 0]
                    (.v128 rLo) _ (.int .w64 immLo :: env) k hT
                    (by dsimp only [envGetList, List.map]; rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_zero, hG1Lo, hG2Lo]; exact hRLo)) ?_
                simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Hi + 3, v2Hi + 3, 0]
                    (.v128 rHi) [] (.int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: env) k hT
                    (by dsimp only [envGetList, List.map]
                        rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_succ,
                            cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_succ,
                            cert_envGet_cons_zero, hG1Hi, hG2Hi]; exact hRHi)) ?_
                rw [cert_wpOps_nil]; exact X86.Entails.rfl
              · exact cert_envAgrees_vexWrite
                  (xs := [.v128 rHi, .int .w64 immHi, .v128 rLo, .int .w64 immLo]) hag rfl rfl rfl
              · intro s hrun hrip hrb hGc
                have hEv := hExec256 rfl s hGc
                rw [hrb] at hEv
                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                  hrun, hrip, true_and, and_true]
                exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)

/-! ## 2. Main Soundness Theorem for `stepAvxInsn?` (Normal Instructions) -/

/-- Soundness of `stepAvxInsn?` for legacy `SsePackedIntExt`, `vzeroupper`, and all 21 VEX/AVX2 ops. -/
public theorem stepAvxInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m m' : SymLocs} {rspAllocaOff? : Option Int} {ops : List Op} {n : Nat}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hcpu : reqCpu.holds cpu)
    (hStep : stepAvxInsn? reqCpu m rspAllocaOff? inst = some (ops, n, m')) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  cases inst with
  | ssePackedIntExt op dst src =>
      cases src with
      | xmm sReg =>
          dsimp only [stepAvxInsn?] at hStep
          cases hAl : ssePackedExtAllowed reqCpu op with
          | false => simp [hAl] at hStep
          | true =>
              simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedExtRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases hD : m.lookup (.xmm dst) with
                  | none => simp [hRid, hD] at hStep
                  | some vD =>
                      cases hS : m.lookup (.xmm sReg) with
                      | none => simp [hRid, hD, hS] at hStep
                      | some vS =>
                          simp only [hRid, hD, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          let res := X86.computePackedIntExt op (rb.readXmm dst) (rb.readXmm sReg)
                          have hGD := hag (.xmm dst) vD hD
                          have hGS := hag (.xmm sReg) vS hS
                          refine ⟨rb.writeXmm dst res, .v128 res :: env, ?_, ?_, ?_⟩
                          · obtain ⟨hT, hR⟩ := x86Raw_ssePackedExt ctx.v4Cfg op rid hRid (rb.readXmm dst) (rb.readXmm sReg)
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [vD, vS] (.v128 res)
                                [] env k hT (by dsimp only [envGetList, List.map]; rw [hGD, hGS]; exact hR)) ?_
                            rw [cert_wpOps_nil]; exact X86.Entails.rfl
                          · exact avx_envAgrees_xmm (xs := [.v128 res]) hag rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hEn := cpuGuard_ssePackedExt hRid hAl hcpu hGc
                            have hRD : s.readXmm dst = rb.readXmm dst := by rw [← hrb]; rfl
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.ssePackedIntExt op dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedIntExt, hEn,
                                X86.readXmmRm128, hRD, hRS, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeXmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeXmm hrb dst res
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hAl : ssePackedExtAllowed reqCpu op with
          | false => simp [hAl] at hStep
          | true =>
              simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedExtRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases hD : m.lookup (.xmm dst) with
                  | none => simp [hRid, hD] at hStep
                  | some vD =>
                      cases hAddr : memAddrOps m rspAllocaOff? addr with
                      | none => simp [hRid, hD, hAddr] at hStep
                      | some pA =>
                          rcases pA with ⟨aOps, nA⟩
                          simp only [hRid, hD, hAddr, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine stepSseAlign16BinMemOps_sound ctx hext hpos hle15 hdec hD
                            (fun a b => x86Raw_ssePackedExt ctx.v4Cfg op rid hRid a b)
                            (fun s eff v hGc hEvA hAl16 hCr hRd => by
                              have hEn := cpuGuard_ssePackedExt hRid hAl hcpu hGc
                              have hNe : (eff &&& 0xf#64 != 0#64) = false := by
                                simp only [bne, beq_iff_eq] at hAl16 ⊢; simp [hAl16]
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedIntExt,
                                hEn, X86.readXmmRm128, X86.readMem128, hEvA, hNe, hCr, hRd])
                            (addrSim_of_memAddrOps ctx hAddr)
  | vzeroupper =>
      dsimp only [stepAvxInsn?] at hStep
      cases hAvx : reqCpu.allowsAvx with
      | false => simp [hAvx] at hStep
      | true =>
          simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
          refine ⟨rb.zeroUpperAll, .v128 0#128 :: env, ?_, cert_envAgrees_vzeroupper hag, ?_⟩
          · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
            exact X86.Entails.rfl
          · intro s hrun hrip hrb hGc
            have hEn := cpuGuard_avx hAvx hcpu hGc
            have hEv : X86.execInstPure .vzeroupper bs.length s =
                X86.EvalResult.pure (s.zeroUpperZmm0_15.setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVzeroupper, hEn]
            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.zeroUpperZmm0_15,
              hrun, hrip, true_and, and_true]
            apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.zeroUpperAll, ← hrb]
  | vexMoveLoad w kind dst src =>
      cases src with
      | xmm sReg =>
          dsimp only [stepAvxInsn?] at hStep
          cases hAvx : reqCpu.allowsAvx with
          | false => simp [hAvx] at hStep
          | true =>
              cases kind with
              | vlddqu | vmovntdqa =>
                  simp [hAvx, show (VexMoveKind.vlddqu == .vlddqu) = true from rfl,
                    show (VexMoveKind.vmovntdqa == .vmovntdqa) = true from rfl] at hStep
              | vmovdqa | vmovdqu | vmovaps | vmovups | vmovapd | vmovupd | vmovntdq | vmovntps | vmovntpd =>
                  simp only [hAvx, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
                    show (VexMoveKind.vmovdqa == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovdqa == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovdqu == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovdqu == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovaps == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovaps == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovups == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovups == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovapd == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovapd == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovupd == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovupd == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovntdq == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovntdq == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovntps == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovntps == .vmovntdqa) = false from rfl,
                    show (VexMoveKind.vmovntpd == .vlddqu) = false from rfl,
                    show (VexMoveKind.vmovntpd == .vmovntdqa) = false from rfl] at hStep
                  cases w with
                  | w128 =>
                      cases hS : m.lookup (.xmm sReg) with
                      | none => simp [hS] at hStep
                      | some vS =>
                          simp only [hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          refine ⟨rb.writeVexXmm dst (rb.readXmm sReg), .v128 0#128 :: env, ?_, ?_, ?_⟩
                          · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                            exact X86.Entails.rfl
                          · rw [writeVexXmm_eq_writeYmm_zero]
                            exact cert_envAgrees_vexWrite (xs := [.v128 0#128]) hag rfl
                              (by simpa [cert_envGet_cons_succ, x86LocEnv] using hGS) rfl
                          · intro s hrun hrip hrb hGc
                            have hEn := cpuGuard_avx hAvx hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalVexMoveLoad,
                              X86.vexMoveEnabled, hEn, X86.readVecRm, X86.VexWidth.is256,
                              avx_except_map_ok, X86.readXmmRm128, X86.writeVexWidth, bv256_extract_lo_zext, hRS,
                              Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                              hrun, hrip, true_and, and_true,
                              show (VexMoveKind.vmovdqa == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovdqu == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovaps == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovups == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovapd == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovupd == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovntdq == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovntps == .vmovntdqa) = false from rfl,
                              show (VexMoveKind.vmovntpd == .vmovntdqa) = false from rfl,
                              Bool.false_and]
                            exact regs_ofState_writeVexXmm hrb dst (rb.readXmm sReg)
                  | w256 =>
                      cases hLo : m.lookup (.xmm sReg) with
                      | none => simp [hLo] at hStep
                      | some vLo =>
                          cases hHi : m.lookup (.ymmHi sReg) with
                          | none => simp [hLo, hHi] at hStep
                          | some vHi =>
                              simp only [hLo, hHi, Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl, rfl⟩
                              refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                              have hGLo := hag (.xmm sReg) vLo hLo
                              have hGHi := hag (.ymmHi sReg) vHi hHi
                              refine ⟨rb.writeYmm dst (rb.readYmmHi sReg ++ rb.readXmm sReg), env,
                                by rw [cert_wpOps_nil]; exact X86.Entails.rfl, ?_, ?_⟩
                              · have hS0 : m.shift 0 = m := by simp [SymLocs.shift]
                                rw [← hS0]
                                exact cert_envAgrees_vexWrite (xs := []) hag rfl hGLo hGHi
                              · intro s hrun hrip hrb hGc
                                have hEn := cpuGuard_avx hAvx hcpu hGc
                                have hYS : s.readYmm sReg = rb.readYmmHi sReg ++ rb.readXmm sReg := by
                                  rw [cpuState_readYmm_eq, hrb]
                                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalVexMoveLoad,
                                  X86.vexMoveEnabled, hEn, X86.readVecRm, X86.VexWidth.is256,
                                  X86.readXmmRm256, X86.writeVexWidth, hYS,
                                  Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                  X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                                  hrun, hrip, true_and, and_true,
                                  show (VexMoveKind.vmovdqa == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovdqu == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovaps == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovups == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovapd == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovupd == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovntdq == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovntps == .vmovntdqa) = false from rfl,
                                  show (VexMoveKind.vmovntpd == .vmovntdqa) = false from rfl,
                                  Bool.false_and]
                                exact regs_ofState_writeYmm hrb dst (rb.readYmmHi sReg ++ rb.readXmm sReg)
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if kind == .vmovntdqa && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hAddr : memAddrOps m rspAllocaOff? addr with
              | none => simp [hAddr] at hStep
              | some pA =>
                  rcases pA with ⟨aOps, nA⟩
                  simp only [hAddr, Option.some.injEq] at hStep
                  have hSim := stepVexMoveLoadMemOps_sound ctx hext hpos hle15 hdec hOk hcpu
                    (addrSim_of_memAddrOps ctx hAddr)
                  rw [hStep] at hSim; exact hSim
  | vexMoveStore w kind addr src =>
      dsimp only [stepAvxInsn?] at hStep
      cases hAvx : reqCpu.allowsAvx with
      | false => simp [hAvx] at hStep
      | true =>
          simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hAddr : memAddrOps m rspAllocaOff? addr with
          | none => simp [hAddr] at hStep
          | some pA =>
              rcases pA with ⟨aOps, nA⟩
              simp only [hAddr] at hStep
              exact stepVexMoveStoreMemOps?_sound ctx hext hpos hle15 hdec hAvx hcpu hStep
                (addrSim_of_memAddrOps ctx hAddr)
  | vexBitwise w op isInt dst src1 src2 =>
      cases src2 with
      | xmm s2 =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if isInt && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              by_cases hSelf : ((op == .pxor || op == .xorps || op == .xorpd) && src1 == s2) = true
              · simp only [hSelf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl, rfl⟩
                have ⟨hXor, hEqS⟩ : (op = .pxor ∨ op = .xorps ∨ op = .xorpd) ∧ src1 = s2 := by
                  simp only [Bool.and_eq_true] at hSelf
                  exact ⟨by have h1 := hSelf.1; revert h1; cases op <;> decide,
                         by have h2 := hSelf.2; revert h2; cases src1 <;> cases s2 <;> decide⟩
                subst hEqS
                refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                refine ⟨rb.writeYmm dst (0#128 ++ 0#128), .v128 0#128 :: env, ?_, ?_, ?_⟩
                · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                  exact X86.Entails.rfl
                · exact cert_envAgrees_vexWrite (xs := [.v128 0#128]) hag rfl rfl rfl
                · intro s hrun hrip hrb hGc
                  have hEn := cpuGuard_requireAvxForWidth hOk hcpu hGc
                  have hZeroEq : s.writeVexXmm dst 0#128 = s.writeYmm dst (0#128 ++ 0#128) := by
                    cases s; simp [X86.CpuState.writeVexXmm, X86.CpuState.writeYmm]
                  have hEv : X86.execInstPure (.vexBitwise w op isInt dst src1 (.xmm src1)) bs.length s =
                      X86.EvalResult.pure ((s.writeYmm dst (0#128 ++ 0#128)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                    rcases hXor with rfl | rfl | rfl <;> cases w <;>
                      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                        X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readXmmRm256,
                        X86.readVexReg, X86.writeVexWidth, hZeroEq])
                  simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                    hrun, hrip, true_and, and_true]
                  exact regs_ofState_writeYmm hrb dst (0#128 ++ 0#128)
              · simp only [hSelf, Bool.false_eq_true, ↓reduceIte] at hStep
                cases h1Lo : m.lookup (.xmm src1) with
                | none => simp [h1Lo] at hStep
                | some v1Lo =>
                    cases h2Lo : m.lookup (.xmm s2) with
                    | none => simp [h1Lo, h2Lo] at hStep
                    | some v2Lo =>
                        simp only [h1Lo, h2Lo] at hStep
                        refine stepVexBinaryReg_sound ctx hext hpos hle15 hdec h1Lo h2Lo hStep
                          (fun a b => x86Raw_sseBit ctx.v4Cfg op a b)
                          (fun hw s hGc => by
                            subst hw; have hEn := cpuGuard_requireAvxForWidth hOk hcpu hGc
                            cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                              X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readVexReg,
                              bv256_zext_eq_concat, bv256_xor_concat, bv256_or_concat, bv256_and_concat,
                              bv256_andn_concat, X86.writeVexWidth, bv256_extract_lo_concat, evalSseBitV4]))
                          (fun hw s hGc => by
                            subst hw; have hEn := cpuGuard_requireAvxForWidth hOk hcpu hGc
                            cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                              X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                              cpuState_readYmm_eq, bv256_xor_concat, bv256_or_concat, bv256_and_concat,
                              bv256_andn_concat, X86.writeVexWidth, evalSseBitV4]))
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if isInt && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hAddr : memAddrOps m rspAllocaOff? addr with
              | none => simp [hAddr] at hStep
              | some pA =>
                  rcases pA with ⟨aOps, nA⟩
                  simp only [hAddr] at hStep
                  refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
                    (fun a b => x86Raw_sseBit ctx.v4Cfg op a b)
                    (fun hw s eff v hGc hEvA hCr hRd => by
                      subst hw; have hEn := cpuGuard_requireAvxForWidth hOk hcpu hGc
                      cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                        X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                        hEvA, hCr, hRd, X86.readVexReg, bv256_zext_eq_concat, bv256_xor_concat,
                        bv256_or_concat, bv256_and_concat, bv256_andn_concat,
                        X86.writeVexWidth, bv256_extract_lo_concat, evalSseBitV4]))
                    (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                      subst hw; have hEn := cpuGuard_requireAvxForWidth hOk hcpu hGc
                      cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                        X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                        hEvA, hCr, hLo, hHi, X86.readVexReg, cpuState_readYmm_eq, bv256_xor_concat,
                        bv256_or_concat, bv256_and_concat, bv256_andn_concat, X86.writeVexWidth, evalSseBitV4]))
                    (addrSim_of_memAddrOps ctx hAddr)
  | vexPackedInt w op dst src1 src2 =>
      cases src2 with
      | xmm s2 =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases h1Lo : m.lookup (.xmm src1) with
                  | none => simp [hRid, h1Lo] at hStep
                  | some v1Lo =>
                      cases h2Lo : m.lookup (.xmm s2) with
                      | none => simp [hRid, h1Lo, h2Lo] at hStep
                      | some v2Lo =>
                          simp only [hRid, h1Lo, h2Lo] at hStep
                          refine stepVexBinaryReg_sound ctx hext hpos hle15 hdec h1Lo h2Lo hStep
                            (fun a b => x86Raw_ssePacked ctx.v4Cfg op rid hRid a b)
                            (fun hw s hGc => by
                              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                                X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readVexReg,
                                X86.liftLane256, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat])
                            (fun hw s hGc => by
                              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                                X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                                X86.liftLane256, cpuState_readYmm_eq, bv256_extract_lo_concat,
                                bv256_extract_hi_concat, X86.writeVexWidth])
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hRid, hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hRid, hAddr] at hStep
                      refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
                        (fun a b => x86Raw_ssePacked ctx.v4Cfg op rid hRid a b)
                        (fun hw s eff v hGc hEvA hCr hRd => by
                          subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                            X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                            hEvA, hCr, hRd, X86.readVexReg, X86.liftLane256, bv256_extract_lo_zext,
                            X86.writeVexWidth, bv256_extract_lo_concat])
                        (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                          subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                            X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                            hEvA, hCr, hLo, hHi, X86.readVexReg, X86.liftLane256, cpuState_readYmm_eq,
                            bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth])
                        (addrSim_of_memAddrOps ctx hAddr)
  | vexPackedIntExt w op dst src1 src2 =>
      cases src2 with
      | xmm s2 =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedExtRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases h1Lo : m.lookup (.xmm src1) with
                  | none => simp [hRid, h1Lo] at hStep
                  | some v1Lo =>
                      cases h2Lo : m.lookup (.xmm s2) with
                      | none => simp [hRid, h1Lo, h2Lo] at hStep
                      | some v2Lo =>
                          simp only [hRid, h1Lo, h2Lo] at hStep
                          refine stepVexBinaryReg_sound ctx hext hpos hle15 hdec h1Lo h2Lo hStep
                            (fun a b => x86Raw_ssePackedExt ctx.v4Cfg op rid hRid a b)
                            (fun hw s hGc => by
                              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                                X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readVexReg,
                                X86.liftLane256, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat])
                            (fun hw s hGc => by
                              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                                X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                                X86.liftLane256, cpuState_readYmm_eq, bv256_extract_lo_concat,
                                bv256_extract_hi_concat, X86.writeVexWidth])
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hRid : ssePackedExtRawIdV4? op with
              | none => simp [hRid] at hStep
              | some rid =>
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hRid, hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hRid, hAddr] at hStep
                      refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
                        (fun a b => x86Raw_ssePackedExt ctx.v4Cfg op rid hRid a b)
                        (fun hw s eff v hGc hEvA hCr hRd => by
                          subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                            X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                            hEvA, hCr, hRd, X86.readVexReg, X86.liftLane256, bv256_extract_lo_zext,
                            X86.writeVexWidth, bv256_extract_lo_concat])
                        (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                          subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                            X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                            hEvA, hCr, hLo, hHi, X86.readVexReg, X86.liftLane256, cpuState_readYmm_eq,
                            bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth])
                        (addrSim_of_memAddrOps ctx hAddr)
  | vexShiftImm w op dst src imm =>
      dsimp only [stepAvxInsn?] at hStep
      cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
      | false => rw [hOk] at hStep; simp at hStep
      | true =>
          rw [hOk] at hStep
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hRid : sseShiftRawIdV4? op with
          | none => simp [hRid] at hStep
          | some rid =>
              cases hLo : m.lookup (.xmm src) with
              | none => simp [hRid, hLo] at hStep
              | some vLo =>
                  simp only [hRid, hLo] at hStep
                  cases w with
                  | w128 =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl, rfl⟩
                      refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                      let res := X86.computeSseShift op (rb.readXmm src) imm.toNat
                      have hGLo := hag (.xmm src) vLo hLo
                      have hCnt : (imm.zeroExtend 64).toNat = imm.toNat := by
                        simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]
                      refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .int .w64 (imm.zeroExtend 64) :: env, ?_, ?_, ?_⟩
                      · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                        obtain ⟨hT, hR⟩ := x86Raw_sseShift ctx.v4Cfg op rid hRid (rb.readXmm src) (imm.zeroExtend 64)
                        rw [hCnt] at hR
                        refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [vLo + 1, 0] (.v128 res)
                            [.pure (.const128 0#128) []] (.int .w64 (imm.zeroExtend 64) :: env) k hT
                            (by dsimp only [envGetList, List.map]
                                rw [cert_envGet_cons_succ, cert_envGet_cons_zero, hGLo]; exact hR)) ?_
                        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                        exact X86.Entails.rfl
                      · rw [writeVexXmm_eq_writeYmm_zero]
                        exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res, .int .w64 (imm.zeroExtend 64)])
                          hag rfl rfl rfl
                      · intro s hrun hrip hrb hGc
                        have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                        have hRS : s.readXmm src = rb.readXmm src := by rw [← hrb]; rfl
                        have hEv : X86.execInstPure (.vexShiftImm .w128 op dst src imm) bs.length s =
                            X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexShiftImm, hEn,
                            X86.readVexReg, X86.liftUnary256, bv256_extract_lo_zext, hRS,
                            X86.writeVexWidth, bv256_extract_lo_concat, res]
                        simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                          hrun, hrip, true_and, and_true]
                        exact regs_ofState_writeVexXmm hrb dst res
                  | w256 =>
                      cases hHi : m.lookup (.ymmHi src) with
                      | none => simp [hHi] at hStep
                      | some vHi =>
                          simp only [hHi, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          let rLo := X86.computeSseShift op (rb.readXmm src) imm.toNat
                          let rHi := X86.computeSseShift op (rb.readYmmHi src) imm.toNat
                          have hGLo := hag (.xmm src) vLo hLo
                          have hGHi := hag (.ymmHi src) vHi hHi
                          have hCnt : (imm.zeroExtend 64).toNat = imm.toNat := by
                            simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]
                          refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: .int .w64 (imm.zeroExtend 64) :: env, ?_, ?_, ?_⟩
                          · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                            obtain ⟨hT1, hR1⟩ := x86Raw_sseShift ctx.v4Cfg op rid hRid (rb.readXmm src) (imm.zeroExtend 64)
                            obtain ⟨_, hR2⟩ := x86Raw_sseShift ctx.v4Cfg op rid hRid (rb.readYmmHi src) (imm.zeroExtend 64)
                            rw [hCnt] at hR1 hR2
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [vLo + 1, 0] (.v128 rLo)
                                [.isaRaw rid [vHi + 2, 1]] (.int .w64 (imm.zeroExtend 64) :: env) k hT1
                                (by dsimp only [envGetList, List.map]
                                    rw [cert_envGet_cons_succ, cert_envGet_cons_zero, hGLo]; exact hR1)) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [vHi + 2, 1] (.v128 rHi)
                                [] (.v128 rLo :: .int .w64 (imm.zeroExtend 64) :: env) k hT1
                                (by dsimp only [envGetList, List.map]
                                    rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_succ,
                                        cert_envGet_cons_zero, hGHi]; exact hR2)) ?_
                            rw [cert_wpOps_nil]; exact X86.Entails.rfl
                          · exact cert_envAgrees_vexWrite (xs := [.v128 rHi, .v128 rLo, .int .w64 (imm.zeroExtend 64)])
                              hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                            have hYS : s.readYmm src = rb.readYmmHi src ++ rb.readXmm src := by
                              rw [cpuState_readYmm_eq, hrb]
                            have hEv : X86.execInstPure (.vexShiftImm .w256 op dst src imm) bs.length s =
                                X86.EvalResult.pure ((s.writeYmm dst (rHi ++ rLo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexShiftImm, hEn,
                                X86.readVexReg, X86.liftUnary256, hYS, bv256_extract_lo_concat,
                                bv256_extract_hi_concat, X86.writeVexWidth, rLo, rHi]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)
  | vexBlendImm w op dst src1 src2 imm =>
      cases src2 with
      | xmm s2 =>
          dsimp only [stepAvxInsn?] at hStep
          cases op with
          | vblendps | vblendpd => simp at hStep
          | vpblendw =>
              cases hOk : (if w == VexWidth.w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
              | false => rw [hOk] at hStep; simp at hStep
              | true =>
                  rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases h1Lo : m.lookup (.xmm src1) with
                  | none => simp [vexBlendRawIdV4?, h1Lo] at hStep
                  | some v1Lo =>
                      cases h2Lo : m.lookup (.xmm s2) with
                      | none => simp [vexBlendRawIdV4?, h1Lo, h2Lo] at hStep
                      | some v2Lo =>
                          simp only [vexBlendRawIdV4?, h1Lo, h2Lo] at hStep
                          cases w <;>
                            exact stepVexBlendImmReg_aux ctx
                              (rid := rawSsePblendw) (immLo := imm.zeroExtend 64) (immHi := imm.zeroExtend 64)
                              (fLo := fun a b => X86.computeBlendImm128 .pblendw a b imm)
                              (fHi := fun a b => X86.computeBlendImm128 .pblendw a b imm)
                              hext hpos hle15 hdec h1Lo h2Lo
                              (fun a b => x86Raw_vexBlend ctx.v4Cfg .vpblendw rawSsePblendw rfl a b imm)
                              (by dsimp only at hStep ⊢; exact hStep)
                              (fun hw s hGc => by
                                cases hw <;>
                                (have hEn : X86.vexBlendImmEnabled .w128 .vpblendw s.cpu = true :=
                                  cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                                   X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128,
                                   X86.readVexReg, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat]))
                              (fun hw s hGc => by
                                cases hw <;>
                                (have hEn : X86.vexBlendImmEnabled .w256 .vpblendw s.cpu = true :=
                                  cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                                   X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                                   cpuState_readYmm_eq, bv256_extract_lo_concat, bv256_extract_hi_concat,
                                   X86.writeVexWidth]))
          | vpblendd =>
              cases hOk : reqCpu.allowsAvx2 with
              | false => rw [hOk] at hStep; simp at hStep
              | true =>
                  rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases h1Lo : m.lookup (.xmm src1) with
                  | none => simp [vexBlendRawIdV4?, h1Lo] at hStep
                  | some v1Lo =>
                      cases h2Lo : m.lookup (.xmm s2) with
                      | none => simp [vexBlendRawIdV4?, h1Lo, h2Lo] at hStep
                      | some v2Lo =>
                          simp only [vexBlendRawIdV4?, h1Lo, h2Lo] at hStep
                          cases w <;>
                            exact stepVexBlendImmReg_aux ctx
                              (rid := rawSsePblendd)
                              (immLo := (imm &&& 0x0F#8).zeroExtend 64)
                              (immHi := ((imm >>> 4) &&& 0x0F#8).zeroExtend 64)
                              (fLo := fun a b => X86.computeBlendImm128 .blendps a b imm)
                              (fHi := fun a b => X86.computeBlendImm128 .blendps a b (imm >>> 4))
                              hext hpos hle15 hdec h1Lo h2Lo
                              (fun a b => x86Raw_vexBlend ctx.v4Cfg .vpblendd rawSsePblendd rfl a b imm)
                              (by dsimp only at hStep ⊢; exact hStep)
                              (fun hw s hGc => by
                                cases hw <;>
                                (have hEn : X86.vexBlendImmEnabled .w128 .vpblendd s.cpu = true :=
                                  cpuGuard_avx2 hOk hcpu hGc
                                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                                   X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128,
                                   X86.readVexReg, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat]))
                              (fun hw s hGc => by
                                cases hw <;>
                                (have hEn : X86.vexBlendImmEnabled .w256 .vpblendd s.cpu = true :=
                                  cpuGuard_avx2 hOk hcpu hGc
                                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                                   X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                                   cpuState_readYmm_eq, bv256_extract_lo_concat, bv256_extract_hi_concat,
                                   X86.writeVexWidth]))
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases op with
          | vblendps | vblendpd => simp at hStep
          | vpblendw =>
              cases hOk : (if w == VexWidth.w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
              | false => rw [hOk] at hStep; simp at hStep
              | true =>
                  rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hAddr] at hStep
                      exact stepVexBlendImmMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep
                        (addrSim_of_memAddrOps ctx hAddr)
          | vpblendd =>
              cases hOk : reqCpu.allowsAvx2 with
              | false => rw [hOk] at hStep; simp at hStep
              | true =>
                  rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hAddr] at hStep
                      exact stepVexBlendImmMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep
                        (addrSim_of_memAddrOps ctx hAddr)
  | vexBroadcast w op dst src =>
      cases src with
      | xmm sReg =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : reqCpu.allowsAvx2 with
          | false => simp [hOk] at hStep
          | true =>
              simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases op with
              | vbroadcastss | vbroadcastsd | vbroadcastf128 | vbroadcasti128 | vpbroadcastq =>
                  simp [vexBroadcastInfoV4?] at hStep
              | vpbroadcastb =>
                  cases hS : m.lookup (.xmm sReg) with
                  | none => simp [vexBroadcastInfoV4?, hS] at hStep
                  | some vS =>
                      cases w with
                      | w128 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 8 (fun _ => (rb.readXmm sReg).extractLsb' 0 8) 16 0#128
                          refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastB .v128 [0] (.v128 res)
                                [.pure (.const128 0#128) []] _ k rfl
                                (by simp [x86RawRel, rawBroadcastB, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 8) (by omega), res])) ?_
                            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                            exact X86.Entails.rfl
                          · rw [writeVexXmm_eq_writeYmm_zero]
                            exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastb dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm8, hRS, X86.writeVexWidth,
                                show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                                packLanes256_const_lo 8 16 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeVexXmm hrb dst res
                      | w256 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 8 (fun _ => (rb.readXmm sReg).extractLsb' 0 8) 16 0#128
                          refine ⟨rb.writeYmm dst (res ++ res), .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastB .v128 [0] (.v128 res)
                                [] _ k rfl
                                (by simp [x86RawRel, rawBroadcastB, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 8) (by omega), res])) ?_
                            rw [cert_wpOps_nil]; exact X86.Entails.rfl
                          · exact cert_envAgrees_vexWrite (xs := [.v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastb dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm8, hRS, X86.writeVexWidth,
                                show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                                show (32 : Nat) = 2 * 16 from rfl,
                                packLanes256_const_double 8 16 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeYmm hrb dst (res ++ res)
              | vpbroadcastw =>
                  cases hS : m.lookup (.xmm sReg) with
                  | none => simp [vexBroadcastInfoV4?, hS] at hStep
                  | some vS =>
                      cases w with
                      | w128 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 16 (fun _ => (rb.readXmm sReg).extractLsb' 0 16) 8 0#128
                          refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastW .v128 [0] (.v128 res)
                                [.pure (.const128 0#128) []] _ k rfl
                                (by simp [x86RawRel, rawBroadcastW, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 16) (by omega), res])) ?_
                            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                            exact X86.Entails.rfl
                          · rw [writeVexXmm_eq_writeYmm_zero]
                            exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastw dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm16, hRS, X86.writeVexWidth,
                                show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                                packLanes256_const_lo 16 8 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeVexXmm hrb dst res
                      | w256 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 16 (fun _ => (rb.readXmm sReg).extractLsb' 0 16) 8 0#128
                          refine ⟨rb.writeYmm dst (res ++ res), .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastW .v128 [0] (.v128 res)
                                [] _ k rfl
                                (by simp [x86RawRel, rawBroadcastW, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 16) (by omega), res])) ?_
                            rw [cert_wpOps_nil]; exact X86.Entails.rfl
                          · exact cert_envAgrees_vexWrite (xs := [.v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastw dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm16, hRS, X86.writeVexWidth,
                                show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                                show (16 : Nat) = 2 * 8 from rfl,
                                packLanes256_const_double 16 8 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeYmm hrb dst (res ++ res)
              | vpbroadcastd =>
                  cases hS : m.lookup (.xmm sReg) with
                  | none => simp [vexBroadcastInfoV4?, hS] at hStep
                  | some vS =>
                      cases w with
                      | w128 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 32 (fun _ => (rb.readXmm sReg).extractLsb' 0 32) 4 0#128
                          refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastD .v128 [0] (.v128 res)
                                [.pure (.const128 0#128) []] _ k rfl
                                (by simp [x86RawRel, rawBroadcastD, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 32) (by omega), res])) ?_
                            simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                            exact X86.Entails.rfl
                          · rw [writeVexXmm_eq_writeYmm_zero]
                            exact cert_envAgrees_vexWrite (xs := [.v128 0#128, .v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastd dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm32, hRS, X86.writeVexWidth,
                                show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                                packLanes256_const_lo 32 4 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeVexXmm hrb dst res
                      | w256 =>
                          simp only [vexBroadcastInfoV4?, hS, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl, rfl⟩
                          refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                          have hGS := hag (.xmm sReg) vS hS
                          let v64 := (rb.readXmm sReg).extractLsb' 0 64
                          let res := X86.packLanes 32 (fun _ => (rb.readXmm sReg).extractLsb' 0 32) 4 0#128
                          refine ⟨rb.writeYmm dst (res ++ res), .v128 res :: .int .w64 v64 :: env, ?_, ?_, ?_⟩
                          · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawTruncV128To64 (.int .w64) [vS]
                                (.int .w64 v64) _ env k rfl (by dsimp only [envGetList, List.map]; rw [hGS]; simp [x86RawRel, rawTruncV128To64, x86LocEnv, argAt, Val.as128, v64])) ?_
                            refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastD .v128 [0] (.v128 res)
                                [] _ k rfl
                                (by simp [x86RawRel, rawBroadcastD, envGetList, List.map, argAt, Val.as64, v64, bv128_extract64_trunc (n := 32) (by omega), res])) ?_
                            rw [cert_wpOps_nil]; exact X86.Entails.rfl
                          · exact cert_envAgrees_vexWrite (xs := [.v128 res, .int .w64 v64]) hag rfl rfl rfl
                          · intro s hrun hrip hrb hGc
                            have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                            have hRS : s.readXmm sReg = rb.readXmm sReg := by rw [← hrb]; rfl
                            have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastd dst (.xmm sReg)) bs.length s =
                                X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                              dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                                hAvx2, X86.readXmmRm32, hRS, X86.writeVexWidth,
                                show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                                show (8 : Nat) = 2 * 4 from rfl,
                                packLanes256_const_double 32 4 (by omega) rfl, res]
                            simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                              hrun, hrip, true_and, and_true]
                            exact regs_ofState_writeYmm hrb dst (res ++ res)
      | mem addr =>
          dsimp only [stepAvxInsn?] at hStep
          cases hOk : reqCpu.allowsAvx2 with
          | false => simp [hOk] at hStep
          | true =>
              simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              cases hAddr : memAddrOps m rspAllocaOff? addr with
              | none => simp [hAddr] at hStep
              | some pA =>
                  rcases pA with ⟨aOps, nA⟩
                  simp only [hAddr] at hStep
                  exact stepVexBroadcastMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep
                    (addrSim_of_memAddrOps ctx hAddr)
  | vexPerm w op dst src1 src2 imm =>
      cases w with
      | w128 => simp [stepAvxInsn?] at hStep
      | w256 =>
          cases src2 with
          | xmm s2 =>
              dsimp only [stepAvxInsn?] at hStep
              cases hOk : reqCpu.allowsAvx2 with
              | false => simp [hOk] at hStep
              | true =>
                  simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases h2Lo : m.lookup (.xmm s2) with
                  | none => simp [h2Lo] at hStep
                  | some v2Lo =>
                      cases h2Hi : m.lookup (.ymmHi s2) with
                      | none => simp [h2Lo, h2Hi] at hStep
                      | some v2Hi =>
                          simp only [h2Lo, h2Hi] at hStep
                          cases op with
                          | vpermps | vpermpd | vpermilpsImm | vpermilpdImm | vpermilpsVar | vpermilpdVar =>
                              simp at hStep
                          | vpermd =>
                              cases h1Lo : m.lookup (.xmm src1) with
                              | none => simp [h1Lo] at hStep
                              | some v1Lo =>
                                  cases h1Hi : m.lookup (.ymmHi src1) with
                                  | none => simp [h1Lo, h1Hi] at hStep
                                  | some v1Hi =>
                                      simp only [h1Lo, h1Hi, Option.some.injEq, Prod.mk.injEq] at hStep
                                      rcases hStep with ⟨rfl, rfl, rfl⟩
                                      refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                                      let a : BitVec 256 := rb.readYmmHi src1 ++ rb.readXmm src1
                                      let b : BitVec 256 := rb.readYmmHi s2 ++ rb.readXmm s2
                                      let res : BitVec 256 := X86.packLanes256 32 (fun i =>
                                        X86.ymmLane b 32 (X86.ymmLane a 32 i &&& 7#32).toNat) 8 0#256
                                      let rLo := res.extractLsb' 0 128
                                      let rHi := res.extractLsb' 128 128
                                      have hG1Lo := hag (.xmm src1) v1Lo h1Lo
                                      have hG1Hi := hag (.ymmHi src1) v1Hi h1Hi
                                      have hG2Lo := hag (.xmm s2) v2Lo h2Lo
                                      have hG2Hi := hag (.ymmHi s2) v2Hi h2Hi
                                      refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: env, ?_, ?_, ?_⟩
                                      · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVpermd .v128 .v128
                                            [v1Lo, v1Hi, v2Lo, v2Hi] (.v128 rLo) (.v128 rHi) [] env k rfl
                                            (by dsimp only [envGetList, List.map]; rw [hG1Lo, hG1Hi, hG2Lo, hG2Hi]
                                                simp [x86RawRel, rawAvxVpermd, x86LocEnv, argAt, Val.as128, a, b, res, rLo, rHi])) ?_
                                        rw [cert_wpOps_nil]; exact X86.Entails.rfl
                                      · exact cert_envAgrees_vexWrite (xs := [.v128 rHi, .v128 rLo]) hag rfl rfl rfl
                                      · intro s hrun hrip hrb hGc
                                        have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                                        have hY1 : s.readYmm src1 = a := by rw [cpuState_readYmm_eq, hrb]
                                        have hY2 : s.readYmm s2 = b := by rw [cpuState_readYmm_eq, hrb]
                                        have hEv : X86.execInstPure (.vexPerm .w256 .vpermd dst src1 (.xmm s2) imm) bs.length s =
                                            X86.EvalResult.pure ((s.writeYmm dst (rHi ++ rLo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPerm, X86.vexPermEnabled,
                                            hAvx2, X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256,
                                            X86.readVexReg, hY1, hY2, X86.writeVexWidth, bv256_split_concat, res, rLo, rHi]
                                        simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                                          hrun, hrip, true_and, and_true]
                                        exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)
                          | vpermq =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl, rfl⟩
                              refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                              let b : BitVec 256 := rb.readYmmHi s2 ++ rb.readXmm s2
                              let res : BitVec 256 := X86.packLanes256 64 (fun i =>
                                X86.ymmLane b 64 ((imm >>> (2 * i)) &&& 3#8).toNat) 4 0#256
                              let rLo := res.extractLsb' 0 128
                              let rHi := res.extractLsb' 128 128
                              have hG2Lo := hag (.xmm s2) v2Lo h2Lo
                              have hG2Hi := hag (.ymmHi s2) v2Hi h2Hi
                              refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: .int .w64 (imm.zeroExtend 64) :: env, ?_, ?_, ?_⟩
                              · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVpermq .v128 .v128
                                    [v2Lo + 1, v2Hi + 1, 0] (.v128 rLo) (.v128 rHi) [] _ k rfl
                                    (by dsimp only [envGetList, List.map]
                                        rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_zero, hG2Lo, hG2Hi]
                                        simp [x86RawRel, rawAvxVpermq, x86LocEnv, argAt, Val.as128, Val.as64,
                                          bv64_trunc_zext_eq (n := 8) (by omega), b, res, rLo, rHi])) ?_
                                rw [cert_wpOps_nil]; exact X86.Entails.rfl
                              · exact cert_envAgrees_vexWrite (xs := [.v128 rHi, .v128 rLo, .int .w64 (imm.zeroExtend 64)])
                                  hag rfl rfl rfl
                              · intro s hrun hrip hrb hGc
                                have hAvx2 := cpuGuard_avx2 hOk hcpu hGc
                                have hY2 : s.readYmm s2 = b := by rw [cpuState_readYmm_eq, hrb]
                                have hEv : X86.execInstPure (.vexPerm .w256 .vpermq dst src1 (.xmm s2) imm) bs.length s =
                                    X86.EvalResult.pure ((s.writeYmm dst (rHi ++ rLo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPerm, X86.vexPermEnabled,
                                    hAvx2, X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256,
                                    hY2, X86.writeVexWidth, bv256_split_concat, res, rLo, rHi]
                                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                                  hrun, hrip, true_and, and_true]
                                exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)
          | mem addr =>
              dsimp only [stepAvxInsn?] at hStep
              cases hOk : reqCpu.allowsAvx2 with
              | false => simp [hOk] at hStep
              | true =>
                  simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hAddr] at hStep
                      exact stepVexPermMemOps?_sound ctx hext hpos hle15 hdec (fun _ => rfl) (fun _ => rfl)
                        hOk hcpu hStep (addrSim_of_memAddrOps ctx hAddr)
  | vexTest w kind dst src =>
      cases kind with
      | vtestps | vtestpd => simp [stepAvxInsn?] at hStep
      | vptest =>
          cases src with
          | xmm sReg =>
              dsimp only [stepAvxInsn?] at hStep
              cases hAvx : reqCpu.allowsAvx with
              | false => simp [hAvx] at hStep
              | true =>
                  simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hALo : m.lookup (.xmm dst) with
                  | none => simp [hALo] at hStep
                  | some vaLo =>
                      cases hBLo : m.lookup (.xmm sReg) with
                      | none => simp [hALo, hBLo] at hStep
                      | some vbLo =>
                          simp only [hALo, hBLo] at hStep
                          cases w with
                          | w128 =>
                              simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                              rcases hStep with ⟨rfl, rfl, rfl⟩
                              refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                              let aLo := rb.readXmm dst
                              let bLo := rb.readXmm sReg
                              let zfV := ((0#128 ++ aLo) &&& (0#128 ++ bLo)) == 0#256
                              let cfV := ((~~~(0#128 ++ aLo)) &&& (0#128 ++ bLo)) == 0#256
                              let fl' : X86.RFlags := { cf := cfV, pf := false, af := false, zf := zfV, sf := false, of := false, df := rb.rflags.df }
                              have hGA := hag (.xmm dst) vaLo hALo
                              have hGB := hag (.xmm sReg) vbLo hBLo
                              refine ⟨rb.setRFlags fl', .bool false :: .bool cfV :: .bool zfV :: .v128 0#128 :: env, ?_, ?_, ?_⟩
                              · simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
                                refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVptest256 .bool .bool
                                    [vaLo + 1, 0, vbLo + 1, 0] (.bool zfV) (.bool cfV) [.pure (.constBool false) []] _ k rfl
                                    (by dsimp only [envGetList, List.map]
                                        rw [cert_envGet_cons_succ, cert_envGet_cons_succ, cert_envGet_cons_zero, hGA, hGB]
                                        simp [x86RawRel, rawAvxVptest256, x86LocEnv, argAt, Val.as128, aLo, bLo, zfV, cfV])) ?_
                                simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                                exact X86.Entails.rfl
                              · exact cert_envAgrees_vptest (xs := [.bool false, .bool cfV, .bool zfV, .v128 0#128])
                                  hag rfl rfl rfl rfl
                              · intro s hrun hrip hrb hGc
                                have hEn := cpuGuard_avx hAvx hcpu hGc
                                have hRA : s.readXmm dst = aLo := by dsimp only [aLo]; rw [← hrb]; rfl
                                have hRB : s.readXmm sReg = bLo := by dsimp only [bLo]; rw [← hrb]; rfl
                                have hDf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
                                have hEv : X86.execInstPure (.vexTest .w128 .vptest dst (.xmm sReg)) bs.length s =
                                    X86.EvalResult.pure ((s.setRFlags fl').setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexTest, hEn,
                                    X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readVexReg,
                                    hRA, hRB, hDf, ← vptest_w128_and_eq aLo bLo, ← vptest_w128_andn_eq aLo bLo, fl', zfV, cfV]
                                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setRFlags,
                                  hrun, hrip, true_and, and_true]
                                apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.setRFlags, ← hrb]
                          | w256 =>
                              cases hAHi : m.lookup (.ymmHi dst) with
                              | none => simp [hAHi] at hStep
                              | some vaHi =>
                                  cases hBHi : m.lookup (.ymmHi sReg) with
                                  | none => simp [hAHi, hBHi] at hStep
                                  | some vbHi =>
                                      simp only [hAHi, hBHi, Option.some.injEq, Prod.mk.injEq] at hStep
                                      rcases hStep with ⟨rfl, rfl, rfl⟩
                                      refine reachesWith_lift_pure_det hext hpos hle15 hdec rfl rfl fun rb env k _ hag => ?_
                                      let a : BitVec 256 := rb.readYmmHi dst ++ rb.readXmm dst
                                      let b : BitVec 256 := rb.readYmmHi sReg ++ rb.readXmm sReg
                                      let zfV := (a &&& b) == 0#256
                                      let cfV := ((~~~a) &&& b) == 0#256
                                      let fl' : X86.RFlags := { cf := cfV, pf := false, af := false, zf := zfV, sf := false, of := false, df := rb.rflags.df }
                                      have hGALo := hag (.xmm dst) vaLo hALo
                                      have hGAHi := hag (.ymmHi dst) vaHi hAHi
                                      have hGBLo := hag (.xmm sReg) vbLo hBLo
                                      have hGBHi := hag (.ymmHi sReg) vbHi hBHi
                                      refine ⟨rb.setRFlags fl', .bool false :: .bool cfV :: .bool zfV :: env, ?_, ?_, ?_⟩
                                      · refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVptest256 .bool .bool
                                            [vaLo, vaHi, vbLo, vbHi] (.bool zfV) (.bool cfV) [.pure (.constBool false) []] env k rfl
                                            (by dsimp only [envGetList, List.map]; rw [hGALo, hGAHi, hGBLo, hGBHi]
                                                simp [x86RawRel, rawAvxVptest256, x86LocEnv, argAt, Val.as128, a, b, zfV, cfV])) ?_
                                        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                                        exact X86.Entails.rfl
                                      · exact cert_envAgrees_vptest (xs := [.bool false, .bool cfV, .bool zfV])
                                          hag rfl rfl rfl rfl
                                      · intro s hrun hrip hrb hGc
                                        have hEn := cpuGuard_avx hAvx hcpu hGc
                                        have hYA : s.readYmm dst = a := by rw [cpuState_readYmm_eq, hrb]
                                        have hYB : s.readYmm sReg = b := by rw [cpuState_readYmm_eq, hrb]
                                        have hDf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
                                        have hEv : X86.execInstPure (.vexTest .w256 .vptest dst (.xmm sReg)) bs.length s =
                                            X86.EvalResult.pure ((s.setRFlags fl').setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                                          dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexTest, hEn,
                                            X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readVexReg,
                                            hYA, hYB, hDf, fl', zfV, cfV]
                                        simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setRFlags,
                                          hrun, hrip, true_and, and_true]
                                        apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.setRFlags, ← hrb]
          | mem addr =>
              dsimp only [stepAvxInsn?] at hStep
              cases hAvx : reqCpu.allowsAvx with
              | false => simp [hAvx] at hStep
              | true =>
                  simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hAddr : memAddrOps m rspAllocaOff? addr with
                  | none => simp [hAddr] at hStep
                  | some pA =>
                      rcases pA with ⟨aOps, nA⟩
                      simp only [hAddr] at hStep
                      exact stepVexTestMemOps?_sound ctx hext hpos hle15 hdec hAvx hcpu hStep
                        (addrSim_of_memAddrOps ctx hAddr)
  | _ => simp [stepAvxInsn?] at hStep

end ProofLib.X86.Lowering
