/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# SSE2 Packed-Integer Lowering Helpers (`ProofLib.X86.Lowering.CertSimd`)

- **Layer / Role**: Untrusted x86-64 lowering helper module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Maps x86-64 constant-time SSE2 integer SIMD instructions (`pxor`/`por`/`pand`/`pandn`,
  `pcmpeq*`/`pcmpgt*`/`padd*`/`psub*`/`pminub`/`pmaxub`/`pavgb`/`punpck*`,
  `pshufd`/`pshufhw`/`pshuflw`, `psll*`/`psrl*`/`psra*`, `pmovmskb`, `movd`/`movq` GPR↔XMM)
  directly onto `x86V4Arch`'s `.ditSafe` `RawId` table and proves single-step `X86.Reaches` and
  V4 L0→L1 refinement rules over `x86V4Arch`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Lowering

open ProofLib.V4 ProofLib.X86.V4 AtomSep
open _root_.X86 (Reg64 XmmReg SseBitOp SsePackedIntOp SseShuffleOp SseShiftOp X86Regs)
open scoped X86.SepNotation

/-! ## 1. `RawId` Classification Helpers (`x86RawTable`) -/

/-- Map any 128-bit SSE bitwise op to its `.ditSafe` `x86RawTable` `RawId`. -/
@[expose] def sseBitRawIdV4 : SseBitOp → RawId
  | .pxor | .xorps | .xorpd => rawPxor
  | .pand | .andps | .andpd => rawSsePand
  | .por  | .orps  | .orpd  => rawSsePor
  | .pandn | .andnps | .andnpd => rawSsePandn

/-- Map any `SsePackedIntOp` to its `.ditSafe` `x86RawTable` `RawId`. -/
@[expose] def ssePackedRawIdV4 : SsePackedIntOp → RawId
  | .pcmpeq .b8   => rawSsePcmpeqb
  | .pcmpeq .w16  => rawSsePcmpeqw
  | .pcmpeq .d32  => rawSsePcmpeqd
  | .pcmpeq .q64  => rawSsePcmpeqd -- unreachable in baseline SSE2 (guarded below)
  | .pcmpgt .b8   => rawSsePcmpgtb
  | .pcmpgt .w16  => rawSsePcmpgtw
  | .pcmpgt .d32  => rawSsePcmpgtd
  | .pcmpgt .q64  => rawSsePcmpgtd -- unreachable in baseline SSE2 (guarded below)
  | .padd .b8     => rawSsePaddb
  | .padd .w16    => rawSsePaddw
  | .padd .d32    => rawSsePaddd
  | .padd .q64    => rawSsePaddq
  | .psub .b8     => rawSsePsubb
  | .psub .w16    => rawSsePsubw
  | .psub .d32    => rawSsePsubd
  | .psub .q64    => rawSsePsubq
  | .pminub       => rawSsePminub
  | .pmaxub       => rawSsePmaxub
  | .pavgb        => rawSsePavgb
  | .punpckl .b8  => rawSsePunpcklbw
  | .punpckh .b8  => rawSsePunpckhbw
  | .punpckl .w16 => rawSsePunpcklwd
  | .punpckh .w16 => rawSsePunpckhwd
  | .punpckl .d32 => rawSsePunpckldq
  | .punpckh .d32 => rawSsePunpckhdq
  | .punpckl .q64 => rawSsePunpcklqdq
  | .punpckh .q64 => rawSsePunpckhqdq

/-- Option-returning `SsePackedIntOp → Option RawId` excluding non-SSE2 64-bit compares. -/
@[expose] def ssePackedRawIdV4? : SsePackedIntOp → Option RawId
  | .pcmpeq .q64 | .pcmpgt .q64 => none
  | op => some (ssePackedRawIdV4 op)

/-- Map any SSE2 shuffle op to its `.ditSafe` `x86RawTable` `RawId`. -/
@[expose] def sseShuffleRawIdV4 : SseShuffleOp → RawId
  | .pshufd  => rawSsePshufd
  | .pshufhw => rawSsePshufhw
  | .pshuflw => rawSsePshuflw

/-- Map any baseline SSE2 immediate packed shift op to its `.ditSafe` `x86RawTable` `RawId`. -/
@[expose] def sseShiftRawIdV4? : SseShiftOp → Option RawId
  | .pslldq     => some rawSsePslldq
  | .psrldq     => some rawSsePsrldq
  | .psll .w16  => some rawSsePsllw
  | .psll .d32  => some rawSsePslld
  | .psll .q64  => some rawSsePsllq
  | .psrl .w16  => some rawSsePsrlw
  | .psrl .d32  => some rawSsePsrld
  | .psrl .q64  => some rawSsePsrlq
  | .psra .w16  => some rawSsePsraw
  | .psra .d32  => some rawSsePsrad
  | _           => none

/-- Pure 128-bit bitwise result matching `X86.evalSseBitwise`. -/
@[expose] def evalSseBitV4 (op : SseBitOp) (a b : BitVec 128) : BitVec 128 :=
  match op with
  | .pxor | .xorps | .xorpd => a ^^^ b
  | .pand | .andps | .andpd => a &&& b
  | .por  | .orps  | .orpd  => a ||| b
  | .pandn | .andnps | .andnpd => (~~~a) &&& b

/-! ## 2. `x86RawTable` / `x86RawRel` Dispatch Lemmas -/

theorem x86Raw_sseBit (cfg : X86CallCfg) (op : SseBitOp) (a b : BitVec 128) :
    x86RawTable (sseBitRawIdV4 op) = some (.pureDet, .ditSafe, [.v128]) ∧
    x86RawRel cfg (sseBitRawIdV4 op) [.v128 a, .v128 b] [.v128 (evalSseBitV4 op a b)] := by
  cases op <;> exact ⟨rfl, rfl⟩

theorem x86Raw_ssePacked (cfg : X86CallCfg) (op : SsePackedIntOp) (rid : RawId)
    (h : ssePackedRawIdV4? op = some rid) (a b : BitVec 128) :
    x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
    x86RawRel cfg rid [.v128 a, .v128 b] [.v128 (X86.computePackedInt op a b)] := by
  cases op with
  | pcmpeq sz | pcmpgt sz | padd sz | psub sz | punpckl sz | punpckh sz =>
      cases sz <;> simp only [ssePackedRawIdV4?, ssePackedRawIdV4, Option.some.injEq,
        reduceCtorEq] at h <;> subst h <;> exact ⟨rfl, rfl⟩
  | pminub | pmaxub | pavgb =>
      simp only [ssePackedRawIdV4?, ssePackedRawIdV4, Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩

theorem x86Raw_sseShuffle (cfg : X86CallCfg) (op : SseShuffleOp) (v : BitVec 128) (imm : BitVec 8) :
    x86RawTable (sseShuffleRawIdV4 op) = some (.pureDet, .ditSafe, [.v128]) ∧
    x86RawRel cfg (sseShuffleRawIdV4 op) [.v128 v, .int .w8 imm]
      [.v128 (X86.computeSseShuffle op v imm)] := by
  cases op <;> exact ⟨rfl, rfl⟩

theorem x86Raw_sseShift (cfg : X86CallCfg) (op : SseShiftOp) (rid : RawId)
    (h : sseShiftRawIdV4? op = some rid) (v : BitVec 128) (cnt : BitVec 64) :
    x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
    x86RawRel cfg rid [.v128 v, .int .w64 cnt]
      [.v128 (X86.computeSseShift op v cnt.toNat)] := by
  cases op with
  | pslldq | psrldq =>
      simp only [sseShiftRawIdV4?, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | psll sz | psrl sz | psra sz =>
      cases sz <;> simp only [sseShiftRawIdV4?, Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> exact ⟨rfl, rfl⟩

/-! ## 3. Generic `wpOp (.isaRaw)` Reduction Helper for `.pureDet` / `.ditSafe` -/

theorem wpOps_isaRaw_ditSafe_det (ctx : X86L1Ctx x86V4Arch)
    (rid : RawId) (retTy : Ty) (args : List VarId) (out : Val)
    (rest : List Op) (env : List Val) (k : List Val → X86.SepProp)
    (hTab : x86RawTable rid = some (.pureDet, .ditSafe, [retTy]))
    (hRel : x86RawRel ctx.v4Cfg rid (envGetList env args) [out]) :
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.isaRaw rid args :: rest) env k ⊢
    wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      rest (out :: env) k := by
  have hL : wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.isaRaw rid args :: rest) env k =
      (X86.emp ∗ (∀ₛ outs : List Val,
        ⌜x86RawRel ctx.v4Cfg rid (envGetList env args) outs ∧ outs.length = [retTy].length⌝ -∗
          wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (outs.reverse ++ env) k)) := by
    simp only [wpOps, wpOp]
    have hT : x86V4Arch.rawTable rid = some (.pureDet, .ditSafe, [retTy]) := hTab
    simp only [hT]
    rfl
  rw [hL, X86.emp_sepConj]
  refine X86.Entails.trans (X86.sepForall_elim _ [out]) ?_
  have h1 : (⌜x86RawRel ctx.v4Cfg rid (envGetList env args) [out] ∧ ([out] : List Val).length = [retTy].length⌝ -∗
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest ([out].reverse ++ env) k) ∗ X86.emp ⊢
      wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (out :: env) k :=
    X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.pure_intro ⟨hRel, rfl⟩))
      (X86.sepImp_elim (X86.Entails.refl _))
  simpa only [X86.sepConj_emp] using h1

/-! ## 4. Direct Single-Step `X86.Reaches` Rules for SSE2 Register Instructions -/

theorem step_sse_bitwise_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseBitOp} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseBitwise op dst (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (evalSseBitV4 op (rb.readXmm dst) (rb.readXmm src)))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise,
      X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> cases op <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.evalSseBitwise, evalSseBitV4, X86.readXmmRm128, X86.EvalResult.pure,
    X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip,
    X86Regs.writeXmm, X86Regs.readXmm, ← hrb])

theorem step_sse_packedInt_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SsePackedIntOp} {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.ssePackedInt op dst (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.computePackedInt op (rb.readXmm dst) (rb.readXmm src)))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt,
      X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.evalSsePackedInt, X86.readXmmRm128, X86.EvalResult.pure,
    X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip,
    X86Regs.writeXmm, X86Regs.readXmm, ← hrb])

theorem step_sse_shuffle_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseShuffleOp} {dst src : XmmReg} {imm : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseShuffle op dst (.xmm src) imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.computeSseShuffle op (rb.readXmm src) imm))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.readXmm,
    X86.CpuState.setRip, X86Regs.writeXmm, X86Regs.readXmm, ← hrb])

theorem step_sse_shift_imm_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {op : SseShiftOp} {dst : XmmReg} {imm : BitVec 8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseShiftImm op dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (X86.computeSseShift op (rb.readXmm dst) imm.toNat))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.readXmm,
    X86.CpuState.setRip, X86Regs.writeXmm, X86Regs.readXmm, ← hrb])

theorem step_pmovmskb_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pmovmskb dst src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (X86.computePmovmskbAux (rb.readXmm src) 16 0#64))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.EvalResult.pure, X86.CpuState.writeReg64, X86.CpuState.readXmm,
    X86.CpuState.setRip, X86Regs.writeReg64, X86Regs.readXmm, ← hrb])

theorem step_movd_to_xmm_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdToXmm dst (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (((rb.readReg64 src).truncate 32).zeroExtend 64 |>.zeroExtend 128))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hTr : (s.readReg64 src).extractLsb' 0 32 = (s.readReg64 src).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand,
      X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.readRmOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.EvalResult.pure,
    X86.CpuState.writeXmm, X86.CpuState.setRip,
    X86Regs.writeXmm, X86Regs.readReg64, ← hrb])

theorem step_movq_to_xmm_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqToXmm dst (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst ((rb.readReg64 src).zeroExtend 128))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand,
      X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.readRmOperand, X86.CpuState.readRegSize, X86.EvalResult.pure,
    X86.CpuState.writeXmm, X86.CpuState.readReg64, X86.CpuState.setRip,
    X86Regs.writeXmm, X86Regs.readReg64, ← hrb])

theorem step_movd_from_xmm_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movdFromXmm (.reg dst) src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((((rb.readXmm src).extractLsb' 0 64).truncate 32).zeroExtend 64))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hTr : (s.xmms.get src).extractLsb' 0 32 =
      ((s.xmms.get src).extractLsb' 0 64).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand,
      X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.EvalResult.pure,
      X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.EvalResult.pure,
    X86.CpuState.readXmm, X86.CpuState.setRip,
    X86Regs.writeReg64, X86Regs.readXmm, hTr, ← hrb])

theorem step_movq_from_xmm_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqFromXmm (.reg dst) src, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((rb.readXmm src).extractLsb' 0 64))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand,
      X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.writeRmOperand, X86.CpuState.writeRegSize, X86.EvalResult.pure,
    X86.CpuState.writeReg64, X86.CpuState.readXmm, X86.CpuState.setRip,
    X86Regs.writeReg64, X86Regs.readXmm, ← hrb])

theorem step_movq_xmm_reg_v4 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqXmm (.xmm dst) (.xmm src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst (((rb.readXmm src).extractLsb' 0 64).zeroExtend 128))) := by
  refine X86.reaches_step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovqXmm,
      X86.readXmmRm64, X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.evalMovqXmm, X86.readXmmRm64, X86.EvalResult.pure,
    X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip,
    X86Regs.writeXmm, X86Regs.readXmm, ← hrb])

private theorem packLanes_allOnes_aux (w : Nat) :
    ∀ (k : Nat) (acc : BitVec 128) (i : Nat), i < 128 →
      (X86.packLanes w (fun _ => ~~~(BitVec.ofNat w 0)) k acc).getLsbD i =
        (decide (i < k * w) || acc.getLsbD i)
  | 0, acc, i, _ => by simp [X86.packLanes]
  | k + 1, acc, i, hi => by
      simp only [X86.packLanes]
      rw [packLanes_allOnes_aux w k _ i hi]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.not_false]
      by_cases hlt : i < k * w
      · have hlt2 : i < (k + 1) * w := by rw [Nat.succ_mul]; omega
        simp [hlt, hlt2]
      · by_cases hlt2 : i < (k + 1) * w
        · have hge : k * w ≤ i := Nat.le_of_not_lt hlt
          have hsub : i - k * w < w := by rw [Nat.succ_mul] at hlt2; omega
          have hsub128 : i - k * w < 128 := by omega
          simp [hlt, hlt2, hsub, hsub128, hi]
        · have hnot : ¬(i - k * w < w) := by rw [Nat.succ_mul] at hlt2; omega
          simp [hlt, hlt2, hnot]

/-- `pcmpeq* xmm, xmm` always produces all-ones (`~~~0#128`) regardless of the prior contents of `xmm`. -/
theorem computePackedInt_pcmpeq_self (sz : X86.SseElemSize) (v : BitVec 128) :
    X86.computePackedInt (.pcmpeq sz) v v = ~~~0#128 := by
  have h1 : X86.computePackedInt (.pcmpeq sz) v v =
      X86.packLanes sz.bits (fun _ => ~~~(BitVec.ofNat sz.bits 0)) sz.lanes 0#128 := by
    simp [X86.computePackedInt]
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [packLanes_allOnes_aux sz.bits sz.lanes 0#128 i hi]
  have hProd : sz.lanes * sz.bits = 128 := by cases sz <;> rfl
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_zero, hProd, hi, decide_true, Bool.true_or,
    Bool.not_false, Bool.true_and]

end ProofLib.X86.Lowering

end
