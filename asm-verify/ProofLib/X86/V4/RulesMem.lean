/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.Logic.SepProp
public import ProofLib.X86.SymExec.StepShapes
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-! # x86-64 V4 L0 → L1 Memory, Unaligned SSE, String-Loop, & Stack-Adjust Lifting Rules -/

open ProofLib.V4 X86 AtomSep
open scoped X86.SepNotation

namespace ProofLib.X86.V4

private theorem regFile_get_set_eq (rf : RegFile) (r : Reg64) (v : BitVec 64) : (rf.set r v).get r = v := by cases r <;> rfl
private theorem regFile_get_set_ne (rf : RegFile) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) : (rf.set r v).get r' = rf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
private theorem xmmFile_get_set_eq (xf : XmmRegFile) (r : XmmReg) (v : BitVec 128) : (xf.set r v).get r = v := by cases r <;> rfl
private theorem xmmFile_get_set_ne (xf : XmmRegFile) {r r' : XmmReg} (hne : r' ≠ r) (v : BitVec 128) : (xf.set r v).get r' = xf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
private theorem envGet_cons_zero (x : Val) (env : List Val) : envGet (x :: env) 0 = x := rfl
private theorem evalAddr_baseDisp {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (base : Reg64) (disp : BitVec 64) (n : Nat) :
    X86.evalAddr s (baseDispAddr base disp) n = s.readReg64 base + disp := by simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]
private theorem bv64_and_mask (x : BitVec 64) : x &&& opSizeMask .Q64 = x := by rw [show opSizeMask .Q64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
private theorem bv64_ofNat_add (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat + y.toNat) = x + y := by apply BitVec.eq_of_toNat_eq; simp
private theorem getLsbD63_eq_decide (x : BitVec 64) : x.getLsbD 63 = decide (x.toInt < 0) := by
  rw [show x.getLsbD 63 = x.msb from by simp [BitVec.msb_eq_getLsbD_last], BitVec.msb_eq_toInt]
private theorem slt_zero_eq_getLsbD63 (x : BitVec 64) : x.slt 0#64 = x.getLsbD 63 := by rw [getLsbD63_eq_decide, BitVec.slt]; simp
private theorem parity8_eq_bvPopcnt (b : BitVec 8) : X86.parity8 b = (bvPopcnt b % 2 == 0) := by
  have hall : ∀ i : Fin 256, X86.parity8 (BitVec.ofNat 8 i.val) = (bvPopcnt (BitVec.ofNat 8 i.val) % 2 == 0) := by decide +kernel
  simpa [BitVec.ofNat_toNat] using hall ⟨b.toNat, b.isLt⟩

private theorem x86LocEnv_writeReg64_ne (rb : X86Regs) (r : Reg64) (v : BitVec 64) {l : X86Loc} (hne : l ≠ .gpr r) :
    x86LocEnv (rb.writeReg64 r v) l = x86LocEnv rb l := by
  cases l with
  | gpr r' => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ (fun h => hne (congrArg X86Loc.gpr h))]
  | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl

private theorem x86LocEnv_writeXmm_ne (rb : X86Regs) (x : XmmReg) (v : BitVec 128) {l : X86Loc} (hne : l ≠ .xmm x) :
    x86LocEnv (rb.writeXmm x v) l = x86LocEnv rb l := by
  cases l with
  | gpr _ | ymmHi _ => rfl | flag f => cases f <;> rfl
  | xmm x' => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))]

private theorem x86EnvAgrees_writeReg64 {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees locMap env rb) (dst : Reg64) (v : BitVec 64) {k : Nat} (hk : xs.length + 1 = k := by rfl) :
    x86EnvAgrees (setLocMap (shiftLocMap k locMap) (.gpr dst) 0) (.int .w64 v :: (xs ++ env)) (rb.writeReg64 dst v) := by
  subst hk
  simpa [setLocsMap, List.cons_append] using x86EnvAgrees_update hag (xs := .int .w64 v :: xs) (us := [(.gpr dst, 0)]) (rb' := rb.writeReg64 dst v)
    (fun l w hm => by simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq])
    (fun l hn _ => x86LocEnv_writeReg64_ne rb dst v (fun h => hn 0 (by simp [h])))

private theorem x86EnvAgrees_writeXmm {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees locMap env rb) (dst : XmmReg) (v : BitVec 128) {k : Nat} (hk : xs.length + 1 = k := by rfl) :
    x86EnvAgrees (setLocMap (shiftLocMap k locMap) (.xmm dst) 0) (.v128 v :: (xs ++ env)) (rb.writeXmm dst v) := by
  subst hk
  simpa [setLocsMap, List.cons_append] using x86EnvAgrees_update hag (xs := .v128 v :: xs) (us := [(.xmm dst, 0)]) (rb' := rb.writeXmm dst v)
    (fun l w hm => by simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmmFile_get_set_eq])
    (fun l hn _ => x86LocEnv_writeXmm_ne rb dst v (fun h => hn 0 (by simp [h])))

private theorem read8_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)} (hlen : memBs.length = 1)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read8 addr = memBs.getD 0 0#8 := by
  have h0 := hread 0 (by omega); simp only [BitVec.add_zero] at h0; rw [h0]; cases memBs with | nil => simp at hlen | cons _ _ => rfl

private theorem read32_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)} (hlen : memBs.length = 4)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read32 addr = AsmCore.word32OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read32, AsmCore.word32OfBytesLE]; rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp)]; rfl

private theorem read64_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)} (hlen : memBs.length = 8)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read64 addr = AsmCore.word64OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp), hread 4 (by simp), hread 5 (by simp), hread 6 (by simp), hread 7 (by simp)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (simp only [BitVec.getLsbD_append, List.getElem_cons_zero, List.getElem_cons_succ]
     repeat first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     try first | rfl | (congr 1; omega))

private theorem read128_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)} (hlen : memBs.length = 16)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read128 addr = AsmCore.word128OfBytesLE memBs 0 := by
  have hlo : m.read64 addr = AsmCore.word64OfBytesLE (memBs.take 8) 0 :=
    read64_of_memBs (by simp [hlen]) fun i hi => by simpa [List.getElem_take] using hread i (by simp [hlen] at hi; omega)
  have hhi : m.read64 (addr + 8#64) = AsmCore.word64OfBytesLE (memBs.drop 8) 0 :=
    read64_of_memBs (by simp [hlen]) fun i hi => by
      have ha : addr + 8#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (8 + i) := by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [ha, hread (8 + i) (by simp [hlen] at hi; omega)]; simp [List.getElem_drop]
  have hT : ∀ j, j < 8 → (memBs.take 8).getD j 0#8 = memBs.getD j 0#8 := fun j hj => by simp [List.getD, hj]
  have hD : ∀ j, (memBs.drop 8).getD j 0#8 = memBs.getD (8 + j) 0#8 := fun j => by simp [List.getD, List.getElem?_drop]
  rw [AsmCore.Mem.read128, hlo, hhi]
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, Nat.zero_add,
    hT 0 (by decide), hT 1 (by decide), hT 2 (by decide), hT 3 (by decide), hT 4 (by decide), hT 5 (by decide), hT 6 (by decide), hT 7 (by decide),
    hD 0, hD 1, hD 2, hD 3, hD 4, hD 5, hD 6, hD 7]

private theorem bvInsertBits_low8_eq (old : BitVec 64) (v : BitVec 8) :
    bvInsertBits 0 8 old (v.zeroExtend 64) = (old &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [bvInsertBits_getLsbD 0 8 old (v.zeroExtend 64) hi]
  have hmask : ∀ k : Fin 64, (0xffffffffffffff00#64).getLsbD k.val = decide (8 ≤ k.val) := by decide +kernel
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, Nat.zero_le, true_and, Nat.sub_zero, hi, decide_true, Bool.true_and, hmask ⟨i, hi⟩]
  by_cases hlt : i < 8 <;> simp [hlt, show (8 ≤ i) ↔ ¬ (i < 8) by omega]

private theorem bmod64_neg_iff (x : Int) (hlo : -(2 ^ 64 : Int) ≤ x) (hhi : x < 2 ^ 64) :
    x.bmod (2 ^ 64) < 0 ↔ ((x < 0 ∧ -(2 ^ 63 : Int) ≤ x) ∨ (2 ^ 63 : Int) ≤ x) := by
  by_cases h1 : x < -(2 ^ 63 : Int)
  · rw [show x.bmod (2 ^ 64) = x + 2 ^ 64 from by rw [Int.bmod_def]; omega]; omega
  · by_cases h2 : (2 ^ 63 : Int) ≤ x
    · rw [show x.bmod (2 ^ 64) = x - 2 ^ 64 from by rw [Int.bmod_def]; omega]; omega
    · rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega

private theorem subS_ovf_eq (a b : BitVec 64) :
    ((a.getLsbD 63 != b.getLsbD 63) && ((a - b).getLsbD 63 != a.getLsbD 63)) = evalOvfPred .subS .w64 a b := by
  have := a.toInt_lt; have := a.le_toInt; have := b.toInt_lt; have := b.le_toInt; apply Bool.eq_iff_iff.mpr
  simp only [getLsbD63_eq_decide, evalOvfPred, W.bits, BitVec.toInt_sub, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq,
    bmod64_neg_iff (a.toInt - b.toInt) (by omega) (by omega)]; omega

private theorem addS_ovf_eq (a b : BitVec 64) :
    ((a.getLsbD 63 == b.getLsbD 63) && ((a + b).getLsbD 63 != a.getLsbD 63)) = evalOvfPred .addS .w64 a b := by
  have := a.toInt_lt; have := a.le_toInt; have := b.toInt_lt; have := b.le_toInt; apply Bool.eq_iff_iff.mpr
  simp only [getLsbD63_eq_decide, evalOvfPred, W.bits, BitVec.toInt_add, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq,
    bmod64_neg_iff (a.toInt + b.toInt) (by omega) (by omega)]; omega

private theorem reaches_strip_agreeExcept {cfg : RunCfg} {pc nextPc : BitVec 64} {P R : X86.SepProp} {rb' : X86Regs}
    (h : Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ (∃ₛ rbF, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbF⌝ ∗ regsOwn rbF) ∗ R)) :
    Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ R) := by
  apply reaches_conseq X86.Entails.rfl _ h; intro pc'; apply X86.sepConj_mono_right; apply X86.sepConj_mono_left
  apply X86.sepExists_elim; intro rbF; apply X86.pure_sepConj_elim_left; intro hag; rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem ptsTo_to_wpWritable {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    X86.ptsTo a .full bs ⊢ wpWritable x86IpmLogic a n := by
  change X86.ptsTo a .full bs ⊢ X86.ptsToUninit a n ∨ₛ ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ X86.ptsTo a .full oldBs
  exact X86.Entails.trans (X86.pure_sepConj_intro_left h X86.Entails.rfl)
    (X86.Entails.trans (X86.sepExists_intro (fun oldBs => ⌜oldBs.length = n⌝ ∗ X86.ptsTo a .full oldBs) bs) (X86.sepOr_intro_right _ _))

private theorem step_mem_write_uninit_det {cfg : RunCfg} {pc nextPc addr : BitVec 64} {n : Nat}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hn : bsNew.length = n) (hbound : n ≤ 2 ^ 64)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.mem.canWrite addr n = true →
      (let res := X86.execInstPure inst bs.length s
       res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem.writeBytes addr bsNew ∧
       res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr n) (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo addr .full bsNew) := by
  subst hn
  exact reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec (fun s h1 h2 h3 h4 => by
    have ⟨a1, a2, a3, am, a4, a5, a6, a7, a8⟩ := heval s h1 h2 h3 h4
    exact ⟨a1, a2, a3, fun a => am ▸ mem_writeBytes_perm s.mem addr bsNew a, fun a => am ▸ mem_writeBytes_anon s.mem addr bsNew a,
      fun i hi => am ▸ mem_writeBytes_in s.mem addr bsNew hbound i hi, fun a ho => am ▸ mem_writeBytes_cells_out s.mem addr bsNew hbound ho, a4, a5, a6, a7, a8⟩) hdet hnoHi32 hnoLdmxcsr)

private theorem wpOp_load_x86_elim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load w vAddr) env k ⊢
      (A.emitLeak ctx.lm (.memRead (envGet env vAddr).as64 w) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ ∗
            X86.ptsTo (envGet env vAddr).as64 dq memBs ∗ (X86.ptsTo (envGet env vAddr).as64 dq memBs -∗ k (Val.decodeLE w memBs :: env))) ∨ₛ
           (X86.ptsToUninit (envGet env vAddr).as64 w.bytes ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ -∗ X86.ptsTo (envGet env vAddr).as64 .full memBs -∗ k (Val.decodeLE w memBs :: env)))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; exact X86.Entails.refl _
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)

private theorem wpOp_load_x86_intro {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    (A.emitLeak ctx.lm (.memRead (envGet env vAddr).as64 w) ∗
        ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ ∗
          X86.ptsTo (envGet env vAddr).as64 dq memBs ∗ (X86.ptsTo (envGet env vAddr).as64 dq memBs -∗ k (Val.decodeLE w memBs :: env))) ∨ₛ
         (X86.ptsToUninit (envGet env vAddr).as64 w.bytes ∗
          ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ -∗ X86.ptsTo (envGet env vAddr).as64 .full memBs -∗ k (Val.decodeLE w memBs :: env)))) ⊢
      wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load w vAddr) env k := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; exact X86.Entails.refl _

private theorem wpOp_store_x86 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr vVal : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.store w vAddr vVal) env k =
      (A.emitLeak ctx.lm (.memWrite (envGet env vAddr).as64 w) ∗ |==> (wpWritable x86IpmLogic (envGet env vAddr).as64 w.bytes ∗
        (X86.ptsTo (envGet env vAddr).as64 .full (Val.encodeLE w (envGet env vVal)) -∗ k env))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; rfl
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl

public section
/-! ## 1. Scalar Memory Loads & Stores (`[base + disp]`) -/
/-- Effective address computation `[base + disp]` in V4 L1 SSA IR (pushes `disp`, then `base + disp`). -/
@[expose] def baseDispOps (disp : BitVec 64) (vBase : VarId) : List Op := [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0]]
end

private theorem wpOps_baseDisp {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {locMap : X86LocMap} {rb : X86Regs} {env : List Val} {base : Reg64} {vBase : VarId}
    (hag : x86EnvAgrees locMap env rb) (hBase : locMap (.gpr base) = some vBase) (disp : BitVec 64) (rest : List Op) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (baseDispOps disp vBase ++ rest) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) k := by
  have hV := x86EnvAgrees_lookup_gpr hag hBase
  simp only [baseDispOps, List.cons_append, List.nil_append, wpOps, wpOp, Bool.false_eq_true, ↓reduceIte, envGetList, List.map, envGet_cons_succ, hV, evalCorePureOp, argAt, evalBinOp, Val.asInt]; rfl

private theorem lift_baseDisp_load_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base : Reg64} {locMap locMap' : X86LocMap} {vBase : VarId} {mw : MemW} {tail : List Op} {inst : Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hBase : locMap (.gpr base) = some vBase)
    (hBody : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (memBs : List (BitVec 8)), x86EnvAgrees locMap env rb → memBs.length = mw.bytes →
      ∃ rb' env',
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.mem.canRead (s.readReg64 base + disp) mw.bytes = true →
          (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (s.readReg64 base + disp + BitVec.ofNat 64 i) = memBs[i]'hi) →
          (let res := X86.execInstPure inst bs.length s
           res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ X86Regs.ofState res.state = rb' ∧
           res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)) ∧
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail (Val.decodeLE mw memBs :: .int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) k ⊢ k env') ∧
        x86EnvAgrees locMap' env' rb')
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap' (baseDispOps disp vBase ++ (.load mw 0 :: tail)) := by
  intro rb env k _; apply l1_start; intro hag; rw [wpOps_baseDisp ctx hag hBase, wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_x86_elim ctx _ _ _ _)))) ?_
  simp only [envGet_cons_zero, Val.as64]
  apply reaches_lift_load; intro dq memBs hlen; obtain ⟨rb', env', hev, hk, hag'⟩ := hBody rb env k memBs hag hlen
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb', env', ?_, hk, hag', rfl⟩
  exact reaches_strip_agreeExcept (X86.Reaches.step_mem_read (rb' := rb') hext hpos hle15 hdec (fun s h1 h2 h3 h4 h5 =>
    hev s h1 h2 h3 (by rw [← hlen]; subst h3; exact h4) (by subst h3; exact h5)) hdet hnoHi32 hnoLdmxcsr)

private theorem lift_baseDisp_store_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base : Reg64} {locMap : X86LocMap} {vBase : VarId} {mw : MemW} {pre : List Op} {vAddr vVal : VarId} {inst : Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hBase : locMap (.gpr base) = some vBase)
    (hBody : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp), x86EnvAgrees locMap env rb →
      ∃ xs vStore,
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (pre ++ [.store mw vAddr vVal]) (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) k =
          (A.emitLeak ctx.lm (.memWrite (rb.readReg64 base + disp) mw) ∗ |==> (wpWritable x86IpmLogic (rb.readReg64 base + disp) mw.bytes ∗
           (X86.ptsTo (rb.readReg64 base + disp) .full (Val.encodeLE mw vStore) -∗ k (xs ++ env)))) ∧
        xs.length = pre.length + 2 ∧
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.mem.canWrite (s.readReg64 base + disp) mw.bytes = true →
          (let res := X86.execInstPure inst bs.length s
           res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ X86Regs.ofState res.state = rb ∧
           res.state.mem = s.mem.writeBytes (s.readReg64 base + disp) (Val.encodeLE mw vStore) ∧ res.state.fsBase = s.fsBase ∧
           res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (shiftLocMap (pre.length + 2) locMap) (baseDispOps disp vBase ++ (pre ++ [.store mw vAddr vVal])) := by
  intro rb env k _; apply l1_start; intro hag; rw [wpOps_baseDisp ctx hag hBase]
  obtain ⟨xs, vStore, hwp, hxsLen, hev⟩ := hBody rb env k hag; rw [hwp]
  refine reaches_lift_store (bsNew := Val.encodeLE mw vStore) (rb' := rb)
    (step_mem_write_uninit_det (rb' := rb) hext hpos hle15 hdec (Val.encodeLE_length mw vStore) (by cases mw <;> decide)
      (fun s h1 h2 h3 h4 => by subst h3; exact hev s h1 h2 rfl h4) hdet hnoHi32 hnoLdmxcsr)
    (by simpa [hxsLen] using x86EnvAgrees_push_list hag xs) rfl

public section

/-- L1 op sequence for `mov dst64, [base + disp]`. -/
@[expose] def load64Ops (disp : BitVec 64) (vBase : VarId) : List Op := baseDispOps disp vBase ++ [.load .w64 0]
/-- L0 → L1 lifting rule for 64-bit scalar memory load (`mov dst64, [base + disp]`). -/
theorem l1_rule_load64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr dst) 0) (load64Ops disp vBase) := by
  refine lift_baseDisp_load_step ctx (mw := .w64) (tail := []) hext hpos hle15 hdec hBase ?_
  intro rb env k memBs hag hlen; let v := AsmCore.word64OfBytesLE memBs 0
  refine ⟨rb.writeReg64 dst v, .int .w64 v :: ([.int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env), ?_, X86.Entails.rfl, x86EnvAgrees_writeReg64 hag dst v⟩
  intro s hrun hrip hrb hcan hread; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, X86.writeRmOperand, CpuState.writeRegSize, evalAddr_baseDisp, hcan, read64_of_memBs hlen hread, EvalResult.pure, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, v])

/-- L1 op sequence for 32-bit zero-extending scalar load (`mov dst32, [base + disp]`). -/
@[expose] def load32ZextOps (disp : BitVec 64) (vBase : VarId) : List Op := baseDispOps disp vBase ++ [.load .w32 0, .pure (.zext .w32 .w64) [0]]
/-- L0 → L1 lifting rule for 32-bit zero-extending memory load (`mov dst32, [base + disp]`). -/
theorem l1_rule_load32_zext {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (load32ZextOps disp vBase) := by
  refine lift_baseDisp_load_step ctx (mw := .w32) (tail := [.pure (.zext .w32 .w64) [0]]) hext hpos hle15 hdec hBase ?_
  intro rb env k memBs hag hlen; let v32 := AsmCore.word32OfBytesLE memBs 0; let v64 := v32.zeroExtend 64
  refine ⟨rb.writeReg64 dst v64, .int .w64 v64 :: ([.int .w32 v32, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env),
    ?_, by simp only [wpOps, wpOp, envGetList, List.map, envGet_cons_zero, evalCorePureOp, argAt, Val.decodeLE, Val.asInt, ↓reduceDIte]; exact X86.Entails.rfl, x86EnvAgrees_writeReg64 hag dst v64⟩
  intro s hrun hrip hrb hcan hread; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, X86.writeRmOperand, CpuState.writeRegSize, evalAddr_baseDisp, hcan, read32_of_memBs hlen hread, EvalResult.pure, CpuState.setRip, CpuState.writeReg32, X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, v32, v64])

/-- L1 op sequence for low-byte 8-bit load preserving upper 56 bits (`mov al/r8, [base + disp]`). -/
@[expose] def load8LowOps (disp : BitVec 64) (vBase vDst : VarId) : List Op :=
  baseDispOps disp vBase ++ [.load .w8 0, .pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [vDst + 4, 0]]
/-- L0 → L1 lifting rule for low-byte 8-bit memory load (`mov al/r8, [base + disp]`). -/
theorem l1_rule_load8_low {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst : Reg8} {base : Reg64} {locMap : X86LocMap} {vBase vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hLow : dst.isHigh = false)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.mem (baseDispAddr base disp)), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hDst : locMap (.gpr dst.toReg64) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 5 locMap) (.gpr dst.toReg64) 0) (load8LowOps disp vBase vDst) := by
  refine lift_baseDisp_load_step ctx (mw := .w8) (tail := [.pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [vDst + 4, 0]]) hext hpos hle15 hdec hBase ?_
  intro rb env k memBs hag hlen; have hDstV := x86EnvAgrees_lookup_gpr hag hDst
  let b := memBs.getD 0 0#8; let merged := bvInsertBits 0 8 (rb.readReg64 dst.toReg64) (b.zeroExtend 64)
  refine ⟨rb.writeReg64 dst.toReg64 merged, .int .w64 merged :: ([.int .w64 (b.zeroExtend 64), .int .w8 b, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env),
    ?_, by simp only [wpOps, wpOp, envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hDstV, evalCorePureOp, argAt, Val.decodeLE, Val.asInt, ↓reduceDIte]; exact X86.Entails.rfl, x86EnvAgrees_writeReg64 hag dst.toReg64 merged⟩
  intro s hrun hrip hrb hcan hread; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize, X86.writeRmOperand, evalAddr_baseDisp, hcan, read8_of_memBs hlen hread, EvalResult.pure, CpuState.setRip, CpuState.writeReg8, hLow, X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64, b, merged, bvInsertBits_low8_eq, hrun, hrip])

/-- L1 op sequence for `movzx dst32, byte [base + disp]`. -/
@[expose] def movzxR32Mem8Ops (disp : BitVec 64) (vBase : VarId) : List Op := baseDispOps disp vBase ++ [.load .w8 0, .pure (.zext .w8 .w64) [0]]
/-- L0 → L1 lifting rule for zero-extending byte load (`movzx eax/r32, byte [base + disp]`). -/
theorem l1_rule_movzx_r32_mem8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (movzxR32Mem8Ops disp vBase) := by
  refine lift_baseDisp_load_step ctx (mw := .w8) (tail := [.pure (.zext .w8 .w64) [0]]) hext hpos hle15 hdec hBase ?_
  intro rb env k memBs hag hlen; let b := memBs.getD 0 0#8; let v64 := b.zeroExtend 64
  refine ⟨rb.writeReg64 dst v64, .int .w64 v64 :: ([.int .w8 b, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env),
    ?_, by simp only [wpOps, wpOp, envGetList, List.map, envGet_cons_zero, evalCorePureOp, argAt, Val.decodeLE, Val.asInt, ↓reduceDIte]; exact X86.Entails.rfl, x86EnvAgrees_writeReg64 hag dst v64⟩
  intro s hrun hrip hrb hcan hread; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, evalAddr_baseDisp, hcan, read8_of_memBs hlen hread, EvalResult.pure, CpuState.setRip, CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, b, v64])

/-- L1 op sequence for 64-bit scalar memory store (`mov [base + disp], src64`). -/
@[expose] def store64Ops (disp : BitVec 64) (vBase vSrc : VarId) : List Op := baseDispOps disp vBase ++ [.store .w64 0 (vSrc + 2)]
/-- L0 → L1 lifting rule for 64-bit scalar memory store (`mov [base + disp], src64`). -/
theorem l1_rule_store64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base src : Reg64} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.reg src), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftLocMap 2 locMap) (store64Ops disp vBase vSrc) := by
  refine lift_baseDisp_store_step ctx (mw := .w64) (pre := []) (vAddr := 0) (vVal := vSrc + 2) hext hpos hle15 hdec hBase ?_
  intro rb env k hag; have hSrcV := x86EnvAgrees_lookup_gpr hag hSrc
  refine ⟨[.int .w64 (rb.readReg64 base + disp), .int .w64 disp], .int .w64 (rb.readReg64 src),
    by rw [List.nil_append, wpOps, wpOp_store_x86]; simp only [envGet_cons_zero, envGet_cons_succ, hSrcV, Val.as64, wpOps]; rfl, rfl, ?_⟩
  intro s hrun hrip hrb hcan; subst hrb; simp only [CpuState.readReg64, MemW.bytes] at hcan
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize, evalAddr_baseDisp, hcan, CpuState.readRegSize, CpuState.readReg64, EvalResult.pure, CpuState.setRip, CpuState.setMem, mem_write64_eq_writeBytes, Val.encodeLE, X86Regs.ofState, X86Regs.readReg64, hrun, hrip])

/-- L1 op sequence for 32-bit scalar memory store (`mov [base + disp], src32`). -/
@[expose] def store32Ops (disp : BitVec 64) (vBase vSrc : VarId) : List Op := baseDispOps disp vBase ++ [.pure (.trunc .w64 .w32) [vSrc + 2], .store .w32 1 0]
/-- L0 → L1 lifting rule for 32-bit scalar memory store (`mov [base + disp], src32`). -/
theorem l1_rule_store32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base src : Reg64} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftLocMap 3 locMap) (store32Ops disp vBase vSrc) := by
  refine lift_baseDisp_store_step ctx (mw := .w32) (pre := [.pure (.trunc .w64 .w32) [vSrc + 2]]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hBase ?_
  intro rb env k hag; have hSrcV := x86EnvAgrees_lookup_gpr hag hSrc; let v32 := (rb.readReg64 src).truncate 32
  refine ⟨[.int .w32 v32, .int .w64 (rb.readReg64 base + disp), .int .w64 disp], .int .w32 v32,
    by rw [List.singleton_append, wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl, wpOps, wpOp_store_x86]; simp only [envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hSrcV, evalCorePureOp, argAt, Val.asInt, Val.as64, ↓reduceDIte, wpOps]; rfl, rfl, ?_⟩
  intro s hrun hrip hrb hcan; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize, evalAddr_baseDisp, hcan, CpuState.readRegSize, CpuState.readReg32, EvalResult.pure, CpuState.setRip, CpuState.setMem, mem_write32_eq_writeBytes, Val.encodeLE, Val.asInt, X86Regs.ofState, X86Regs.readReg64, v32, hrun, hrip])

/-- L1 op sequence for 8-bit low-byte memory store (`mov [base + disp], src8`). -/
@[expose] def store8Ops (disp : BitVec 64) (vBase vSrc : VarId) : List Op := baseDispOps disp vBase ++ [.pure (.trunc .w64 .w8) [vSrc + 2], .store .w8 1 0]
/-- L0 → L1 lifting rule for low-byte 8-bit memory store (`mov [base + disp], src8`). -/
theorem l1_rule_store8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base : Reg64} {src : Reg8} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hLow : src.isHigh = false)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddr base disp)) (.reg8 src), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftLocMap 3 locMap) (store8Ops disp vBase vSrc) := by
  refine lift_baseDisp_store_step ctx (mw := .w8) (pre := [.pure (.trunc .w64 .w8) [vSrc + 2]]) (vAddr := 1) (vVal := 0) hext hpos hle15 hdec hBase ?_
  intro rb env k hag; have hSrcV := x86EnvAgrees_lookup_gpr hag hSrc; let b := (rb.readReg64 src.toReg64).truncate 8
  refine ⟨[.int .w8 b, .int .w64 (rb.readReg64 base + disp), .int .w64 disp], .int .w8 b,
    by rw [List.singleton_append, wpOps, wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl, wpOps, wpOp_store_x86]; simp only [envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hSrcV, evalCorePureOp, argAt, Val.asInt, Val.as64, ↓reduceDIte, wpOps]; rfl, rfl, ?_⟩
  intro s hrun hrip hrb hcan; subst hrb
  have hextr : (s.regs.get src.toReg64).extractLsb' 0 8 = b := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [b, X86Regs.readReg64, X86Regs.ofState, hi]
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand, X86.writeOpSize, evalAddr_baseDisp, hcan, CpuState.readReg8, hLow, EvalResult.pure, CpuState.setRip, CpuState.setMem, Val.encodeLE, Val.asInt, X86Regs.ofState, hextr, show s.mem.write8 (s.readReg64 base + disp) b = s.mem.writeBytes (s.readReg64 base + disp) [b] from rfl, hrun, hrip])

/-! ## 2. Unaligned 128-bit SSE (`movdqu` / `movups`, zero `align16` `Op.assert`) -/

/-- L1 op sequence for unaligned 128-bit SSE load (`movdqu`/`movups xmm, [base + disp]`). -/
@[expose] def sseLoad128UnalignedOps (disp : BitVec 64) (vBase : VarId) : List Op := baseDispOps disp vBase ++ [.load .w128 0]
/-- L0 → L1 lifting rule for unaligned 128-bit SSE load (`movdqu`/`movups xmm, [base + disp]`). -/
theorem l1_rule_sse_load128_unaligned {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {kind : SseMoveKind} {dst : XmmReg} {base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hkind : kind = .movdqu ∨ kind = .movups)
    (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 3 locMap) (.xmm dst) 0) (sseLoad128UnalignedOps disp vBase) := by
  refine lift_baseDisp_load_step ctx (mw := .w128) (tail := []) hext hpos hle15 hdec hBase ?_
  intro rb env k memBs hag hlen; let v := AsmCore.word128OfBytesLE memBs 0
  refine ⟨rb.writeXmm dst v, .v128 v :: ([.int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env), ?_, X86.Entails.rfl, x86EnvAgrees_writeXmm hag dst v⟩
  intro s hrun hrip hrb hcan hread; subst hrb; have hunal : (kind == .movaps || kind == .movdqa) = false := by rcases hkind with rfl | rfl <;> rfl
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, X86.readXmmRm128, X86.readMem128, hunal, evalAddr_baseDisp, hcan, read128_of_memBs hlen hread, EvalResult.pure, CpuState.setRip, CpuState.writeXmm, X86Regs.ofState, X86Regs.writeXmm, hrun, hrip, v])

/-- L1 op sequence for unaligned 128-bit SSE store (`movdqu`/`movups [base + disp], xmm`). -/
@[expose] def sseStore128UnalignedOps (disp : BitVec 64) (vBase vSrc : VarId) : List Op := baseDispOps disp vBase ++ [.store .w128 0 (vSrc + 2)]
/-- L0 → L1 lifting rule for unaligned 128-bit SSE store (`movdqu`/`movups [base + disp], xmm`). -/
theorem l1_rule_sse_store128_unaligned {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {kind : SseMoveKind} {base : Reg64} {src : XmmReg} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hkind : kind = .movdqu ∨ kind = .movups)
    (hdec : X86.decode bs = some (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src), bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftLocMap 2 locMap) (sseStore128UnalignedOps disp vBase vSrc) := by
  refine lift_baseDisp_store_step ctx (mw := .w128) (pre := []) (vAddr := 0) (vVal := vSrc + 2) hext hpos hle15 hdec hBase ?_
  intro rb env k hag; have hSrcV := x86EnvAgrees_lookup_xmm hag hSrc
  refine ⟨[.int .w64 (rb.readReg64 base + disp), .int .w64 disp], .v128 (rb.readXmm src),
    by rw [List.nil_append, wpOps, wpOp_store_x86]; simp only [envGet_cons_zero, envGet_cons_succ, hSrcV, Val.as64, wpOps]; rfl, rfl, ?_⟩
  intro s hrun hrip hrb hcan; subst hrb; have hunal : (kind == .movaps || kind == .movdqa) = false := by rcases hkind with rfl | rfl <;> rfl
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, X86.readXmmRm128, X86.writeMem128, hunal, evalAddr_baseDisp, hcan, CpuState.readXmm, EvalResult.pure, CpuState.setRip, CpuState.setMem, mem_write128_eq_writeBytes, Val.encodeLE, X86Regs.ofState, X86Regs.readXmm, hrun, hrip])

/-! ## 3. Self-Looping String Ops (`rep movsb`, `rep stosq`) -/

/-- Exact 2-byte machine encoding of `rep movsb` (`F3 A4`). -/
@[expose] def repMovsbBytes : List (BitVec 8) := [0xF3#8, 0xA4#8]
/-- Decode lemma for `rep movsb`. -/
theorem decode_repMovsbBytes : X86.decode repMovsbBytes = some (.movs .B8 .rep, 2) := by decide
/-- L0 → L1 zero-count exit rule for `rep movsb` (`rcx = 0` → `pc + 2`, zero L1 ops).
    Gated on `ctx.lm = .erased` because `rep movsb` emits `.nonDit [0, dfBit]` in `X86.stepEffects`. -/
theorem l1_rule_rep_movsb_zero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} (hext : ctx.runCfg.prog.externAt? pc = none) :
    X86L1StepSimG ctx (X86.codeAt pc repMovsbBytes) pc (fun rb _ => rb.readReg64 .rcx = 0#64) (fun pc' _ _ => pc' = pc + 2#64) locMap locMap [] := by
  have _ := hlm
  intro rb env k hrcx; apply l1_start; intro hag; simp only [wpOps]; refine reaches_lift_det ?_ hag rfl
  apply X86.Reaches.step_pure_det hext (by decide) (by decide) (by simpa [repMovsbBytes] using decode_repMovsbBytes); intro s hrun hrip hrb; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [repMovsbBytes, show (RepPrefix.rep != RepPrefix.none) = true from rfl, show s.readReg64 .rcx = 0#64 from hrcx, EvalResult.pure, CpuState.setRip, hrun, hrip, X86Regs.ofState])

/-- L1 op sequence for one `rep movsb` iteration (`DF = 0`, `rcx ≠ 0`). -/
@[expose] def repMovsbStepOps (vRsi vRdi vRcx : VarId) : List Op :=
  [.load .w8 vRsi, .store .w8 (vRdi + 1) 0, .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [vRsi + 2, 0], .pure (.bin .add .w64) [vRdi + 3, 1], .pure (.bin .sub .w64) [vRcx + 4, 2]]
/-- Post-state location map after one `rep movsb` iteration. -/
@[expose] def repMovsbStepLocMap (locMap : X86LocMap) : X86LocMap := setLocsMap (shiftLocMap 5 locMap) [(.gpr .rsi, 2), (.gpr .rdi, 1), (.gpr .rcx, 0)]
/-- L0 → L1 single-iteration self-loop rule for `rep movsb` (`DF = 0`, `rcx ≠ 0`).
    Gated on `ctx.lm = .erased` because `rep movsb` emits `.nonDit [rcx, dfBit, val]` in `X86.stepEffects`. -/
theorem l1_rule_rep_movsb_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} {vRsi vRdi vRcx : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hRsi : locMap (.gpr .rsi) = some vRsi) (hRdi : locMap (.gpr .rdi) = some vRdi) (hRcx : locMap (.gpr .rcx) = some vRcx)
    (rb : X86Regs) (env : List Val) (q : Dfrac) (val oldDst : BitVec 8) (k : List Val → X86.SepProp) (F : X86.SepProp) (hdf : rb.rflags.df = false) (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi; let rdi := rb.readReg64 .rdi; let rcx' := rb.readReg64 .rcx - 1#64
    let nextPc := if rcx' == 0#64 then pc + 2#64 else pc
    let env' := [.int .w64 rcx', .int .w64 (rdi + 1#64), .int .w64 (rsi + 1#64), .int .w64 1#64, .int .w8 val] ++ env
    (X86.Reaches ctx.runCfg pc (X86.codeAt pc repMovsbBytes ∗ x86StateRel A ctx.lm locMap env rb (ptsToU8 rsi q val ∗ ptsToU8 rdi .full oldDst) F)
      (fun pc' => X86.codeAt pc repMovsbBytes ∗ ∃ₛ rb' : X86Regs, ⌜pc' = nextPc⌝ ∗ x86StateRel A ctx.lm (repMovsbStepLocMap locMap) env' rb' (ptsToU8 rsi q val ∗ ptsToU8 rdi .full val) F)) ∧
    (x86EnvAgrees locMap env rb →
      (A.emitLeak ctx.lm (.memRead rsi .w8) ∗ A.emitLeak ctx.lm (.memWrite rdi .w8) ∗ ptsToU8 rsi q val ∗ ptsToU8 rdi .full oldDst ∗ ((ptsToU8 rsi q val ∗ ptsToU8 rdi .full val) -∗ k env')) ⊢
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (repMovsbStepOps vRsi vRdi vRcx) env k) := by
  have _ := hlm
  intro rsi rdi rcx' nextPc env'; let rb' := ((rb.writeReg64 .rsi (rsi + 1#64)).writeReg64 .rdi (rdi + 1#64)).writeReg64 .rcx rcx'
  constructor
  · simp only [x86StateRel]; apply reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl); apply l1_start; intro hag
    have hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc repMovsbBytes ∗ X86.regsOwn rb ∗ (X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [oldDst]))
        (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ (X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val])) := by
      refine reaches_strip_agreeExcept (X86.Reaches.step_mem_read_write_ptsTo (cfg := ctx.runCfg) (pc := pc) (nextPc := nextPc)
        (readAddr := rsi) (writeAddr := rdi) (bs := repMovsbBytes) (inst := .movs .B8 .rep) (rb := rb) (rb' := rb')
        (q := q) (readBs := [val]) (bsOld := [oldDst]) (bsNew := [val]) (ug := 0#16) (uf := RFlagsMask.none)
        hext (by decide) (by decide) (by simpa [repMovsbBytes] using decode_repMovsbBytes) rfl ?_)
      intro s hrun hrip hrb hcanR hreadR _ hcanW _; subst hrb; simp only [X86Regs.ofState, X86Regs.readReg64, List.length_singleton, rsi, rdi] at hdf hcanR hcanW hreadR
      have htrunc : (val.zeroExtend 64).truncate 8 = val := by simp
      have hrcxNe : (s.regs.get .rcx == 0#64) = false := by simpa [X86Regs.readReg64, X86Regs.ofState] using hrcx
      have hrcxMid : ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).get .rcx = s.regs.get .rcx := by rw [regFile_get_set_ne _ (by decide), regFile_get_set_ne _ (by decide)]
      have hread8 : s.mem.read8 (s.regs.get .rsi) = val := by simpa using hreadR 0 (by decide)
      have hw : s.mem.write8 (s.regs.get .rdi) val = s.mem.writeBytes (s.regs.get .rdi) [val] := rfl
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [repMovsbBytes, List.length_cons, List.length_nil, show (RepPrefix.rep != RepPrefix.none) = true from rfl,
        CpuState.readReg64, hrcxNe, Bool.and_false, Bool.false_eq_true, ↓reduceIte, X86.readOpSize, X86.writeOpSize, OpSize.bytes, hcanR, hcanW, Bool.not_true,
        hread8, htrunc, X86.stringStepDelta, hdf, hw, EvalResult.pure, CpuState.setRip, CpuState.setMem, CpuState.writeReg64, X86Regs.ofState, hrcxMid, hrip])
      exact ⟨hrun, rfl, by simp [rb', rcx', rsi, rdi, X86Regs.writeReg64, X86Regs.readReg64, X86Regs.ofState], fun a => mem_writeBytes_perm s.mem _ [val] a,
        fun a => mem_writeBytes_anon s.mem _ [val] a, fun i hi => mem_writeBytes_in s.mem _ [val] (by simp) i hi, fun _ ho => mem_writeBytes_cells_out s.mem _ [val] (by simp) ho,
        trivial, trivial, trivial, trivial, trivial⟩
    have hag' : x86EnvAgrees (repMovsbStepLocMap locMap) env' rb' := by
      apply x86EnvAgrees_update hag (xs := [.int .w64 rcx', .int .w64 (rdi + 1#64), .int .w64 (rsi + 1#64), .int .w64 1#64, .int .w8 val])
      · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [envGet, rb', x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq, regFile_get_set_ne]
      · intro l hn _; rw [x86LocEnv_writeReg64_ne _ .rcx _ (fun h => hn 0 (by simp [h])), x86LocEnv_writeReg64_ne _ .rdi _ (fun h => hn 1 (by simp [h])), x86LocEnv_writeReg64_ne _ .rsi _ (fun h => hn 2 (by simp [h]))]
    have hdup : X86.codeAt pc repMovsbBytes ⊢ X86.codeAt pc repMovsbBytes ∗ X86.codeAt pc repMovsbBytes := X86.extract_pers X86.Entails.rfl
    apply reaches_conseq (by apply X86.Entails.trans (X86.sepConj_mono_left _ hdup); simp only [ptsToU8]; sep_perm) _ (reaches_frame (X86.codeAt pc repMovsbBytes ∗ A.ditInv ctx.lm ∗ F) hstep)
    intro pc'; apply X86.Entails.trans (by sep_perm); apply X86.pure_sepConj_elim_left; intro hpc
    have hfront : (X86.regsOwn rb' ∗ X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val] ∗ X86.codeAt pc repMovsbBytes ∗ A.ditInv ctx.lm ∗ F) ⊢
        (X86.codeAt pc repMovsbBytes ∗ (X86.regsOwn rb' ∗ X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val] ∗ A.ditInv ctx.lm ∗ F)) := by sep_perm
    refine X86.Entails.trans hfront (X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb')))
    apply X86.pure_sepConj_intro_left hpc; simp only [x86EnvMatch, ptsToU8]; exact X86.Entails.trans (X86.pure_sepConj_intro_left hag' X86.Entails.rfl) (by sep_perm)
  · intro hag; have hRsiV := x86EnvAgrees_lookup_gpr hag hRsi; have hRdiV := x86EnvAgrees_lookup_gpr hag hRdi; have hRcxV := x86EnvAgrees_lookup_gpr hag hRcx
    rw [repMovsbStepOps, wpOps]
    refine X86.Entails.trans ?_ (wpOp_load_x86_intro ctx _ _ _ _); simp only [hRsiV, Val.as64, MemW.bytes]
    apply X86.sepConj_mono_right _; refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ _); refine X86.Entails.trans ?_ (X86.sepExists_intro _ q); refine X86.Entails.trans ?_ (X86.sepExists_intro _ [val]); apply X86.pure_sepConj_intro_left rfl
    have h1 : (A.emitLeak ctx.lm (.memWrite rdi .w8) ∗ ptsToU8 rsi q val ∗ ptsToU8 rdi .full oldDst ∗ ((ptsToU8 rsi q val ∗ ptsToU8 rdi .full val) -∗ k env')) ⊢
        (X86.ptsTo rsi q [val] ∗ (A.emitLeak ctx.lm (.memWrite rdi .w8) ∗ X86.ptsTo rdi .full [oldDst] ∗ ((X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) -∗ k env'))) := by simp only [ptsToU8]; sep_perm
    refine X86.Entails.trans h1 (X86.sepConj_mono_right _ (X86.sepImp_intro ?_))
    rw [wpOps, wpOp_store_x86]; simp only [envGet_cons_zero, envGet_cons_succ, hRdiV, Val.decodeLE, Val.as64, Val.encodeLE, Val.asInt, MemW.bytes, ↓reduceDIte]
    have h2 : ((A.emitLeak ctx.lm (.memWrite rdi .w8) ∗ X86.ptsTo rdi .full [oldDst] ∗ ((X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) -∗ k env')) ∗ X86.ptsTo rsi q [val]) ⊢
        (A.emitLeak ctx.lm (.memWrite rdi .w8) ∗ X86.ptsTo rdi .full [oldDst] ∗ (X86.ptsTo rsi q [val] ∗ ((X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) -∗ k env'))) := by sep_perm
    refine X86.Entails.trans h2 (X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.bupd_intro _)))
    refine X86.Entails.trans (X86.sepConj_mono_left _ (ptsTo_to_wpWritable rfl)) (X86.sepConj_mono_right _ (X86.sepImp_intro ?_))
    simp only [wpOps, wpOp, Bool.false_eq_true, ↓reduceIte, envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hRsiV, hRdiV, hRcxV, evalCorePureOp, argAt, evalBinOp, Val.asInt, ↓reduceDIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
    exact X86.Entails.trans (by sep_perm) (X86.sepImp_mp (X86.ptsTo rsi q [val] ∗ X86.ptsTo rdi .full [val]) (k env'))

/-- Exact 3-byte machine encoding of `rep stosq` (`F3 48 AB`). -/
@[expose] def repStosqBytes : List (BitVec 8) := [0xF3#8, 0x48#8, 0xAB#8]
/-- Decode lemma for `rep stosq`. -/
theorem decode_repStosqBytes : X86.decode repStosqBytes = some (.stos .Q64 .rep, 3) := by decide
/-- L0 → L1 zero-count exit rule for `rep stosq` (`rcx = 0` → `pc + 3`, zero L1 ops).
    Gated on `ctx.lm = .erased` because `rep stosq` emits `.nonDit [0, dfBit]` in `X86.stepEffects`. -/
theorem l1_rule_rep_stosq_zero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} (hext : ctx.runCfg.prog.externAt? pc = none) :
    X86L1StepSimG ctx (X86.codeAt pc repStosqBytes) pc (fun rb _ => rb.readReg64 .rcx = 0#64) (fun pc' _ _ => pc' = pc + 3#64) locMap locMap [] := by
  have _ := hlm
  intro rb env k hrcx; apply l1_start; intro hag; simp only [wpOps]; refine reaches_lift_det ?_ hag rfl
  apply X86.Reaches.step_pure_det hext (by decide) (by decide) (by simpa [repStosqBytes] using decode_repStosqBytes); intro s hrun hrip hrb; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [repStosqBytes, show (RepPrefix.rep != RepPrefix.none) = true from rfl, show s.readReg64 .rcx = 0#64 from hrcx, EvalResult.pure, CpuState.setRip, hrun, hrip, X86Regs.ofState])

/-- L1 op sequence for one `rep stosq` iteration (`DF = 0`, `rcx ≠ 0`). -/
@[expose] def repStosqStepOps (vRax vRdi vRcx : VarId) : List Op :=
  [.store .w64 vRdi vRax, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRdi + 1, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [vRcx + 3, 0]]
/-- Post-state location map after one `rep stosq` iteration. -/
@[expose] def repStosqStepLocMap (locMap : X86LocMap) : X86LocMap := setLocsMap (shiftLocMap 4 locMap) [(.gpr .rdi, 2), (.gpr .rcx, 0)]
/-- L0 → L1 single-iteration self-loop rule for `rep stosq` (`DF = 0`, `rcx ≠ 0`).
    Gated on `ctx.lm = .erased` because `rep stosq` emits `.nonDit [rcx, dfBit, rax]` in `X86.stepEffects`. -/
theorem l1_rule_rep_stosq_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} {vRax vRdi vRcx : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hRax : locMap (.gpr .rax) = some vRax) (hRdi : locMap (.gpr .rdi) = some vRdi) (hRcx : locMap (.gpr .rcx) = some vRcx) :
    X86L1StepSimG ctx (X86.codeAt pc repStosqBytes) pc (fun rb _ => rb.rflags.df = false ∧ rb.readReg64 .rcx ≠ 0#64)
      (fun pc' rb' _ => pc' = if rb'.readReg64 .rcx == 0#64 then pc + 3#64 else pc) locMap (repStosqStepLocMap locMap) (repStosqStepOps vRax vRdi vRcx) := by
  have _ := hlm
  intro rb env k ⟨hdf, hrcx⟩; apply l1_start; intro hag
  have hRaxV := x86EnvAgrees_lookup_gpr hag hRax; have hRdiV := x86EnvAgrees_lookup_gpr hag hRdi; have hRcxV := x86EnvAgrees_lookup_gpr hag hRcx
  let rax := rb.readReg64 .rax; let rdi := rb.readReg64 .rdi; let rcx' := rb.readReg64 .rcx - 1#64
  let rb' := (rb.writeReg64 .rdi (rdi + 8#64)).writeReg64 .rcx rcx'; let bsNew := AsmCore.leBytes64 rax
  rw [repStosqStepOps, wpOps, wpOp_store_x86]
  simp only [hRdiV, hRaxV, Val.as64, MemW.bytes, Val.encodeLE, wpOps, wpOp, Bool.false_eq_true, ↓reduceIte, envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hRcxV, evalCorePureOp, argAt, evalBinOp, Val.asInt, ↓reduceDIte]
  have hag' : x86EnvAgrees (repStosqStepLocMap locMap) ([.int .w64 rcx', .int .w64 1#64, .int .w64 (rdi + 8#64), .int .w64 8#64] ++ env) rb' := by
    apply x86EnvAgrees_update hag (xs := [.int .w64 rcx', .int .w64 1#64, .int .w64 (rdi + 8#64), .int .w64 8#64])
    · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [envGet, rb', x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq, regFile_get_set_ne]
    · intro l hn _; rw [x86LocEnv_writeReg64_ne _ .rcx _ (fun h => hn 0 (by simp [h])), x86LocEnv_writeReg64_ne _ .rdi _ (fun h => hn 2 (by simp [h]))]
  refine reaches_lift_store (nextPc := if rcx' == 0#64 then pc + 3#64 else pc) (bsNew := bsNew) (rb' := rb')
    (step_mem_write_uninit_det hext (by decide) (by decide) (by simpa [repStosqBytes] using decode_repStosqBytes) rfl (by decide) ?_)
    hag' (by simp [rb', X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_eq])
  intro s hrun hrip hrb hcan; subst hrb; simp only [X86Regs.ofState, X86Regs.readReg64] at hdf hcan
  have hrcxNe : (s.regs.get .rcx == 0#64) = false := by simpa [X86Regs.readReg64, X86Regs.ofState] using hrcx
  have hrcxMid : (s.regs.set .rdi (s.regs.get .rdi + 8#64)).get .rcx = s.regs.get .rcx := regFile_get_set_ne _ (by decide) _
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [repStosqBytes, show (RepPrefix.rep != RepPrefix.none) = true from rfl, hrcxNe, CpuState.readRegSize, X86.writeOpSize, hcan, X86.stringStepDelta, hdf, mem_write64_eq_writeBytes, EvalResult.pure, CpuState.setRip, CpuState.setMem, CpuState.writeReg64, CpuState.readReg64, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrcxMid, hrun, hrip, rax, rdi, rcx', rb', bsNew])

/-! ## 4. Multi-SP-Adjust Prologue / Epilogue Stack Pointer Updates -/

/-- Post-state location map after `sub rsp, imm` or `add rsp, imm` (`af` killed; `df` preserved). -/
@[expose] def rspAluImmLocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 9 locMap) (.flag .af)) [(.gpr .rsp, 7), (.flag .zf, 5), (.flag .sf, 4), (.flag .cf, 3), (.flag .of, 2), (.flag .pf, 0)]
/-- L1 op sequence for `sub rsp, imm`. -/
@[expose] def subRspImmOps (imm : BitVec 64) (vRsp : VarId) : List Op :=
  [.pure (.const .w64 imm) [], .pure (.bin .sub .w64) [vRsp + 1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
   .pure (.cmp .slt .w64) [2, 1], .pure (.ovf .subU .w64) [vRsp + 5, 4], .pure (.ovf .subS .w64) [vRsp + 6, 5], .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]]
/-- L1 op sequence for `add rsp, imm`. -/
@[expose] def addRspImmOps (imm : BitVec 64) (vRsp : VarId) : List Op :=
  [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [vRsp + 1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
   .pure (.cmp .slt .w64) [2, 1], .pure (.ovf .addU .w64) [vRsp + 5, 4], .pure (.ovf .addS .w64) [vRsp + 6, 5], .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]]
end

private theorem x86EnvAgrees_rspAlu {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees locMap env rb) (imm res : BitVec 64) (rf : RFlags) (bCf bOf : Bool)
    (hcf : bCf = rf.cf) (hof : bOf = rf.of) (hzf : (res == 0#64) = rf.zf) (hsf : res.slt 0#64 = rf.sf)
    (hpf : (bvPopcnt (res.truncate 8) % 2 == 0) = rf.pf) (hdf : rf.df = rb.rflags.df) :
    x86EnvAgrees (rspAluImmLocMap locMap)
      ([.bool (bvPopcnt (res.truncate 8) % 2 == 0), .int .w8 (res.truncate 8), .bool bOf, .bool bCf, .bool (res.slt 0#64), .bool (res == 0#64), .int .w64 0#64, .int .w64 res, .int .w64 imm] ++ env)
      ((rb.writeReg64 .rsp res).setRFlags rf) := by
  have hagK := x86EnvAgrees_kill (x86EnvAgrees_push_list hag
    [.bool (bvPopcnt (res.truncate 8) % 2 == 0), .int .w8 (res.truncate 8), .bool bOf, .bool bCf, .bool (res.slt 0#64), .bool (res == 0#64), .int .w64 0#64, .int .w64 res, .int .w64 imm]) (.flag .af)
  apply x86EnvAgrees_setLocs _
  · intro l v hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [envGet, x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, regFile_get_set_eq, hzf, hsf, hcf, hof, hpf]
  · intro l v hl hn; rw [hagK l v hl]
    cases l with
    | gpr r => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, regFile_get_set_ne rb.regs (r := .rsp) (r' := r) (fun h => hn 7 (by subst h; simp))]
    | xmm _ | ymmHi _ => rfl
    | flag f => cases f with
      | df => simp [x86LocEnv, X86Regs.setRFlags, hdf] | af => simp [killLocMap] at hl
      | cf => exact absurd (by simp) (hn 3) | pf => exact absurd (by simp) (hn 0)
      | zf => exact absurd (by simp) (hn 5) | sf => exact absurd (by simp) (hn 4) | of => exact absurd (by simp) (hn 2)

public section

/-- L0 → L1 lifting rule for prologue stack allocation (`sub rsp, imm`). -/
theorem l1_rule_sub_rsp_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRsp : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg .rsp) (.imm imm), bs.length)) (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (rspAluImmLocMap locMap) (subRspImmOps imm vRsp) := by
  intro rb env k _; apply l1_start; intro hag; have hRspV := x86EnvAgrees_lookup_gpr hag hRsp
  let a := rb.readReg64 .rsp; let res := a - imm; let rf := (computeSub .Q64 a imm false rb.rflags.df).2
  simp only [subRspImmOps, wpOps, wpOp, Bool.false_eq_true, ↓reduceIte, envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hRspV, evalCorePureOp, argAt, evalBinOp, evalCmpPred, Val.asInt]
  refine reaches_lift_det (rb' := (rb.writeReg64 .rsp res).setRFlags rf) ?_
    (x86EnvAgrees_rspAlu hag imm res rf _ _ (by simp [rf, computeSub, evalOvfPred, bv64_and_mask, a]) (by rw [← subS_ovf_eq]; simp [rf, computeSub, bv64_and_mask, a])
      (by simp [rf, computeSub, bv64_and_mask, a, res]) (by rw [slt_zero_eq_getLsbD63]; simp [rf, computeSub, bv64_and_mask, a, res])
      (by rw [← parity8_eq_bvPopcnt]; simp [rf, computeSub, bv64_and_mask, a, res]) (by simp [rf, computeSub])) rfl
  apply X86.Reaches.step_pure_det hext hpos hle15 hdec; intro s hrun hrip hrb; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, bv64_and_mask, computeSub, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64, X86Regs.ofState, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, hrun, hrip, a, res, rf])

/-- L0 → L1 lifting rule for epilogue stack deallocation (`add rsp, imm`). -/
theorem l1_rule_add_rsp_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRsp : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg .rsp) (.imm imm), bs.length)) (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (rspAluImmLocMap locMap) (addRspImmOps imm vRsp) := by
  intro rb env k _; apply l1_start; intro hag; have hRspV := x86EnvAgrees_lookup_gpr hag hRsp
  let a := rb.readReg64 .rsp; let res := a + imm; let rf := (computeAdd .Q64 a imm false rb.rflags.df).2
  simp only [addRspImmOps, wpOps, wpOp, Bool.false_eq_true, ↓reduceIte, envGetList, List.map, envGet_cons_zero, envGet_cons_succ, hRspV, evalCorePureOp, argAt, evalBinOp, evalCmpPred, Val.asInt]
  refine reaches_lift_det (rb' := (rb.writeReg64 .rsp res).setRFlags rf) ?_
    (x86EnvAgrees_rspAlu hag imm res rf _ _ (by simp [rf, computeAdd, evalOvfPred, W.bits, bv64_and_mask, a]) (by rw [← addS_ovf_eq]; simp [rf, computeAdd, bv64_and_mask, bv64_ofNat_add, a])
      (by simp [rf, computeAdd, bv64_and_mask, bv64_ofNat_add, a, res]) (by rw [slt_zero_eq_getLsbD63]; simp [rf, computeAdd, bv64_and_mask, bv64_ofNat_add, a, res])
      (by rw [← parity8_eq_bvPopcnt]; simp [rf, computeAdd, bv64_and_mask, bv64_ofNat_add, a, res]) (by simp [rf, computeAdd])) rfl
  apply X86.Reaches.step_pure_det hext hpos hle15 hdec; intro s hrun hrip hrb; subst hrb
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, X86.readOperand, X86.writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, bv64_and_mask, bv64_ofNat_add, computeAdd, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64, X86Regs.ofState, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, hrun, hrip, a, res, rf])

end

end ProofLib.X86.V4
