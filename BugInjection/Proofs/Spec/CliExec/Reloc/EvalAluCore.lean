/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Core State-Update & Arithmetic Lemmas for Relocatable Tagged ALU (`Reloc.EvalAluCore`)

Provides `RelocAgrees` register/flag/PC/SIMD preservation lemmas, 64-bit `AddWithCarry64`
flag-invariance lemmas for in-bounds region pointers, and page-aligned (`% 4096 = 0`) bitwise
identities used by `Reloc.EvalAlu`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore

public section

set_option autoImplicit false

open Arm64 (AddWithCarry64 CpuState Memory PState Reg State Width)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  FastRegs btGet_btSet_ne btGet_btSet_same canonPState_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  ByteTag EnvValid RegTag RegionInfo RegionsCanonValid RelocAgrees RelocMeta RelocState VRegTag
  asWholePtr_sound bv64Byte getGprTag getVRegTag regTag_agrees_concrete_iff setGprTag
  setGprTag_getGprTag_ne setGprTag_getGprTag_same setVRegTag setVRegTag_getVRegTag_ne
  setVRegTag_getVRegTag_same
)

/-! ## Basic `RelocAgrees` Read, Update & Preservation Lemmas -/

theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem reg_fromZRBits_ne_sp (b : BitVec 5) : Reg.fromZRBits b ≠ .sp := by
  unfold Reg.fromZRBits; split <;> nofun

theorem relocAgrees_readReg64 {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (r : Reg) :
    RegTag.Agrees env (st.fs.readReg64 r) (s.readReg64 r) (getGprTag st.rm r) := by
  cases r with
  | sp => exact regTag_agrees_concrete_iff.mpr hag.sp.symm
  | xzr => exact regTag_agrees_concrete_iff.mpr rfl
  | gpr idx =>
    by_cases h31 : (idx == 31#5) = true
    · simp only [FastState.readReg64, CpuState.readReg64, getGprTag, h31, ↓reduceIte]
      exact regTag_agrees_concrete_iff.mpr rfl
    · have hne : idx ≠ 31#5 := fun h => h31 (by simp [h])
      have hread : st.fs.readReg64 (.gpr idx) = st.fs.regs.readGpr idx := by
        simp [FastState.readReg64, h31]
      rw [hread]; exact hag.gprAgrees idx hne

theorem relocAgrees_readReg64_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} (hc : getGprTag st.rm r = .concrete) :
    s.readReg64 r = st.fs.readReg64 r := by
  have h := relocAgrees_readReg64 hag r; rw [hc] at h; exact regTag_agrees_concrete_iff.mp h

theorem relocAgrees_readReg_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (w : Width) {r : Reg} (hc : getGprTag st.rm r = .concrete) :
    s.readReg w r = st.fs.readReg w r := by
  have h64 := relocAgrees_readReg64_concrete hag hc
  cases w <;> simp [FastState.readReg, FastState.readReg32, CpuState.readReg, CpuState.readReg32, h64]

theorem relocAgrees_readReg64_asWholePtr {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} {regIdx : Nat} {off : BitVec 64}
    (hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 r) (getGprTag st.rm r) = some (regIdx, off)) :
    s.readReg64 r = env regIdx + off :=
  asWholePtr_sound hag.envValid (relocAgrees_readReg64 hag r) hptr

private theorem fastRegs_readGpr_writeGpr_same (rg : FastRegs) (idx : BitVec 5) (val : BitVec 64) :
    (rg.writeGpr idx val).readGpr idx = val := by
  simp [FastRegs.writeGpr, FastRegs.readGpr, btGet_btSet_same 5 _ rg.gprs _ idx.isLt]

private theorem fastRegs_readGpr_writeGpr_ne (rg : FastRegs) {i1 i2 : BitVec 5} (hne : i1 ≠ i2)
    (val : BitVec 64) : (rg.writeGpr i1 val).readGpr i2 = rg.readGpr i2 := by
  have hne_nat : i1.toNat ≠ i2.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  simp [FastRegs.writeGpr, FastRegs.readGpr,
    btGet_btSet_ne 5 i1.toNat i2.toNat rg.gprs _ i1.isLt i2.isLt hne_nat]

private theorem fastRegs_readVReg_writeVReg_same (rg : FastRegs) (idx : BitVec 5) (val : BitVec 128) :
    (rg.writeVReg idx val).readVReg idx = val := by
  simp [FastRegs.writeVReg, FastRegs.readVReg, btGet_btSet_same 5 _ rg.vregs _ idx.isLt]

private theorem fastRegs_readVReg_writeVReg_ne (rg : FastRegs) {i1 i2 : BitVec 5} (hne : i1 ≠ i2)
    (val : BitVec 128) : (rg.writeVReg i1 val).readVReg i2 = rg.readVReg i2 := by
  have hne_nat : i1.toNat ≠ i2.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  simp [FastRegs.writeVReg, FastRegs.readVReg,
    btGet_btSet_ne 5 i1.toNat i2.toNat rg.vregs _ i1.isLt i2.isLt hne_nat]

private theorem cleanBV64_eq (v : BitVec 64) (k : Nat) (hn : v.toNat = k) :
    BitVec.ofNat 64 k = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt v.isLt]

private theorem setGprTag_fields (rm : RelocMeta) (r : Reg) (t : RegTag) :
    (setGprTag rm r t).regions = rm.regions ∧ (setGprTag rm r t).nextCanonBase = rm.nextCanonBase ∧
    (setGprTag rm r t).memTags = rm.memTags ∧ (setGprTag rm r t).vregTags = rm.vregTags := by
  cases r with
  | sp | xzr => exact ⟨rfl, rfl, rfl, rfl⟩
  | gpr idx =>
    dsimp only [setGprTag]
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split <;> simp

private theorem setVRegTag_fields (rm : RelocMeta) (idx : BitVec 5) (t : VRegTag) :
    (setVRegTag rm idx t).regions = rm.regions ∧ (setVRegTag rm idx t).nextCanonBase = rm.nextCanonBase ∧
    (setVRegTag rm idx t).memTags = rm.memTags ∧ (setVRegTag rm idx t).gprTags = rm.gprTags := by
  dsimp only [setVRegTag]; split <;> simp

theorem relocAgrees_writeReg64 {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (rd : Reg) (canonVal realVal : BitVec 64) (t : RegTag)
    (ht : RegTag.Agrees env canonVal realVal t) (hsp : rd = .sp → t = .concrete) :
    RelocAgrees { fs := st.fs.writeReg64 rd canonVal, rm := setGprTag st.rm rd t } env
      (s.writeReg64 rd realVal) := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, stStatus, sg⟩, rm⟩
  have hrm := setGprTag_fields rm rd t
  cases rd with
  | xzr => exact hag
  | sp =>
    have heq : realVal = canonVal := regTag_agrees_concrete_iff.mp ((hsp rfl) ▸ ht)
    dsimp only [FastState.writeReg64, setGprTag, CpuState.writeReg64]
    cases hn : canonVal.toNat with
    | zero => exact { hag with sp := by dsimp only; rw [heq]; exact cleanBV64_eq canonVal 0 hn }
    | succ k => exact { hag with sp := by dsimp only; rw [heq]; exact cleanBV64_eq canonVal (Nat.succ k) hn }
  | gpr idx =>
    dsimp only [FastState.writeReg64, CpuState.writeReg64]
    by_cases h31 : (idx == 31#5) = true
    · simp only [h31, ↓reduceIte]
      have hset : setGprTag rm (.gpr idx) t = rm := by simp [setGprTag, h31]
      rw [hset]; exact hag
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hrw := fastRegs_readGpr_writeGpr_same rg idx canonVal
      have hrv : ∀ i, (rg.writeGpr idx canonVal).readVReg i = rg.readVReg i := fun _ => by
        simp [FastRegs.writeGpr, FastRegs.readVReg]
      rcases hrg : rg.writeGpr idx canonVal with ⟨g', v'⟩
      refine {
        regionsValid := by dsimp only; rw [hrm.1, hrm.2.1]; exact hag.regionsValid
        envValid := by dsimp only; rw [hrm.1]; exact hag.envValid
        canonValid := by dsimp only; rw [hrm.1]; exact hag.canonValid
        memAgrees := by
          rcases hag.memAgrees with ⟨h1, h2, h3⟩
          exact ⟨by dsimp only; simpa [hrm.1, hrm.2.2.1] using h1,
                 by dsimp only; simpa [hrm.1, hrm.2.2.1] using h2,
                 by dsimp only; simpa [hrm.1] using h3⟩
        gprAgrees := fun i hi => by
          dsimp only
          by_cases heq : i = idx
          · subst heq; rw [setGprTag_getGprTag_same]
            simp only [h31, Bool.false_eq_true, ↓reduceIte, CpuState.readReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            have hreg : (⟨g', v'⟩ : FastRegs).readGpr i = canonVal := by rw [← hrg]; exact hrw
            rw [hreg]; exact ht
          · have hne_reg : Reg.gpr idx ≠ Reg.gpr i := fun h => heq (Reg.gpr.inj h).symm
            rw [setGprTag_getGprTag_ne rm hne_reg t]
            have hne_sym : idx ≠ i := fun h => heq h.symm
            have hreg : (⟨g', v'⟩ : FastRegs).readGpr i = rg.readGpr i := by
              rw [← hrg]; exact fastRegs_readGpr_writeGpr_ne rg hne_sym canonVal
            have hi31 : (i == 31#5) = false := beq_false_of_ne hi
            have hsreg : ({ s with regs := s.regs.write idx realVal } : State).readReg64 (.gpr i) =
                s.readReg64 (.gpr i) := by
              simp [CpuState.readReg64, hi31, Arm64.RegFile.read, Arm64.RegFile.write, heq]
            rw [hreg, hsreg]; exact hag.gprAgrees i hi
        vregAgrees := fun i => by
          dsimp only
          have hv : (⟨g', v'⟩ : FastRegs).readVReg i = rg.readVReg i := by rw [← hrg]; exact hrv i
          have hvt : getVRegTag (setGprTag rm (.gpr idx) t) i = getVRegTag rm i := by
            simp [getVRegTag, hrm.2.2.2]
          rw [hv, hvt]; exact hag.vregAgrees i
        sp := hag.sp, pc := hag.pc, pstate := hag.pstate, tpidrEl0 := hag.tpidrEl0,
        fpsr := hag.fpsr, brkStart := hag.brkStart, brk := hag.brk,
        physMemAvail := hag.physMemAvail, fs := hag.fs, exclFails := hag.exclFails,
        trace := hag.trace, status := hag.status, sigAltStack := hag.sigAltStack
      }

theorem relocAgrees_writeReg {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (w : Width) (rd : Reg) (canonVal realVal : BitVec 64) (t : RegTag)
    (ht : RegTag.Agrees env
      (match w with | .W32 => (canonVal.truncate 32).zeroExtend 64 | .W64 => canonVal)
      (match w with | .W32 => (realVal.truncate 32).zeroExtend 64 | .W64 => realVal) t)
    (hsp : rd = .sp → t = .concrete) :
    RelocAgrees { fs := st.fs.writeReg w rd canonVal, rm := setGprTag st.rm rd t } env
      (s.writeReg w rd realVal) :=
  relocAgrees_writeReg64 hag rd _ _ t ht hsp

theorem relocAgrees_setPState {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (ps : PState) :
    RelocAgrees { st with fs := st.fs.setPState ps } env (s.setPState ps) := by
  rcases st with ⟨⟨rg, sp, pc, _, m, tp, fp, bs, bk, ph, ffs, ex, tr, stStatus, sg⟩, rm⟩
  dsimp only [FastState.setPState, CpuState.setPState]; rw [canonPState_eq]; exact { hag with pstate := rfl }

theorem relocAgrees_applyOptPState {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (optPs : Option PState) :
    RelocAgrees { st with fs := match optPs with | some ps => st.fs.setPState ps | none => st.fs } env
      (match optPs with | some ps => s.setPState ps | none => s) := by
  cases optPs with | none => exact hag | some ps => exact relocAgrees_setPState hag ps

theorem relocAgrees_setPC {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (newPC : BitVec 64) :
    RelocAgrees { st with fs := st.fs.setPC newPC } env (s.setPC newPC) := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, stStatus, sg⟩, rm⟩
  dsimp only [FastState.setPC, CpuState.setPC]
  cases hn : newPC.toNat with
  | zero => exact { hag with pc := cleanBV64_eq newPC 0 hn }
  | succ k => exact { hag with pc := cleanBV64_eq newPC (Nat.succ k) hn }

theorem relocAgrees_advancePC {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) :
    RelocAgrees { st with fs := st.fs.advancePC } env s.advancePC := by
  simp only [FastState.advancePC, CpuState.advancePC, ← hag.pc]; exact relocAgrees_setPC hag _

theorem relocAgrees_writeVReg128 {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (rd : BitVec 5) (canonVal realVal : BitVec 128) (t : VRegTag)
    (ht : VRegTag.Agrees env canonVal realVal t) :
    RelocAgrees { fs := st.fs.writeVReg128 rd canonVal, rm := setVRegTag st.rm rd t } env
      (s.writeVReg128 rd realVal) := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, stStatus, sg⟩, rm⟩
  have hrm := setVRegTag_fields rm rd t
  dsimp only [FastState.writeVReg128, CpuState.writeVReg128]
  have hvw := fastRegs_readVReg_writeVReg_same rg rd canonVal
  have hgv : ∀ i, (rg.writeVReg rd canonVal).readGpr i = rg.readGpr i := fun _ => by
    simp [FastRegs.writeVReg, FastRegs.readGpr]
  rcases hrv : rg.writeVReg rd canonVal with ⟨g', v'⟩
  refine {
    regionsValid := by dsimp only; rw [hrm.1, hrm.2.1]; exact hag.regionsValid
    envValid := by dsimp only; rw [hrm.1]; exact hag.envValid
    canonValid := by dsimp only; rw [hrm.1]; exact hag.canonValid
    memAgrees := by
      rcases hag.memAgrees with ⟨h1, h2, h3⟩
      exact ⟨by dsimp only; simpa [hrm.1, hrm.2.2.1] using h1,
             by dsimp only; simpa [hrm.1, hrm.2.2.1] using h2,
             by dsimp only; simpa [hrm.1] using h3⟩
    gprAgrees := fun i hi => by
      dsimp only
      have hg : (⟨g', v'⟩ : FastRegs).readGpr i = rg.readGpr i := by rw [← hrv]; exact hgv i
      have hgt : getGprTag (setVRegTag rm rd t) (.gpr i) = getGprTag rm (.gpr i) := by
        simp [getGprTag, hrm.2.2.2]
      rw [hg, hgt]; exact hag.gprAgrees i hi
    vregAgrees := fun i => by
      dsimp only
      by_cases heq : i = rd
      · subst heq; rw [setVRegTag_getVRegTag_same]
        have hv : (⟨g', v'⟩ : FastRegs).readVReg i = canonVal := by rw [← hrv]; exact hvw
        rw [hv]; simp only [CpuState.readVReg128, Arm64.VRegFile.read, Arm64.VRegFile.write, ↓reduceIte]
        exact ht
      · have hne_sym : rd ≠ i := fun h => heq h.symm
        rw [setVRegTag_getVRegTag_ne rm hne_sym t]
        have hv : (⟨g', v'⟩ : FastRegs).readVReg i = rg.readVReg i := by
          rw [← hrv]; exact fastRegs_readVReg_writeVReg_ne rg hne_sym canonVal
        rw [hv]; simp only [CpuState.readVReg128, Arm64.VRegFile.read, Arm64.VRegFile.write, heq, ↓reduceIte]
        exact hag.vregAgrees i
    sp := hag.sp, pc := hag.pc, pstate := hag.pstate, tpidrEl0 := hag.tpidrEl0,
    fpsr := hag.fpsr, brkStart := hag.brkStart, brk := hag.brk,
    physMemAvail := hag.physMemAvail, fs := hag.fs, exclFails := hag.exclFails,
    trace := hag.trace, status := hag.status, sigAltStack := hag.sigAltStack
  }

theorem vregTag_mkNorm_agrees {env : Nat → BitVec 64} {canon real : BitVec 128} {lo hi : RegTag}
    (hlo : RegTag.Agrees env (canon.truncate 64) (real.truncate 64) lo)
    (hhi : RegTag.Agrees env ((canon >>> 64).truncate 64) ((real >>> 64).truncate 64) hi) :
    VRegTag.Agrees env canon real (VRegTag.mkNorm lo hi) := by
  cases lo <;> cases hi <;> exact ⟨hlo, hhi⟩

/-! ## 64-Bit `AddWithCarry64` & Pointer Arithmetic Lemmas -/

theorem addWithCarry64_add_val (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.truncate,
    BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem addWithCarry64_sub_val (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt; omega

private theorem msb_eq_decide_ge {n : Nat} (hn : 0 < n) (v : BitVec n) :
    v.msb = decide (2 ^ (n - 1) ≤ v.toNat) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega),
    BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hv := v.isLt
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hdiv : v.toNat / 2 ^ (n - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  by_cases hge : 2 ^ (n - 1) ≤ v.toNat
  · have h1 : 1 ≤ v.toNat / 2 ^ (n - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    have : v.toNat / 2 ^ (n - 1) = 1 := by omega
    simp [this, hge]
  · have : v.toNat / 2 ^ (n - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, hge]

private theorem signExtend_65_toNat_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x.signExtend 65).toNat = x.toNat := by
  have hmsb : x.msb = false := by
    rw [msb_eq_decide_ge (by decide) x]; simp [show ¬(2 ^ 63 ≤ x.toNat) by omega]
  rw [BitVec.toNat_signExtend]
  simp only [↓reduceIte, hmsb, Bool.false_eq_true, BitVec.toNat_setWidth]; omega

private theorem signExtend_65_toNat_not_of_lt {y : BitVec 64} (hy : y.toNat < 2 ^ 63) :
    ((~~~y).signExtend 65).toNat = 2 ^ 65 - 1 - y.toNat := by
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hmsb : (~~~y).msb = true := by
    rw [msb_eq_decide_ge (by decide) (~~~y), hnot]
    simp [show 2 ^ 63 ≤ 2 ^ 64 - 1 - y.toNat by omega]
  rw [BitVec.toNat_signExtend]
  simp only [↓reduceIte, hmsb, BitVec.toNat_setWidth, hnot]; omega

theorem env_ptr_toNat_bounds {regions : List RegionInfo} {fm : FastMem}
    {env : Nat → BitVec 64} {nextBase : BitVec 64}
    (hreg : RegionsCanonValid regions nextBase) (henv : EnvValid regions fm env)
    {r : Nat} (hr : r < regions.length) {off : BitVec 64} (hoff : off.toNat < 2 ^ 32) :
    (env r + off).toNat = (env r).toNat + off.toNat ∧
    Arm64.MMAP_MIN_ADDR ≤ (env r + off).toNat ∧ (env r + off).toNat < 2 ^ 49 := by
  have hb := henv.bounds r hr; have he := hreg.entries r hr
  have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmin : Arm64.MMAP_MIN_ADDR = 65536 := rfl
  have hadd : (env r + off).toNat = (env r).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; omega
  exact ⟨hadd, by omega, by omega⟩

theorem ptr_ne_zero_of_bounds {regions : List RegionInfo} {fm : FastMem}
    {env : Nat → BitVec 64} {nextBase : BitVec 64}
    (hreg : RegionsCanonValid regions nextBase) (henv : EnvValid regions fm env)
    {r : Nat} (hr : r < regions.length) {off : BitVec 64} (hoff : off.toNat < 2 ^ 32) :
    env r + off ≠ 0#64 := by
  have ⟨_, hge, _⟩ := env_ptr_toNat_bounds hreg henv hr hoff
  have hmin : Arm64.MMAP_MIN_ADDR = 65536 := rfl
  intro h0; have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega

theorem addWithCarry64_ptr_adds {x y : BitVec 64}
    (hlo : Arm64.MMAP_MIN_ADDR ≤ x.toNat) (hhi : x.toNat < 2 ^ 49) (hy : y.toNat < 2 ^ 24) :
    AddWithCarry64 x y false = (x + y, { n := false, z := false, c := false, v := false }) := by
  have hmin : Arm64.MMAP_MIN_ADDR = 65536 := rfl
  have husum : (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).toNat = y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hssum : (0#65 + (y.signExtend 65 + x.signExtend 65)).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      signExtend_65_toNat_of_lt (by omega), signExtend_65_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hres_eq : (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x + y :=
    addWithCarry64_add_val x y
  have hN : (x + y).msb = false := by
    rw [msb_eq_decide_ge (by decide), BitVec.toNat_add]
    simp [show ¬(2 ^ 63 ≤ (x.toNat + y.toNat) % 2 ^ 64) by omega]
  have hZ : ((x + y) == 0#64) = false := by
    apply beq_false_of_ne; intro h0
    have := congrArg BitVec.toNat h0; rw [BitVec.toNat_add] at this; simp at this; omega
  have hC : (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).msb = false := by
    rw [msb_eq_decide_ge (by decide), husum]; simp [show ¬(2 ^ 64 ≤ y.toNat + x.toNat) by omega]
  have hS : (0#65 + (y.signExtend 65 + x.signExtend 65)).msb = false := by
    rw [msb_eq_decide_ge (by decide), hssum]; simp [show ¬(2 ^ 64 ≤ y.toNat + x.toNat) by omega]
  simp only [AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
  rw [hres_eq, hN, hZ, hC, hS]; rfl

theorem addWithCarry64_ptr_subs {x y : BitVec 64}
    (hlo : Arm64.MMAP_MIN_ADDR ≤ x.toNat) (hhi : x.toNat < 2 ^ 49)
    (hy : y.toNat < Arm64.MMAP_MIN_ADDR) :
    AddWithCarry64 x (~~~y) true = (x - y, { n := false, z := false, c := true, v := false }) := by
  have hmin : Arm64.MMAP_MIN_ADDR = 65536 := rfl
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have husum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 + (x.toNat - y.toNat) := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnot]; omega
  have hssum : (1#65 + ((~~~y).signExtend 65 + x.signExtend 65)).toNat = x.toNat - y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      signExtend_65_toNat_not_of_lt (by omega), signExtend_65_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hres_nat : (x - y).toNat = x.toNat - y.toNat := by rw [BitVec.toNat_sub]; omega
  have hres_eq : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y :=
    addWithCarry64_sub_val x y
  have hN : (x - y).msb = false := by
    rw [msb_eq_decide_ge (by decide), hres_nat]; simp [show ¬(2 ^ 63 ≤ x.toNat - y.toNat) by omega]
  have hZ : ((x - y) == 0#64) = false := by
    apply beq_false_of_ne; intro h0
    have := congrArg BitVec.toNat h0; rw [hres_nat] at this; simp at this; omega
  have hC : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = true := by
    rw [msb_eq_decide_ge (by decide), husum]; simp [show 2 ^ 64 ≤ 2 ^ 64 + (x.toNat - y.toNat) by omega]
  have hS : (1#65 + ((~~~y).signExtend 65 + x.signExtend 65)).msb = false := by
    rw [msb_eq_decide_ge (by decide), hssum]; simp [show ¬(2 ^ 64 ≤ x.toNat - y.toNat) by omega]
  simp only [AddWithCarry64, ↓reduceIte]
  rw [hres_eq, hN, hZ, hC, hS]; rfl

private theorem addWithCarry64_sub_lt_63 {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    AddWithCarry64 a (~~~b) true =
      (a - b, { n := (a - b).msb, z := (a - b) == 0#64, c := decide (b.toNat ≤ a.toNat), v := false }) := by
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hres_eq : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b :=
    addWithCarry64_sub_val a b
  have husum : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = 2 ^ 64 + a.toNat - b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnot]; omega
  have hC : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).msb = decide (b.toNat ≤ a.toNat) := by
    rw [msb_eq_decide_ge (by decide), husum]
    by_cases hle : b.toNat ≤ a.toNat
    · simp [hle, show 2 ^ 64 ≤ 2 ^ 64 + a.toNat - b.toNat by omega]
    · simp [hle, show ¬(2 ^ 64 ≤ 2 ^ 64 + a.toNat - b.toNat) by omega]
  have hssum : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 65 - (b.toNat - a.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      signExtend_65_toNat_not_of_lt hb, signExtend_65_toNat_of_lt ha]
    simp only [BitVec.toNat_ofNat]; split <;> omega
  have hsub_nat : (a - b).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 - (b.toNat - a.toNat) := by
    rw [BitVec.toNat_sub]; split <;> omega
  have hV : ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) = false := by
    rw [msb_eq_decide_ge (by decide), msb_eq_decide_ge (by decide), hssum, hsub_nat]
    split
    · simp [show ¬(2 ^ 64 ≤ a.toNat - b.toNat) by omega, show ¬(2 ^ 63 ≤ a.toNat - b.toNat) by omega]
    · simp [show 2 ^ 64 ≤ 2 ^ 65 - (b.toNat - a.toNat) by omega,
            show 2 ^ 63 ≤ 2 ^ 64 - (b.toNat - a.toNat) by omega]
  simp only [AddWithCarry64, ↓reduceIte]
  rw [hres_eq, hC, hV]

theorem addWithCarry64_same_base_subs {base o1 o2 : BitVec 64}
    (hb : base.toNat < 2 ^ 48) (h1 : o1.toNat < 2 ^ 32) (h2 : o2.toNat < 2 ^ 32) :
    AddWithCarry64 (base + o1) (~~~(base + o2)) true = AddWithCarry64 o1 (~~~o2) true := by
  have ha1 : (base + o1).toNat = base.toNat + o1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; omega
  have ha2 : (base + o2).toNat = base.toNat + o2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; omega
  rw [addWithCarry64_sub_lt_63 (by omega) (by omega),
      addWithCarry64_sub_lt_63 (by omega) (by omega)]
  have hdiff : (base + o1) - (base + o2) = o1 - o2 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega
  have hle : decide ((base + o2).toNat ≤ (base + o1).toNat) = decide (o2.toNat ≤ o1.toNat) := by
    rw [ha1, ha2]; by_cases h : o2.toNat ≤ o1.toNat <;> simp [h]
  rw [hdiff, hle]

/-! ## Page-Aligned (`% 4096 = 0`) Bitwise Identities -/

theorem add_getLsbD_lt_12 {a b : BitVec 64} (ha : a.toNat % 4096 = 0) {i : Nat} (hi : i < 12) :
    (a + b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem (by omega),
    BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
  have hmod : (a + b).toNat % 4096 = b.toNat % 4096 := by rw [BitVec.toNat_add]; omega
  have hdiv : ∀ n : Nat, (n / 2 ^ i) % 2 = ((n % 4096) / 2 ^ i) % 2 := by
    intro n
    have hlt : 2 ^ (i + 1) ∣ 4096 := by
      have : 4096 = 2 ^ 12 := by decide
      rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hlt with ⟨k, hk⟩
    have hp : 0 < 2 ^ i := Nat.two_pow_pos i
    have h1 : n = 4096 * (n / 4096) + n % 4096 := (Nat.div_add_mod n 4096).symm
    have h2 : 4096 * (n / 4096) = 2 ^ i * (2 * (k * (n / 4096))) := by
      calc 4096 * (n / 4096) = (2 ^ (i + 1) * k) * (n / 4096) := by rw [hk]
        _ = (2 ^ i * 2) * (k * (n / 4096)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ = 2 ^ i * (2 * (k * (n / 4096))) := Nat.mul_assoc _ _ _
    have h3 : n / 2 ^ i = 2 * (k * (n / 4096)) + (n % 4096) / 2 ^ i := by
      calc n / 2 ^ i = (2 ^ i * (2 * (k * (n / 4096))) + n % 4096) / 2 ^ i := by rw [← h2, ← h1]
        _ = 2 * (k * (n / 4096)) + (n % 4096) / 2 ^ i := Nat.mul_add_div hp _ _
    rw [h3]; omega
  simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv (a + b).toNat, hdiv b.toNat, hmod]

private theorem add_getLsbD_ge_12_of_div_eq {a b1 b2 : BitVec 64}
    (ha : a.toNat % 4096 = 0) (hdiv : b1.toNat / 4096 = b2.toNat / 4096)
    {i : Nat} (hi : 12 ≤ i) :
    (a + b1).getLsbD i = (a + b2).getLsbD i := by
  by_cases hlt : i < 64
  · rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt,
      BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_eq : (a + b1).toNat / 4096 = (a + b2).toNat / 4096 := by
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have h1 : (a.toNat + b1.toNat) % 2 ^ 64 / 4096 = (a.toNat / 4096 + b1.toNat / 4096) % 2 ^ 52 := by omega
      have h2 : (a.toNat + b2.toNat) % 2 ^ 64 / 4096 = (a.toNat / 4096 + b2.toNat / 4096) % 2 ^ 52 := by omega
      rw [h1, h2, hdiv]
    have hpow : 2 ^ i = 4096 * 2 ^ (i - 12) := by
      have : 4096 = 2 ^ 12 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
  · rw [BitVec.getLsbD_of_ge (a + b1) i (by omega), BitVec.getLsbD_of_ge (a + b2) i (by omega)]

private theorem toNat_div_4096_eq_of_ge_12 {b1 b2 : BitVec 64}
    (h : ∀ i, 12 ≤ i → i < 64 → b1.getLsbD i = b2.getLsbD i) :
    b1.toNat / 4096 = b2.toNat / 4096 := by
  have hsh : b1 >>> 12 = b2 >>> 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight]
    by_cases hlt : 12 + i < 64
    · exact h (12 + i) (by omega) hlt
    · rw [BitVec.getLsbD_of_ge b1 (12 + i) (by omega), BitVec.getLsbD_of_ge b2 (12 + i) (by omega)]
  have := congrArg BitVec.toNat hsh
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  exact this

private theorem getLsbD_false_of_lt_4096 {m : BitVec 64} (hm : m.toNat ≤ 0xfff)
    {i : Nat} (hi : 12 ≤ i) : m.getLsbD i = false := by
  by_cases hlt : i < 64
  · rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 4096 ≤ 2 ^ i := by
      have : 4096 = 2 ^ 12 := by decide
      rw [this]; exact Nat.pow_le_pow_right (by decide) hi
    have h0 : m.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem add_and_low12 {a b mask : BitVec 64} (ha : a.toNat % 4096 = 0) (hm : mask.toNat ≤ 0xfff) :
    (a + b) &&& mask = b &&& mask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · rw [add_getLsbD_lt_12 ha h12]
  · rw [getLsbD_false_of_lt_4096 hm (by omega), Bool.and_false, Bool.and_false]

theorem add_and_low12_w32 {a b mask : BitVec 64} (ha : a.toNat % 4096 = 0) (hm : mask.toNat ≤ 0xfff) :
    (((a + b).truncate 32).zeroExtend 64 &&& mask).truncate 32 = (b &&& mask).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hi64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hi64, decide_true, Bool.true_and]
  by_cases h12 : i < 12
  · rw [add_getLsbD_lt_12 ha h12]
  · rw [getLsbD_false_of_lt_4096 hm (by omega), Bool.and_false, Bool.and_false]

theorem add_and_high_mask {a b mask : BitVec 64} (ha : a.toNat % 4096 = 0) (hm : (~~~mask).toNat ≤ 0xfff) :
    (a + b) &&& mask = a + (b &&& mask) := by
  have hmask_true : ∀ i, 12 ≤ i → i < 64 → mask.getLsbD i = true := fun i h12 hlt => by
    have hnf := getLsbD_false_of_lt_4096 hm h12
    simp only [BitVec.getLsbD_not, hlt, decide_true, Bool.true_and, Bool.not_eq_false'] at hnf; exact hnf
  have hdiv : b.toNat / 4096 = (b &&& mask).toNat / 4096 :=
    toNat_div_4096_eq_of_ge_12 fun i h12 hlt => by simp [BitVec.getLsbD_and, hmask_true i h12 hlt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h12 : i < 12
  · simp only [BitVec.getLsbD_and, add_getLsbD_lt_12 ha h12]
  · simp only [BitVec.getLsbD_and, hmask_true i (by omega) hi, Bool.and_true]
    exact add_getLsbD_ge_12_of_div_eq ha hdiv (by omega)

theorem add_or_low12 {a b mask : BitVec 64} (ha : a.toNat % 4096 = 0) (hm : mask.toNat ≤ 0xfff) :
    (a + b) ||| mask = a + (b ||| mask) := by
  have hdiv : b.toNat / 4096 = (b ||| mask).toNat / 4096 :=
    toNat_div_4096_eq_of_ge_12 fun i h12 _ => by simp [BitVec.getLsbD_or, getLsbD_false_of_lt_4096 hm h12]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h12 : i < 12
  · simp only [BitVec.getLsbD_or, add_getLsbD_lt_12 ha h12]
  · have hge : 12 ≤ i := by omega
    simp only [BitVec.getLsbD_or, getLsbD_false_of_lt_4096 hm hge, Bool.or_false]
    exact add_getLsbD_ge_12_of_div_eq ha hdiv hge

theorem add_xor_low12 {a b mask : BitVec 64} (ha : a.toNat % 4096 = 0) (hm : mask.toNat ≤ 0xfff) :
    (a + b) ^^^ mask = a + (b ^^^ mask) := by
  have hdiv : b.toNat / 4096 = (b ^^^ mask).toNat / 4096 :=
    toNat_div_4096_eq_of_ge_12 fun i h12 _ => by simp [BitVec.getLsbD_xor, getLsbD_false_of_lt_4096 hm h12]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h12 : i < 12
  · simp only [BitVec.getLsbD_xor, add_getLsbD_lt_12 ha h12]
  · have hge : 12 ≤ i := by omega
    simp only [BitVec.getLsbD_xor, getLsbD_false_of_lt_4096 hm hge, Bool.bne_false]
    exact add_getLsbD_ge_12_of_div_eq ha hdiv hge

theorem eor_ptrs_agrees {env : Nat → BitVec 64} {a1 a2 o1 o2 : BitVec 64}
    (ha1 : a1.toNat % 4096 = 0) (ha2 : a2.toNat % 4096 = 0) :
    RegTag.Agrees env (o1 ^^^ o2) ((a1 + o1) ^^^ (a2 + o2))
      (.bytes .concrete (.masked 0x0f#8) (.masked 0#8) (.masked 0#8)
              (.masked 0#8) (.masked 0#8) (.masked 0#8) (.masked 0#8)) := by
  intro j hj
  match j with
  | 0 =>
    dsimp only [RegTag.getByte, ByteTag.Agrees]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
    rw [add_getLsbD_lt_12 ha1 (by omega), add_getLsbD_lt_12 ha2 (by omega)]
  | 1 =>
    dsimp only [RegTag.getByte, ByteTag.Agrees]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bv64Byte, BitVec.truncate, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, Nat.mul_one]
    by_cases h4 : i < 4
    · rw [add_getLsbD_lt_12 ha1 (by omega), add_getLsbD_lt_12 ha2 (by omega)]
    · have hm : (0x0f#8).getLsbD i = false := by match i with | 4 | 5 | 6 | 7 => decide
      simp [hm]
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [RegTag.getByte, ByteTag.Agrees]

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalAluCore
