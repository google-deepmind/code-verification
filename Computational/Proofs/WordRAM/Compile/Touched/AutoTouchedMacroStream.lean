/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop  -- proof-setup: allow-public-import

/-!
# Shared Stream & Scratch-Frame Monotone Combinators (`AutoTouchedMacroStream`)

Unified `MonoPT` / `cfgCheck_mono` engine for bit-stream output templates with `k` scratch slots
below `regHp = hp + k` and output buffer at `xD = hp + k + 1`, `xP ≤ 9 * (c.time - t0)` under
the universal ceiling `BStream hp k t0 c := hp + k + 3 + (9 * (c.time - t0)) / 16` (`16 ≤ w`).
Covers `k = 0` (`VarintAndWrap`) and `k = 12` (`SpqrStateJoin`) with a single shared library.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_time)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS xE xF u1 u2 u3 u4 u5
  rdCode wrCode stepCode bodyCode copyLoop copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (step0 step1 maskLoad32 lenBlob
  emit1Pre emit1 emit2 emit3 emit4 varCalc varAdv varBody varLoop emitVar prepAll copyAll
  prepClamp prepZero zeroBody zeroLoop copyPad clampClear closeClamp
  emit1_length emit2_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (rdCode_tch)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  blockAt_iteCode_parts progPreserves execs_preserves progNoStore execs_noStore isNoMemSimpleAll
  isSimpleAll_of_noMemSimpleAll noMemSimpleAll_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  MonoPT.len_eq MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.nil MonoPT.iteLe MonoInv.simple
  MonoInv.rawWhileLe)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode
  shiftCode_cons shiftCode_append CfgSpec cfgCheck cfgCheck_mono)

/-- Universal time-monotone touched ceiling for a stream at `hp + k + 1` (`16 ≤ w`). -/
abbrev BStream (hp k t0 : Nat) (c : RAMCfg numRegs) : Nat :=
  hp + k + 3 + (9 * (c.time - t0)) / 16

theorem bStream_mono (hp k t0 : Nat) (c c' : RAMCfg numRegs) (ht : c.time ≤ c'.time) :
    BStream hp k t0 c ≤ BStream hp k t0 c' := by
  dsimp only [BStream]
  have := Nat.div_le_div_right (c := 16) (show 9 * (c.time - t0) ≤ 9 * (c'.time - t0) by omega)
  omega

theorem bStream_goto (hp k t0 : Nat) (c : RAMCfg numRegs) (pc' : Nat) :
    BStream hp k t0 c ≤ BStream hp k t0 (goto c pc') :=
  bStream_mono hp k t0 c (goto c pc') (by simp [goto])

theorem bStream_lt {w hp k t0 : Nat} (hw : 16 ≤ w) (c : RAMCfg numRegs) :
    hp + k + 1 + (0 + 9 * (c.time - t0)) / w + 1 < BStream hp k t0 c := by
  dsimp only [BStream]; rw [Nat.zero_add]
  have := Nat.div_le_div_left hw (by omega : 0 < 16) (a := 9 * (c.time - t0))
  omega

theorem shiftCode_of_simple (δ : Nat) :
    ∀ is : List (RAMInstr numRegs), isSimpleAll is = true → shiftCode δ is = is
  | [], _ => rfl
  | i :: rest, h => by
    simp only [isSimpleAll, Bool.and_eq_true] at h
    cases i <;> simp [Computational.Proofs.WordRAM.Compile.Touched.Basic.isSimple] at h
    all_goals simp [shiftCode_cons, shiftInstr, shiftCode_of_simple δ rest h]

@[expose] def scrOfK (hp k : Nat) (c : RAMCfg numRegs) : Fin k → Nat :=
  fun j => c.data.mem (hp + j.val)

@[expose] def mscrK (m0 : Nat → Nat) (hp k : Nat) (s : Fin k → Nat) (a : Nat) : Nat :=
  if h : hp ≤ a ∧ a < hp + k then s ⟨a - hp, by omega⟩ else m0 a

theorem mscrK_lt {m0 : Nat → Nat} {hp k a : Nat} {s : Fin k → Nat} (ha : a < hp) :
    mscrK m0 hp k s a = m0 a := by
  simp [mscrK, show ¬ (hp ≤ a ∧ a < hp + k) by omega]

theorem mscrK_slot (m0 : Nat → Nat) (hp k : Nat) (s : Fin k → Nat) (j : Fin k) :
    mscrK m0 hp k s (hp + j.val) = s j := by
  have hj := j.isLt
  simp [mscrK, show hp ≤ hp + j.val ∧ hp + j.val < hp + k by omega]

/-- Stream + `k`-slot scratch-frame invariant preserving `m0` below `hp` and slots `< k0`. -/
@[expose] def SInv (w fp hp k t0 : Nat) (m0 : Nat → Nat) (k0 : Nat) (s : Fin k → Nat)
    (c : RAMCfg numRegs) : Prop :=
  t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + k ∧
  c.data.regs xW = w ∧ c.data.regs xD = hp + k + 1 ∧ c.data.regs xP ≤ 9 * (c.time - t0) ∧
  (∀ a < hp, c.data.mem a = m0 a) ∧ ∀ j : Fin k, j.val < k0 → c.data.mem (hp + j.val) = s j

theorem sInv_goto {w fp hp k t0 k0 : Nat} {m0 : Nat → Nat} {s : Fin k → Nat}
    {c : RAMCfg numRegs} (pc' : Nat) (h : SInv w fp hp k t0 m0 k0 s c) :
    SInv w fp hp k t0 m0 k0 s (goto c pc') :=
  ⟨by have := h.1; simp only [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   by have := h.2.2.2.2.2.1; simp only [goto]; omega, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem sInv_drop {w fp hp k t0 : Nat} {m0 : Nat → Nat} {s : Fin k → Nat}
    (slot : Fin k) (v : Nat) {c : RAMCfg numRegs}
    (h : SInv w fp hp k t0 m0 (slot.val + 1) (Function.update s slot v) c) :
    SInv w fp hp k t0 m0 slot.val s c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   fun j hj => by
     have hne : j ≠ slot := fun he => by subst he; omega
     simpa [Function.update_apply, hne] using h.2.2.2.2.2.2.2 j (by omega)⟩

abbrev sKeep : Fin numRegs → Bool :=
  fun i => decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xP)

theorem sInv_of_pres {w fp hp k t0 k0 : Nat} {m0 : Nat → Nat} {s : Fin k → Nat}
    {c : RAMCfg numRegs} (is : List (RAMInstr numRegs)) (hI : SInv w fp hp k t0 m0 k0 s c)
    (hns : progNoStore is = true) (hkp : progPreserves sKeep is = true) :
    SInv w fp hp k t0 m0 k0 s (execs is c) := by
  have htm := execs_time is c
  have hpr := execs_preserves sKeep is c hkp
  refine ⟨by have := hI.1; omega, (hpr regFp (by decide)).trans hI.2.1,
    (hpr regHp (by decide)).trans hI.2.2.1, (hpr xW (by decide)).trans hI.2.2.2.1,
    (hpr xD (by decide)).trans hI.2.2.2.2.1,
    by rw [hpr xP (by decide), htm]; have := hI.2.2.2.2.2.1; omega,
    fun a ha => by rw [execs_noStore is c hns]; exact hI.2.2.2.2.2.2.1 a ha,
    fun j hj => by rw [execs_noStore is c hns]; exact hI.2.2.2.2.2.2.2 j hj⟩

abbrev mkSSpec (k k0 : Nat) (kp : Fin numRegs → Bool) : CfgSpec numRegs :=
  { fReg := regHp, minNeg := k, hReg := regFp, wReg := xW, dReg := xD, pReg := xP,
    useH := false, useP := true, rateP := 9, maxS := 1,
    keep := fun i => decide (i = regFp ∨ i = regHp) || kp i,
    allowFRd := fun off => decide (-(k : Int) ≤ off ∧ off < 0),
    allowFWr := fun off => decide ((k0 : Int) - (k : Int) ≤ off ∧ off < 0) }

abbrev mkSSpec0 (kp : Fin numRegs → Bool) : CfgSpec numRegs :=
  { fReg := regHp, minNeg := 0, hReg := regFp, wReg := xW, dReg := xD, pReg := xP,
    useH := false, useP := true, rateP := 9, maxS := 1,
    keep := fun i => decide (i = regFp ∨ i = regHp) || kp i,
    allowFRd := fun _ => false, allowFWr := fun _ => false }

section Combinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {fp hp k t0 : Nat} {m0 : Nat → Nat}

abbrev SPT (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (hp k t0 o l : Nat)
    (P Q : RAMCfg numRegs → Prop) : Prop :=
  MonoPT (spec := spec) w M p o l P (fun c c' => Q c' ∧ BStream hp k t0 c ≤ BStream hp k t0 c')
    (BStream hp k t0)

theorem sSeq {o o2 la lb : Nat} {P Q R : RAMCfg numRegs → Prop}
    (h1 : SPT (spec := spec) w M p hp k t0 o la P Q)
    (h2 : SPT (spec := spec) w M p hp k t0 o2 lb Q R) (ho : o + la = o2 := by omega) :
    SPT (spec := spec) w M p hp k t0 o (la + lb) P R :=
  MonoPT.seq h1 (ho ▸ h2) rfl (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ hA hB => ⟨hB.1, le_trans hA.2 hB.2⟩)

theorem sSeqL {o o2 la lb len : Nat} {P Q R : RAMCfg numRegs → Prop}
    (h1 : SPT (spec := spec) w M p hp k t0 o la P Q)
    (h2 : SPT (spec := spec) w M p hp k t0 o2 lb Q R)
    (ho : o + la = o2 := by omega) (hl : la + lb = len := by omega) :
    SPT (spec := spec) w M p hp k t0 o len P R :=
  (sSeq h1 h2 ho).len_eq hl

theorem sMono {o l : Nat} {P P' Q Q' : RAMCfg numRegs → Prop}
    (h : SPT (spec := spec) w M p hp k t0 o l P Q) (hP : ∀ c, P' c → P c) (hQ : ∀ c, Q c → Q' c) :
    SPT (spec := spec) w M p hp k t0 o l P' Q' :=
  h.mono (fun c _ hc => hP c hc) (fun _ c' _ _ _ ⟨hq, hb⟩ => ⟨hQ c' hq, hb⟩) (fun _ _ _ _ _ _ => le_rfl)

theorem sWhenNe {o lb : Nat} {r z : Fin numRegs} {body : List (RAMInstr numRegs)}
    {P Q : RAMCfg numRegs → Prop} (hb : BlockAt p o (iteCode (.eq r z) body [] o))
    (hl : body.length = lb)
    (hPg : ∀ c pc', P c → P (goto c pc'))
    (hQg : ∀ c pc', Q c → Q (goto c pc'))
    (hSkip : ∀ c, P c → c.data.regs r = c.data.regs z → Q c)
    (hBody : BlockAt p (o + 1) body →
      SPT (spec := spec) w M p hp k t0 (o + 1) lb
        (fun c => P c ∧ c.data.regs r ≠ c.data.regs z) Q) :
    SPT (spec := spec) w M p hp k t0 o (lb + 2) P Q := by
  subst hl
  obtain ⟨hbr, hbB, hj, _⟩ := blockAt_iteCode_parts hb
  exact (MonoPT.iteLe (Post := fun c c' => Q c' ∧ BStream hp k t0 c ≤ BStream hp k t0 c')
    (.eq r z) hbr (by simpa only [List.length_nil, Nat.add_zero] using hj) hPg
    (fun _ _ _ pc₂ ⟨hq, hB⟩ => ⟨hQg _ pc₂ hq, le_trans (bStream_goto hp k t0 _ _) (le_trans hB (bStream_goto hp k t0 _ _))⟩)
    (fun _ _ _ ⟨hq, hB⟩ => ⟨hq, le_trans (bStream_goto hp k t0 _ _) hB⟩) (bStream_goto hp k t0)
    ((hBody hbB).mono (fun c _ ⟨hp', hcnd⟩ => ⟨hp', by simpa [condHolds] using hcnd⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
    ((MonoPT.nil _ _ _).mono (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨hEq, hp', hcnd⟩ => by subst hEq; exact ⟨hSkip _ hp' (by simpa [condHolds] using hcnd), le_rfl⟩)
      (fun _ _ _ _ _ _ => le_rfl))).len_eq (by omega)

theorem sWhenNeInv {o lb k0 : Nat} {s : Fin k → Nat} {r z : Fin numRegs} {body : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode (.eq r z) body [] o)) (hl : body.length = lb)
    (hBody : BlockAt p (o + 1) body →
      SPT (spec := spec) w M p hp k t0 (o + 1) lb
        (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s)) :
    SPT (spec := spec) w M p hp k t0 o (lb + 2)
      (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  sWhenNe hb hl (fun _ pc' h => sInv_goto pc' h) (fun _ pc' h => sInv_goto pc' h) (fun _ h _ => h)
    fun hbB => sMono (hBody hbB) (fun _ h => h.1) (fun _ h => h)

theorem sWeak {o l kS kB : Nat} {R : RAMCfg numRegs → Prop} (hk : kS ≤ kB) (s0 : Fin k → Nat)
    (h : ∀ s : Fin k → Nat, SPT (spec := spec) w M p hp k t0 o l
      (fun c => SInv w fp hp k t0 m0 kB s c ∧ R c) (SInv w fp hp k t0 m0 kB s)) :
    SPT (spec := spec) w M p hp k t0 o l
      (fun c => SInv w fp hp k t0 m0 kS s0 c ∧ R c) (SInv w fp hp k t0 m0 kS s0) := by
  intro T c c' hpc ⟨hJ, hR⟩ hc'
  obtain ⟨hpc', ⟨hJ', hB⟩, ht⟩ := h (scrOfK hp k c) T c c' hpc
    ⟨⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1, hJ.2.2.2.2.2.2.1, fun _ _ => rfl⟩, hR⟩ hc'
  exact ⟨hpc', ⟨⟨hJ'.1, hJ'.2.1, hJ'.2.2.1, hJ'.2.2.2.1, hJ'.2.2.2.2.1, hJ'.2.2.2.2.2.1,
    hJ'.2.2.2.2.2.2.1, fun j hj => (hJ'.2.2.2.2.2.2.2 j (by omega)).trans (hJ.2.2.2.2.2.2.2 j hj)⟩, hB⟩, ht⟩

theorem sCfgKeep_mono (k0 : Nat) (kp : Fin numRegs → Bool) {o len : Nat} {s : Fin k → Nat}
    (code0 : List (RAMInstr numRegs)) (hw : 16 ≤ w) (hk : k0 ≤ k)
    (hb : BlockAt p o (shiftCode o code0)) (hl : code0.length = len)
    (hchk : cfgCheck (mkSSpec k k0 kp) code0 = true := by decide) :
    MonoPT (spec := spec) w M p o len (SInv w fp hp k t0 m0 k0 s)
      (fun c c' => SInv w fp hp k t0 m0 k0 s c' ∧ c.time ≤ c'.time ∧
        (∀ i, kp i = true → c'.data.regs i = c.data.regs i) ∧ BStream hp k t0 c ≤ BStream hp k t0 c')
      (BStream hp k t0) :=
  (cfgCheck_mono (mkSSpec k k0 kp) code0 (hp + k) 0 0 (hp + k) (hp + k + 1) 0 t0
    (fun y => y < hp + k0) (mscrK m0 hp k s) (BStream hp k t0) hb hl hchk
    (by dsimp only [mkSSpec]; omega) (bStream_mono hp k t0)
    (fun _ h => by cases h)
    (fun off hok _ a ha => by simp only [decide_eq_true_eq] at hok; omega)
    (fun h => by cases h) (fun _ _ => by omega) (fun _ _ hz => by omega)
    (fun off hok _ a ha c _ => by
      simp only [decide_eq_true_eq] at hok; dsimp only [BStream]; rcases hok with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (fun h => by cases h) (fun c _ => by dsimp only [BStream]; omega)
    (fun _ c _ => bStream_lt hw c)).mono
    (fun _ _ ⟨ht, _, hH, hW, hD, hP, hm0, hs⟩ =>
      ⟨ht, hH, (fun h => by cases h), (fun _ => ⟨hW, hD, by simpa using hP⟩),
       (fun _ h => by cases h), (fun _ h => by cases h), fun y hy => by
         by_cases hlt : y < hp
         · rw [hm0 y hlt, mscrK_lt hlt]
         · let j : Fin k := ⟨y - hp, by omega⟩
           have hj : y = hp + j.val := by dsimp [j]; omega
           rw [hj, hs j (by dsimp [j]; omega), mscrK_slot]⟩)
    (fun _ _ _ hI _ ⟨hC, htm, hk', _, _, hB⟩ =>
      ⟨⟨hC.1, (hk' regFp (by simp)).trans hI.2.1, hC.2.1,
        (hC.2.2.2.1 rfl).1, (hC.2.2.2.1 rfl).2.1, by simpa using (hC.2.2.2.1 rfl).2.2,
        fun a ha => (hC.2.2.2.2.2.2 a (by omega)).trans (mscrK_lt ha),
        fun j hj => (hC.2.2.2.2.2.2 (hp + j.val) (by omega)).trans (mscrK_slot m0 hp k s j)⟩,
       htm, fun i hi => hk' i (by simp [hi]), hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

theorem sCfg_mono (k0 : Nat) {o len : Nat} {s : Fin k → Nat} (code0 : List (RAMInstr numRegs))
    (hw : 16 ≤ w) (hk : k0 ≤ k) (hb : BlockAt p o (shiftCode o code0)) (hl : code0.length = len)
    (hchk : cfgCheck (mkSSpec k k0 (fun _ => false)) code0 = true := by decide) :
    SPT (spec := spec) w M p hp k t0 o len (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  (sCfgKeep_mono k0 (fun _ => false) code0 hw hk hb hl hchk).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.2⟩) (fun _ _ _ _ _ _ => le_rfl)

theorem sCfg0Keep_mono (kp : Fin numRegs → Bool) {o len k0 : Nat} {s : Fin k → Nat}
    (code0 : List (RAMInstr numRegs)) (hw : 16 ≤ w) (hb : BlockAt p o (shiftCode o code0))
    (hl : code0.length = len) (hchk : cfgCheck (mkSSpec0 kp) code0 = true := by decide) :
    MonoPT (spec := spec) w M p o len (SInv w fp hp k t0 m0 k0 s)
      (fun c c' => SInv w fp hp k t0 m0 k0 s c' ∧ c.time ≤ c'.time ∧
        (∀ i, kp i = true → c'.data.regs i = c.data.regs i) ∧ BStream hp k t0 c ≤ BStream hp k t0 c')
      (BStream hp k t0) :=
  (cfgCheck_mono (mkSSpec0 kp) code0 (hp + k) 0 0 (hp + k) (hp + k + 1) 0 t0
    (fun y => y < hp + min k0 k) (mscrK m0 hp k s) (BStream hp k t0) hb hl hchk
    (Nat.zero_le _) (bStream_mono hp k t0)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ _ => by omega) (fun _ _ hz => by omega)
    (fun _ h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    (fun c _ => by dsimp only [BStream]; omega) (fun _ c _ => bStream_lt hw c)).mono
    (fun _ _ ⟨ht, _, hH, hW, hD, hP, hm0, hs⟩ =>
      ⟨ht, hH, (fun h => by cases h), (fun _ => ⟨hW, hD, by simpa using hP⟩),
       (fun _ h => by cases h), (fun _ h => by cases h), fun y hy => by
         by_cases hlt : y < hp
         · rw [hm0 y hlt, mscrK_lt hlt]
         · let j : Fin k := ⟨y - hp, by omega⟩
           have hj : y = hp + j.val := by dsimp [j]; omega
           rw [hj, mscrK_slot]; exact hs j (by dsimp [j]; omega)⟩)
    (fun _ _ _ hI _ ⟨hC, htm, hk', _, _, hB⟩ =>
      ⟨⟨hC.1, (hk' regFp (by simp)).trans hI.2.1, hC.2.1,
        (hC.2.2.2.1 rfl).1, (hC.2.2.2.1 rfl).2.1, by simpa using (hC.2.2.2.1 rfl).2.2,
        fun a ha => (hC.2.2.2.2.2.2 a (by omega)).trans (mscrK_lt ha),
        fun j hj => by
          have := hC.2.2.2.2.2.2 (hp + j.val) (by have := j.isLt; omega)
          rw [mscrK_slot] at this; exact this⟩,
       htm, fun i hi => hk' i (by simp [hi]), hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

theorem sCfg0_mono {o len k0 : Nat} {s : Fin k → Nat} (code0 : List (RAMInstr numRegs))
    (hw : 16 ≤ w) (hb : BlockAt p o (shiftCode o code0)) (hl : code0.length = len)
    (hchk : cfgCheck (mkSSpec0 (fun _ => false)) code0 = true := by decide) :
    SPT (spec := spec) w M p hp k t0 o len (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  (sCfg0Keep_mono (fun _ => false) code0 hw hb hl hchk).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.2⟩) (fun _ _ _ _ _ _ => le_rfl)

theorem sPres {o len k0 : Nat} {s : Fin k → Nat} {P Q : RAMCfg numRegs → Prop}
    (is : List (RAMInstr numRegs)) (hb : BlockAt p o is) (hl : is.length = len)
    (hs : isSimpleAll is = true) (hns : progNoStore is = true) (hkp : progPreserves sKeep is = true)
    (hQ : ∀ c, SInv w fp hp k t0 m0 k0 s c → P c → Q (execs is c))
    (hT : ∀ c, SInv w fp hp k t0 m0 k0 s c → P c → InstrsTouchedBelow (BStream hp k t0 (execs is c)) is c) :
    SPT (spec := spec) w M p hp k t0 o len
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ P c) (fun c => SInv w fp hp k t0 m0 k0 s c ∧ Q c) :=
  (MonoPT.simple is hb hs fun c _ ⟨hI, hP⟩ _ =>
    ⟨⟨⟨sInv_of_pres is hI hns hkp, hQ c hI hP⟩,
      bStream_mono hp k t0 c _ (by rw [execs_time]; omega)⟩, hT c hI hP⟩).len_eq hl

theorem sNoMem {o len k0 : Nat} {s : Fin k → Nat} (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hl : is.length = len) (hnm : isNoMemSimpleAll is = true)
    (hns : progNoStore is = true) (hkp : progPreserves sKeep is = true) :
    SPT (spec := spec) w M p hp k t0 o len (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  MonoInv.simple is hb hl (isSimpleAll_of_noMemSimpleAll hnm) fun c _ hI _ =>
    ⟨sInv_of_pres is hI hns hkp, bStream_mono hp k t0 c _ (by rw [execs_time]; omega),
     noMemSimpleAll_instrsTouchedBelow _ hnm c⟩

theorem sEmit1 (b : BitVec 8) {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emit1 b)) :
    SPT (spec := spec) w M p hp k t0 o 24 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) := by
  have hb' : BlockAt p o (emit1Pre b ++ (wrCode ++ [.const u5 9, .bin .add xP xP u5])) := by
    simpa only [emit1, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 8 hb' rfl
  exact sSeqL (sNoMem (len := 8) (emit1Pre b) h1 rfl rfl rfl rfl)
    (sCfg0_mono (len := 16) (wrCode ++ [.const u5 9, .bin .add xP xP u5]) hw
      (by rwa [shiftCode_of_simple _ _ rfl]) rfl (by decide))

theorem sEmit2 (b1 b2 : BitVec 8) {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emit2 b1 b2)) :
    SPT (spec := spec) w M p hp k t0 o 48 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 24 hb (emit1_length b1)
  exact sSeqL (sEmit1 b1 hw h1) (sEmit1 b2 hw h2)

theorem sEmit3 (b1 b2 b3 : BitVec 8) {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emit3 b1 b2 b3)) :
    SPT (spec := spec) w M p hp k t0 o 72 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 24 hb (emit1_length b1)
  exact sSeqL (sEmit1 b1 hw h1) (sEmit2 b2 b3 hw h2)

theorem sEmit4 (b1 b2 b3 b4 : BitVec 8) {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emit4 b1 b2 b3 b4)) :
    SPT (spec := spec) w M p hp k t0 o 96 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 48 hb (emit2_length b1 b2)
  exact sSeqL (sEmit2 b1 b2 hw h1) (sEmit2 b3 b4 hw h2)

theorem sEmitVar {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w) (hb : BlockAt p o (emitVar o)) :
    SPT (spec := spec) w M p hp k t0 o 32 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  sCfg0_mono (emitVar 0) hw (by
    simpa [emitVar, varLoop, varBody, shiftCode_cons, shiftCode_append, shiftInstr,
      shiftCode_of_simple o varCalc rfl, shiftCode_of_simple o wrCode rfl,
      shiftCode_of_simple o varAdv rfl, Nat.add_assoc] using hb) rfl (by decide)

theorem sZeroLoop {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w) (hb : BlockAt p o (zeroLoop o)) :
    SPT (spec := spec) w M p hp k t0 o 20 (SInv w fp hp k t0 m0 k0 s) (SInv w fp hp k t0 m0 k0 s) :=
  sCfg0_mono (zeroLoop 0) hw (by
    simpa [zeroLoop, zeroBody, shiftCode_cons, shiftCode_append, shiftInstr,
      shiftCode_of_simple o wrCode rfl, shiftCode_of_simple o stepCode rfl,
      Nat.add_assoc] using hb) rfl (by decide)

/-- Unified loop combinator covering both `copyLoop` (`lm = 0, ls = 3`) and `convLoop` (`lm = 5, ls = 4`). -/
private theorem sBitLoop {oL lm ls k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (mid st : List (RAMInstr numRegs)) (hlm : mid.length = lm) (hls : st.length = ls)
    (hb : BlockAt p oL (.branch (.eq xS xE) (oL + (19 + lm + 14 + ls) + 2) ::
      ((rdCode ++ mid ++ wrCode ++ st) ++ [.jump oL])))
    (hmid : isNoMemSimpleAll mid = true) (hmidNs : progNoStore mid = true)
    (hmidKp : progPreserves (fun i => sKeep i || decide (i = xA ∨ i = xS)) mid = true)
    (hst : isNoMemSimpleAll st = true) (hstNs : progNoStore st = true)
    (hstKp : progPreserves (fun i => decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xA)) st = true)
    (hstPS : ∀ c, (execs st c).data.regs xP ≤ c.data.regs xP + 9 ∧ (execs st c).data.regs xS ≤ c.data.regs xS + 9)
    (hls1 : 1 ≤ ls) :
    SPT (spec := spec) w M p hp k t0 oL (19 + lm + 14 + ls + 2)
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0))
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) := by
  refine MonoInv.rawWhileLe hb (lb := 19 + lm + 14 + ls)
    (by simp only [List.length_append, hlm, hls]; rfl) rfl
    (fun _ pc' ⟨hI, hA, hS⟩ => ⟨sInv_goto pc' hI, hA, by simp only [goto]; omega⟩)
    (bStream_goto hp k t0) fun hbB => ?_
  have hb' : BlockAt p (oL + 1) (rdCode ++ (mid ++ (wrCode ++ st))) := by
    simpa only [List.append_assoc] using hbB
  obtain ⟨hbR, hb1⟩ := blockAt_split_wp 19 hb' rfl
  obtain ⟨hbM, hb2⟩ := blockAt_split_wp lm hb1 hlm
  obtain ⟨hbW, hbSt⟩ := blockAt_split_wp 14 hb2 rfl
  have sR := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := k) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 19)
    (P := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0))
    (Q := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0))
    rdCode hbR rfl rfl rfl rfl
    (fun c _ ⟨hA, hS⟩ =>
      have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xA ∨ i = xS)) rdCode c rfl
      ⟨by rw [hkp xA (by decide)]; exact hA, by rw [hkp xS (by decide), execs_time]; omega⟩)
    (fun c hI ⟨hA, hS⟩ => (rdCode_tch (B0 := BStream hp k t0 (execs rdCode c)) (c := c) (by
      rw [hI.2.2.2.1]; have := Nat.div_le_div_left hw (by omega : 0 < 16) (a := c.data.regs xS)
      have hlen : rdCode.length = 19 := rfl; have ht := hI.1
      dsimp only [BStream]; rw [execs_time, hlen]; omega)).1)
  let I : RAMCfg numRegs → Prop :=
    fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)
  have sM : SPT (spec := spec) w M p hp k t0 (oL + 1 + 19) lm I I :=
    MonoInv.simple mid hbM hlm (isSimpleAll_of_noMemSimpleAll hmid) fun c _ ⟨hI, hA, hS⟩ _ => by
      have htm := execs_time mid c
      have hkp := execs_preserves _ mid c hmidKp
      refine ⟨⟨⟨by have := hI.1; omega, (hkp regFp (by decide)).trans hI.2.1,
        (hkp regHp (by decide)).trans hI.2.2.1, (hkp xW (by decide)).trans hI.2.2.2.1,
        (hkp xD (by decide)).trans hI.2.2.2.2.1,
        by rw [hkp xP (by decide), htm]; have := hI.2.2.2.2.2.1; omega,
        fun a ha => by rw [execs_noStore mid c hmidNs]; exact hI.2.2.2.2.2.2.1 a ha,
        fun j hj => by rw [execs_noStore mid c hmidNs]; exact hI.2.2.2.2.2.2.2 j hj⟩,
        by rw [hkp xA (by decide)]; exact hA, by rw [hkp xS (by decide), htm]; omega⟩,
        bStream_mono hp k t0 _ _ (by omega), noMemSimpleAll_instrsTouchedBelow _ hmid c⟩
  have sW : SPT (spec := spec) w M p hp k t0 (oL + 1 + 19 + lm) 14 I I :=
    (sCfg0Keep_mono (fun i => decide (i = xA ∨ i = xS)) wrCode hw
      (by rwa [shiftCode_of_simple _ _ rfl]) rfl (by decide)).mono
      (fun _ _ h => h.1)
      (fun _ _ _ ⟨_, hA, hS⟩ _ ⟨hI', htm, hk', hB⟩ =>
        ⟨⟨hI', by rw [hk' xA (by decide)]; exact hA, by rw [hk' xS (by decide)]; omega⟩, hB⟩)
      (fun _ _ _ _ _ _ => le_rfl)
  have sSt : SPT (spec := spec) w M p hp k t0 (oL + 1 + 19 + lm + 14) ls I I :=
    MonoInv.simple st hbSt hls (isSimpleAll_of_noMemSimpleAll hst) fun c _ ⟨hI, hA, hS⟩ _ => by
      have htm : (execs st c).time = c.time + ls := by rw [execs_time, hls]
      have ht := hI.1; have hP := hI.2.2.2.2.2.1; obtain ⟨hp9, hs9⟩ := hstPS c
      have hpr := execs_preserves _ st c hstKp
      refine ⟨⟨⟨by omega, (hpr regFp (by decide)).trans hI.2.1, (hpr regHp (by decide)).trans hI.2.2.1,
        (hpr xW (by decide)).trans hI.2.2.2.1, (hpr xD (by decide)).trans hI.2.2.2.2.1,
        by rw [htm]; omega,
        fun a ha => by rw [execs_noStore st c hstNs]; exact hI.2.2.2.2.2.2.1 a ha,
        fun j hj => by rw [execs_noStore st c hstNs]; exact hI.2.2.2.2.2.2.2 j hj⟩,
        by rw [hpr xA (by decide)]; exact hA, by rw [htm]; omega⟩,
        bStream_mono hp k t0 _ _ (by omega), noMemSimpleAll_instrsTouchedBelow _ hst c⟩
  exact sSeqL (sSeq (sSeq sR sM) sW) sSt

theorem sCopyLoop {oL k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w) (hb : BlockAt p oL (copyLoop oL)) :
    SPT (spec := spec) w M p hp k t0 oL 38
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0))
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) :=
  sBitLoop hw [] stepCode rfl rfl (by simpa [copyLoop, bodyCode, List.append_assoc] using hb)
    rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨by simp +decide [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs],
      by simp +decide [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs]⟩) (by decide)

theorem sConvLoop {oL k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w) (hb : BlockAt p oL (convLoop oL)) :
    SPT (spec := spec) w M p hp k t0 oL 44
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0))
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) :=
  sBitLoop hw fixCode step8Code rfl rfl (by simpa [convLoop, cbodyCode, List.append_assoc] using hb)
    rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨by simp +decide [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs],
      by simp +decide [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs]⟩) (by decide)

theorem sLdArg {dst o k0 : Nat} {s : Fin k → Nat} (hd : fp + (dst + 1) < hp) (hb : BlockAt p o (ldArg dst)) :
    SPT (spec := spec) w M p hp k t0 o 3 (SInv w fp hp k t0 m0 k0 s)
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = m0 (fp + (dst + 1))) :=
  (sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := k) (t0 := t0) (m0 := m0)
    (s := s) (len := 3) (P := fun _ => True) (Q := fun c => c.data.regs u1 = m0 (fp + (dst + 1)))
    (ldArg dst) hb rfl rfl rfl rfl
    (fun _ hI _ => by simp +decide [ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hI.2.1, hI.2.2.2.2.2.2.1 _ hd])
    (fun c hI _ => by
      set B1 := BStream hp k t0 (execs (ldArg dst) c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp +decide only [ldArg, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.1]; omega)).mono
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)

theorem sStep0 {o k0 ptr : Nat} {s : Fin k → Nat} (hptr : ptr < hp) (hb : BlockAt p o step0) :
    SPT (spec := spec) w M p hp k t0 o 1
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr)
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = m0 ptr) :=
  sPres step0 hb rfl rfl rfl rfl
    (fun _ hI hu1 => by simp +decide [step0, execs_cons, execs_nil, exec, set_regs, hu1, hI.2.2.2.2.2.2.1 ptr hptr])
    (fun _ _ hu1 => by simp +decide [step0, InstrsTouchedBelow, InstrTouchedBelow, hu1]; dsimp only [BStream]; omega)

theorem sStep1 {o k0 ptr : Nat} {s : Fin k → Nat} (hptr : ptr + 1 < hp) (hb : BlockAt p o step1) :
    SPT (spec := spec) w M p hp k t0 o 3
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr)
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = m0 (ptr + 1)) :=
  sPres step1 hb rfl rfl rfl rfl
    (fun _ hI hu1 => by simp +decide [step1, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hu1, hI.2.2.2.2.2.2.1 _ hptr])
    (fun c _ hu1 => by
      set B1 := BStream hp k t0 (execs step1 c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp +decide only [step1, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, true_and, and_true, hu1]; omega)

@[expose] def walkSeq : List Bool → List (RAMInstr numRegs)
  | [] => []
  | false :: bs => step0 ++ walkSeq bs
  | true :: bs => step1 ++ walkSeq bs

abbrev walkLen : List Bool → Nat
  | [] => 0
  | false :: bs => 1 + walkLen bs
  | true :: bs => 3 + walkLen bs

@[expose] def walkPtr (m0 : Nat → Nat) (ptr : Nat) : List Bool → Nat
  | [] => ptr
  | false :: bs => walkPtr m0 (m0 ptr) bs
  | true :: bs => walkPtr m0 (m0 (ptr + 1)) bs

@[expose] def walkOk (m0 : Nat → Nat) (hp ptr : Nat) : List Bool → Prop
  | [] => True
  | false :: bs => ptr < hp ∧ walkOk m0 hp (m0 ptr) bs
  | true :: bs => ptr + 1 < hp ∧ walkOk m0 hp (m0 (ptr + 1)) bs

theorem sWalkSeq (bs : List Bool) :
    ∀ {o k0 ptr : Nat} {s : Fin k → Nat}, walkOk m0 hp ptr bs → BlockAt p o (walkSeq bs) →
      SPT (spec := spec) w M p hp k t0 o (walkLen bs)
        (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr)
        (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = walkPtr m0 ptr bs) := by
  induction bs with
  | nil =>
    intro _ _ _ _ _ _
    exact (MonoPT.nil _ _ _).mono (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨hEq, h⟩ => by subst hEq; exact ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ => le_rfl)
  | cons b bs ih =>
    intro o k0 ptr s hok hb
    cases b with
    | false => obtain ⟨h1, h2⟩ := blockAt_split_wp 1 hb rfl; exact sSeq (sStep0 hok.1 h1) (ih hok.2 h2)
    | true => obtain ⟨h1, h2⟩ := blockAt_split_wp 3 hb rfl; exact sSeq (sStep1 hok.1 h1) (ih hok.2 h2)

theorem sWalk (len dst : Nat) (bs : List Bool) {o k0 : Nat} {s : Fin k → Nat}
    (hd : fp + (dst + 1) < hp) (hok : walkOk m0 hp (m0 (fp + (dst + 1))) bs)
    (hb : BlockAt p o (ldArg dst ++ walkSeq bs)) (hl : 3 + walkLen bs = len := by rfl) :
    SPT (spec := spec) w M p hp k t0 o len (SInv w fp hp k t0 m0 k0 s)
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = walkPtr m0 (m0 (fp + (dst + 1))) bs) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 3 hb rfl
  exact sSeqL (sLdArg hd h1) (sWalkSeq bs hok h2) rfl hl

theorem sMask32 {o k0 ptr : Nat} {s : Fin k → Nat} (hptr : ptr + 1 < hp) (hb : BlockAt p o maskLoad32) :
    SPT (spec := spec) w M p hp k t0 o 7
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr) (SInv w fp hp k t0 m0 k0 s) :=
  sMono (sPres (Q := fun _ => True) maskLoad32 hb rfl rfl rfl rfl (fun _ _ _ => trivial) fun c _ hu1 => by
    set B1 := BStream hp k t0 (execs maskLoad32 c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp +decide only [maskLoad32, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
      set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hu1]; omega)
    (fun _ h => h) (fun _ h => h.1)

theorem sLenBlob {o k0 ptr : Nat} {s : Fin k → Nat} (hptr : ptr < hp) (hb : BlockAt p o lenBlob) :
    SPT (spec := spec) w M p hp k t0 o 5
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr) (SInv w fp hp k t0 m0 k0 s) :=
  sMono (sPres (Q := fun _ => True) lenBlob hb rfl rfl rfl rfl (fun _ _ _ => trivial) fun c _ hu1 => by
    set B1 := BStream hp k t0 (execs lenBlob c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp +decide only [lenBlob, InstrsTouchedBelow, InstrTouchedBelow, and_true, hu1]; omega)
    (fun _ h => h) (fun _ h => h.1)

theorem sCopyAll {o k0 ptr : Nat} {s : Fin k → Nat} (hw : 16 ≤ w) (hptr : ptr < hp)
    (hb : BlockAt p o (copyAll o)) :
    SPT (spec := spec) w M p hp k t0 o 44
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr) (SInv w fp hp k t0 m0 k0 s) := by
  obtain ⟨hbP, hbL⟩ := blockAt_split_wp 6 hb rfl
  have sP := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := k) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 6) (P := fun c => c.data.regs u1 = ptr)
    (Q := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) prepAll hbP rfl rfl rfl rfl
    (fun _ _ hu1 => ⟨by simp +decide [prepAll, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hu1]; omega,
      by simp +decide [prepAll, execs_cons, execs_nil, exec, set_regs]⟩)
    (fun c _ hu1 => by
      set B1 := BStream hp k t0 (execs prepAll c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp +decide only [prepAll, InstrsTouchedBelow, InstrTouchedBelow, and_true, hu1]; omega)
  exact sMono (sSeqL sP (sCopyLoop hw hbL)) (fun _ h => h) (fun _ h => h.1)

theorem sCopyClamp (k1 k2 : Nat) {o k0 ptr : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hptr : ptr < hp) (hb : BlockAt p o (prepClamp k1 k2 ++ copyLoop (o + 14))) :
    SPT (spec := spec) w M p hp k t0 o 52
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr) (SInv w fp hp k t0 m0 k0 s) := by
  obtain ⟨hbP, hbL⟩ := blockAt_split_wp 14 hb rfl
  have sP := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := k) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 14) (P := fun c => c.data.regs u1 = ptr)
    (Q := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) (prepClamp k1 k2) hbP rfl rfl rfl rfl
    (fun _ _ hu1 => ⟨by simp +decide [prepClamp, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hu1]; omega,
      by simp +decide [prepClamp, execs_cons, execs_nil, exec, set_regs]⟩)
    (fun c _ hu1 => by
      set B1 := BStream hp k t0 (execs (prepClamp k1 k2) c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp +decide only [prepClamp, InstrsTouchedBelow, InstrTouchedBelow, and_true, hu1]; omega)
  exact sMono (sSeqL sP (sCopyLoop hw hbL)) (fun _ h => h) (fun _ h => h.1)

theorem sCopyPad (k1 k2 : Nat) {o k0 ptr : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hptr : ptr < hp) (hb : BlockAt p o (copyPad k1 k2 o)) :
    SPT (spec := spec) w M p hp k t0 o 78
      (fun c => SInv w fp hp k t0 m0 k0 s c ∧ c.data.regs u1 = ptr) (SInv w fp hp k t0 m0 k0 s) := by
  dsimp only [copyPad] at hb
  obtain ⟨hb0, hbZ⟩ := blockAt_split_wp 58 hb (by simp [prepClamp, copyLoop_length, prepZero])
  obtain ⟨hb1, hbPZ⟩ := blockAt_split_wp 52 hb0 (by simp [prepClamp, copyLoop_length])
  exact sSeqL (sSeq (sCopyClamp k1 k2 hw hptr hb1) (sNoMem (len := 6) (prepZero k1 k2) hbPZ rfl rfl rfl rfl))
    (sZeroLoop hw hbZ)

theorem sSetupCode {o k0 : Nat} {s : Fin k → Nat} (hb : BlockAt p o (setupCode w)) :
    MonoPT (spec := spec) w M p o 13
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + k ∧
        ∀ a < hp + k, c.data.mem a = mscrK m0 hp k s a)
      (fun c c' => SInv w fp hp k t0 m0 k0 s c' ∧ c'.data.regs xA = c.data.regs xA ∧
        c'.data.regs xS = c.data.regs xS ∧ c'.data.regs xF = c.data.regs xF ∧
        c.time + 13 ≤ c'.time ∧ BStream hp k t0 c ≤ BStream hp k t0 c')
      (BStream hp k t0) :=
  (MonoPT.simple (setupCode w) hb rfl fun c _ ⟨ht, hF, hH, hm⟩ _ => by
    have htm : (execs (setupCode w) c).time = c.time + 13 := rfl
    have hBle := bStream_mono hp k t0 c (execs (setupCode w) c) (by omega)
    have hpr := execs_preserves (fun i : Fin numRegs =>
      decide (i = regFp ∨ i = regHp ∨ i = xA ∨ i = xS ∨ i = xF)) (setupCode w) c rfl
    refine ⟨⟨⟨by omega, (hpr regFp (by decide)).trans hF, (hpr regHp (by decide)).trans hH,
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
      fun a ha => by
        simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false, hH]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact (hm a (by omega)).trans (mscrK_lt ha),
      fun j hj => by
        simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          set_mem, Function.update_apply, ite_true, ite_false, hH]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact (hm (hp + j.val) (by omega)).trans (mscrK_slot m0 hp k s j)⟩,
      hpr xA (by decide), hpr xS (by decide), hpr xF (by decide), by omega, hBle⟩, ?_⟩
    set B1 := BStream hp k t0 (execs (setupCode w) c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp +decide only [setupCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
      set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hH]
    exact ⟨by omega, by omega⟩).len_eq rfl

theorem sFinCode (dst : Nat) {o : Nat} (hdst : fp + dst < hp) (hb : BlockAt p o (finCode dst)) :
    MonoPT (spec := spec) w M p o 10
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + k)
      (fun c c' => BStream hp k t0 c ≤ BStream hp k t0 c') (BStream hp k t0) :=
  (MonoPT.simple (finCode dst) hb rfl fun c _ ⟨_, hF, hH⟩ _ => by
    have hBle := bStream_mono hp k t0 c (execs (finCode dst) c) (by rw [execs_time]; omega)
    set B1 := BStream hp k t0 (execs (finCode dst) c); have : hp + k + 3 ≤ B1 := by dsimp only [B1, BStream]; omega
    refine ⟨hBle, ?_⟩
    simp +decide only [finCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
      set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hF, hH]
    exact ⟨by omega, by omega⟩).len_eq rfl

theorem sCloseClamp (C dst : Nat) {o k0 : Nat} {s : Fin k → Nat} (hw : 16 ≤ w)
    (hdst : fp + dst < hp) (hb : BlockAt p o (closeClamp C dst)) :
    MonoPT (spec := spec) w M p o 27 (SInv w fp hp k t0 m0 k0 s)
      (fun c c' => BStream hp k t0 c ≤ BStream hp k t0 c') (BStream hp k t0) := by
  obtain ⟨hbC, hbF⟩ := blockAt_split_wp 17 hb rfl
  have sC : SPT (spec := spec) w M p hp k t0 o 17 (SInv w fp hp k t0 m0 k0 s)
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + k) :=
    (MonoPT.simple (clampClear C) hbC rfl fun c _ hI _ => by
      have htm : (execs (clampClear C) c).time = c.time + 17 := rfl
      have hBle := bStream_mono hp k t0 c (execs (clampClear C) c) (by omega)
      have hpr := execs_preserves (fun i : Fin numRegs => decide (i = regFp ∨ i = regHp)) (clampClear C) c rfl
      have hmn : (C - (C - c.data.regs xP / 9)) * 9 ≤ c.data.regs xP := by omega
      have hdiv : (C - (C - c.data.regs xP / 9)) * 9 / w ≤ (9 * (c.time - t0)) / 16 :=
        le_trans (Nat.div_le_div_right (le_trans hmn hI.2.2.2.2.2.1))
          (Nat.div_le_div_left hw (by omega : 0 < 16))
      set B1 := BStream hp k t0 (execs (clampClear C) c)
      have hB1 : hp + k + 3 + (9 * (c.time - t0)) / 16 ≤ B1 := by
        dsimp only [B1, BStream]; rw [htm]
        have := Nat.div_le_div_right (c := 16) (show 9 * (c.time - t0) ≤ 9 * (c.time + 17 - t0) by omega); omega
      refine ⟨⟨⟨by have := hI.1; omega, (hpr regFp (by decide)).trans hI.2.1,
        (hpr regHp (by decide)).trans hI.2.2.1⟩, hBle⟩, ?_⟩
      simp +decide only [clampClear, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true,
        hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1]
      exact ⟨by omega, by omega, by omega⟩).len_eq rfl
  exact (MonoPT.seq sC (sFinCode dst hdst hbF) rfl (fun _ _ _ _ _ h => h.1)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl

end Combinators

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream
