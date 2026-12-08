/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BitStream -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-! # Macro-free 9-bit field copy (`copyLoop`, 38 instrs, lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BitCopy

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp)
open Prims (exec execs SafeAll safeAll_append execs_append execs_queries)
open MacroExtDet (DetB det_straight)
open MacroWord.Nav (fits_mono set_regs set_mem)
open Templates.BlobEqW (and_two_pow_sub_one and_two_pow_sub_one_lt shift_one_lt)
open Templates.BitStream (sb rdVal rdVal_lt rdVal_sb mask_shr memW memW_other sb_memW_lt sb_memW_field memW_inv wr_fits)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex forBlk maxField maxFields qfreeCheck smallP_of_maxFields_le qfree_of_check
  detBT4_straight detBT4_for detBT4Ex_seq)
open AutoCodec.Micro (RegOnlyAvoid execs_regOnly loopParts)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "RIs" => List (RAMInstr numRegs)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

abbrev xW    : Fin numRegs := ⟨2, by decide⟩
abbrev xMask : Fin numRegs := ⟨3, by decide⟩
abbrev xD    : Fin numRegs := ⟨4, by decide⟩
abbrev xP    : Fin numRegs := ⟨5, by decide⟩
abbrev xA    : Fin numRegs := ⟨6, by decide⟩
abbrev xS    : Fin numRegs := ⟨7, by decide⟩
abbrev xE    : Fin numRegs := ⟨8, by decide⟩
abbrev xB    : Fin numRegs := ⟨9, by decide⟩
abbrev xF    : Fin numRegs := ⟨10, by decide⟩
abbrev u1    : Fin numRegs := ⟨11, by decide⟩
abbrev u2    : Fin numRegs := ⟨12, by decide⟩
abbrev u3    : Fin numRegs := ⟨13, by decide⟩
abbrev u4    : Fin numRegs := ⟨14, by decide⟩
abbrev u5    : Fin numRegs := ⟨15, by decide⟩

@[expose] def rdCode : RIs :=
  [.bin .div u1 xS xW, .bin .mod u2 xS xW, .bin .add u1 xA u1, .load u3 u1,
   .bin .and u3 u3 xMask, .bin .shiftRight u3 u3 u2, .const u4 1, .bin .add u1 u1 u4,
   .load u1 u1, .const u5 9, .bin .add u5 u5 u2, .bin .sub u5 u5 xW,
   .bin .shiftLeft u5 u4 u5, .bin .sub u5 u5 u4, .bin .and u1 u1 u5,
   .bin .sub u5 xW u2, .bin .shiftLeft u1 u1 u5, .bin .or u3 u3 u1, .bin .and u3 u3 xB]
@[expose] def wrCode : RIs :=
  [.bin .div u1 xP xW, .bin .mod u2 xP xW, .bin .add u1 xD u1, .bin .sub u5 xW u2,
   .bin .shiftRight u4 u3 u5, .bin .shiftLeft u5 u4 u5, .bin .sub u3 u3 u5,
   .bin .shiftLeft u3 u3 u2, .load u5 u1, .bin .or u5 u5 u3, .store u1 u5,
   .const u5 1, .bin .add u1 u1 u5, .store u1 u4]
@[expose] def stepCode : RIs := [.const u5 9, .bin .add xP xP u5, .bin .add xS xS u5]
@[expose] def bodyCode : RIs := rdCode ++ wrCode ++ stepCode
@[expose] def copyLoop (oL : Nat) : RIs := .branch (.eq xS xE) (oL + 38) :: bodyCode ++ [.jump oL]

@[simp] theorem rdCode_length : rdCode.length = 19 := rfl
@[simp] theorem wrCode_length : wrCode.length = 14 := rfl
@[simp] theorem stepCode_length : stepCode.length = 3 := rfl
@[simp] theorem bodyCode_length : bodyCode.length = 36 := rfl
@[simp] theorem copyLoop_length (oL : Nat) : (copyLoop oL).length = 38 := rfl

theorem fits_two_pow_le {w c : Nat} (hw : 16 ≤ w) (hc : c < 2 ^ 16) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)
theorem two_mul_le_two_pow (w : Nat) (hw : 1 ≤ w) : 2 * w ≤ 2 ^ w := by
  have := Nat.lt_two_pow_self (n := w - 1)
  have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  omega

private theorem shl_mask_lt {w r x : Nat} (hr : r < w) (hw : 9 ≤ w) :
    (x &&& ((1 <<< (9 + r - w)) - 1)) <<< (w - r) < 2 ^ w := by
  rw [Nat.one_shiftLeft, and_two_pow_sub_one, Nat.shiftLeft_eq]
  by_cases h : 9 + r ≤ w
  · rw [show 9 + r - w = 0 by omega, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]; exact Nat.two_pow_pos w
  · calc x % 2 ^ (9 + r - w) * 2 ^ (w - r) < 2 ^ (9 + r - w) * 2 ^ (w - r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2 ^ 9 := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

@[expose] def Keep (c c' : Cfg) : Prop := ∀ i : Fin numRegs, i.val < 11 → rg c' i = rg c i

theorem regOnly_lt11 (skip : List (Fin numRegs)) (code : RIs) (c : Cfg)
    (h : RegOnlyAvoid ([regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF].filter (· ∉ skip)) code = true) :
    mm (execs code c) = mm c ∧ ∀ i : Fin numRegs, i.val < 11 → i ∉ skip → rg (execs code c) i = rg c i :=
  let ⟨hm, hr⟩ := execs_regOnly _ code c h
  ⟨hm, fun ⟨k, hk⟩ hlt hne => hr ⟨k, hk⟩ (List.mem_filter.mpr
    ⟨by simp only at hlt; interval_cases k <;> simp [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF],
     decide_eq_true hne⟩)⟩

theorem rdCode_tch {w a S B : Nat} {c : Cfg} (hW : rg c xW = w) (hA : rg c xA = a)
    (hS : rg c xS = S) (ha : a + S / w + 1 < B) : InstrsTouchedBelow B rdCode c := by
  simp +decide only [rdCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hA, hS, true_and, and_true]; exact ⟨by omega, ha⟩
theorem wrCode_tch {w d P B : Nat} {c : Cfg} (hW : rg c xW = w) (hD : rg c xD = d)
    (hP : rg c xP = P) (hd : d + P / w + 1 < B) : InstrsTouchedBelow B wrCode c := by
  simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hD, hP, true_and, and_true]; exact ⟨by omega, by omega, hd⟩

theorem rd_facts {w a S : Nat} (hw : 16 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S)
    (c : Cfg) (hW : rg c xW = w) (hM : rg c xMask = 2 ^ w - 1) (hA : rg c xA = a) (hS : rg c xS = S) (hB : rg c xB = 511) :
    SafeAll w rdCode c ∧ mm (execs rdCode c) = mm c ∧ Keep c (execs rdCode c) ∧
    rg (execs rdCode c) u3 = rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9 := by
  have hr : S % w < w := Nat.mod_lt _ (by omega); have hwfit : Fits w w := Nat.lt_two_pow_self
  have h2w := two_mul_le_two_pow w (by omega)
  have h5 : Fits w ((mm c (a + S / w) &&& 2 ^ w - 1) >>> (S % w)) := lt_of_le_of_lt (Nat.shiftRight_le _ _) (and_two_pow_sub_one_lt le_rfl)
  have h11 : Fits w (1 <<< (9 + S % w - w)) := shift_one_lt (by omega)
  have h12 : Fits w (1 <<< (9 + S % w - w) - 1) := fits_mono h11 (Nat.sub_le _ _)
  have h15 := shl_mask_lt (x := mm c (a + S / w + 1)) hr (by omega); have h16 := Nat.or_lt_two_pow h5 h15
  have ⟨hmR, hkR⟩ := regOnly_lt11 [] rdCode c rfl
  refine ⟨by micro_simp [rdCode, hW, hM, hA, hS, hB]
             exact ⟨fits_mono hfS (Nat.div_le_self _ _), fits_mono hwfit hr.le, fits_mono hfa (by omega),
               and_two_pow_sub_one_lt le_rfl, h5, fits_two_pow_le hw (by decide), hfa, fits_two_pow_le hw (by decide),
               by unfold Fits; omega, by unfold Fits; omega, h11, h12, lt_of_le_of_lt Nat.and_le_right h12,
               fits_mono hwfit (Nat.sub_le _ _), h15, h16, lt_of_le_of_lt Nat.and_le_left h16⟩,
    hmR, fun i hi => hkR i hi (by simp),
    by micro_simp [rdCode, hW, hM, hA, hS, hB]; unfold rdVal; rw [mask_shr (by omega), Nat.one_shiftLeft]; rfl⟩

theorem wr_facts {w d P g : Nat} (hw : 16 ≤ w) (hg : g < 2 ^ 9) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P)
    (c : Cfg) (hW : rg c xW = w) (hD : rg c xD = d) (hP : rg c xP = P) (h3 : rg c u3 = g) (hinv : mm c (d + P / w) < 2 ^ (P % w)) :
    SafeAll w wrCode c ∧ mm (execs wrCode c) = memW w (mm c) d P g ∧ Keep c (execs wrCode c) := by
  have hR : P % w < w := Nat.mod_lt _ (by omega)
  have hg' : g < 2 ^ w := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨f1, f2, f3, f4, f5⟩ := wr_fits (by omega) (P % w) g w (mm c (d + P / w)) hR le_rfl hg' hinv
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine ⟨by micro_simp [wrCode, hW, hD, hP, h3]
             exact ⟨fits_mono hfP (Nat.div_le_self _ _), fits_mono hwfit hR.le, fits_mono hfd (by omega),
               fits_mono hwfit (Nat.sub_le _ _), f1, lt_of_le_of_lt f2 hg', f3, f4, f5, fits_two_pow_le hw (by decide), hfd⟩,
    by micro_simp [wrCode, hW, hD, hP, h3]; rfl,
    fun i hi => AutoCodec.Micro.execs_avoidRegs [regHp, regFp, xW, xMask, xD, xP, xA, xS, xE, xB, xF] wrCode c rfl i
      (by fin_cases i <;> simp_all [regFp, regHp])⟩

@[expose] def BitInv (w a d P0 ev dP : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat)
    (tgt : Nat → Bool) (q0 S_v j : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧ rg c xA = a ∧ rg c xD = d ∧
  rg c xE = ev ∧ rg c xB = 511 ∧ rg c xS = S_v ∧ rg c xP = P0 + dP * j ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c i = rs i) ∧
  (∀ x, x < d → mm c x = m0 x) ∧ (∀ t, t < P0 → sb w (mm c) d t = sb w m0 d t) ∧
  (∀ u, u < dP * j → sb w (mm c) d (P0 + u) = tgt u) ∧
  mm c (d + (P0 + dP * j) / w) < 2 ^ ((P0 + dP * j) % w)

theorem bitLoopStep {w a d P0 ev dP S S' S'' j B g' q0 : Nat} {m0 : Nat → Nat} {rs : Fin numRegs → Nat}
    {tgt : Nat → Bool} {mid stp : RIs} {c : Cfg} (hw : 16 ≤ w) (hdP : dP ≤ 9) (hg' : g' < 2 ^ dP)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (hfd : Fits w (d + (P0 + dP * j) / w + 1)) (hfP : Fits w (P0 + dP * j))
    (haB : a + S / w + 1 < B) (hdB : d + (P0 + dP * j) / w + 1 < B)
    (hI : BitInv w a d P0 ev dP m0 rs tgt q0 S j c)
    (hmid : let c1 := execs rdCode c
      rg c1 xB = 511 → rg c1 xS = S → rg c1 u3 = rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9 →
      SafeAll w mid c1 ∧ InstrsTouchedBelow B mid c1 ∧ mm (execs mid c1) = mm c1 ∧
      rg (execs mid c1) u3 = g' ∧ rg (execs mid c1) xS = S' ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → rg (execs mid c1) i = rg c1 i)
    (hstp : let c3 := execs wrCode (execs mid (execs rdCode c))
      rg c3 xP = P0 + dP * j → rg c3 xS = S' →
      SafeAll w stp c3 ∧ InstrsTouchedBelow B stp c3 ∧ mm (execs stp c3) = mm c3 ∧
      rg (execs stp c3) xP = P0 + dP * j + dP ∧ rg (execs stp c3) xS = S'' ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → rg (execs stp c3) i = rg c3 i)
    (hfield : ∀ t' < dP, g'.testBit t' = tgt (dP * j + t')) :
    let c' := execs stp (execs wrCode (execs mid (execs rdCode c)))
    SafeAll w (rdCode ++ mid ++ wrCode ++ stp) c ∧ InstrsTouchedBelow B (rdCode ++ mid ++ wrCode ++ stp) c ∧
    BitInv w a d P0 ev dP m0 rs tgt q0 S'' (j + 1) c' := by
  have hw0 : 0 < w := by omega
  obtain ⟨hq0, hW, hM, hA, hD, hE, hB, hS, hP, hrs, hlow, hpre, hcopy, hinv⟩ := hI
  set P := P0 + dP * j
  obtain ⟨hsR, hmR, hkR, hu3R⟩ := rd_facts hw hfa hfS c hW hM hA hS hB
  obtain ⟨hsM, htM, hmM, hu3, hS2, hkM⟩ := hmid ((hkR xB (by decide)).trans hB) ((hkR xS (by decide)).trans hS) hu3R
  set c2 := execs mid (execs rdCode c)
  have h2 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → rg c2 i = rg c i := fun i hi hne => (hkM i hi hne).trans (hkR i hi)
  have hg9 : g' < 2 ^ 9 := lt_of_lt_of_le hg' (Nat.pow_le_pow_right (by norm_num) hdP)
  obtain ⟨hsW, hmW, hkW⟩ := wr_facts hw hg9 hfd hfP c2 ((h2 xW (by decide) (by decide)).trans hW)
    ((h2 xD (by decide) (by decide)).trans hD) ((h2 xP (by decide) (by decide)).trans hP) hu3 (by rw [hmM, hmR]; exact hinv)
  obtain ⟨hsS, htS, hmS, hP', hS'', hkS⟩ := hstp ((hkW xP (by decide)).trans ((h2 xP (by decide) (by decide)).trans hP))
    ((hkW xS (by decide)).trans hS2)
  set c' := execs stp (execs wrCode c2)
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c' i = rg c i :=
    fun i hi hS' hP' => (hkS i hi hP' hS').trans ((hkW i hi).trans (h2 i hi hS'))
  have hmem : mm c' = memW w (mm c) d P g' := by rw [hmS, hmW, hmM, hmR]
  have kr : ∀ {r : Fin numRegs} {v}, r.val < 11 → r ≠ xS → r ≠ xP → rg c r = v → rg c' r = v := fun h1 h2 h3 hv => (hregs _ h1 h2 h3).trans hv
  refine ⟨by simp only [safeAll_append, execs_append]; exact ⟨⟨⟨hsR, hsM⟩, hsW⟩, hsS⟩,
    by simp only [instrsTouchedBelow_append, execs_append]
       exact ⟨⟨⟨rdCode_tch hW hA hS haB, htM⟩, wrCode_tch ((h2 xW (by decide) (by decide)).trans hW)
         ((h2 xD (by decide) (by decide)).trans hD) ((h2 xP (by decide) (by decide)).trans hP) hdB⟩, htS⟩,
    by simp only [c', c2, execs_queries, hq0],
    kr (by decide) (by decide) (by decide) hW, kr (by decide) (by decide) (by decide) hM,
    kr (by decide) (by decide) (by decide) hA, kr (by decide) (by decide) (by decide) hD,
    kr (by decide) (by decide) (by decide) hE, kr (by decide) (by decide) (by decide) hB, hS'',
    by rw [hP', Nat.mul_succ]; omega, fun i hi h1 h2 => (hregs i hi h1 h2).trans (hrs i hi h1 h2),
    fun x hx => by have := Nat.zero_le (P / w); rw [hmem, memW_other (w := w) (mm c) d P g' x (by omega) (by omega)]; exact hlow x hx,
    fun t ht => by rw [hmem, sb_memW_lt hw0 _ _ _ _ _ (by omega)]; exact hpre t ht,
    fun u hu => by
      rw [hmem]; by_cases huu : u < dP * j
      · rw [sb_memW_lt hw0 _ _ _ _ _ (by omega)]; exact hcopy u huu
      · obtain ⟨t', rfl⟩ : ∃ t', u = dP * j + t' := ⟨u - dP * j, by omega⟩
        rw [show P0 + (dP * j + t') = P + t' by omega, sb_memW_field hw0 _ _ _ _ _ (by rw [Nat.mul_succ] at hu; omega) hinv]
        exact hfield t' (by rw [Nat.mul_succ] at hu; omega),
    by rw [hmem, show P0 + dP * (j + 1) = P + dP by rw [Nat.mul_succ]; omega]; exact memW_inv hw0 (mm c) d P g' dP (by omega) hg' hinv⟩

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : Prog}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

theorem seqC {o1 o2 N t1 t2 t B : Nat} {b1 b2 : RIs} {P Q R : Cfg → Prop}
    (h1 : D4E o1 b1 N P (fun _ => Q) t1 (fun _ => B)) (h2 : D4E o2 b2 N Q (fun _ => R) t2 (fun _ => B))
    (ho : o1 + b1.length = o2) (ht : t1 + t2 ≤ t) : D4E o1 (b1 ++ b2) N P (fun _ => R) t (fun _ => B) :=
  detBT4Ex_seq h1 h2 ho (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) ht
theorem monoNC {o N N' t B : Nat} {b : RIs} {P Q : Cfg → Prop}
    (h : D4E o b N P (fun _ => Q) t (fun _ => B)) (hN : N ≤ N') : D4E o b N' P (fun _ => Q) t (fun _ => B) :=
  h.mono (fun _ x => x) (fun _ _ _ _ x => x) le_rfl (fun _ _ _ => le_rfl) hN

theorem forLoop_detBT4 {oL N_sm B N : Nat} {cnd : RAMCond numRegs} {body : RIs}
    {Inv : Nat → Cfg → Prop} {gB : Cfg → Cfg} (hb : BlockAt p oL (forBlk cnd body oL))
    (hN : maxFields (forBlk cnd body oL) ≤ N_sm) (hqf : qfreeCheck body = true)
    (hInvG : ∀ k c pc', Inv k c → Inv k (goto c pc')) (hDone : ∀ c, c.pc = oL → Inv 0 c → condHolds c cnd = true)
    (hCont : ∀ k c, c.pc = oL → Inv (k + 1) c → condHolds c cnd = false) (hgB : ∀ c, execs body c = gB c)
    (hStep : ∀ k c, Inv (k + 1) c → SafeAll w body c ∧ InstrsTouchedBelow B body c ∧ Inv k (gB c)) :
    D4E oL (forBlk cnd body oL) N_sm (Inv N) (fun _ => Inv 0) (N * (body.length + 2) + 1) (fun _ => B) := by
  have hbm : maxFields body ≤ N_sm := le_trans (by simp [forBlk, RamSymExec.DetBT4.whileBlk]) hN
  have hoN : oL + (body.length + 2) ≤ N_sm := le_trans (by simp [forBlk, RamSymExec.DetBT4.whileBlk, maxField]; left; omega) hN
  have hB : BlockAt p (oL + 1) body := (loopParts body.length hb rfl).2.1
  exact ⟨_, detBT4_for cnd Inv (gB := gB) (fun _ => B) hb (smallP_of_maxFields_le hbm) (qfree_of_check hqf)
    hoN hInvG (fun _ _ => rfl) hDone hCont
    (fun k => ((detBT4_straight body (oL + 1) N_sm hB (fun c hc => (hStep k c hc).1)
      (fun c hc => (hStep k c hc).2.1) (smallP_of_maxFields_le hbm) (qfree_of_check hqf)).congr_g
      fun c _ _ => hgB c).mono' (fun _ h => h) (fun c _ hc _ => (hStep k c hc).2.2) le_rfl)
    (fun _ _ _ => le_rfl) N⟩

theorem rd_detBT4 (o N B : Nat) (hb : BlockAt p o rdCode) (a S : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (haB : a + S / w + 1 < B) (hN : maxFields rdCode ≤ N) :
    D4 o rdCode N (fun c => rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧ rg c xA = a ∧ rg c xS = S ∧ rg c xB = 511)
      (execs rdCode) (fun c c' => c'.queries = c.queries ∧ mm c' = mm c ∧ Keep c c' ∧
        rg c' u3 = rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9) 19 (fun _ => B) :=
  (detBT4_straight rdCode o N hb (fun c ⟨hW, hM, hA, hS, hB⟩ => (rd_facts hw hfa hfS c hW hM hA hS hB).1)
    (fun _ ⟨hW, _, hA, hS, _⟩ => rdCode_tch hW hA hS haB) (smallP_of_maxFields_le hN) (qfree_of_check rfl)).mono'
    (fun _ h => h) (fun c _ ⟨hW, hM, hA, hS, hB⟩ _ => let ⟨_, hm, hk, hu3⟩ := rd_facts hw hfa hfS c hW hM hA hS hB; ⟨execs_queries _ _, hm, hk, hu3⟩) le_rfl
theorem rd_det (o : Nat) (hb : BlockAt p o rdCode) (a S : Nat) (hw : 16 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    DetB (spec := spec) w M p o 19
      (fun c => rg c xW = w ∧ rg c xMask = 2 ^ w - 1 ∧ rg c xA = a ∧ rg c xS = S ∧ rg c xB = 511) (execs rdCode)
      (fun c c' => c'.queries = c.queries ∧ mm c' = mm c ∧ Keep c c' ∧
        rg c' u3 = rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9) 19 :=
  (rd_detBT4 o (maxFields rdCode) (a + S / w + 2) hb a S hw hfa hfS (by omega) le_rfl).toDetB

theorem wr_detBT4 (o N B : Nat) (hb : BlockAt p o wrCode) (d P g : Nat) (hw : 16 ≤ w) (hg : g < 2 ^ 9)
    (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P) (hdB : d + P / w + 1 < B) (hN : maxFields wrCode ≤ N) :
    D4 o wrCode N (fun c => rg c xW = w ∧ rg c xD = d ∧ rg c xP = P ∧ rg c u3 = g ∧ mm c (d + P / w) < 2 ^ (P % w))
      (execs wrCode) (fun c c' => c'.queries = c.queries ∧ mm c' = memW w (mm c) d P g ∧ Keep c c') 14 (fun _ => B) :=
  (detBT4_straight wrCode o N hb (fun c ⟨hW, hD, hP, h3, hinv⟩ => (wr_facts hw hg hfd hfP c hW hD hP h3 hinv).1)
    (fun _ ⟨hW, hD, hP, _, _⟩ => wrCode_tch hW hD hP hdB) (smallP_of_maxFields_le hN) (qfree_of_check rfl)).mono'
    (fun _ h => h) (fun c _ ⟨hW, hD, hP, h3, hinv⟩ _ => let ⟨_, hm, hk⟩ := wr_facts hw hg hfd hfP c hW hD hP h3 hinv; ⟨execs_queries _ _, hm, hk⟩) le_rfl
theorem wr_det (o : Nat) (hb : BlockAt p o wrCode) (d P g : Nat) (hw : 16 ≤ w) (hg : g < 2 ^ 9)
    (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P) :
    DetB (spec := spec) w M p o 14
      (fun c => rg c xW = w ∧ rg c xD = d ∧ rg c xP = P ∧ rg c u3 = g ∧ mm c (d + P / w) < 2 ^ (P % w))
      (execs wrCode) (fun c c' => c'.queries = c.queries ∧ mm c' = memW w (mm c) d P g ∧ Keep c c') 14 :=
  (wr_detBT4 o (maxFields wrCode) (d + P / w + 2) hb d P g hw hg hfd hfP (by omega) le_rfl).toDetB

@[expose] def CopyInv (w a d S0 P0 N : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (c : Cfg) : Prop :=
  k ≤ N ∧ BitInv w a d P0 (S0 + 9 * N) 9 m0 rs (fun t => sb w m0 a (S0 + t)) q0 (S0 + 9 * (N - k)) (N - k) c
@[expose] def bodyG (c : Cfg) : Cfg := execs stepCode (execs wrCode (execs rdCode c))

private theorem body_step {w a d S0 P0 N B : Nat} {m0 : Nat → Nat} {rs : Fin numRegs → Nat} {q0 k : Nat}
    (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d) (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B)
    (c : Cfg) (hI : CopyInv w a d S0 P0 N m0 rs q0 (k + 1) c) :
    SafeAll w bodyCode c ∧ InstrsTouchedBelow B bodyCode c ∧ CopyInv w a d S0 P0 N m0 rs q0 k (bodyG c) := by
  obtain ⟨hkN, hBI⟩ := hI; set j := N - (k + 1); set S := S0 + 9 * j
  have hlow := hBI.2.2.2.2.2.2.2.2.2.2.1; have hd_lt := hdB (9 * j) (by omega)
  have hst := bitLoopStep (mid := []) (stp := stepCode) (S' := S) (S'' := S + 9)
    (g' := rdVal w (mm c (a + S / w)) (mm c (a + S / w + 1)) (S % w) 9) hw le_rfl (rdVal_lt _ _ _ 9 (by omega))
    (fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S ≤ S0 + 9 * N by omega); omega))
    (fits_mono hfS0 (by omega))
    (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show P0 + 9 * j ≤ P0 + 9 * N by omega); omega))
    (fits_mono hfP0 (by omega)) (by have := hsrc S (by omega); have := Nat.zero_le ((P0 + 9 * j) / w); omega) hd_lt hBI
    (fun _ hS1 hu3 => ⟨trivial, trivial, rfl, hu3, hS1, fun _ _ _ => rfl⟩)
    (fun hP3 hS3 => let ⟨hm, hr⟩ := regOnly_lt11 [xP, xS] stepCode _ (by decide)
      ⟨by dsimp only [execs] at hP3 hS3; micro_simp [stepCode, hP3, hS3]
          exact ⟨fits_two_pow_le hw (by decide), fits_mono hfP0 (by omega), fits_mono hfS0 (by omega)⟩,
       by simp +decide [stepCode, InstrsTouchedBelow, InstrTouchedBelow], hm,
       by dsimp only [execs] at hP3; micro_simp [stepCode, hP3],
       by dsimp only [execs] at hS3; micro_simp [stepCode, hS3], fun i hi h1 h2 => hr i hi (by simp [h1, h2])⟩)
    (fun t' ht' => by rw [rdVal_sb (by omega) (mm c) a S 9 t' (by omega) ht']; unfold sb; rw [hlow _ (hsrc _ (by omega)), show S0 + (9 * j + t') = S + t' by omega])
  exact ⟨by simpa [bodyCode] using hst.1, by simpa [bodyCode] using hst.2.1, by omega,
    by rw [show N - k = j + 1 by omega, show S0 + 9 * (j + 1) = S + 9 by omega]; exact hst.2.2⟩

theorem body_det (oB : Nat) (hb : BlockAt p oB bodyCode) (a d S0 P0 N : Nat) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * N))
    (hfa : Fits w (a + (S0 + 9 * N) / w + 1)) (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d) :
    DetB (spec := spec) w M p oB 36 (CopyInv w a d S0 P0 N m0 rs q0 (k + 1)) bodyG
      (fun _ c' => CopyInv w a d S0 P0 N m0 rs q0 k c') 36 :=
  have hB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < d + (P0 + 9 * N) / w + 2 := fun t ht => by
    have := Nat.div_le_div_right (c := w) (show P0 + t ≤ P0 + 9 * N by omega); omega
  ((det_straight bodyCode oB hb).congr_g fun c _ _ => by simp [bodyCode, bodyG, execs_append]).mono'
    (fun c hc => (body_step hw hfS0 hfa hfP0 hfd hsrc hB c hc).1)
    (fun c _ hc _ => (body_step hw hfS0 hfa hfP0 hfd hsrc hB c hc).2.2) le_rfl

theorem copyLoop_detBT4 (oL N_sm B : Nat) (hb : BlockAt p oL (copyLoop oL)) (a d S0 P0 N : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * N))
    (hfa : Fits w (a + (S0 + 9 * N) / w + 1)) (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d) (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B)
    (hN : maxFields (copyLoop oL) ≤ N_sm) :
    D4E oL (copyLoop oL) N_sm (CopyInv w a d S0 P0 N m0 rs q0 N)
      (fun _ c' => CopyInv w a d S0 P0 N m0 rs q0 0 c') (N * 38 + 1) (fun _ => B) :=
  forLoop_detBT4 (cnd := .eq xS xE) (body := bodyCode) (Inv := CopyInv w a d S0 P0 N m0 rs q0) (gB := bodyG)
    hb hN rfl (fun _ _ _ hI => by simpa [CopyInv, BitInv, goto] using hI)
    (fun _ _ ⟨_, _, _, _, _, _, hE, _, hS, _⟩ => by simp [condHolds, hE, hS])
    (fun _ _ _ ⟨hk, _, _, _, _, _, hE, _, hS, _⟩ => by simp [condHolds, hE, hS]; omega)
    (fun _ => by simp [bodyCode, bodyG, execs_append]) (fun _ c hc => body_step hw hfS0 hfa hfP0 hfd hsrc hdB c hc)

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.BitCopy
