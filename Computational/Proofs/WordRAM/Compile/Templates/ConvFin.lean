/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

/-! # Macro-free `BitVec (8 n) → bytes` conversion finisher (`convFin`, lane L1e) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ConvFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp BlobAt)
open Prims (exec execs execs_queries)
open MacroWord.Nav (fits_mono set_regs)
open Templates.BlobEqW (le_wordsFor_mul)
open Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 fits_two_pow_le seqC)
open Templates.ConvLoop (convLoop ConvInv convB convLoop_detBT4)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxFields qfreeCheck smallP_of_maxFields_le qfree_of_check
  detBT4_straight_reflective detBT4_param_wit)
open AutoCodec.Micro (execs_avoidRegs blkSplit)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

section Frame

@[expose] def frameF : Nat → (Nat → Bool) → List Bool
  | 0, _ => [false]
  | n + 1, f => true :: (List.ofFn (fun i : Fin 8 => f i.val) ++ frameF n (fun j => f (j + 8)))

theorem frameF_length (n : Nat) (f : Nat → Bool) : (frameF n f).length = 9 * n + 1 := by
  induction n generalizing f with | zero => rfl | succ n ih => simp [frameF, ih]; omega

theorem frameF_getElem (n : Nat) (f : Nat → Bool) (t : Nat) (ht : t < (frameF n f).length) :
    (frameF n f)[t] = if t = 9 * n then false else if t % 9 = 0 then true else f (8 * (t / 9) + t % 9 - 1) := by
  induction n generalizing f t with
  | zero => have : t = 0 := by simp [frameF] at ht; omega
            subst this; rfl
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t =>
      simp only [frameF, List.getElem_cons_succ]
      by_cases h8 : t < 8
      · rw [List.getElem_append_left (by simpa using h8), List.getElem_ofFn,
          Nat.mod_eq_of_lt (by omega : t + 1 < 9), Nat.div_eq_of_lt (by omega : t + 1 < 9)]
        simp only [show t + 1 ≠ 9 * (n + 1) by omega, show t + 1 ≠ 0 by omega, ite_false]; congr 1; omega
      · have hlen : (List.ofFn (fun i : Fin 8 => f i.val)).length = 8 := List.length_ofFn
        rw [List.getElem_append_right (by rw [hlen]; omega)]; simp only [hlen]
        rw [ih, show (t + 1) % 9 = (t - 8) % 9 by omega, show (t + 1) / 9 = (t - 8) / 9 + 1 by omega]
        by_cases hz : t - 8 = 9 * n
        · simp only [hz, ite_true, show t + 1 = 9 * (n + 1) by omega]
        · simp only [hz, ite_false, show t + 1 ≠ 9 * (n + 1) by omega]; split; · rfl
          · congr 1; omega

theorem encode_bytes_frameF (l : List (BitVec 8)) (f : Nat → Bool)
    (h : ∀ j (hj : j < l.length) i, i < 8 → l[j].getLsbD i = f (8 * j + i)) : BitCodec.encode l = frameF l.length f := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    change true :: (BitCodec.encode b ++ BitCodec.encode l) = frameF (l.length + 1) f; simp only [frameF]
    have hb : BitCodec.encode b = List.ofFn (fun i : Fin 8 => f i.val) :=
      congrArg List.ofFn <| funext fun i => by simpa using h 0 (Nat.zero_lt_succ _) i.val i.isLt
    rw [hb, ih (fun j => f (j + 8))]
    intro j hj i hi; have := h (j + 1) (by simp; omega) i hi; simp only [List.getElem_cons_succ] at this
    rwa [show 8 * (j + 1) + i = 8 * j + i + 8 by omega] at this

theorem encode_bv_getD {k : Nat} (v : BitVec k) (j : Nat) : (BitCodec.encode v).getD j false = v.getLsbD j := by
  change (List.ofFn fun (i : Fin k) => v.getLsbD i.val).getD j false = _
  by_cases hj : j < k <;> simp [List.getD_eq_getElem?_getD, hj, BitVec.getLsbD_of_ge, show ¬ j < k → k ≤ j by omega]

theorem encode_bv_length {k : Nat} (v : BitVec k) : (BitCodec.encode v).length = k := by
  change (List.ofFn fun (i : Fin k) => v.getLsbD i.val).length = k; simp

end Frame

section Template

@[expose] def openCodeRaw (w dst hdr w0 hpStep eVal pVal : Nat) : List Instr :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .bin .add xA xA xB, .copy xF regHp, .const u2 hdr, .store xF u2, .bin .add xD xF xB,
   .const u2 w0, .store xD u2, .const u2 hpStep, .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xE eVal, .const xS 0, .const xP pVal]

@[expose] def openCode (w n dst : Nat) : List Instr :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .bin .add xA xA xB, .copy xF regHp, .const u2 (9 * n + 1), .store xF u2, .bin .add xD xF xB,
   .const u2 0, .store xD u2, .const u2 (wordsFor w (9 * n + 1) + 1), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xE (8 * n), .const xS 0, .const xP 0]
@[expose] def closeCode (dst : Nat) : List Instr := [.const u1 dst, .bin .add u1 regFp u1, .store u1 xF]
@[expose] def convFin (w n dst oF : Nat) : List Instr := openCode w n dst ++ (convLoop (oF + 24) ++ closeCode dst)
@[simp] theorem openCode_length (w n dst : Nat) : (openCode w n dst).length = 24 := rfl
@[simp] theorem convFin_length (w n dst oF : Nat) : (convFin w n dst oF).length = 71 := rfl
@[expose] def convExtra (n : Nat) : Nat := 44 * n + 28

@[expose] def openM1 (m0 : Nat → Nat) (hp hdr w0 : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp hdr) (hp + 1) w0

@[expose] def openRs (w fp hp x hpStep eVal : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + hpStep else if i = regFp then fp else if i = xW then w
  else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 1 else if i = xA then x + 1
  else if i = xE then eVal else if i = xB then 511 else if i = xF then hp else 0

theorem wordsFor_le_self {w L : Nat} (hw : 0 < w) : wordsFor w L ≤ L := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul; obtain ⟨a, rfl⟩ : ∃ a, w = a + 1 := ⟨w - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, L = b + 1 := ⟨L - 1, by omega⟩
    rw [show b + 1 + (a + 1) - 1 = b + a + 1 by omega]; nlinarith

theorem div_le_wordsFor {w L : Nat} (hw : 0 < w) : L / w ≤ wordsFor w L := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_le_div_right (by omega)

theorem div_lt_wordsFor {w L i : Nat} (hw : 0 < w) (h : i < L) : i / w < wordsFor w L :=
  (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le h (le_wordsFor_mul hw))

theorem mask_eq {w : Nat} (hw : 1 ≤ w) : (1 <<< (w - 1) - 1) + (1 <<< (w - 1) - 1) + 1 = 2 ^ w - 1 := by
  rw [Nat.one_shiftLeft]; have h1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  omega

abbrev OpenPost (w fp hp x hpStep eVal hdr w0 pVal q0 : Nat) (m0 : Nat → Nat) (c' : Cfg) : Prop :=
  c'.queries = q0 ∧ rg c' xW = w ∧ rg c' xMask = 2 ^ w - 1 ∧ rg c' xA = x + 1 ∧ rg c' xD = hp + 1 ∧
  rg c' xE = eVal ∧ rg c' xB = 511 ∧ rg c' xS = 0 ∧ rg c' xP = pVal ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c' i = openRs w fp hp x hpStep eVal i) ∧
  mm c' = openM1 m0 hp hdr w0

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : Prog}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

theorem openCodeRaw_detBT4 {o N_sm B dst hdr w0 hpStep eVal pVal q0 fp hp x : Nat} {m0 : Nat → Nat}
    (hb : BlockAt p o (openCodeRaw w dst hdr w0 hpStep eVal pVal)) (hm : maxFields (openCodeRaw w dst hdr w0 hpStep eVal pVal) ≤ N_sm)
    (hw : 16 ≤ w) (hx : m0 (fp + (dst + 1)) = x) (hfd : Fits w (fp + (dst + 1))) (hfx : Fits w (x + 1))
    (hfh : Fits w (hp + hpStep)) (hfH : Fits w hdr) (hfw0 : Fits w w0) (hfe : Fits w eVal) (hfpv : Fits w pVal)
    (hhp1 : 1 ≤ hpStep) (hB1 : fp + (dst + 1) < B) (hB2 : hp + 1 < B) :
    D4 o (openCodeRaw w dst hdr w0 hpStep eVal pVal) N_sm
      (fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0)
      (execs (openCodeRaw w dst hdr w0 hpStep eVal pVal))
      (fun _ => OpenPost w fp hp x hpStep eVal hdr w0 pVal q0 m0) 24 (fun _ => B) := by
  have hwf : Fits w w := Nat.lt_two_pow_self; have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpw1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hpw2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hmask := mask_eq (w := w) (by omega)
  exact detBT4_straight_reflective (openCodeRaw w dst hdr w0 hpStep eVal pVal) o N_sm hb rfl hm
    (fun _ ⟨_, hfp, hhp, hm'⟩ => by
      micro_simp [openCodeRaw, hfp, hhp, hm', hfd1, hx]
      and_intros <;> first
        | (rw [hmask]; unfold Fits; omega) | (rw [hsh]; unfold Fits; omega)
        | exact fits_mono hfd (by omega) | exact hfx | exact fits_mono hfh (by omega)
        | exact hfH | exact hfw0 | exact hfe | exact hfpv | exact fits_mono hwf (by omega) | exact fits_two_pow_le hw (by norm_num))
    (fun _ ⟨_, hfp, hhp, _⟩ => by
      simp +decide only [openCodeRaw, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, hfp, hhp, hfd1, true_and, and_true]; exact ⟨hB1, by omega, hB2⟩)
    (fun _ _ ⟨hq, hfp, hhp, hm'⟩ => by
      micro_simp [OpenPost, openCodeRaw, openM1, hq, hfp, hhp, hm', hfd1, hx, hmask]
      rintro ⟨k, hk⟩ hi h1 h2; simp only at hi; interval_cases k <;> simp_all [openRs, regHp, regFp, Fin.ext_iff])

theorem closeCode_detBT4 {o N_sm B dst fp val : Nat} (hb : BlockAt p o (closeCode dst))
    (hm : maxFields (closeCode dst) ≤ N_sm) (hfD : Fits w (fp + dst)) (hB : fp + dst < B)
    {Pre : Cfg → Prop} (hPre : ∀ c, Pre c → rfp c = fp ∧ rg c xF = val) :
    D4 o (closeCode dst) N_sm Pre (execs (closeCode dst))
      (fun c c' => c'.queries = c.queries ∧ rfp c' = fp ∧ rhp c' = rhp c ∧ mm c' = Function.update (mm c) (fp + dst) val)
      3 (fun _ => B) :=
  detBT4_straight_reflective (closeCode dst) o N_sm hb rfl hm
    (fun c hc => by have hfp := (hPre c hc).1; micro_simp [closeCode, hfp]; exact ⟨fits_mono hfD (by omega), hfD⟩)
    (fun c hc => by
      simp +decide only [closeCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, true_and, and_true, (hPre c hc).1]; exact hB)
    (fun c _ hc => let ⟨hfp, hxF⟩ := hPre c hc; let hk := execs_avoidRegs [regFp, regHp] (closeCode dst) c rfl
      ⟨execs_queries _ _, (hk regFp (by decide)).trans hfp, hk regHp (by decide), by micro_simp [closeCode, hfp, hxF]⟩)

theorem openLoopClose_detBT4 {o N_sm tO tL t : Nat} {op lp cl : List Instr}
    {Pre : Cfg → Prop} {Post : Cfg → Cfg → Prop} {B : Cfg → Nat}
    (hb : BlockAt p o (op ++ (lp ++ cl))) (hN : maxFields (op ++ (lp ++ cl)) ≤ N_sm)
    (hqf : qfreeCheck (op ++ (lp ++ cl)) = true) (ht : tO + (tL + 3) ≤ t)
    (hP : ∀ {q0 fp hp m0}, (∃ c0, Pre c0 ∧ c0.queries = q0 ∧ rfp c0 = fp ∧ rhp c0 = hp ∧ mm c0 = m0) →
      ∃ (Inv0 Inv1 : Cfg → Prop) (B0 : Nat),
        (∀ c, Pre c → c.queries = q0 → rfp c = fp → rhp c = hp → mm c = m0 → B0 ≤ B c) ∧
        D4E o op N_sm (fun c => c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0) (fun _ => Inv0) tO (fun _ => B0) ∧
        D4E (o + op.length) lp N_sm Inv0 (fun _ => Inv1) tL (fun _ => B0) ∧
        D4E (o + op.length + lp.length) cl N_sm Inv1
          (fun _ c' => ∀ c, Pre c → c.queries = q0 → rfp c = fp → rhp c = hp → mm c = m0 → Post c c') 3 (fun _ => B0)) :
    D4E o (op ++ (lp ++ cl)) N_sm Pre Post t B := by
  refine detBT4_param_wit hb (smallP_of_maxFields_le hN) (qfree_of_check hqf) (fun c => (c.queries, rfp c, rhp c, mm c)) ?_
  rintro ⟨q0, fp, hp, m0⟩ ⟨c0, hPre0, heq⟩
  simp only [Prod.mk.injEq] at heq; obtain ⟨h1, h2, h3, h4⟩ := heq
  obtain ⟨Inv0, Inv1, B0, hB0, hO4, hL4, hC4⟩ := hP ⟨c0, hPre0, h1, h2, h3, h4⟩
  exact (seqC hO4 (seqC hL4 hC4 rfl le_rfl) rfl ht).mono
    (fun _ ⟨_, h⟩ => by simpa [Prod.mk.injEq] using h)
    (fun c _ _ ⟨hPre, h⟩ hPost => by simp only [Prod.mk.injEq] at h; exact hPost c hPre h.1 h.2.1 h.2.2.1 h.2.2.2)
    le_rfl (fun c _ ⟨hPre, h⟩ => by simp only [Prod.mk.injEq] at h; exact hB0 c hPre h.1 h.2.1 h.2.2.1 h.2.2.2) le_rfl

theorem closeBlob_detBT4 {o N_sm B dst hb0 fp hp x w0 eVal q0 : Nat} {m0 : Nat → Nat} {res : List Bool}
    {Inv : Cfg → Prop} (hClose : BlockAt p o (closeCode dst)) (hmC : maxFields (closeCode dst) ≤ N_sm)
    (hw0 : 0 < w) (hfD : Fits w (fp + dst)) (hB : fp + dst < B) (hdst : fp + dst < hp) (hbh : hb0 ≤ hp)
    (hInv : ∀ c, Inv c → c.queries = q0 ∧
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c i = openRs w fp hp x (wordsFor w res.length + 1) eVal i) ∧
      (∀ a, a < hp + 1 → mm c a = openM1 m0 hp res.length w0 a) ∧
      ∀ i (hi : i < res.length), sb w (mm c) (hp + 1) i = res[i]) :
    D4E o (closeCode dst) N_sm Inv
      (fun _ c' => c'.queries = q0 ∧ rfp c' = fp ∧ rhp c' = hp + (wordsFor w res.length + 1) ∧
        (∀ a, a < hp → a ≠ fp + dst → mm c' a = m0 a) ∧ mm c' (fp + dst) = hp ∧
        BlobAt w (mm c') hb0 (rhp c') hp res) 3 (fun _ => B) :=
  ((closeCode_detBT4 (spec := spec) (M := M) (B := B) (fp := fp) (val := hp) hClose hmC hfD hB
    fun c hc => let ⟨_, hr, _, _⟩ := hInv c hc
      ⟨(hr regFp (by decide) (by decide) (by decide)).trans rfl, (hr xF (by decide) (by decide) (by decide)).trans rfl⟩).mono'
    (fun _ h => h) (fun c _ hc ⟨hq', hfp', hhp', hm'⟩ => by
      obtain ⟨hq, hr, hlow, hsb⟩ := hInv c hc
      have hhp : rhp c = hp + (wordsFor w res.length + 1) := (hr regHp (by decide) (by decide) (by decide)).trans rfl
      refine ⟨hq'.trans hq, hfp', hhp'.trans hhp,
        fun a ha hne => by rw [hm', Function.update_of_ne hne, hlow a (by omega)]; simp [openM1, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
        by rw [hm', Function.update_self], ?_⟩
      rw [hhp'.trans hhp]
      refine ⟨by rw [hm', Function.update_of_ne (by omega), hlow hp (by omega)]; simp [openM1], hbh, by omega, ?_⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hm']
      have hsbm : sb w (Function.update (mm c) (fp + dst) hp) (hp + 1) i = sb w (mm c) (hp + 1) i := by
        unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
      rw [hsbm, hsb i hi]) le_rfl).toEx

theorem openBlobFin_detBT4 {n hdr w0 eVal pVal tL : Nat} {lp : List Instr} {src res : List Bool}
    {hbase dst room oF N_sm : Nat} (hroom : 2 ≤ room) (hw : 16 ≤ w) (hlp : lp.length = 44) (hqf : qfreeCheck lp = true)
    (hRes : res.length = hdr) (hhdr : hdr ≤ 44 * n + 20) (hw0' : w0 < 2 ^ 16) (heVal : eVal ≤ 8 * n) (hpVal : pVal ≤ 9)
    (htL : 24 + (tL + 3) ≤ convExtra n)
    (hblk : BlockAt p oF (openCodeRaw w dst hdr w0 (wordsFor w hdr + 1) eVal pVal ++ (lp ++ closeCode dst)))
    (hN : maxFields (openCodeRaw w dst hdr w0 (wordsFor w hdr + 1) eVal pVal ++ (lp ++ closeCode dst)) ≤ N_sm)
    (hBody : ∀ (q0 fp hp : Nat) (m0 : Nat → Nat),
      fp + dst + room ≤ hbase → 0 < hbase → hbase ≤ hp → Fits w (hp + convExtra n) →
      BlobAt w m0 hbase hp (m0 (fp + (dst + 1))) src → BlockAt p (oF + 24) lp → maxFields lp ≤ N_sm →
      ∃ Inv0 Inv1 : Cfg → Prop,
        (∀ c, OpenPost w fp hp (m0 (fp + (dst + 1))) (wordsFor w hdr + 1) eVal hdr w0 pVal q0 m0 c → Inv0 c) ∧
        D4E (oF + 24) lp N_sm Inv0 (fun _ => Inv1) tL (fun _ => hp + convExtra n) ∧
        ∀ c, Inv1 c → c.queries = q0 ∧
          (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → rg c i = openRs w fp hp (m0 (fp + (dst + 1))) (wordsFor w hdr + 1) eVal i) ∧
          (∀ a, a < hp + 1 → mm c a = openM1 m0 hp hdr w0 a) ∧
          ∀ i (hi : i < hdr), sb w (mm c) (hp + 1) i = res[i]'(hRes.symm ▸ hi)) :
    D4E oF (openCodeRaw w dst hdr w0 (wordsFor w hdr + 1) eVal pVal ++ (lp ++ closeCode dst)) N_sm
      (fun c => (rfp c + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ rhp c ∧ Fits w (rhp c + convExtra n)) ∧
        BlobAt w (mm c) hbase (rhp c) (mm c (rfp c + (dst + 1))) src)
      (fun c c' => c'.queries = c.queries ∧ rfp c' = rfp c ∧ rhp c' = rhp c + (wordsFor w hdr + 1) ∧
        (∀ a, a < rhp c → a ≠ rfp c + dst → mm c' a = mm c a) ∧ mm c' (rfp c + dst) = rhp c ∧
        BlobAt w (mm c') hbase (rhp c') (rhp c) res)
      (convExtra n) (fun c => rhp c + convExtra n) := by
  obtain ⟨hOpen, hLC⟩ := blkSplit (oB := oF + 24) (hblk : BlockAt p oF _) rfl
  obtain ⟨hLoop, hClose⟩ := blkSplit (oB := oF + 68) hLC (by simp [hlp])
  have hw0 : 0 < w := by omega
  have hmO : maxFields (openCodeRaw w dst hdr w0 (wordsFor w hdr + 1) eVal pVal) ≤ N_sm := le_trans (by simp) hN
  have hmL : maxFields lp ≤ N_sm := le_trans (by simp) hN
  have hmC : maxFields (closeCode dst) ≤ N_sm := le_trans (by simp) hN
  refine openLoopClose_detBT4 (tO := 24) (tL := tL) hblk hN (by simp [openCodeRaw, closeCode, qfreeCheck, MacroExtDet.isQuery, hqf]) htL ?_
  rintro q0 fp hp m0 ⟨c0, ⟨⟨hdr', hb0, hbh, hfit⟩, hbl⟩, hq0, hfp0, hhp0, hm0⟩
  simp only [hfp0, hhp0, hm0] at hdr' hbh hfit hbl
  set x := m0 (fp + (dst + 1)); have hxp := hbl.2.2.1; have hWl := wordsFor_le_self (w := w) (L := hdr) hw0
  set B0 := hp + convExtra n
  have hfit' : Fits w (hp + (44 * n + 28)) := hfit
  obtain ⟨Inv0, Inv1, hO, hL4, hC⟩ := hBody q0 fp hp m0 hdr' hb0 hbh hfit hbl hLoop hmL
  refine ⟨Inv0, Inv1, B0, fun _ _ _ _ hhp _ => hhp ▸ le_rfl, ?_, hL4, ?_⟩
  · exact ((openCodeRaw_detBT4 (spec := spec) (M := M) (B := B0) hOpen hmO hw rfl (fits_mono hfit' (by omega))
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_two_pow_le hw hw0')
      (fits_mono hfit' (by omega)) (fits_two_pow_le hw (by omega)) (by omega) (by dsimp [B0, convExtra]; omega)
      (by dsimp [B0, convExtra]; omega)).mono' (fun _ h => h) (fun _ _ _ h => hO _ h) le_rfl).toEx
  · rw [Nat.add_assoc, show (openCodeRaw w dst hdr w0 (wordsFor w hdr + 1) eVal pVal).length + lp.length = 68 by simp [openCodeRaw, hlp]]
    exact (closeBlob_detBT4 (spec := spec) (M := M) (B := B0) (hb0 := hbase) (fp := fp) (hp := hp) (x := x) (w0 := w0)
      (eVal := eVal) (q0 := q0) (m0 := m0) (res := res) hClose hmC hw0 (fits_mono hfit' (by omega))
      (by dsimp [B0, convExtra]; omega) (by omega) hbh (fun c hc => let ⟨hq, hr, hlow, hsb⟩ := hC c hc
        ⟨hq, hRes.symm ▸ hr, hRes.symm ▸ hlow, fun i hi => hsb i (hRes ▸ hi)⟩)).mono
      (fun _ h => h) (fun _ _ _ _ hPost c _ hq' hfp' hhp' hm' => by rw [hq', hfp', hhp', hm']; exact hRes ▸ hPost)
      le_rfl (fun _ _ _ => le_rfl) le_rfl

theorem convFin_detBT4 (n : Nat) (l : List Bool) (hl : l.length = 8 * n) (hbase dst room oF N_sm : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (convFin w n dst oF)) (hN : maxFields (convFin w n dst oF) ≤ N_sm) :
    D4E oF (convFin w n dst oF) N_sm
      (fun c => (rfp c + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ rhp c ∧ Fits w (rhp c + convExtra n)) ∧
        BlobAt w (mm c) hbase (rhp c) (mm c (rfp c + (dst + 1))) l)
      (fun c c' => c'.queries = c.queries ∧ rfp c' = rfp c ∧ rhp c' = rhp c + (wordsFor w (9 * n + 1) + 1) ∧
        (∀ a, a < rhp c → a ≠ rfp c + dst → mm c' a = mm c a) ∧ mm c' (rfp c + dst) = rhp c ∧
        BlobAt w (mm c') hbase (rhp c') (rhp c) (frameF n (fun j => l.getD j false)))
      (convExtra n) (fun c => rhp c + convExtra n) := by
  have hw0 : 0 < w := by omega
  refine openBlobFin_detBT4 (n := n) (hdr := 9 * n + 1) (w0 := 0) (eVal := 8 * n) (pVal := 0) (tL := n * 44 + 1)
    hroom hw (by simp) rfl (frameF_length ..) (by omega) (by omega) le_rfl (by omega) (by unfold convExtra; omega) hblk hN ?_
  intro q0 fp hp m0 hdr hb0 hbh hfit ⟨_, hbx, hxp, hunp⟩ hLoop hmL
  set x := m0 (fp + (dst + 1)); have hfit' : Fits w (hp + (44 * n + 28)) := hfit
  have hW8 := div_le_wordsFor (w := w) (L := 8 * n) hw0; have hW9 := div_le_wordsFor (w := w) (L := 9 * n) hw0
  have hW9' := wordsFor_le_self (w := w) (L := 9 * n) hw0; have hxp8 : x + 1 + wordsFor w (8 * n) ≤ hp := hl ▸ hxp
  set m1 := openM1 m0 hp (9 * n + 1) 0; set rs1 := openRs w fp hp x (wordsFor w (9 * n + 1) + 1) (8 * n)
  refine ⟨ConvInv w (x + 1) (hp + 1) n m1 rs1 q0 n, ConvInv w (x + 1) (hp + 1) n m1 rs1 q0 0,
    fun _ ⟨hq, hW, hM, hA, hD, hE, hB, hS, hP, hR, hm'⟩ =>
      ⟨le_rfl, hq, hW, hM, hA, hD, hE, hB, by simpa using hS, by simpa using hP, hR, fun _ _ => congrFun hm' _,
        fun _ ht => absurd ht (Nat.not_lt_zero _), fun _ ht => by omega, by simp [hm', openM1]⟩,
    convLoop_detBT4 (spec := spec) (M := M) (oF + 24) N_sm (hp + convExtra n) hLoop (x + 1) (hp + 1) n m1 rs1 q0 hw
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
      (fun i hi => by have := div_lt_wordsFor hw0 hi; omega)
      (fun t ht => by have := Nat.div_le_self t w; dsimp only [convExtra]; omega) hmL,
    fun c ⟨_, hq, _, _, _, _, _, _, _, _, hr, hlow, _, hsb, htop⟩ => ⟨hq, hr, hlow, fun i hi => by
      rw [frameF_getElem]; by_cases hi9 : i = 9 * n
      · subst hi9; simp only [ite_true]; simp only [Nat.sub_zero, Nat.zero_add] at htop; exact testBit_false_of_lt_pow htop le_rfl
      · simp only [hi9, ite_false]; have hsbi := hsb i (by omega); simp only [Nat.zero_add] at hsbi
        rw [hsbi]; unfold convB; split; · rfl
        · have hj : 8 * (i / 9) + i % 9 - 1 < l.length := by omega
          have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) l).mp hunp _ hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hsrc]; unfold sb
          have hlt : x + 1 + (8 * (i / 9) + i % 9 - 1) / w < hp := lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_wordsFor hw0 hj) _) hxp
          simp [m1, openM1, show x + 1 + (8 * (i / 9) + i % 9 - 1) / w ≠ hp + 1 by omega,
            show x + 1 + (8 * (i / 9) + i % 9 - 1) / w ≠ hp by omega]⟩⟩

end Det
end Template
end Computational.Proofs.WordRAM.Compile.Templates.ConvFin
