/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy -- proof-setup: allow-public-import

/-! # Byte-string finishers `cons` / `takeK` / `drop` / `take` (lane L1c), RAM level -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.BytesFin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp)
open Prims (execs SafeAll Safe exec)
open MacroExtDet (DetB)
open MacroWord.Nav (fits_mono)
open Templates.BitStream (sb)
open Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 fits_two_pow_le seqC monoNC)
open Templates.BlobCopy (setupCode tailCode SegSt SetupPre SegPre TailOut setup_detBT4 tail_detBT4)
open Touched.Basic (InstrsTouchedBelow InstrTouchedBelow)
open RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxFields blockAt_split detBT4_straight_reflective)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def litCode (g : Nat) : List Instr := [.const u1 g, .store xD u1, .const xP 9]
@[expose] def ldArg (dst : Nat) : List Instr := [.const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1]

@[expose] def proCons (dst : Nat) : List Instr :=
  ldArg dst ++ [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .const xS 0, .bin .add xA u1 u4, .const u5 9, .bin .add u3 u2 u5]

@[expose] def proTakeK (dst K : Nat) : List Instr :=
  ldArg dst ++ [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div u3 u2 u5,
    .const xS K, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9, .bin .mul xE xS u5,
    .const xS 0, .bin .add u3 xE u4, .bin .add xA u1 u4]

@[expose] def proDrop (dst : Nat) : List Instr :=
  ldArg dst ++ [.load xS u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u2 u1, .bin .sub xE u2 u4,
    .const u5 9, .bin .div u3 xE u5, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9,
    .bin .mul xS xS u5, .bin .sub u3 xE xS, .bin .add u3 u3 u4, .bin .add xA u1 u4]

@[expose] def proTake (dst : Nat) : List Instr :=
  ldArg dst ++ [.load xS u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u2 u1, .bin .sub xE u2 u4,
    .const u5 9, .bin .div u3 xE u5, .bin .sub u5 xS u3, .bin .sub xS xS u5, .const u5 9,
    .bin .mul xE xS u5, .const xS 0, .bin .add u3 xE u4, .bin .add xA u1 u4]

@[expose] def shape (w : Nat) (pro : List Instr) (mid : Nat → List Instr) (ml dst o : Nat) : List Instr :=
  pro ++ setupCode w ++ mid (o + pro.length + 13) ++ tailCode (o + pro.length + 13 + ml) dst
@[simp] theorem litCode_length (g : Nat) : (litCode g).length = 3 := rfl
@[simp] theorem proCons_length (dst : Nat) : (proCons dst).length = 10 := rfl
@[simp] theorem proTakeK_length (dst K : Nat) : (proTakeK dst K).length = 16 := rfl
@[simp] theorem proDrop_length (dst : Nat) : (proDrop dst).length = 18 := rfl
@[simp] theorem proTake_length (dst : Nat) : (proTake dst).length = 18 := rfl

local macro "bf_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec,
    List.cons_append, List.nil_append, _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
    Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

local notation "D4" => DetBT4 (spec := spec) w M p
local notation "D4E" => DetBT4Ex (spec := spec) w M p

@[expose] def ProPost (fp hp : Nat) (m0 : Nat → Nat) (q0 L a S E f : Nat) (c : Cfg) : Prop :=
  SetupPre fp hp L a S E f m0 q0 c
@[expose] def PassSt (w fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (P a S E f : Nat) (c : Cfg) : Prop := SegPre w fp hp L m0 q0 cont P a S E f c
@[expose] def TailPost (w fp hp hb0 dst : Nat) (m0 : Nat → Nat) (q0 L : Nat) (bs : List Bool) (c' : Cfg) : Prop :=
  TailOut w fp hp L hb0 dst m0 q0 bs c'
@[expose] def ProPre (fp hp : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (c : Cfg) : Prop :=
  c.queries = q0 ∧ rfp c = fp ∧ rhp c = hp ∧ mm c = m0 ∧ rg c xF = f0

local macro "bf_pro" hb:ident hw:ident "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| exact detBT4_straight_reflective _ _ _ $hb rfl le_rfl
    (fun _ ⟨_, hfp, _, hm, _⟩ => by
      bf_ev [ldArg, hfp, hm, $ds,*]
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) $hw
      unfold Fits at *; and_intros <;> omega)
    (fun _ ⟨_, hfp, _, hm, _⟩ => by bf_ev [ldArg, hfp, hm, $ds,*]; try (and_intros <;> omega); try omega)
    (fun _ _ ⟨hq, hfp, hhp, hm, hf⟩ => by bf_ev [ProPost, SetupPre, ldArg, hq, hfp, hhp, hm, hf, $ds,*]))

theorem shape_detBT4 (dst o B : Nat) (pro : List Instr) (mid : Nat → List Instr) (ml : Nat)
    (hml : (mid (o + pro.length + 13)).length = ml) (hb : BlockAt p o (shape w pro mid ml dst o)) (Pre : Cfg → Prop)
    (fp hp L hb0 : Nat) (m0 : Nat → Nat) (q0 a0 S0 E0 f0 : Nat) (cont : Nat → Bool) (P a S N f : Nat)
    (bs : List Bool) (tp tm : Nat)
    (hpro : D4 o pro (maxFields pro) Pre (execs pro) (fun _ => ProPost fp hp m0 q0 L a0 S0 E0 f0) tp (fun _ => B))
    (hmid : D4E (o + pro.length + 13) (mid (o + pro.length + 13)) (maxFields (mid (o + pro.length + 13)))
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a0 S0 E0 f0)
      (fun _ => PassSt w fp hp L m0 q0 cont P a S (S + 9 * N) f) tm (fun _ => B))
    (hw : 16 ≤ w) (hL : bs.length = L) (hPN : P + 9 * N + 1 = L) (hcont : ∀ i, i < P → cont i = bs.getD i false)
    (hsb : ∀ t, t < 9 * N → sb w m0 a (S + t) = bs.getD (P + t) false) (hlast : bs.getD (L - 1) false = false)
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfS : Fits w (S + 9 * N)) (hfa : Fits w (a + (S + 9 * N) / w + 1))
    (hfL : Fits w L) (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfdst : Fits w (fp + dst))
    (hsrc : ∀ i, i < S + 9 * N → a + i / w < hp) (hB : hp + 1 + (P + 9 * N) / w + 1 < B) :
    D4E o (shape w pro mid ml dst o) (maxFields (shape w pro mid ml dst o)) Pre
      (fun _ => TailPost w fp hp hb0 dst m0 q0 L bs) (tp + 13 + tm + (N * 38 + 1 + 10)) (fun _ => B) := by
  obtain ⟨hbPSM, hbT⟩ := blockAt_split (oB := o + pro.length + 13 + ml) (hb : BlockAt p o _) (by simp [hml]; omega)
  have _ := Nat.zero_le ((P + 9 * N) / w); set Nsh := maxFields (shape w pro mid ml dst o)
  have h1 := (hpro.mono_N (N' := Nsh) (by simp [Nsh, shape])).toEx
  have h2 := ((setup_detBT4 (spec := spec) (M := M) (o + pro.length) B hbPSM.left.right fp hp L a0 S0 E0 f0 m0 q0
    (fun _ => false) hw (fits_mono hfh (by have := Nat.zero_le ((L - 1) / w); omega)) (by omega)).mono_N (N' := Nsh)
    (by simp [Nsh, shape])).toEx
  have h3 := monoNC (N' := Nsh) hmid (by simp [Nsh, shape])
  have h4 := monoNC (N' := Nsh) (tail_detBT4 (spec := spec) (M := M) (o + pro.length + 13 + ml) dst B hbT fp hp L hb0
    m0 q0 cont P a S N f bs hw hL hPN hcont hsb hlast hdst hhb hfS hfa hfL hfh hfdst hsrc hB) (by simp [Nsh, shape])
  exact (seqC (seqC (seqC h1 h2 rfl le_rfl) h3 (by simp; omega) le_rfl) h4 (by simp [hml]; omega) le_rfl).eq_blk rfl

theorem lit_detBT4 (o g B : Nat) (hb : BlockAt p o (litCode g)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 a S E f : Nat) (hw : 16 ≤ w) (hg : g < 512) (hB : hp + 1 < B) :
    D4 o (litCode g) (maxFields (litCode g)) (PassSt w fp hp L m0 q0 (fun _ => false) 0 a S E f) (execs (litCode g))
      (fun _ => PassSt w fp hp L m0 q0 (fun i => g.testBit i) 9 a S E f) 3 (fun _ => B) :=
  detBT4_straight_reflective (litCode g) o _ hb rfl le_rfl
    (fun _ _ => by bf_ev [litCode]; exact ⟨fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega)⟩)
    (fun _ ⟨⟨_, _, _, _, _, _, hD, _⟩, _⟩ => by bf_ev [litCode, hD]; exact hB)
    (fun _ _ ⟨⟨hq, hfp, hhp, hW, hM, hB', hD, _, hlow, hhd, _, _⟩, hA, hS, hE, hF⟩ => by
      bf_ev [PassSt, SegPre, SegSt, litCode, hq, hfp, hhp, hW, hM, hB', hD, hA, hS, hE, hF]
      exact ⟨fun x hx => by simp [show x ≠ hp + 1 by omega]; exact hlow x hx, by simp [hhd],
        fun i hi => by unfold sb; simp [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w)],
        by simp [Nat.div_eq_of_lt (by omega : 9 < w), Nat.mod_eq_of_lt (by omega : 9 < w)]; exact hg⟩)

theorem lit_det (o g : Nat) (hb : BlockAt p o (litCode g)) (fp hp L : Nat) (m0 : Nat → Nat)
    (q0 a S E f : Nat) (hw : 16 ≤ w) (hg : g < 512) :
    DetB (spec := spec) w M p o 3 (PassSt w fp hp L m0 q0 (fun _ => false) 0 a S E f) (execs (litCode g))
      (fun _ => PassSt w fp hp L m0 q0 (fun i => g.testBit i) 9 a S E f) 3 :=
  (lit_detBT4 o g (hp + 2) hb fp hp L m0 q0 a S E f hw hg (by omega)).toDetB

theorem proCons_detBT4 (o dst B : Nat) (hb : BlockAt p o (proCons dst)) (fp hp v Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hLx : m0 v = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hf3 : Fits w (Lx + 9))
    (hB1 : fp + (dst + 1) < B) (hB2 : v < B) :
    D4 o (proCons dst) (maxFields (proCons dst)) (ProPre fp hp m0 q0 f0) (execs (proCons dst))
      (fun _ => ProPost fp hp m0 q0 (Lx + 9) (v + 1) 0 (Lx - 1) f0) 10 (fun _ => B) := by
  bf_pro hb hw [proCons, hv, hLx]

theorem proTakeK_detBT4 (o dst K B : Nat) (hb : BlockAt p o (proTakeK dst K)) (fp hp v Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hLx : m0 v = Lx)
    (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1)) (hfL : Fits w Lx) (hK : Fits w K)
    (hL1 : 1 ≤ Lx) (hB1 : fp + (dst + 1) < B) (hB2 : v < B) :
    D4 o (proTakeK dst K) (maxFields (proTakeK dst K)) (ProPre fp hp m0 q0 f0) (execs (proTakeK dst K))
      (fun _ => ProPost fp hp m0 q0 ((K - (K - (Lx - 1) / 9)) * 9 + 1) (v + 1) 0 ((K - (K - (Lx - 1) / 9)) * 9) f0)
      16 (fun _ => B) := by
  bf_pro hb hw [proTakeK, hv, hLx]

theorem proDrop_detBT4 (o dst B : Nat) (hb : BlockAt p o (proDrop dst)) (fp hp v nv pa Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv)
    (hpa : m0 (v + 1) = pa) (hLx : m0 pa = Lx) (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1))
    (hf3 : Fits w (pa + 1)) (hfL : Fits w Lx) (hfn : Fits w nv) (hL1 : 1 ≤ Lx)
    (hB1 : fp + (dst + 1) < B) (hB2 : v + 1 < B) (hB3 : pa < B) :
    D4 o (proDrop dst) (maxFields (proDrop dst)) (ProPre fp hp m0 q0 f0) (execs (proDrop dst))
      (fun _ => ProPost fp hp m0 q0 (Lx - 1 - (nv - (nv - (Lx - 1) / 9)) * 9 + 1) (pa + 1)
        ((nv - (nv - (Lx - 1) / 9)) * 9) (Lx - 1) f0) 18 (fun _ => B) := by
  bf_pro hb hw [proDrop, hv, hnv, hpa, hLx]

theorem proTake_detBT4 (o dst B : Nat) (hb : BlockAt p o (proTake dst)) (fp hp v nv pa Lx f0 : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hnv : m0 v = nv)
    (hpa : m0 (v + 1) = pa) (hLx : m0 pa = Lx) (hf1 : Fits w (fp + (dst + 1))) (hf2 : Fits w (v + 1))
    (hf3 : Fits w (pa + 1)) (hfL : Fits w Lx) (hfn : Fits w nv) (hL1 : 1 ≤ Lx)
    (hB1 : fp + (dst + 1) < B) (hB2 : v + 1 < B) (hB3 : pa < B) :
    D4 o (proTake dst) (maxFields (proTake dst)) (ProPre fp hp m0 q0 f0) (execs (proTake dst))
      (fun _ => ProPost fp hp m0 q0 ((nv - (nv - (Lx - 1) / 9)) * 9 + 1) (pa + 1) 0
        ((nv - (nv - (Lx - 1) / 9)) * 9) f0) 18 (fun _ => B) := by
  bf_pro hb hw [proTake, hv, hnv, hpa, hLx]

end Blocks
end Computational.Proofs.WordRAM.Compile.Templates.BytesFin
