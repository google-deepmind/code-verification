/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import

/-! # Macro-free unary word and one-word scalar templates (lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.UnaryWord

open _root_.MainSecurity (RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Interface (numRegs regHp regFp Slots Repr exprFitsW)
open Spec (FramePre)
open Prims (exec execs SafeAll Safe safeAll_append execs_append loadSlot storeSlot loadOff Repr_update)
open Compose (FinPost)
open Templates.Scalar (r2 r3 r4 r5 RegOp copyFin copyFin_spec copyFin_length storeFin pre_fits Src
  boxFin boxFin_spec boxFin_length box_pre upd3_hp upd3_hp1)
open ExprCompile (Gen GenOK codeUn)
open Touched.Basic (isSimpleAll InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append
  storeSlot_instrsTouchedBelow GenOKT genTouched_un_simple framePre_win_lt_hp)

local notation "Cfg" => RAMCfg numRegs
local notation "Instr" => RAMInstr numRegs
local notation "FP" => FramePre
local notation "RP" => Interface.Repr
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

@[expose] def q6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def q7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def q8 : Fin numRegs := ⟨8, by decide⟩
@[expose] def q9 : Fin numRegs := ⟨9, by decide⟩
@[expose] def q10 : Fin numRegs := ⟨10, by decide⟩

@[expose] def Pres (c c' : Cfg) : Prop := rfp c' = rfp c ∧ rhp c' = rhp c ∧ mm c' = mm c

local macro "sw_simp" : tactic =>
  `(tactic| simp only [SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, execs, exec, RAMData.set, RAMBinOp.eval,
    Pres, Function.update_apply, q6, q7, q8, q9, q10, r2, r3, r4, r5, regFp, regHp, loadSlot, loadOff, storeSlot,
    List.cons_append, List.nil_append, Fin.mk.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte,
    OfNat.ofNat_ne_zero, true_and, and_true, Nat.reduceEqDiff, Nat.add_zero] at *)
local macro "sw_close" : tactic =>
  `(tactic| (and_intros <;> first | rfl | trivial | assumption | exact if_congr Iff.rfl rfl rfl |
    ((try simp only [Fits] at *); omega) | ((try simp only [Fits] at *); split_ifs <;> omega)))

variable {S : Sig}

section UnaryOps

variable {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {Γ : List (Ty S)}

private theorem gen_unary_both (o : O.Op) {a : Expr O Γ (O.dom o)} (F : Nat → List Instr) (K : Nat)
    (hK : ∀ dst, (F dst).length = K) (hS : ∀ dst, isSimpleAll (F dst) = true)
    (hF : ∀ (ρ : Env Γ) (hb dst room : Nat) (offs : Slots) (c : Cfg), 2 ≤ room →
      FP w enc ρ offs hb dst room K c → RP w enc hb (rhp c) (mm c) (O.dom o) (a.eval ρ) (mm c (rfp c + (dst + 1))) →
      SafeAll w (F dst) c ∧ InstrsTouchedBelow (rhp c + K) (F dst) c ∧
      FinPost w enc (O.cod o) hb dst K (O.eval o (a.eval ρ)) c (execs (F dst) c)) :
    (∀ ga la ra Xa, GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (codeUn ga la (fun _ dst _ => F dst)) (la + K) (max 2 (ra + 1)) (fun ρ => Xa ρ + K) (.op o a)) ∧
    (∀ ga la ra Xa, GenOKT w M enc B ga la ra Xa a →
      GenOKT w M enc B (codeUn ga la (fun _ dst _ => F dst)) (la + K) (max 2 (ra + 1)) (fun ρ => Xa ρ + K) (.op o a)) := by
  have hOK : ∀ ga la ra Xa, GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (codeUn ga la (fun _ dst _ => F dst)) (la + K) (max 2 (ra + 1)) (fun ρ => Xa ρ + K) (.op o a) := by
    intro ga la ra Xa ⟨hlA, tA, hbA, okA⟩
    refine ⟨fun _ _ _ => by simp [codeUn, hlA, hK], fun ρ => tA ρ + K,
      fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega, fun p offs dst room oP hr hblk => ?_⟩
    simp only [codeUn] at hblk
    have hF' := fun ρ hb c hP (_ : exprFitsW w enc (.op o a) ρ) ha => hF ρ hb dst room offs c (by omega) (hK dst ▸ hP) ha
    simpa [hK] using Compose.ExprOK.unary (.op o a) a offs dst room oP la tA (F dst) (by omega)
      (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (hlA offs (dst + 1) oP ▸ hblk.right)
      (fun _ h => h.1) (fun ρ hb c hP hE ha => (hF' ρ hb c hP hE ha).1)
      (fun ρ hb c hP hE ha => hK dst ▸ (hF' ρ hb c hP hE ha).2.2)
  exact ⟨hOK, fun ga la ra Xa hA => GenOKT.of_genOK (hOK ga la ra Xa hA.toGenOK)
    (genTouched_un_simple (.op o a) a (fun _ dst => F dst) K (fun _ => K) hA le_rfl (fun _ => hK)
      (fun _ => hS) (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun offs dst room ρ hb c hrm hP _ ha => (hF ρ hb dst room offs c hrm hP ha).2.1)⟩

structure SameReprSpec (enc : Enc S) {O : Ops S} (o : O.Op) : Prop where
  repr : ∀ (w hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    RP w enc hb hp mem (O.dom o) v x → RP w enc hb hp mem (O.cod o) (O.eval o v) x

@[expose] def copyCode (ga : Gen) (la : Nat) : Gen := codeUn ga la (fun _ dst _ => copyFin (dst + 1) dst)

theorem gen_copy_both (o : O.Op) (sp : SameReprSpec enc o) (a : Expr O Γ (O.dom o)) :
    (∀ ga la ra Xa, GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (copyCode ga la) (la + 6) (max 2 (ra + 1)) (fun ρ => Xa ρ + 6) (.op o a)) ∧
    (∀ ga la ra Xa, GenOKT w M enc B ga la ra Xa a →
      GenOKT w M enc B (copyCode ga la) (la + 6) (max 2 (ra + 1)) (fun ρ => Xa ρ + 6) (.op o a)) :=
  gen_unary_both o (fun dst => copyFin (dst + 1) dst) 6 (fun _ => copyFin_length ..) (fun _ => rfl)
    fun _ hb dst _ _ c hrm hP ha => by
      have hpf := pre_fits hP; have h0 := hpf.1 0 (by omega); have h1 := hpf.1 1 (by omega)
      have hd0 := framePre_win_lt_hp hP (j := 0) (by omega); have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
      have ⟨hs, hfp⟩ := copyFin_spec (dst + 1) hb dst _ c h1.1 h1.2 (by simpa using h0.1) (by simpa using h0.2)
        (by omega) (sp.repr w hb _ _ _ _ ha)
      exact ⟨hs, by unfold copyFin; sw_simp; omega, hfp⟩

@[expose] def headFin {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (dst : Nat) : List Instr :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ op.ops ++ storeSlot r2 r4 dst

structure HeadSpec (w : Nat) (enc : Enc S) {O : Ops S} (o : O.Op) (Q : Nat → Prop) (g : Nat → Nat) : Prop where
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    RP w enc hb hp mem (O.dom o) v x → x < hp ∧ Q (mem x) ∧ RP w enc hb hp mem (O.cod o) (O.eval o v) (g (mem x))

@[expose] def headCode {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => headFin op dst)

theorem gen_head_both {Q : Nat → Prop} {g : Nat → Nat} (op : RegOp w (fun x _ => Q x) (fun x _ => g x))
    (hsOp : isSimpleAll op.ops = true) (htOp : ∀ B0 c, InstrsTouchedBelow B0 op.ops c)
    (o : O.Op) (sp : HeadSpec w enc o Q g) (a : Expr O Γ (O.dom o)) :
    (∀ ga la ra Xa, GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (headCode op ga la) (la + (op.ops.length + 9)) (max 2 (ra + 1)) (fun ρ => Xa ρ + (op.ops.length + 9)) (.op o a)) ∧
    (∀ ga la ra Xa, GenOKT w M enc B ga la ra Xa a →
      GenOKT w M enc B (headCode op ga la) (la + (op.ops.length + 9)) (max 2 (ra + 1)) (fun ρ => Xa ρ + (op.ops.length + 9)) (.op o a)) :=
  gen_unary_both o (headFin op) (op.ops.length + 9) (fun _ => by simp [headFin]; omega)
    (fun _ => by simp [headFin, Touched.Basic.isSimpleAll_append, hsOp]; exact ⟨rfl, rfl, rfl⟩)
    fun _ hb dst _ _ c hrm hP ha => by
      have hpf := pre_fits hP; obtain ⟨hxp, hQ, hr⟩ := sp.repr hb _ _ _ _ ha
      have fh := hpf.2.1 0 (Nat.zero_le _); have h0 := hpf.1 0 (by omega); have h1 := hpf.1 1 (by omega)
      have hd0 := framePre_win_lt_hp hP (j := 0) (by omega); have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
      set pre := loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0; set c2 := execs pre c
      have ⟨hs0, ht0, hv2, hfp2, hhp2, hm2⟩ : SafeAll w pre c ∧ InstrsTouchedBelow (rhp c + (op.ops.length + 9)) pre c ∧
          rg c2 r2 = mm c (mm c (rfp c + (dst + 1))) ∧ Pres c c2 := by
        have h1a := h1.1; have h1b := h1.2; dsimp only [c2, pre]; sw_simp; sw_close
      have ex : execs (pre ++ op.ops) c = execs op.ops c2 := execs_append ..
      have hsf := storeFin (enc := enc) (t := O.cod o) (pre ++ op.ops) r2 (by decide) hb dst _ c
        ((safeAll_append ..).2 ⟨hs0, op.safe c2 (hv2 ▸ hQ)⟩) h0.1 (by simpa using h0.2)
        (by rw [ex, op.fp, hfp2]) (by rw [ex, op.hp, hhp2]) (by rw [ex, op.hp, hhp2]; omega)
        (fun _ _ => by rw [ex, op.mem, hm2])
        (by rw [ex, op.hp, hhp2, op.mem, hm2, op.val, hv2]; exact Repr_update w enc (Or.inl (by omega)) _ _ _ hr)
      refine ⟨by simpa [headFin, pre, List.append_assoc] using hsf.1, ?_,
        by simpa [headFin, pre, List.append_assoc, show 3 + (3 + (op.ops.length + 3)) = op.ops.length + 9 by omega] using hsf.2⟩
      change InstrsTouchedBelow _ (pre ++ op.ops ++ storeSlot r2 r4 dst) c
      rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
      exact ⟨⟨ht0, htOp _ _⟩, storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [ex, op.fp, hfp2]; omega)⟩

@[expose] def lenOp {w : Nat} : RegOp w (fun x _ => Fits w 9 ∧ Fits w x) (fun x _ => (x - 1) / 9) where
  ops := [.const r3 1, .bin .sub r2 r2 r3, .const r3 9, .bin .div r2 r2 r3]
  safe _ := fun ⟨h9, hx⟩ => by sw_simp; unfold Fits at h9 hx ⊢; exact ⟨by omega, by omega, h9, lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
  val _ := by sw_simp
  fp _ := by sw_simp
  hp _ := by sw_simp
  mem _ := by sw_simp

structure WordBlobSpec (w : Nat) (enc : Enc S) {O : Ops S} (o : O.Op) (L : Nat) : Prop where
  fitsL : Fits w L
  repr : ∀ (hb hp : Nat) (mem : Nat → Nat) (v : (O.dom o).denote) (x : Nat),
    RP w enc hb hp mem (O.dom o) v x → ∀ (hb' hp' : Nat) (mem' : Nat → Nat) (p : Nat),
    0 < p → hb' ≤ p → p + 2 ≤ hp' → mem' p = L → mem' (p + 1) = x → RP w enc hb' hp' mem' (O.cod o) (O.eval o v) p

@[expose] def wordBlobCode (L : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst _ => boxFin (.const L) (.slot (dst + 1)) dst)

theorem gen_wordBlob_both (o : O.Op) {L : Nat} (sp : WordBlobSpec w enc o L) (a : Expr O Γ (O.dom o)) :
    (∀ ga la ra Xa, GenOK w M enc B ga la ra Xa a →
      GenOK w M enc B (wordBlobCode L ga la) (la + 16) (max 2 (ra + 1)) (fun ρ => Xa ρ + 16) (.op o a)) ∧
    (∀ ga la ra Xa, GenOKT w M enc B ga la ra Xa a →
      GenOKT w M enc B (wordBlobCode L ga la) (la + 16) (max 2 (ra + 1)) (fun ρ => Xa ρ + 16) (.op o a)) :=
  gen_unary_both o (fun dst => boxFin (.const L) (.slot (dst + 1)) dst) 16 (fun _ => boxFin_length ..) (fun _ => rfl)
    fun _ hb dst _ _ c hrm hP ha => by
      obtain ⟨hf, hs, hc, hfd, hfa, hw, hb0, hbh, -⟩ := box_pre hP (by simp) (by omega)
      have hd0 := framePre_win_lt_hp hP (j := 0) (by omega); have hd1 := framePre_win_lt_hp hP (j := 1) (by omega)
      have ⟨h1, h2⟩ := boxFin_spec _ _ hb dst _ c (hc L sp.fitsL) (hs 1 (by omega)) hf hfd hfa
        (sp.repr hb _ _ _ _ ha hb _ _ _ (by omega) hbh le_rfl (upd3_hp (by omega)) (upd3_hp1 (by omega)))
      exact ⟨h1, by simp only [boxFin, Templates.Scalar.box2, Src.code, Prims.alloc, Prims.constR, Prims.storeOff]; sw_simp; omega, h2⟩

end UnaryOps

@[expose] def maskCode (L : Nat) : List Instr :=
  [.const q7 L, .const q6 1, .bin .sub q8 q7 q6, .bin .shiftLeft q9 q6 q8,
   .bin .sub q10 q9 q6, .bin .add q10 q10 q9, .bin .and r2 r2 q10, .bin .and r3 r3 q10]

theorem two_pow_half {L : Nat} (h0 : 0 < L) : 2 ^ (L - 1) + 2 ^ (L - 1) = 2 ^ L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩; rw [Nat.add_sub_cancel, Nat.pow_succ]; omega

private theorem maskCode_facts {w B0 : Nat} (L : Nat) (h0 : 0 < L) (hLw : L ≤ w) (c : Cfg) :
    SafeAll w (maskCode L) c ∧ InstrsTouchedBelow B0 (maskCode L) c ∧
    rg (execs (maskCode L) c) r2 = rg c r2 % 2 ^ L ∧ rg (execs (maskCode L) c) r3 = rg c r3 % 2 ^ L ∧
    rg (execs (maskCode L) c) q10 = 2 ^ L - 1 ∧ rg (execs (maskCode L) c) q7 = L ∧
    rg (execs (maskCode L) c) q6 = 1 ∧ Pres c (execs (maskCode L) c) := by
  have hh := two_pow_half h0; have hPw : 2 ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hLw
  have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow; have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hM : 2 ^ (L - 1) - 1 + 2 ^ (L - 1) = 2 ^ L - 1 := by omega
  have m2 := Nat.mod_lt (rg c r2) (Nat.two_pow_pos L); have m3 := Nat.mod_lt (rg c r3) (Nat.two_pow_pos L)
  unfold maskCode; sw_simp; simp only [Nat.shiftLeft_eq, Nat.one_mul, hM, Nat.and_two_pow_sub_one_eq_mod]; sw_close

@[expose] def ld1Code (dst : Nat) : List Instr := loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 1

theorem ld1_facts {w K : Nat} (dst : Nat) (c : Cfg) (hK : 1 ≤ K) (hfit : Fits w (rhp c + K))
    (hd1 : rfp c + (dst + 1) < rhp c) (hx : mm c (rfp c + (dst + 1)) + 1 < rhp c) :
    SafeAll w (ld1Code dst) c ∧ InstrsTouchedBelow (rhp c + K) (ld1Code dst) c ∧
    rg (execs (ld1Code dst) c) r2 = mm c (mm c (rfp c + (dst + 1)) + 1) ∧ Pres c (execs (ld1Code dst) c) := by
  unfold ld1Code; sw_simp; sw_close

@[expose] def ld2Code (dst : Nat) : List Instr :=
  loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 0 ++ loadOff r2 r2 r4 1 ++ loadOff r3 r5 r4 1 ++ loadOff r3 r3 r4 1

theorem ld2_facts {w K : Nat} (dst : Nat) (c : Cfg) (hK : 1 ≤ K) (hfit : Fits w (rhp c + K))
    (hd1 : rfp c + (dst + 1) < rhp c) (hx : mm c (rfp c + (dst + 1)) + 1 < rhp c)
    (ha : mm c (mm c (rfp c + (dst + 1))) + 1 < rhp c) (hb : mm c (mm c (rfp c + (dst + 1)) + 1) + 1 < rhp c) :
    SafeAll w (ld2Code dst) c ∧ InstrsTouchedBelow (rhp c + K) (ld2Code dst) c ∧
    rg (execs (ld2Code dst) c) r2 = mm c (mm c (mm c (rfp c + (dst + 1))) + 1) ∧
    rg (execs (ld2Code dst) c) r3 = mm c (mm c (mm c (rfp c + (dst + 1)) + 1) + 1) ∧
    Pres c (execs (ld2Code dst) c) := by
  unfold ld2Code; sw_simp; sw_close

structure Body (w L : Nat) (P : Nat → Nat → Prop) (f : Nat → Nat → Nat) where
  ops : List Instr
  safe : ∀ c : Cfg, rg c q10 = 2 ^ L - 1 → rg c q6 = 1 → P (rg c r2) (rg c r3) → SafeAll w ops c
  tch : ∀ B0 (c : Cfg), InstrsTouchedBelow B0 ops c
  val : ∀ c : Cfg, rg c q10 = 2 ^ L - 1 → rg c q6 = 1 → P (rg c r2) (rg c r3) → rg (execs ops c) r2 = f (rg c r2) (rg c r3)
  q7 : ∀ c : Cfg, rg (execs ops c) q7 = rg c q7
  pres : ∀ c : Cfg, Pres c (execs ops c)

@[expose] def nilBody (w L : Nat) : Body w L (fun _ _ => True) (fun a _ => a) :=
  ⟨[], fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

private theorem sub_div_self (x y : Nat) : (y - x) / (y - x) = if x < y then 1 else 0 := by
  split; · exact Nat.div_self (by omega)
  · rw [show y - x = 0 by omega]

private theorem mod_two_cases {x P : Nat} (hx : x < 2 * P) : x % P = if P ≤ x then x - P else x := by
  split; · rw [Nat.mod_eq_sub_mod (by assumption), Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

@[expose] def ltBody (w L : Nat) : Body w L (fun _ b => Fits w b ∧ Fits w 1) (fun a b => if a < b then 1 else 0) :=
  ⟨[.bin .sub r3 r3 r2, .bin .div r2 r3 r3], fun _ _ _ ⟨hb, h1⟩ => by sw_simp; simp only [sub_div_self]; sw_close,
   fun _ _ => by sw_simp, fun _ _ _ _ => by sw_simp; simp only [sub_div_self]; sw_close, fun _ => by sw_simp, fun _ => by sw_simp⟩

local macro "sw_arith" l:term:max ww:term:max "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    (sw_simp; simp only [sub_div_self, Fits, $hs,*] at *; try rw [mod_two_cases (by omega)]
     generalize (2 : Nat) ^ $l = P at *; try generalize (2 : Nat) ^ $ww = W at *
     try and_intros <;> (try split_ifs) <;>
       (try simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at *) <;> omega))

@[expose] def addBody (w L : Nat) :
    Body w L (fun a b => a < 2 ^ L ∧ b < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w) (fun a b => (a + b) % 2 ^ L) :=
  ⟨[.bin .sub q8 q10 r3, .bin .sub q9 r2 q8, .bin .div q9 q9 q9, .bin .mul q8 q8 q9,
    .bin .add q8 q8 q9, .bin .sub q9 q6 q9, .bin .mul r3 r3 q9, .bin .add r2 r2 r3, .bin .sub r2 r2 q8],
   fun _ hM h1 ⟨ha, hb, h2, hw⟩ => by sw_arith L w [hM, h1], fun _ _ => by sw_simp,
   fun _ hM h1 ⟨ha, hb, _, _⟩ => by sw_arith L w [hM, h1], fun _ => by sw_simp, fun _ => by sw_simp⟩

@[expose] def subBody (w L : Nat) :
    Body w L (fun a b => a < 2 ^ L ∧ b < 2 ^ L ∧ 2 ≤ 2 ^ L ∧ 2 ^ L ≤ 2 ^ w) (fun a b => (2 ^ L - b + a) % 2 ^ L) :=
  ⟨[.bin .sub q9 r3 r2, .bin .div q9 q9 q9, .bin .sub q8 q10 r3, .bin .mul q8 q8 q9,
    .bin .sub r3 r2 r3, .bin .mul r2 r2 q9, .bin .add q8 q8 r2, .bin .add q8 q8 q9, .bin .add r2 r3 q8],
   fun _ hM h1 ⟨ha, hb, h2, hw⟩ => by sw_arith L w [hM, h1], fun _ _ => by sw_simp,
   fun _ hM _ ⟨ha, hb, _, _⟩ => by sw_arith L w [hM], fun _ => by sw_simp, fun _ => by sw_simp⟩

@[expose] def boxCode : List Instr :=
  [.copy r5 regHp, .const r4 2, .bin .add regHp regHp r4, .store r5 q7, .const r4 1, .bin .add r4 r5 r4, .store r4 r2]

private theorem swPrefix_facts {w L B0 : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (ld : List Instr) (body : Body w L P f) (c : Cfg) (A B : Nat) (h0 : 0 < L) (hLw : L ≤ w)
    (hld : SafeAll w ld c) (hldT : InstrsTouchedBelow B0 ld c) (hA : rg (execs ld c) r2 = A) (hB : rg (execs ld c) r3 = B)
    (hpres : Pres c (execs ld c)) (hP : P (A % 2 ^ L) (B % 2 ^ L)) :
    let c3 := execs (ld ++ maskCode L ++ body.ops) c
    SafeAll w (ld ++ maskCode L ++ body.ops) c ∧ InstrsTouchedBelow B0 (ld ++ maskCode L ++ body.ops) c ∧
    rg c3 r2 = f (A % 2 ^ L) (B % 2 ^ L) ∧ rg c3 q7 = L ∧ Pres c c3 := by
  obtain ⟨ms, mt, m2, m3, m10, m7, m6, mf, mh, mm'⟩ := maskCode_facts (w := w) (B0 := B0) L h0 hLw (execs ld c)
  set c2 := execs (maskCode L) (execs ld c)
  have v2 : rg c2 r2 = A % 2 ^ L := m2.trans (by rw [hA]); have v3 : rg c2 r3 = B % 2 ^ L := m3.trans (by rw [hB])
  obtain ⟨bf, bh, bm⟩ := body.pres c2; obtain ⟨lf, lh, lm⟩ := hpres
  have ex : execs (ld ++ maskCode L ++ body.ops) c = execs body.ops c2 := by rw [execs_append, execs_append]
  exact ⟨by rw [safeAll_append, safeAll_append, execs_append]; exact ⟨⟨hld, ms⟩, body.safe c2 m10 m6 (v2 ▸ v3 ▸ hP)⟩,
    by simp only [instrsTouchedBelow_append, execs_append]; exact ⟨⟨hldT, mt⟩, body.tch B0 c2⟩,
    by rw [ex, body.val c2 m10 m6 (v2 ▸ v3 ▸ hP), v2, v3], by rw [ex, body.q7, m7],
    by rw [ex]; exact ⟨bf.trans (mf.trans lf), bh.trans (mh.trans lh), bm.trans (mm'.trans lm)⟩⟩

section SW

variable {w : Nat} {enc : Enc S} {t : Ty S} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
  (ld : List Instr) (L : Nat) (body : Body w L P f) (hb dst K : Nat) (v : t.denote) (c : Cfg) (A B : Nat)
  (h0 : 0 < L) (hLw : L ≤ w) (hld : SafeAll w ld c) (hldT : InstrsTouchedBelow (rhp c + K) ld c)
  (hA : rg (execs ld c) r2 = A) (hB : rg (execs ld c) r3 = B) (hpres : Pres c (execs ld c))
  (hfit : Fits w (rhp c + K)) (hd0 : rfp c + dst < rhp c)
include h0 hLw hld hldT hA hB hpres hfit hd0

theorem swStore_spec (hP : P (A % 2 ^ L) (B % 2 ^ L))
    (hr : ∀ hp mem, RP w enc hb hp mem t v (f (A % 2 ^ L) (B % 2 ^ L))) :
    let F := ld ++ maskCode L ++ body.ops ++ storeSlot r2 r4 dst
    SafeAll w F c ∧ InstrsTouchedBelow (rhp c + K) F c ∧ FinPost w enc t hb dst F.length v c (execs F c) := by
  obtain ⟨hs, ht, hval, _, hf, hh, hm⟩ := swPrefix_facts ld body c A B h0 hLw hld hldT hA hB hpres hP
  have hsf := storeFin (enc := enc) (t := t) _ r2 (by decide) hb dst v c hs
    (by unfold Fits at hfit ⊢; omega) (by unfold Fits at hfit ⊢; omega) hf hh.ge (by omega)
    (fun a _ => congrFun hm a) (by rw [hval]; exact hr _ _)
  exact ⟨hsf.1, (instrsTouchedBelow_append ..).2 ⟨ht, storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [hf]; omega)⟩, hsf.2⟩

theorem swBox_spec (hK2 : 2 ≤ K) (_hb0 : 0 < hb) (hbh : hb ≤ rhp c) (_hw : rfp c + dst < hb)
    (hP : P (A % 2 ^ L) (B % 2 ^ L))
    (hr : ∀ (hp' : Nat) (mem' : Nat → Nat) (p : Nat), 0 < p → hb ≤ p → p + 2 ≤ hp' →
      mem' p = L → mem' (p + 1) = f (A % 2 ^ L) (B % 2 ^ L) → RP w enc hb hp' mem' t v p) :
    let F := ld ++ maskCode L ++ body.ops ++ boxCode ++ storeSlot r5 r4 dst
    SafeAll w F c ∧ InstrsTouchedBelow (rhp c + K) F c ∧ FinPost w enc t hb dst F.length v c (execs F c) := by
  obtain ⟨hs, ht, h32, h37, h3f, h3h, h3m⟩ := swPrefix_facts ld body c A B h0 hLw hld hldT hA hB hpres hP
  set c3 := execs (ld ++ maskCode L ++ body.ops) c
  have ⟨xs, xt, xf, xh, x5, xm⟩ : SafeAll w boxCode c3 ∧ InstrsTouchedBelow (rhp c + K) boxCode c3 ∧
      rfp (execs boxCode c3) = rfp c3 ∧ rhp (execs boxCode c3) = rhp c3 + 2 ∧ rg (execs boxCode c3) r5 = rhp c3 ∧
      mm (execs boxCode c3) = Function.update (Function.update (mm c3) (rhp c3) (rg c3 q7)) (rhp c3 + 1) (rg c3 r2) := by
    have hf3 : Fits w (rhp c3 + 2) := by rw [h3h]; unfold Fits at hfit ⊢; omega
    have hb3 : rhp c3 + 2 ≤ rhp c + K := by rw [h3h]; omega
    unfold boxCode; sw_simp; sw_close
  have hl : 2 ≤ (ld ++ maskCode L ++ body.ops ++ boxCode).length := by simp [boxCode]; omega
  have hsf := storeFin (enc := enc) (t := t) (ld ++ maskCode L ++ body.ops ++ boxCode) r5 (by decide) hb dst v c
    (by rw [safeAll_append]; exact ⟨hs, xs⟩) (by unfold Fits at hfit ⊢; omega) (by unfold Fits at hfit ⊢; omega)
    (by rw [execs_append, xf, h3f]) (by rw [execs_append, xh, h3h]; omega) (by rw [execs_append, xh, h3h]; omega)
    (fun a ha => by rw [execs_append, xm, h3h, h3m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by rw [execs_append, show execs (ld ++ maskCode L ++ body.ops) c = c3 from rfl, xh, x5, xm, h3h, h37, h32]
        exact hr _ _ _ (by omega) hbh le_rfl (upd3_hp (by omega)) (upd3_hp1 (by omega)))
  refine ⟨hsf.1, ?_, hsf.2⟩
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  exact ⟨⟨ht, xt⟩, storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [execs_append, xf, h3f]; omega)⟩

end SW
end Computational.Proofs.WordRAM.Compile.Templates.UnaryWord
