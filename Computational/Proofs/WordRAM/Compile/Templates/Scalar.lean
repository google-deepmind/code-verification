/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Common  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import

/-! # DSL → word-RAM compiler: scalar and box expression templates -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Scalar

open _root_.MainSecurity (RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Slots FrameRepr exprFitsW)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll Safe safeAll_append execs_append loadSlot storeSlot loadOff storeOff
  alloc constR storeSlot_safe storeSlot_regs storeSlot_mem loadSlot_safe loadSlot_regs loadSlot_mem
  constR_safe constR_regs constR_mem AgreeOn Repr_transfer Repr_update)
open Compose (FinPost)
open Templates.Common (ITchB IsTchB isTchB_append ExprOKB)

variable {S : Sig}

@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩

local notation "Cfg" => RAMCfg numRegs
local notation "RIs" => List (RAMInstr numRegs)
local notation "FP" => FramePre
local notation "RP" => Interface.Repr
local notation "Upd" => Function.update
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rg" c:term:max : term => `(($c).data.regs)
local macro:max "mm" c:term:max : term => `(($c).data.mem)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)

local macro "sc_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [SafeAll, Safe, IsTchB, ITchB, exec, RAMData.set, Function.update,
    RAMBinOp.eval, r2, r3, r4, r5, regFp, regHp, $ls,*] at *)

theorem pre_fits {w : Nat} {enc : Enc S} {Γ : List (Ty S)} {ρ : Env Γ} {offs hb dst room head c}
    (h : FP w enc ρ offs hb dst room head c) :
    (∀ k, k < room → Fits w (dst + k) ∧ Fits w (rfp c + (dst + k))) ∧
    (∀ j, j ≤ head → Fits w (rhp c + j)) ∧ 0 < hb ∧ rfp c + dst + room ≤ hb ∧ hb ≤ rhp c := by
  obtain ⟨-, -, hb0, hw, hbh, hfit, -⟩ := h; unfold Fits at hfit ⊢
  exact ⟨fun k hk => ⟨by omega, by omega⟩, fun j hj => by omega, hb0, hw, hbh⟩

private theorem loadSlot_tchB B d k c (h : rfp c + k < B) : IsTchB B (loadSlot d r4 k) c := by
  simp only [regFp] at h; sc_ev [loadSlot]; exact h
private theorem storeSlot_tchB B s k c (h : rfp c + k < B) : IsTchB B (storeSlot s r4 k) c := by
  simp only [regFp] at h; sc_ev [storeSlot]; exact h

theorem storeFin {w : Nat} {enc : Enc S} {t : Ty S} (pre : RIs) (s : Fin numRegs) (hs : r4 ≠ s)
    (hb dst : Nat) (v : t.denote) (c : Cfg) (hsafe : SafeAll w pre c) (hfd : Fits w dst)
    (hfa : Fits w (rfp c + dst)) (hfp : rfp (execs pre c) = rfp c) (hhp1 : rhp c ≤ rhp (execs pre c))
    (hhp2 : rhp (execs pre c) ≤ rhp c + pre.length)
    (hmem : ∀ a, a < rhp c → mm (execs pre c) a = mm c a)
    (hrepr : RP w enc hb (rhp (execs pre c)) (Upd (mm (execs pre c)) (rfp c + dst) (rg (execs pre c) s))
      t v (rg (execs pre c) s)) :
    SafeAll w (pre ++ storeSlot s r4 dst) c ∧
      FinPost w enc t hb dst (pre ++ storeSlot s r4 dst).length v c (execs (pre ++ storeSlot s r4 dst) c) := by
  rw [safeAll_append, execs_append]
  have hr := storeSlot_regs (execs pre c) s r4 dst (by decide)
  have hm := storeSlot_mem (execs pre c) s r4 dst (by decide) hs
  have hfp' : rfp (execs (storeSlot s r4 dst) (execs pre c)) = rfp c := by rw [hr, Function.update_of_ne (by decide), hfp]
  have hhp' : rhp (execs (storeSlot s r4 dst) (execs pre c)) = rhp (execs pre c) := by rw [hr, Function.update_of_ne (by decide)]
  exact ⟨⟨hsafe, storeSlot_safe w _ s r4 dst hfd (hfp ▸ hfa) (by decide)⟩, hfp', hhp' ▸ hhp1,
    by rw [hhp']; simp; omega, fun a ha hne => by rw [hm, hfp, Function.update_of_ne hne]; exact hmem a ha,
    by rw [hhp', hm, hfp, Function.update_self]; exact hrepr⟩

structure RegOp (w : Nat) (P : Nat → Nat → Prop) (f : Nat → Nat → Nat) where
  ops : RIs
  safe : ∀ c : Cfg, P (rg c r2) (rg c r3) → SafeAll w ops c
  val : ∀ c : Cfg, rg (execs ops c) r2 = f (rg c r2) (rg c r3)
  fp : ∀ c : Cfg, rfp (execs ops c) = rfp c
  hp : ∀ c : Cfg, rhp (execs ops c) = rhp c
  mem : ∀ c : Cfg, mm (execs ops c) = mm c

@[expose] def binFin {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (dst : Nat) : RIs :=
  loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2) ++ op.ops ++ storeSlot r2 r4 dst
@[expose] def unFin {w : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (dst : Nat) : RIs :=
  loadSlot r2 r4 (dst + 1) ++ op.ops ++ storeSlot r2 r4 dst
@[expose] def constFin (k dst : Nat) : RIs := constR r2 k ++ storeSlot r2 r4 dst

inductive Src | slot (k : Nat) | const (v : Nat)
@[expose] def Src.code : Src → RIs | .slot k => loadSlot r2 r4 k | .const v => constR r2 v
@[expose] def Src.val (c : Cfg) : Src → Nat | .slot k => mm c (rfp c + k) | .const v => v
@[expose] def Src.ok (w : Nat) (c : Cfg) : Src → Prop
  | .slot k => Fits w k ∧ Fits w (rfp c + k) ∧ rfp c + k < rhp c | .const v => Fits w v
@[expose] def box2 (s0 s1 : Src) : RIs :=
  alloc r5 r4 2 ++ s0.code ++ storeOff r5 r2 r4 0 ++ s1.code ++ storeOff r5 r2 r4 1
@[expose] def boxFin (s0 s1 : Src) (dst : Nat) : RIs := box2 s0 s1 ++ storeSlot r5 r4 dst
@[simp] theorem boxFin_length (s0 s1 : Src) (dst : Nat) :
    (boxFin s0 s1 dst).length = s0.code.length + s1.code.length + 12 := by simp [boxFin, box2]; omega
@[expose] def projFin (i dst : Nat) : RIs := loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i ++ storeSlot r2 r4 dst
@[expose] def copyFin (k dst : Nat) : RIs := loadSlot r2 r4 k ++ storeSlot r2 r4 dst
@[simp] theorem copyFin_length (k dst : Nat) : (copyFin k dst).length = 6 := rfl
@[expose] def varSlot : {Γ : List (Ty S)} → {t : Ty S} → Slots → Var Γ t → Nat
  | _, _, o :: _, .zero => o | _, _, _ :: offs, .succ v => varSlot offs v | _, _, [], _ => 0

theorem boxFin_spec {w : Nat} {enc : Enc S} {t : Ty S} (s0 s1 : Src) (hb dst : Nat) (v : t.denote) (c : Cfg)
    (h0 : s0.ok w c) (h1 : s1.ok w c) (hf : Fits w (rhp c + 2)) (hfd : Fits w dst) (hfa : Fits w (rfp c + dst))
    (hrepr : RP w enc hb (rhp c + 2)
      (Upd (Upd (Upd (mm c) (rhp c) (s0.val c)) (rhp c + 1) (s1.val c)) (rfp c + dst) (rhp c)) t v (rhp c)) :
    SafeAll w (boxFin s0 s1 dst) c ∧
      FinPost w enc t hb dst (boxFin s0 s1 dst).length v c (execs (boxFin s0 s1 dst) c) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at hf
  have ⟨hs, hfp, hhp, h5, hm⟩ : SafeAll w (box2 s0 s1) c ∧ rfp (execs (box2 s0 s1) c) = rfp c ∧
      rhp (execs (box2 s0 s1) c) = rhp c + 2 ∧ rg (execs (box2 s0 s1) c) r5 = rhp c ∧
      mm (execs (box2 s0 s1) c) = Upd (Upd (mm c) (rhp c) (s0.val c)) (rhp c + 1) (s1.val c) := by
    cases s0 <;> cases s1 <;> simp only [Src.ok, Src.val, Fits, regFp, regHp] at h0 h1 hf ⊢ <;>
      simp [box2, Src.code, alloc, loadSlot, constR, storeOff, SafeAll, Safe, exec, RAMData.set,
        RAMBinOp.eval, Function.update_apply, r2, r4, r5, regFp, regHp, Fits] <;>
      repeat (first | exact hw0 | apply And.intro | omega | (split <;> first | rfl | omega))
  have : 2 ≤ (box2 s0 s1).length := by cases s0 <;> cases s1 <;> simp [box2, Src.code]
  exact storeFin (enc := enc) (t := t) (box2 s0 s1) r5 (by decide) hb dst v c hs hfd hfa hfp (by omega) (by omega)
    (fun _ ha => by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by rw [hhp, hm, h5]; exact hrepr)

private theorem boxFin_tchB {w B : Nat} (s0 s1 : Src) dst c (h0 : s0.ok w c) (h1 : s1.ok w c)
    (hhp : rhp c + 1 < B) (hdst : rfp c + dst < B) : IsTchB B (boxFin s0 s1 dst) c := by
  cases s0 <;> cases s1 <;>
    (simp only [Src.ok, regFp, regHp] at h0 h1 hhp hdst
     simp +decide only [IsTchB, ITchB, boxFin, box2, Src.code, alloc, loadSlot, constR, storeOff, storeSlot,
       List.cons_append, List.nil_append, exec, RAMData.set, RAMBinOp.eval, Function.update_apply,
       ite_true, ite_false, true_and, and_true, r2, r4, r5, regFp, regHp]
     repeat (first | exact trivial | omega | apply And.intro))

private theorem agree3 {hb hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hb) :
    AgreeOn hb hp mem (Upd (Upd (Upd mem hp x) (hp + 1) y) q z) :=
  fun _ _ _ => by repeat rw [Function.update_of_ne (by omega)]
theorem upd3_hp {hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hp) :
    Upd (Upd (Upd mem hp x) (hp + 1) y) q z hp = x := by
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
theorem upd3_hp1 {hp q x y z : Nat} {mem : Nat → Nat} (hq : q < hp) :
    Upd (Upd (Upd mem hp x) (hp + 1) y) q z (hp + 1) = y := by
  rw [Function.update_of_ne (by omega), Function.update_self]

theorem copyFin_spec {w : Nat} {enc : Enc S} {t : Ty S} (k hb dst : Nat) (v : t.denote) (c : Cfg)
    (hk : Fits w k) (hfk : Fits w (rfp c + k)) (hfd : Fits w dst) (hfa : Fits w (rfp c + dst))
    (hw : rfp c + dst < hb) (hr : RP w enc hb (rhp c) (mm c) t v (mm c (rfp c + k))) :
    SafeAll w (copyFin k dst) c ∧ FinPost w enc t hb dst (copyFin k dst).length v c (execs (copyFin k dst) c) :=
  storeFin (enc := enc) (t := t) (loadSlot r2 r4 k) r2 (by decide) hb dst v c
    (loadSlot_safe w c r2 r4 k hk hfk (by decide)) hfd hfa (by sc_ev [loadSlot]) (by sc_ev [loadSlot])
    (by sc_ev [loadSlot]) (fun _ _ => by sc_ev [loadSlot])
    (by sc_ev [loadSlot]; exact Repr_update w enc (Or.inl hw) _ _ _ hr)

private theorem varSlot_repr {w : Nat} {enc : Enc S} {hb hp : Nat} {mem : Nat → Nat} {fp : Nat} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t) (offs : Slots),
      FrameRepr w enc hb hp mem fp ρ offs → varSlot offs v ∈ offs ∧ RP w enc hb hp mem t (ρ.get v) (mem (fp + varSlot offs v))
  | _, _, .cons _ _, .zero, _ :: _, h => ⟨by simp [varSlot], h.1⟩
  | _, _, .cons _ ρ, .succ v, _ :: offs, h => let ih := varSlot_repr ρ v offs h.2; ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
  | _, _, .cons _ _, _, [], h => by simp [FrameRepr] at h

section Ops

variable (w : Nat)
private theorem sub_div_self (x y : Nat) : (y - x) / (y - x) = if x < y then 1 else 0 := by
  split; exact Nat.div_self (by omega); rw [show y - x = 0 by omega]
local macro "mkRO" ops:term "," sf:term : term =>
  `(⟨$ops, $sf, fun _ => by sc_ev [], fun _ => by sc_ev [], fun _ => by sc_ev [], fun _ => by sc_ev []⟩)

@[expose] def addOp : RegOp w (fun x y => Fits w (x + y)) (· + ·) := mkRO [.bin .add r2 r2 r3], fun _ h => by sc_ev []; exact h
@[expose] def subOp : RegOp w (fun x _ => Fits w x) (· - ·) := mkRO [.bin .sub r2 r2 r3], fun _ h => by sc_ev [Fits]; omega
@[expose] def mulKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w (k * x)) (fun x _ => k * x) :=
  mkRO [.const r3 k, .bin .mul r2 r3 r2], fun _ h => by sc_ev []; exact h
@[expose] def divKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w x) (fun x _ => x / k) :=
  mkRO [.const r3 k, .bin .div r2 r2 r3], fun _ h => by sc_ev []; exact ⟨h.1, lt_of_le_of_lt (Nat.div_le_self _ _) h.2⟩
@[expose] def modKOp (k : Nat) : RegOp w (fun x _ => Fits w k ∧ Fits w x) (fun x _ => x % k) :=
  mkRO [.const r3 k, .bin .mod r2 r2 r3], fun _ h => by sc_ev []; exact ⟨h.1, lt_of_le_of_lt (Nat.mod_le _ _) h.2⟩
@[expose] def ltOp : RegOp w (fun _ y => Fits w y ∧ Fits w 1) (fun x y => if x < y then 1 else 0) :=
  ⟨[.bin .sub r3 r3 r2, .bin .div r2 r3 r3], fun _ h => by sc_ev [sub_div_self, Fits]; exact ⟨by omega, by split <;> omega⟩,
   fun _ => by simp [execs, exec, RAMData.set, Function.update, RAMBinOp.eval, sub_div_self],
   fun _ => by sc_ev [], fun _ => by sc_ev [], fun _ => by sc_ev []⟩
@[expose] def eqOp : RegOp w (fun x y => Fits w x ∧ Fits w y ∧ Fits w 1) (fun x y => if x = y then 1 else 0) :=
  ⟨[.bin .sub r5 r2 r3, .bin .sub r3 r3 r2, .bin .add r5 r5 r3, .bin .div r5 r5 r5, .const r2 1, .bin .sub r2 r2 r5],
   fun c h => by
     have hd := sub_div_self 0 (rg c r2 - rg c r3 + (rg c r3 - rg c r2))
     sc_ev []; rw [hd]; unfold Fits at h ⊢; exact ⟨by omega, by omega, by omega, by split <;> omega, h.2.2, by omega⟩,
   fun c => by
     have hd := sub_div_self 0 (rg c r2 - rg c r3 + (rg c r3 - rg c r2))
     sc_ev []; rw [hd]; split <;> simp_all [eq_comm],
   fun _ => by sc_ev [], fun _ => by sc_ev [], fun _ => by sc_ev []⟩
@[expose] def notOp : RegOp w (fun _ _ => Fits w 1) (fun x _ => 1 - x) :=
  mkRO [.const r3 1, .bin .sub r2 r3 r2], fun _ h => by sc_ev []; unfold Fits at h ⊢; omega
@[expose] def andOp : RegOp w (fun x y => Fits w (x * y)) (· * ·) := mkRO [.bin .mul r2 r2 r3], fun _ h => by sc_ev []; exact h

end Ops

section Instances

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : Enc S} {p : RAMProgram numRegs} {Γ : List (Ty S)}
local notation "EOK" => ExprOK w M enc p
local notation "EOKB" => ExprOKB
local notation "EF" => exprFitsW w enc
local notation "BA" => BlockAt p

theorem fits_one {ρ : Env Γ} {offs hb dst room head c} (h : FP w enc ρ offs hb dst room head c) : Fits w 1 := by
  obtain ⟨-, h2, h3, -, h5⟩ := pre_fits h; have := h2 0 (Nat.zero_le _); unfold Fits at *; omega

theorem box_pre {ρ : Env Γ} {offs hb dst room head c} (h : FP w enc ρ offs hb dst room head c)
    (hh : 2 ≤ head) (hr : 1 ≤ room) :
    Fits w (rhp c + 2) ∧ (∀ k, k < room → (Src.slot (dst + k)).ok w c) ∧ (∀ v, Fits w v → (Src.const v).ok w c) ∧
    Fits w dst ∧ Fits w (rfp c + dst) ∧ rfp c + dst < hb ∧ 0 < hb ∧ hb ≤ rhp c ∧ Fits w 1 := by
  obtain ⟨hk, hj, hb0, hw, hbh⟩ := pre_fits h; have h0 := hk 0 (by omega)
  exact ⟨hj 2 hh, fun k hk' => ⟨(hk k hk').1, (hk k hk').2, by omega⟩, fun _ hv => hv, h0.1, by simpa using h0.2, by omega, hb0, hbh, fits_one h⟩

local macro "BinB" tr:ident a:term:max b:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ {offs dst room o la lb tA tB} (_hroom : 3 ≤ room)
      (_hA : EOKB $tr w M enc p o la $a offs (dst + 1) (room - 1) tA)
      (_hB : EOKB $tr w M enc p (o + la) lb $b offs (dst + 2) (room - 2) tB)
      (_hfin : BA (o + la + lb) ($fin dst)),
      EOKB $tr w M enc p o (la + lb + $k) $e offs dst room (fun ρ => tA ρ + tB ρ + $k))
local macro "UnB" tr:ident a:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ {offs dst room o la tA} (_hroom : 2 ≤ room)
      (_hA : EOKB $tr w M enc p o la $a offs (dst + 1) (room - 1) tA) (_hfin : BA (o + la) ($fin dst)),
      EOKB $tr w M enc p o (la + $k) $e offs dst room (fun ρ => tA ρ + $k))
local macro "BinOK" a:term:max b:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ offs dst room o la lb tA tB (hroom : 3 ≤ room) (hA : EOK o la $a offs (dst + 1) (room - 1) tA)
      (hB : EOK (o + la) lb $b offs (dst + 2) (room - 2) tB) (hfin : BA (o + la + lb) ($fin dst)),
      EOK o (la + lb + $k) $e offs dst room (fun ρ => tA ρ + tB ρ + $k))
local macro "UnOK" a:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ offs dst room o la tA (hroom : 2 ≤ room) (hA : EOK o la $a offs (dst + 1) (room - 1) tA)
      (hfin : BA (o + la) ($fin dst)), EOK o (la + $k) $e offs dst room (fun ρ => tA ρ + $k))

private theorem regOp_fin {t : Ty S} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) (ld : RIs)
    {hb dst B : Nat} (v : t.denote) (c : Cfg) (hldS : SafeAll w ld c) (hldM : mm (execs ld c) = mm c)
    (hldF : rfp (execs ld c) = rfp c) (hldH : rhp (execs ld c) = rhp c) (hfd : Fits w dst) (hfa : Fits w (rfp c + dst))
    (hP : P (rg (execs ld c) r2) (rg (execs ld c) r3))
    (hR : ∀ hp' mem', RP w enc hb hp' mem' t v (f (rg (execs ld c) r2) (rg (execs ld c) r3)))
    (hldT : IsTchB B ld c) (hopT : ∀ c', IsTchB B op.ops c') (hdT : rfp c + dst < B) :
    SafeAll w (ld ++ op.ops ++ storeSlot r2 r4 dst) c ∧
      FinPost w enc t hb dst (ld ++ op.ops ++ storeSlot r2 r4 dst).length v c (execs (ld ++ op.ops ++ storeSlot r2 r4 dst) c) ∧
      IsTchB B (ld ++ op.ops ++ storeSlot r2 r4 dst) c := by
  have ex : execs (ld ++ op.ops) c = execs op.ops (execs ld c) := execs_append ..
  have hsf := storeFin (enc := enc) (t := t) (ld ++ op.ops) r2 (by decide) hb dst v c
    ((safeAll_append ..).2 ⟨hldS, op.safe _ hP⟩) hfd hfa (by rw [ex, op.fp, hldF]) (by rw [ex, op.hp, hldH])
    (by rw [ex, op.hp, hldH]; omega) (fun _ _ => by rw [ex, op.mem, hldM]) (by rw [ex, op.val]; exact hR _ _)
  exact ⟨hsf.1, hsf.2, by simp only [isTchB_append, execs_append]; exact ⟨⟨hldT, hopT _⟩, storeSlot_tchB _ r2 dst _ (by rw [op.fp, hldF]; omega)⟩⟩

private theorem exprOKB_bin {tr} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) {offs dst room o la lb tA tB}
    (hroom : 3 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : EOKB tr w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB) (hfin : BA (o + la + lb) (binFin op dst))
    (hfits : ∀ ρ, EF e ρ → EF a ρ ∧ EF b ρ)
    (hval : ∀ ρ hb hp mem x y, EF e ρ → Fits w 1 → RP w enc hb hp mem ta (a.eval ρ) x →
      RP w enc hb hp mem tb (b.eval ρ) y → P x y ∧ ∀ hp' mem', RP w enc hb hp' mem' t (e.eval ρ) (f x y))
    (htch : ∀ B c, IsTchB B op.ops c := by intro _ _; repeat constructor) :
    EOKB tr w M enc p o (la + lb + (op.ops.length + 9)) e offs dst room (fun ρ => tA ρ + tB ρ + (op.ops.length + 9)) := by
  rw [show op.ops.length + 9 = (binFin op dst).length by simp [binFin]; omega]
  refine ExprOKB.binary e a b offs dst room o la lb tA tB (binFin op dst) hroom hA hB hfin hfits fun ρ hb c hP hE ha hb' => ?_
  obtain ⟨hf0, -, -, hw, hbh⟩ := pre_fits hP; obtain ⟨hPv, hrep⟩ := hval ρ hb _ _ _ _ hE (fits_one hP) ha hb'
  have h1 := hf0 1 (by omega); have h2 := hf0 2 (by omega)
  have h := regOp_fin (enc := enc) (t := t) op (loadSlot r2 r4 (dst + 1) ++ loadSlot r3 r4 (dst + 2)) (hb := hb) (dst := dst)
    (B := rhp c + (binFin op dst).length) (e.eval ρ) c
    ((safeAll_append ..).2 ⟨loadSlot_safe w c r2 r4 _ h1.1 h1.2 (by decide),
      loadSlot_safe w _ r3 r4 _ h2.1 (by rw [show rfp (execs (loadSlot r2 r4 _) c) = rfp c by sc_ev [loadSlot]]; exact h2.2) (by decide)⟩)
    (by sc_ev [loadSlot]) (by sc_ev [loadSlot]) (by sc_ev [loadSlot]) (hf0 0 (by omega)).1 (by simpa using (hf0 0 (by omega)).2)
    (by sc_ev [loadSlot]; exact hPv) (fun _ _ => by sc_ev [loadSlot]; exact hrep _ _)
    ((isTchB_append ..).2 ⟨loadSlot_tchB _ r2 _ c (by omega), loadSlot_tchB _ r3 _ _ (by rw [show rfp (execs (loadSlot r2 r4 _) c) = rfp c by sc_ev [loadSlot]]; omega)⟩)
    (htch _) (by omega)
  exact ⟨h.1, h.2.1, fun _ => h.2.2⟩

private theorem exprOKB_un {tr} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f) {offs dst room o la tA}
    (hroom : 2 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA) (hfin : BA (o + la) (unFin op dst))
    (hfits : ∀ ρ, EF e ρ → EF a ρ)
    (hval : ∀ ρ hb hp mem x, EF e ρ → Fits w 1 → RP w enc hb hp mem ta (a.eval ρ) x →
      ∀ y, P x y ∧ ∀ hp' mem', RP w enc hb hp' mem' t (e.eval ρ) (f x y))
    (htch : ∀ B c, IsTchB B op.ops c := by intro _ _; repeat constructor) :
    EOKB tr w M enc p o (la + (op.ops.length + 6)) e offs dst room (fun ρ => tA ρ + (op.ops.length + 6)) := by
  rw [show op.ops.length + 6 = (unFin op dst).length by simp [unFin]; omega]
  refine ExprOKB.unary e a offs dst room o la tA (unFin op dst) hroom hA hfin hfits fun ρ hb c hP hE ha => ?_
  obtain ⟨hf0, -, -, hw, hbh⟩ := pre_fits hP
  have h := regOp_fin (enc := enc) (t := t) op (loadSlot r2 r4 (dst + 1)) (hb := hb) (dst := dst)
    (B := rhp c + (unFin op dst).length) (e.eval ρ) c
    (loadSlot_safe w c r2 r4 _ (hf0 1 (by omega)).1 (hf0 1 (by omega)).2 (by decide))
    (by sc_ev [loadSlot]) (by sc_ev [loadSlot]) (by sc_ev [loadSlot]) (hf0 0 (by omega)).1 (by simpa using (hf0 0 (by omega)).2)
    (by sc_ev [loadSlot]; exact (hval ρ hb _ _ _ hE (fits_one hP) ha _).1)
    (fun _ _ => by sc_ev [loadSlot]; exact (hval ρ hb _ _ _ hE (fits_one hP) ha _).2 _ _)
    (loadSlot_tchB _ r2 _ c (by omega)) (htch _) (by omega)
  exact ⟨h.1, h.2.1, fun _ => h.2.2⟩

private theorem exprOK_const {t : Ty S} (e : Expr O Γ t) k offs dst room o (hroom : 1 ≤ room) (hfin : BA o (constFin k dst))
    (hval : ∀ ρ : Env Γ, EF e ρ → Fits w 1 → Fits w k ∧ ∀ hb hp mem, RP w enc hb hp mem t (e.eval ρ) k) :
    EOK o 4 e offs dst room (fun _ => 4) :=
  (ExprOKB.leaf (tr := false) e offs dst room o (constFin k dst) hroom hfin fun ρ hb c hP hE => by
    obtain ⟨hk, hr⟩ := hval ρ hE (fits_one hP); have hf := (pre_fits hP).1 0 (by omega)
    have hsf := storeFin (enc := enc) (t := t) (constR r2 k) r2 (by decide) hb dst (e.eval ρ) c
      (constR_safe w c r2 k hk) hf.1 hf.2 (by sc_ev [constR]) (by sc_ev [constR]) (by sc_ev [constR])
      (fun _ _ => by sc_ev [constR]) (by sc_ev [constR]; exact hr hb _ _)
    exact ⟨hsf.1, hsf.2, fun h => by cases h⟩).toOK

private theorem exprOKB_proj {tr} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) i (hi : i < 2)
    {offs dst room o la tA} (hroom : 2 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BA (o + la) (projFin i dst)) (hfits : ∀ ρ, EF e ρ → EF a ρ)
    (hval : ∀ ρ hb hp mem x, RP w enc hb hp mem ta (a.eval ρ) x → hb ≤ x ∧ x + 2 ≤ hp ∧ RP w enc hb hp mem t (e.eval ρ) (mem (x + i))) :
    EOKB tr w M enc p o (la + 9) e offs dst room (fun ρ => tA ρ + 9) :=
  ExprOKB.unary e a offs dst room o la tA (projFin i dst) hroom hA hfin hfits fun ρ hb c hP _ ha => by
    have hpf := pre_fits hP; obtain ⟨_, hx2, hr⟩ := hval ρ hb _ _ _ ha
    have fh := hpf.2.1 0 (Nat.zero_le _); have h0 := hpf.1 0 (by omega); have h1 := hpf.1 1 (by omega)
    have hw := hpf.2.2.2.1; have hbh := hpf.2.2.2.2
    have hsf := storeFin (enc := enc) (t := t) (loadSlot r5 r4 (dst + 1) ++ loadOff r2 r5 r4 i) r2 (by decide) hb dst _ c
      (by simp only [Fits, regFp, regHp] at fh h1 hx2; sc_ev [loadSlot, loadOff, Fits]; omega)
      h0.1 (by simpa using h0.2) (by sc_ev [loadSlot, loadOff]) (by sc_ev [loadSlot, loadOff])
      (by sc_ev [loadSlot, loadOff]) (fun _ _ => by sc_ev [loadSlot, loadOff])
      (by simp only [regFp] at hw; sc_ev [loadSlot, loadOff]; exact Repr_update w enc (Or.inl (by omega)) _ _ _ hr)
    exact ⟨hsf.1, hsf.2, fun _ => by simp only [regFp, regHp] at hw hbh hx2; sc_ev [projFin, loadSlot, loadOff, storeSlot]; omega⟩

private theorem exprOKB_box1 {tr} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (s0 s1 : Src)
    {offs dst room o la tA} (hroom : 2 ≤ room) (hl : (boxFin s0 s1 dst).length = 16)
    (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA) (hfin : BA (o + la) (boxFin s0 s1 dst))
    (hfits : ∀ ρ, EF e ρ → EF a ρ)
    (hpre : ∀ ρ hb c, FP w enc ρ offs hb dst room 16 c → RP w enc hb (rhp c) (mm c) ta (a.eval ρ) (mm c (rfp c + (dst + 1))) →
      s0.ok w c ∧ s1.ok w c ∧ RP w enc hb (rhp c + 2)
        (Upd (Upd (Upd (mm c) (rhp c) (s0.val c)) (rhp c + 1) (s1.val c)) (rfp c + dst) (rhp c)) t (e.eval ρ) (rhp c)) :
    EOKB tr w M enc p o (la + 16) e offs dst room (fun ρ => tA ρ + 16) := by
  rw [← hl]
  refine ExprOKB.unary e a offs dst room o la tA (boxFin s0 s1 dst) hroom hA hfin hfits fun ρ hb c hP _ ha => ?_
  obtain ⟨hf, _, _, hfd, hfa, hw, _, hbh, _⟩ := box_pre hP (by omega) (by omega)
  obtain ⟨h0, h1, hr⟩ := hpre ρ hb c (hl ▸ hP) ha
  have hsf := boxFin_spec (enc := enc) s0 s1 hb dst (e.eval ρ) c h0 h1 hf hfd hfa hr
  exact ⟨hsf.1, hsf.2, fun _ => boxFin_tchB s0 s1 dst c h0 h1 (by omega) (by omega)⟩

private theorem toBinOK {t ta tb : Ty S} {a : Expr O Γ ta} {b : Expr O Γ tb} {e : Expr O Γ t} {fin : Nat → RIs} {k}
    (h : BinB false a b e fin k) : BinOK a b e fin k := fun _ _ _ _ _ _ _ _ hr hA hB hf => (h hr (.ofOK hA) (.ofOK hB) hf).toOK
private theorem toUnOK {t ta : Ty S} {a : Expr O Γ ta} {e : Expr O Γ t} {fin : Nat → RIs} {k}
    (h : UnB false a e fin k) : UnOK a e fin k := fun _ _ _ _ _ _ hr hA hf => (h hr (.ofOK hA) hf).toOK

private theorem box_sum_aux {ρ : Env Γ} {offs hb dst room c} (hP : FP w enc ρ offs hb dst room 16 c) (hr : 2 ≤ room)
    (k : Nat) (hk : Fits w k) {v : Ty S} {val : v.denote} (ha : RP w enc hb (rhp c) (mm c) v val (mm c (rfp c + (dst + 1)))) :
    let m := Upd (Upd (Upd (mm c) (rhp c) k) (rhp c + 1) (mm c (rfp c + (dst + 1)))) (rfp c + dst) (rhp c)
    (Src.const k).ok w c ∧ (Src.slot (dst + 1)).ok w c ∧ 0 < rhp c ∧ hb ≤ rhp c ∧ rhp c + 2 ≤ rhp c + 2 ∧ m (rhp c) = k ∧
      RP w enc hb (rhp c + 2) m v val (m (rhp c + 1)) := by
  obtain ⟨_, hs, hc, _, _, hw, hb0, hbh, _⟩ := box_pre hP (by omega) (by omega)
  exact ⟨hc k hk, hs 1 (by omega), by omega, hbh, le_rfl, upd3_hp (by omega),
    by rw [upd3_hp1 (by omega)]; exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha⟩

theorem ExprOKB_add {tr} (a b : Expr O Γ .nat) : BinB tr a b (.add a b) (binFin (addOp w)) 10 :=
  fun hr hA hB hf => exprOKB_bin _ a b (addOp w) hr hA hB hf (fun _ h => ⟨h.1, h.2.1⟩)
    (by rintro _ _ _ _ _ _ hE _ ⟨rfl, _⟩ ⟨rfl, _⟩; exact ⟨hE.2.2, fun _ _ => ⟨rfl, hE.2.2⟩⟩)
theorem ExprOKB_sub {tr} (a b : Expr O Γ .nat) : BinB tr a b (.sub a b) (binFin (subOp w)) 10 :=
  fun hr hA hB hf => exprOKB_bin _ a b (subOp w) hr hA hB hf (fun _ h => h)
    (by rintro _ _ _ _ _ _ _ _ ⟨rfl, hx⟩ ⟨rfl, _⟩; exact ⟨hx, fun _ _ => ⟨rfl, by simp only [Expr.eval, Fits] at hx ⊢; omega⟩⟩)
theorem ExprOKB_and {tr} (a b : Expr O Γ .bool) : BinB tr a b (.and a b) (binFin (andOp w)) 10 :=
  fun hr hA hB hf => exprOKB_bin _ a b (andOp w) hr hA hB hf (fun _ h => h) fun ρ _ _ _ _ _ _ h1 ha hb' => by
    simp only [Expr.eval, Interface.Repr] at ha hb' ⊢; subst ha hb'; unfold Fits at h1 ⊢
    by_cases hx : a.eval ρ = true <;> by_cases hy : b.eval ρ = true <;> simp [hx, hy]; rintro rfl; simp at h1
theorem ExprOKB_lt {tr} (a b : Expr O Γ .nat) : BinB tr a b (.lt a b) (binFin (ltOp w)) 11 :=
  fun hr hA hB hf => exprOKB_bin _ a b (ltOp w) hr hA hB hf (fun _ h => h)
    (by rintro _ _ _ _ _ _ _ h1 ⟨rfl, _⟩ ⟨rfl, hy⟩; exact ⟨⟨hy, h1⟩, fun _ _ => by simp [Expr.eval, Interface.Repr]⟩)
theorem ExprOKB_eqN {tr} (a b : Expr O Γ .nat) : BinB tr a b (.eqN a b) (binFin (eqOp w)) 15 :=
  fun hr hA hB hf => exprOKB_bin _ a b (eqOp w) hr hA hB hf (fun _ h => h)
    (by rintro _ _ _ _ _ _ _ h1 ⟨rfl, hx⟩ ⟨rfl, hy⟩; exact ⟨⟨hx, hy, h1⟩, fun _ _ => by simp [Expr.eval, Interface.Repr]⟩)
theorem ExprOKB_mulK {tr} k (a : Expr O Γ .nat) : UnB tr a (.mulK k a) (unFin (mulKOp w k)) 8 :=
  fun hr hA hf => exprOKB_un _ a (mulKOp w k) hr hA hf (fun _ h => h.2.1)
    (by rintro _ _ _ _ _ hE _ ⟨rfl, _⟩ _; exact ⟨⟨hE.1, hE.2.2⟩, fun _ _ => ⟨rfl, hE.2.2⟩⟩)
theorem ExprOKB_divK {tr} k (a : Expr O Γ .nat) : UnB tr a (.divK k a) (unFin (divKOp w k)) 8 :=
  fun hr hA hf => exprOKB_un _ a (divKOp w k) hr hA hf (fun _ h => h.2)
    (by rintro _ _ _ _ _ hE _ ⟨rfl, hx⟩ _; exact ⟨⟨hE.1, hx⟩, fun _ _ => ⟨rfl, lt_of_le_of_lt (Nat.div_le_self _ _) hx⟩⟩)
theorem ExprOKB_modK {tr} k (a : Expr O Γ .nat) : UnB tr a (.modK k a) (unFin (modKOp w k)) 8 :=
  fun hr hA hf => exprOKB_un _ a (modKOp w k) hr hA hf (fun _ h => h.2)
    (by rintro _ _ _ _ _ hE _ ⟨rfl, hx⟩ _; exact ⟨⟨hE.1, hx⟩, fun _ _ => ⟨rfl, lt_of_le_of_lt (Nat.mod_le _ _) hx⟩⟩)
theorem ExprOKB_not {tr} (a : Expr O Γ .bool) : UnB tr a (.not a) (unFin (notOp w)) 8 :=
  fun hr hA hf => exprOKB_un _ a (notOp w) hr hA hf (fun _ h => h) fun ρ _ _ _ _ _ h1 ha _ => by
    simp only [Expr.eval, Interface.Repr] at ha ⊢; subst ha; exact ⟨h1, fun _ _ => by by_cases hx : a.eval ρ = true <;> simp [hx]⟩
theorem ExprOKB_var {tr} {t : Ty S} (v : Var Γ t) offs dst room o (hroom : 1 ≤ room) (hfin : BA o (copyFin (varSlot offs v) dst)) :
    EOKB tr w M enc p o 6 (.var v : Expr O Γ t) offs dst room (fun _ => 6) :=
  ExprOKB.leaf (.var v) offs dst room o (copyFin (varSlot offs v) dst) hroom hfin fun ρ hb c hP _ => by
    have hpf := pre_fits hP; obtain ⟨hF, hoffs, -, hw, hbh, -, -⟩ := hP; obtain ⟨hmem, hr⟩ := varSlot_repr ρ v offs hF
    have hk := hoffs _ hmem; have h0 := hpf.1 0 (by omega); have fh := hpf.2.1 0 (Nat.zero_le _)
    have hsf := copyFin_spec (varSlot offs v) hb dst _ c (by unfold Fits at *; omega) (by unfold Fits at *; omega)
      h0.1 (by simpa using h0.2) (by omega) hr
    exact ⟨hsf.1, hsf.2, fun _ => (isTchB_append ..).2 ⟨loadSlot_tchB _ r2 _ c (by omega),
      storeSlot_tchB _ r2 dst _ (by rw [show rfp (execs (loadSlot r2 r4 _) c) = rfp c by sc_ev [loadSlot]]; omega)⟩⟩
theorem ExprOKB_fst {tr} {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnB tr a (.fst a) (projFin 0) 9 :=
  fun hr hA hf => exprOKB_proj _ a 0 (by omega) hr hA hf (fun _ h => h) fun _ _ _ _ _ ha => ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
theorem ExprOKB_snd {tr} {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnB tr a (.snd a) (projFin 1) 9 :=
  fun hr hA hf => exprOKB_proj _ a 1 (by omega) hr hA hf (fun _ h => h) fun _ _ _ _ _ ha => ⟨ha.2.1, ha.2.2.1, ha.2.2.2.2⟩
theorem ExprOKB_pair {tr} {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) offs dst room o la lb tA tB
    (hroom : 3 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : EOKB tr w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BA (o + la + lb) (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)) :
    EOKB tr w M enc p o (la + lb + 18) (.pair a b) offs dst room (fun ρ => tA ρ + tB ρ + 18) :=
  ExprOKB.binary (.pair a b) a b offs dst room o la lb tA tB _ hroom hA hB hfin (fun _ h => h) fun ρ hb c hP _ ha hb' => by
    obtain ⟨hf, hs, -, hfd, hfa, hw, hb0, hbh, -⟩ := box_pre hP (by simp [boxFin_length, Src.code]) (by omega)
    have hsf := boxFin_spec (enc := enc) _ _ hb dst ((Expr.pair a b).eval ρ) c (hs 1 (by omega)) (hs 2 (by omega)) hf hfd hfa
      ⟨by omega, hbh, by omega, by rw [upd3_hp (by omega)]; exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha,
        by rw [upd3_hp1 (by omega)]; exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ hb'⟩
    exact ⟨hsf.1, hsf.2, fun _ => boxFin_tchB _ _ dst c (hs 1 (by omega)) (hs 2 (by omega)) (by simp [boxFin_length, Src.code]) (by omega)⟩
theorem ExprOKB_inl {tr} {t u : Ty S} (a : Expr O Γ t) :
    UnB tr a (.inl a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 0) (.slot (d + 1)) d) 16 :=
  fun hr hA hf => exprOKB_box1 _ a _ _ hr rfl hA hf (fun _ h => h) fun _ _ _ hP ha =>
    box_sum_aux hP hr 0 (by have := fits_one hP; unfold Fits at *; omega) ha
theorem ExprOKB_inr {tr} {t u : Ty S} (a : Expr O Γ u) :
    UnB tr a (.inr a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 1) (.slot (d + 1)) d) 16 :=
  fun hr hA hf => exprOKB_box1 _ a _ _ hr rfl hA hf (fun _ h => h) fun _ _ _ hP ha => box_sum_aux hP hr 1 (fits_one hP) ha
theorem ExprOKB_some {tr} {t : Ty S} (a : Expr O Γ t) : UnB tr a (.some a) (fun d => boxFin (.slot (d + 1)) (.const 0) d) 16 :=
  fun hr hA hf => exprOKB_box1 _ a _ _ hr rfl hA hf (fun _ h => h) fun _ _ _ hP ha => by
    obtain ⟨_, hs, hc, _, _, hw, hb0, hbh, h1⟩ := box_pre hP (by omega) (by omega)
    exact ⟨hs 1 (by omega), hc 0 (by unfold Fits at *; omega),
      ⟨by omega, hbh, by omega, by rw [upd3_hp (by omega)]; exact Repr_transfer w enc (agree3 hw) (by omega) _ _ _ ha⟩⟩

theorem ExprOK_add (a b : Expr O Γ .nat) : BinOK a b (.add a b) (binFin (addOp w)) 10 := toBinOK (ExprOKB_add a b)
theorem ExprOK_sub (a b : Expr O Γ .nat) : BinOK a b (.sub a b) (binFin (subOp w)) 10 := toBinOK (ExprOKB_sub a b)
theorem ExprOK_and (a b : Expr O Γ .bool) : BinOK a b (.and a b) (binFin (andOp w)) 10 := toBinOK (ExprOKB_and a b)
theorem ExprOK_lt (a b : Expr O Γ .nat) : BinOK a b (.lt a b) (binFin (ltOp w)) 11 := toBinOK (ExprOKB_lt a b)
theorem ExprOK_eqN (a b : Expr O Γ .nat) : BinOK a b (.eqN a b) (binFin (eqOp w)) 15 := toBinOK (ExprOKB_eqN a b)
theorem ExprOK_mulK k (a : Expr O Γ .nat) : UnOK a (.mulK k a) (unFin (mulKOp w k)) 8 := toUnOK (ExprOKB_mulK k a)
theorem ExprOK_divK k (a : Expr O Γ .nat) : UnOK a (.divK k a) (unFin (divKOp w k)) 8 := toUnOK (ExprOKB_divK k a)
theorem ExprOK_modK k (a : Expr O Γ .nat) : UnOK a (.modK k a) (unFin (modKOp w k)) 8 := toUnOK (ExprOKB_modK k a)
theorem ExprOK_not (a : Expr O Γ .bool) : UnOK a (.not a) (unFin (notOp w)) 8 := toUnOK (ExprOKB_not a)
theorem ExprOK_var {t : Ty S} (v : Var Γ t) offs dst room o (hroom : 1 ≤ room) (hfin : BA o (copyFin (varSlot offs v) dst)) :
    EOK o 6 (.var v : Expr O Γ t) offs dst room (fun _ => 6) := (ExprOKB_var v offs dst room o hroom hfin).toOK
theorem ExprOK_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnOK a (.fst a) (projFin 0) 9 := toUnOK (ExprOKB_fst a)
theorem ExprOK_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnOK a (.snd a) (projFin 1) 9 := toUnOK (ExprOKB_snd a)
theorem ExprOK_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) :
    BinOK a b (.pair a b) (fun d => boxFin (.slot (d + 1)) (.slot (d + 2)) d) 18 :=
  toBinOK fun hr hA hB hf => ExprOKB_pair a b _ _ _ _ _ _ _ _ hr hA hB hf
theorem ExprOK_inl {t u : Ty S} (a : Expr O Γ t) :
    UnOK a (.inl a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 0) (.slot (d + 1)) d) 16 := toUnOK (ExprOKB_inl a)
theorem ExprOK_inr {t u : Ty S} (a : Expr O Γ u) :
    UnOK a (.inr a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 1) (.slot (d + 1)) d) 16 := toUnOK (ExprOKB_inr a)
theorem ExprOK_some {t : Ty S} (a : Expr O Γ t) : UnOK a (.some a) (fun d => boxFin (.slot (d + 1)) (.const 0) d) 16 := toUnOK (ExprOKB_some a)
local macro "ConstOK" k:term:max e:term:max : term =>
  `(∀ offs dst room o (_hroom : 1 ≤ room) (_hfin : BA o (constFin $k dst)), EOK o 4 $e offs dst room (fun _ => 4))
theorem ExprOK_unit : ConstOK 0 (.unit : Expr O Γ .unit) := fun _ _ _ _ hr hf =>
  exprOK_const _ 0 _ _ _ _ hr hf fun _ _ h1 => ⟨by unfold Fits at *; omega, fun _ _ _ => by simp [Interface.Repr]⟩
theorem ExprOK_none {t : Ty S} : ConstOK 0 (.none : Expr O Γ (.opt t)) := fun _ _ _ _ hr hf =>
  exprOK_const _ 0 _ _ _ _ hr hf fun _ _ h1 => ⟨by unfold Fits at *; omega, fun _ _ _ => by simp [Expr.eval, Interface.Repr]⟩
theorem ExprOK_bool b : ConstOK (if b then 1 else 0) (.bool b : Expr O Γ .bool) := fun _ _ _ _ hr hf =>
  exprOK_const _ _ _ _ _ _ hr hf fun _ _ h1 => ⟨by unfold Fits at *; split <;> omega, fun _ _ _ => by cases b <;> rfl⟩
theorem ExprOK_nat n : ConstOK n (.nat n : Expr O Γ .nat) := fun _ _ _ _ hr hf =>
  exprOK_const _ _ _ _ _ _ hr hf fun _ hE _ => ⟨hE, fun _ _ _ => ⟨rfl, hE⟩⟩

end Instances
end Computational.Proofs.WordRAM.Compile.Templates.Scalar
