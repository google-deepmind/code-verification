/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Compile.Templates.Common
public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import

/-! # Templates.Lists: `len`, `nil`, `take`, `cons` list templates -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Lists

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open Interface (numRegs regHp regFp Slots Repr FrameDiscipline exprFitsW cellPtr)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll Safe AgreeOn Repr_transfer cellPtr_congr execs_queries)
open Templates.Common (framePre_child framePre_after framePre_bounds OptTB ITchB IsTchB execs_optTB ExprOKB)
open Templates.Scalar (pre_fits)
open Compose (FinPost seq_det straight_det)

@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩

local notation "Instr" => RAMInstr numRegs
local notation "Upd" => Function.update
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "ls_ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r3, r4, r5, r6, r7, regFp, regHp, Fits, Nat.add_assoc, $ls,*])
local macro "ls_tch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [IsTchB, ITchB, exec, RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, r5, r6, r7, regFp, regHp, Nat.add_assoc, $ls,*]
    try repeat' apply And.intro
    all_goals first | exact trivial | omega))
local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])

@[expose] def lenTail (dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .load r3 r2, .load r3 r3, .store r2 r3]

@[expose] def nilCode (dst : Nat) : List Instr :=
  [.copy r2 regHp, .const r3 2, .bin .add regHp regHp r3, .const r4 0, .store r2 r4,
   .const r3 1, .bin .add r3 r2 r3, .store r3 r4, .const r3 dst, .bin .add r3 regFp r3, .store r3 r2]

@[expose] def takeTail (dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .load r3 r2, .const r4 1, .bin .add r5 r2 r4, .load r5 r5,
   .load r6 r5, .bin .sub r3 r6 r3, .bin .sub r3 r6 r3, .bin .add r5 r5 r4, .load r5 r5,
   .copy r6 regHp, .const r4 2, .bin .add regHp regHp r4, .store r6 r3,
   .const r4 1, .bin .add r4 r6 r4, .store r4 r5, .store r2 r6]

theorem takeTail_length (dst : Nat) : (takeTail dst).length = 19 := rfl

@[expose] def consTail (dst : Nat) : List Instr :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r3 1, .const r7 2, .bin .add r4 r2 r7,
   .load r4 r4, .bin .add r5 r4 r3, .load r5 r5, .load r6 r4, .bin .add r6 r6 r3,
   .bin .add r4 r2 r3, .load r4 r4, .copy r7 regHp, .const r3 4, .bin .add regHp regHp r3, .store r7 r4,
   .const r3 1, .bin .add r3 r7 r3, .store r3 r5, .const r3 2, .bin .add r3 r7 r3, .store r3 r6,
   .const r3 3, .bin .add r3 r7 r3, .store r3 r7, .const r3 2, .bin .add r3 r7 r3, .store r2 r3]

section Templates

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {p : RAMProgram numRegs}
local notation "FP" => FramePre w enc
local notation "EB" => ExprOKB
local notation "EO" => ExprOK w M enc p

theorem len_okB {tr : Bool} {t : Ty S} {o len : Nat} {l : Expr O Γ (.list t)} {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (hroom : 1 ≤ room)
    (hl : EB tr w M enc p o len l offs dst room time) (hp : BlockAt p (o + len) (lenTail dst)) :
    EB tr w M enc p o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) := by
  intro ρ hb ι spec _ _; obtain ⟨g, hg⟩ := hl ρ hb (spec := spec)
  have hA := hg.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (time ρ + 5) c ∧ exprFitsW w enc (.len l) ρ)
    (fun _ ⟨hpc, hP, hE⟩ => ⟨hpc, framePre_child w enc hP le_rfl le_rfl (by omega), hE⟩) (fun _ _ _ h => h) le_rfl
  have hB : BlockSpec (spec := spec) w M p (o + len) 5 _ _ 5 _ := straight_det (lenTail dst) hp
  refine ⟨_, (seq_det hA hB fun c _ ⟨hpre, _⟩ ⟨_, hD, _⟩ => by
    obtain ⟨_, hw, hbp, hfit⟩ := framePre_bounds w enc hpre; have hfp := hD.1
    simp only [regFp, regHp] at hw hbp hfit hfp; ls_ev [lenTail, hfp]; omega).mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ ⟨-, hpre, -⟩ ⟨hpc, rfl, ⟨hq, ⟨hfp, hhp1, hhp2, hr, hun⟩, hTL⟩, -⟩
  obtain ⟨_, hw, hbp, _⟩ := framePre_bounds w enc hpre; set sc := execs (lenTail dst) (g c)
  have e1 : rfp sc = rfp (g c) := by ls_ev [sc, lenTail]
  have e2 : rhp sc = rhp (g c) := by ls_ev [sc, lenTail]
  have e3 : mm sc = Upd (mm (g c)) (rfp (g c) + dst) (mm (g c) (mm (g c) (rfp (g c) + dst))) := by ls_ev [sc, lenTail]
  refine ⟨hpc, rfl, (execs_queries ..).trans hq,
    ⟨e1.trans hfp, e2 ▸ hhp1, by dsimp only; omega,
     by rw [e3, hfp, Function.update_self]; exact ⟨hr.2.2.2.1, by simpa [Expr.eval] using hr.2.2.2.2.1⟩,
     fun a ha hw' => by rw [e3, hfp, Function.update_of_ne (by omega)]; exact hun a ha hw'⟩,
    (hTL.mono (by dsimp only; omega)).trans (execs_optTB fun _ => by
      have := hr.2.2.1; simp only [regFp, regHp] at hw hbp hfp hhp2 this; ls_tch [lenTail, hfp])⟩

theorem len_ok {t : Ty S} {o len : Nat} {l : Expr O Γ (.list t)} {offs dst room time} (hroom : 1 ≤ room)
    (hl : EO o len l offs dst room time) (hp : BlockAt p (o + len) (lenTail dst)) :
    EO o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) :=
  (len_okB (tr := false) hroom (.ofOK hl) hp).toOK

theorem nil_okB {tr : Bool} {t : Ty S} {o : Nat} {offs : Slots} {dst room : Nat} (hroom : 1 ≤ room)
    (hp : BlockAt p o (nilCode dst)) :
    EB tr w M enc p o 11 (.nil (t := t) (Γ := Γ) (O := O)) offs dst room (fun _ => 11) := by
  have hlen : (nilCode dst).length = 11 := rfl
  refine hlen ▸ ExprOKB.leaf (.nil : Expr O Γ (.list t)) offs dst room o (nilCode dst) hroom hp fun _ hb c hpre _ => ?_
  obtain ⟨hb0, hw, hbp, hfit⟩ := framePre_bounds w enc hpre; rw [hlen] at hfit
  have hw0 : w ≠ 0 := by rintro rfl; simp at hfit
  set sc := execs (nilCode dst) c
  have e3 : mm sc = Upd (Upd (Upd (mm c) (rhp c) 0) (rhp c + 1) 0) (rfp c + dst) (rhp c) := by ls_ev [sc, nilCode]
  have e2 : rhp sc = rhp c + 2 := by ls_ev [sc, nilCode]
  refine ⟨by simp only [regFp, regHp] at hw hbp hfit; ls_ev [nilCode]; omega,
    ⟨by ls_ev [sc, nilCode], by omega, by rw [hlen]; omega, fun _ _ _ => by rw [e3]; upd_ne, by
      rw [e2, e3, Function.update_self]
      exact ⟨by omega, hbp, by omega, by upd_ne; rw [Function.update_self]; rfl, Nat.two_pow_pos w,
        fun _ hk => by simp [Expr.eval] at hk⟩⟩,
    fun _ => by simp only [regFp, regHp] at hw hbp; ls_tch [nilCode, hlen]⟩

theorem nil_ok {t : Ty S} {o : Nat} {offs dst room} (hroom : 1 ≤ room) (hp : BlockAt p o (nilCode dst)) :
    EO o 11 (.nil (t := t) (Γ := Γ) (O := O)) offs dst room (fun _ => 11) :=
  (nil_okB (tr := false) hroom hp).toOK

theorem take_okB {tr : Bool} {t : Ty S} {o lenN lenL : Nat} {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tn tl : Env Γ → Nat} (hroom : 2 ≤ room)
    (hn : EB tr w M enc p o lenN n offs dst room tn)
    (hl : EB tr w M enc p (o + lenN) lenL l offs (dst + 1) (room - 1) tl)
    (hp : BlockAt p (o + lenN + lenL) (takeTail dst)) :
    EB tr w M enc p o (lenN + lenL + 19) (.take n l) offs dst room (fun ρ => tn ρ + tl ρ + 19) := by
  intro ρ hb ι spec _ _; obtain ⟨gn, hgn⟩ := hn ρ hb (spec := spec); obtain ⟨gl, hgl⟩ := hl ρ hb (spec := spec)
  have hA := hgn.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧ exprFitsW w enc (.take n l) ρ)
    (fun _ ⟨hpc, hP, hE⟩ => ⟨hpc, framePre_child w enc hP le_rfl le_rfl (by omega), hE.1⟩) (fun _ _ _ h => h) le_rfl
  have hAB := seq_det hA hgl fun _ _ ⟨hpre, hfit⟩ ⟨_, hD, _⟩ =>
    ⟨framePre_after hpre hD le_rfl le_rfl (by omega) (by omega) (by omega), hfit.2⟩
  have hB : BlockSpec (spec := spec) w M p (o + (lenN + lenL)) 19 _ _ 19 _ :=
    straight_det (takeTail dst) (by rwa [← Nat.add_assoc])
  refine ⟨_, (seq_det hAB hB fun c _ ⟨hpre, _⟩ ⟨⟨_, ⟨fn1, fn2, fn3, _, _⟩, _⟩, _, ⟨fl1, fl2, fl3, fl4, _⟩, _⟩ => by
    obtain ⟨_, hw, hbp, hfit'⟩ := framePre_bounds w enc hpre; rw [fn1] at fl1 fl4
    obtain ⟨-, -, yp, ylen, yfit, -⟩ := fl4; simp only [Fits] at yfit; rw [← ylen] at yfit
    have hw0 : w ≠ 0 := by rintro rfl; simp at hfit'
    simp only [regFp, regHp] at hw hbp hfit' fn2 fn3 fl2 fl3 yp yfit fl1; ls_ev [takeTail, fl1]; omega).mono
    (fun _ h => h) ?_ (by dsimp only; omega)⟩
  rintro c _ ⟨-, hpre, -⟩ ⟨hpc, rfl, ⟨⟨hqn, ⟨fn1, fn2, fn3, fn4, fn5⟩, hTn⟩, hql, ⟨fl1, fl2, fl3, fl4, fl5⟩, hTl⟩, -⟩
  obtain ⟨hb0, hw, hbp, _⟩ := framePre_bounds w enc hpre; set c2 := gl (gn c); set sc := execs (takeTail dst) c2
  have e1 : rfp sc = rfp c2 := by ls_ev [sc, takeTail]
  have e2 : rhp sc = rhp c2 + 2 := by ls_ev [sc, takeTail]
  have e3 : mm sc = Upd (Upd (Upd (mm c2) (rhp c2) (mm c2 (mm c2 (rfp c2 + (dst + 1))) -
      (mm c2 (mm c2 (rfp c2 + (dst + 1))) - mm c2 (rfp c2 + dst))))
      (rhp c2 + 1) (mm c2 (mm c2 (rfp c2 + (dst + 1)) + 1))) (rfp c2 + dst) (rhp c2) := by ls_ev [sc, takeTail]
  rw [fn1] at fl1 fl4 fl5; rw [fl1] at e1 e3
  have hnv : mm c2 (rfp c + dst) = n.eval ρ := by rw [fl5 _ (by omega) (Or.inl (by omega))]; exact fn4.1
  obtain ⟨hy0, hby, hyp, hlen, hfit, hcells⟩ := fl4
  refine ⟨hpc, rfl, by rw [execs_queries, hql, hqn], ⟨e1, by omega, by dsimp only; omega, ?_,
    fun a ha hw' => by rw [e3]; upd_ne; rw [fl5 a (by omega) (by omega), fn5 a ha hw']⟩,
    ((hTn.mono (by dsimp only; omega)).trans (hTl.mono (by dsimp only; omega))).trans (execs_optTB fun _ => by
      simp only [regFp, regHp] at hw hbp fn3 fl3 hyp fl1; ls_tch [takeTail, fl1])⟩
  change Repr w enc hb _ (mm sc) _ _ (mm sc _); rw [e2, show mm sc (rfp c + dst) = rhp c2 by rw [e3, Function.update_self]]
  have hag : AgreeOn hb (rhp c2) (mm c2) (mm sc) := fun _ _ _ => by rw [e3]; upd_ne
  refine ⟨by omega, by omega, le_rfl,
    by rw [e3]; upd_ne; rw [Function.update_self, hnv, hlen, Expr.eval, List.length_take]; omega,
    by simp only [Expr.eval, List.length_take, Fits] at hfit ⊢; omega, fun k hk => ?_⟩
  have hk' : k < (l.eval ρ).length := by simp only [Expr.eval, List.length_take] at hk; omega
  rw [show mm sc (rhp c2 + 1) = mm c2 (mm c2 (rfp c + (dst + 1)) + 1) by rw [e3]; upd_ne; rw [Function.update_self],
    cellPtr_congr hag _ k fun j hj => ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩]
  obtain ⟨h6, h7, h8⟩ := hcells k hk'
  exact ⟨h6, by omega, by
    rw [hag _ h6 (by omega)]
    simpa [Expr.eval, List.getElem_take] using Repr_transfer w enc hag (by omega : rhp c2 ≤ rhp c2 + 2) t _ _ h8⟩

theorem take_ok {t : Ty S} {o lenN lenL : Nat} {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    {offs dst room tn tl} (hroom : 2 ≤ room) (hn : EO o lenN n offs dst room tn)
    (hl : EO (o + lenN) lenL l offs (dst + 1) (room - 1) tl) (hp : BlockAt p (o + lenN + lenL) (takeTail dst)) :
    EO o (lenN + lenL + 19) (.take n l) offs dst room (fun ρ => tn ρ + tl ρ + 19) :=
  (take_okB (tr := false) hroom (.ofOK hn) (.ofOK hl) hp).toOK

theorem cons_okB {tr : Bool} {t : Ty S} {o lx ll : Nat} {x : Expr O Γ t} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tx tl : Env Γ → Nat} (hroom : 3 ≤ room)
    (hx : EB tr w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hl : EB tr w M enc p (o + lx) ll l offs (dst + 2) (room - 2) tl)
    (hp : BlockAt p (o + lx + ll) (consTail dst)) :
    EB tr w M enc p o (lx + ll + 28) (.cons x l) offs dst room (fun ρ => tx ρ + tl ρ + 28) := by
  have hlenC : (consTail dst).length = 28 := rfl
  refine hlenC ▸ ExprOKB.binary (.cons x l) x l offs dst room o lx ll tx tl (consTail dst)
    hroom hx hl hp (fun _ h => ⟨h.1, h.2.1⟩) fun ρ hb c hpre hfit hrx hrl => ?_
  obtain ⟨-, -, yp, ylen, yfit, hcells⟩ := hrl; obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre; rw [hlenC] at hh
  have hfl := hfit.2.2; have hk2 := hk 2 (by omega); have hh4 := hh 4 (by omega)
  have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at hh4
  set sc := execs (consTail dst) c
  have e2 : rhp sc = rhp c + 4 := by ls_ev [sc, consTail]
  have e3 : mm sc = Upd (Upd (Upd (Upd (Upd (mm c) (rhp c) (mm c (rfp c + (dst + 1))))
      (rhp c + 1) (mm c (mm c (rfp c + (dst + 2)) + 1))) (rhp c + 2) (mm c (mm c (rfp c + (dst + 2))) + 1))
      (rhp c + 3) (rhp c)) (rfp c + dst) (rhp c + 2) := by ls_ev [sc, consTail]
  refine ⟨by simp only [Fits, regFp, regHp] at hk2 hh4 yp ylen yfit hfl hw hbh; rw [← ylen] at hfl; ls_ev [consTail]; omega,
    ⟨by ls_ev [sc, consTail], by omega, by rw [hlenC]; omega, fun _ _ hne => by rw [e3, Function.update_of_ne hne]; upd_ne, ?_⟩,
    fun _ => by simp only [regFp, regHp] at hw hbh yp; ls_tch [consTail, hlenC]⟩
  change Repr w enc hb _ (mm sc) _ _ (mm sc _); rw [e2, show mm sc (rfp c + dst) = rhp c + 2 by rw [e3, Function.update_self]]
  have hag : AgreeOn hb (rhp c) (mm c) (mm sc) := fun _ _ _ => by rw [e3]; upd_ne
  have hx1 : mm sc (rhp c + 2 + 1) = rhp c := by
    rw [e3, Function.update_of_ne (by omega), show rhp c + 2 + 1 = rhp c + 3 by omega, Function.update_self]
  refine ⟨by omega, by omega, by omega, by rw [e3]; upd_ne; rw [Function.update_self, ylen]; rfl,
    by simpa [Expr.eval] using hfit.2.2, fun k hk => ?_⟩
  cases k with
  | zero =>
    simp only [cellPtr, hx1]
    exact ⟨by omega, by omega, by rw [e3]; upd_ne; rw [Function.update_self]; exact Repr_transfer w enc hag (by omega) t _ _ hrx⟩
  | succ k =>
    have hk' : k < (l.eval ρ).length := by simp [Expr.eval] at hk; omega
    have hz1 : mm sc (rhp c + 1) = mm c (mm c (rfp c + (dst + 2)) + 1) := by rw [e3]; upd_ne; rw [Function.update_self]
    rw [hx1, show cellPtr (mm sc) (rhp c) (k + 1) = cellPtr (mm sc) (mm c (mm c (rfp c + (dst + 2)) + 1)) k by simp only [cellPtr, hz1],
      cellPtr_congr hag _ k fun j hj => ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩]
    obtain ⟨h6, h7, h8⟩ := hcells k hk'
    exact ⟨h6, by omega, by rw [hag _ h6 (by omega)]; simpa [Expr.eval] using Repr_transfer w enc hag (by omega) t _ _ h8⟩

theorem cons_ok {t : Ty S} {o lx ll : Nat} {x : Expr O Γ t} {l : Expr O Γ (.list t)} {offs dst room tx tl}
    (hroom : 3 ≤ room) (hx : EO o lx x offs (dst + 1) (room - 1) tx)
    (hl : EO (o + lx) ll l offs (dst + 2) (room - 2) tl) (hp : BlockAt p (o + lx + ll) (consTail dst)) :
    EO o (lx + ll + 28) (.cons x l) offs dst room (fun ρ => tx ρ + tl ρ + 28) :=
  (cons_okB (tr := false) hroom (.ofOK hx) (.ofOK hl) hp).toOK

end Templates
end Computational.Proofs.WordRAM.Compile.Templates.Lists
