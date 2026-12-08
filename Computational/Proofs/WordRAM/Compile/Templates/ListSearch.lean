/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav

/-! # Templates.ListSearch: bounded list searches `findB K l q` and `anyB K l q` -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListSearch

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockAt BlockAt.singleton)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp Slots FrameDiscipline ValFitsW exprFitsW cellPtr)
open Spec (FramePre ExprOK)
open Fits (exprFitsW_val)
open Prims (exec execs SafeAll Safe AgreeOn Repr_transfer cellPtr_succ execs_queries)
open Compose (Mid pre_of_mid disc_repr FramePre.mono_head)
open MacroWord.Nav (set_regs set_mem)
open ExprCompile (Gen GenOK loopX blockAt_cast)
open Templates.Scalar (pre_fits fits_one)
open Templates.ListLoops (DetEx sum_map_add_const sum_map_take_le sum_range_getElem?_map
  gen_cost_aux agree_of_mid toOKAndTouched GenOKM)
open Touched.Basic (TouchedBelow InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow
  framePre_win_lt_hp ExprTouched GenOKT)

@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩
@[expose] def r9 : Fin numRegs := ⟨9, by decide⟩
@[expose] def r10 : Fin numRegs := ⟨10, by decide⟩
@[expose] def r11 : Fin numRegs := ⟨11, by decide⟩
@[expose] def r12 : Fin numRegs := ⟨12, by decide⟩
@[expose] def r13 : Fin numRegs := ⟨13, by decide⟩

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "RIs" => List (RAMInstr numRegs)
local notation "Upd" => Function.update
local notation "TB" => TouchedBelow
local notation "ITB" => InstrsTouchedBelow
local notation "tGR" => TouchedBelow.goto_right
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])
local macro "ls_exec" id:term : tactic => `(tactic| (
  try dsimp +zetaDelta only; repeat' apply And.intro
  all_goals first | exact execs_queries _ _ |
    simp [$id:term, exec, RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, regHp, Nat.add_assoc]))
local macro "ls_safe" id:term : tactic => `(tactic| (
  simp [$id:term, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, Fits, Nat.add_assoc]
  try repeat' apply And.intro
  all_goals first | assumption | omega))
local macro "ls_tch" id:term : tactic => `(tactic|
  simp +decide only [$id:term, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true])

@[expose] def entryB (K dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r11 1, .bin .add r3 r2 r11,
   .bin .add r4 r3 r11, .bin .add r5 r4 r11, .load r6 r3, .load r7 r6,
   .bin .add r8 r6 r11, .load r8 r8, .const r12 K, .bin .sub r10 r12 r7,
   .bin .sub r10 r12 r10, .bin .div r13 r10 r10, .bin .mul r9 r13 r8, .load r9 r9,
   .const r13 0, .store r2 r13, .store r3 r8, .store r4 r10, .store r5 r9]
@[expose] def postB (dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r11 1, .bin .add r3 r2 r11,
   .bin .add r4 r3 r11, .bin .add r5 r4 r11, .bin .add r6 r5 r11, .load r6 r6,
   .load r7 r2, .load r8 r3, .load r9 r4, .bin .sub r12 r11 r7, .bin .mul r12 r12 r6,
   .bin .mul r12 r12 r8, .bin .add r12 r7 r12, .bin .add r13 r8 r11, .load r13 r13,
   .bin .sub r10 r9 r11, .bin .div r6 r10 r10, .bin .mul r6 r6 r13, .load r6 r6,
   .store r2 r12, .store r3 r13, .store r4 r10, .store r5 r6, .const r11 0]
@[expose] def anyExit (_dst : Nat) : RIs := [.load r7 r2, .bin .div r12 r7 r7, .store r2 r12]

theorem entryB_length (K dst : Nat) : (entryB K dst).length = 21 := rfl
theorem postB_length (dst : Nat) : (postB dst).length = 26 := rfl
theorem anyExit_length (dst : Nat) : (anyExit dst).length = 3 := rfl

theorem sum_map_le_linear {α : Type} {f g : α → Nat} {c : Nat} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ c + g x) → (xs.map f).sum ≤ c * xs.length + (xs.map g).sum :=
  ListLoops.sum_map_le_linear

private theorem div_self_le_one (n : Nat) : n / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; simp; rw [Nat.div_self hn]
private theorem mask_lt {n p B : Nat} (hB : 0 < B) (hp : 0 < n → p < B) : (n / n) * p < B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; simp [hB]; rw [Nat.div_self hn, Nat.one_mul]; exact hp hn
private theorem acc_step (A r c : Nat) : A + (1 - A) * r * c = if A = 0 then r * c else A := by
  by_cases h : A = 0; · subst h; simp
  · simp [h, show 1 - A = 0 by omega]
private theorem mid_upd4 {dst room : Nat} {c c' : Cfg} {v0 v1 v2 v3 : Nat} (hroom : 4 ≤ room)
    (hm : mm c' = Upd (Upd (Upd (Upd (mm c) (rfp c + dst) v0) (rfp c + (dst + 1)) v1)
      (rfp c + (dst + 2)) v2) (rfp c + (dst + 3)) v3) (hfp : rfp c' = rfp c) (hhp : rhp c' = rhp c) : Mid dst room 0 c c' :=
  ⟨hfp, by omega, by omega, fun _ _ _ => by rw [hm]; upd_ne⟩

private abbrev firstCell (c : Cfg) (dst : Nat) : Nat := mm c (mm c (rfp c + (dst + 1)) + 1)
private def preT {α : Type} (tq : α → Nat) (Ls : List α) (k : Nat) : Nat := ((Ls.take k).map (fun x => tq x + 27)).sum
private def searchT {α : Type} (tq : α → Nat) (Ls : List α) : Nat := (Ls.map (fun x => tq x + 27)).sum + 22
private theorem preT_succ {α : Type} (tq : α → Nat) (Ls : List α) (k : Nat) (hk : k < Ls.length) :
    preT tq Ls (k + 1) = preT tq Ls k + (tq Ls[k] + 27) := by
  simp only [preT, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

section Main

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {Γ : List (Ty S)} {t : Ty S}

local notation "FP" => FramePre w enc
local notation "RP" => Interface.Repr w enc
local notation "FD" => FrameDiscipline w enc
local notation "GO" => GenOK w M enc
local notation "GOT" => GenOKT w M enc

private def SearchSt (hb dst room : Nat) (c₁ : Cfg) (Ls : List t.denote) (P : t.denote → Bool) (tq : t.denote → Nat) (k : Nat) (c : Cfg) : Prop :=
  c.queries = c₁.queries ∧ Mid dst room (preT tq Ls k) c₁ c ∧
  RP hb (rhp c) (mm c) (.opt t) ((Ls.take k).find? P) (mm c (rfp c + dst)) ∧
  mm c (rfp c + (dst + 1)) = cellPtr (mm c₁) (firstCell c₁ dst) k ∧ mm c (rfp c + (dst + 2)) = Ls.length - k ∧
  (k < Ls.length → mm c (rfp c + (dst + 3)) = mm c₁ (cellPtr (mm c₁) (firstCell c₁ dst) k)) ∧ rg c r2 = rfp c₁ + dst
private def SCtx (ρ : Env Γ) (offs : Slots) (hb dst room K H : Nat) (c₁ : Cfg) (L Ls : List t.denote) (tq : t.denote → Nat) : Prop :=
  5 ≤ room ∧ FP ρ offs hb dst room H c₁ ∧ RP hb (rhp c₁) (mm c₁) (.list t) L (mm c₁ (rfp c₁ + (dst + 1))) ∧
  Fits w K ∧ Ls = L.take K ∧ (Ls.map (fun x => tq x + 27)).sum ≤ H

section SearchCore

variable {ρ : Env Γ} {offs : Slots} {hb dst room K H : Nat}
local notation "SSt" => SearchSt (w := w) (enc := enc) hb dst room
local notation "SC" => SCtx (w := w) (enc := enc) ρ offs hb dst room K H

private theorem search_entry {c₁ : Cfg} {L Ls : List t.denote} (P : t.denote → Bool) (tq : t.denote → Nat) (hctx : SC c₁ L Ls tq) :
    let ce := execs (entryB K dst) c₁
    SafeAll w (entryB K dst) c₁ ∧ ITB (rhp c₁) (entryB K dst) c₁ ∧ SSt c₁ Ls P tq 0 ce ∧ rg ce r10 = Ls.length ∧ rg ce r11 = 1 := by
  obtain ⟨hroom, hpre, ⟨_, _, hLp, hLlen, _, hcells⟩, hK, rfl, -⟩ := hctx; obtain ⟨hkf, hhf, _, hwin, hbh⟩ := pre_fits hpre
  let ce := execs (entryB K dst) c₁; let fp := rfp c₁; let hdr := mm c₁ (fp + (dst + 1))
  let n := K - (K - mm c₁ hdr); let P0 := mm c₁ (hdr + 1)
  have ⟨e1, e2, e3, er2, e4, e5, e6⟩ :
      mm ce = Upd (Upd (Upd (Upd (mm c₁) (fp + dst) 0) (fp + (dst + 1)) P0) (fp + (dst + 2)) n) (fp + (dst + 3)) (mm c₁ ((n / n) * P0)) ∧
      rfp ce = fp ∧ rhp ce = rhp c₁ ∧ rg ce r2 = fp + dst ∧ rg ce r10 = n ∧ rg ce r11 = 1 ∧ ce.queries = c₁.queries := by ls_exec entryB
  have hlen : (L.take K).length = n := by simp only [List.length_take, n, hdr, fp, hLlen]; omega
  have hm0 : (n / n) * P0 < rhp c₁ := mask_lt (by omega) fun hn => by
    have := (hcells 0 (by simp only [n, hdr, fp, hLlen] at hn; omega)).2.1; simp only [cellPtr] at this; dsimp only [P0, hdr, fp]; omega
  refine ⟨by have hhp0 := hhf 0 (Nat.zero_le _); have h3 := (hkf 3 (by omega)).2; have hone := fits_one hpre
             have h0 := (hkf 0 (by omega)).1; have hdiv := div_self_le_one n; have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at hone
             simp only [Fits, regFp, regHp, n, P0, hdr, fp] at h0 hK hone h3 hhp0 hLp hdiv hm0; ls_safe entryB,
    by ls_tch entryB; simp only [regFp, regHp, Nat.add_assoc, n, P0, hdr, fp] at hwin hbh hLp hm0 ⊢
       exact ⟨by omega, by omega, by omega, hm0, by omega, by omega, by omega, by omega⟩,
    ⟨e6, by simpa [preT] using mid_upd4 (by omega) e1 e2 e3,
     by rw [e1, e2]; upd_ne; rw [Function.update_self]; simp [Interface.Repr],
     by rw [e1, e2]; upd_ne; rw [Function.update_self]; rfl, by rw [e1, e2]; upd_ne; rw [Function.update_self, hlen]; rfl,
     fun hk0 => by rw [e1, e2, Function.update_self, Nat.div_self (hlen ▸ hk0), Nat.one_mul]; rfl, er2⟩, by rw [e4, hlen], e5⟩

private theorem search_step {c₁ c c' : Cfg} {L Ls : List t.denote} {P : t.denote → Bool} {tq : t.denote → Nat} {k : Nat}
    (hctx : SC c₁ L Ls tq) (hst : SSt c₁ Ls P tq k c) (hk : k < Ls.length) (hq : c'.queries = c.queries)
    (hd : FD .bool hb (dst + 4) (room - 4) (tq Ls[k]) c (P Ls[k]) c') :
    let cp' := execs (postB dst) c'
    SafeAll w (postB dst) c' ∧ ITB (rhp c₁) (postB dst) c' ∧ SSt c₁ Ls P tq (k + 1) cp' ∧ rg cp' r10 = Ls.length - (k + 1) ∧ rg cp' r11 = 0 := by
  obtain ⟨hroom, hpre, hrL, hK, hLs, hH⟩ := hctx; obtain ⟨hq1, hm, hA, h1, h2, h3, -⟩ := hst
  have hsk := (sum_map_take_le (fun x => tq x + 27) Ls (k + 1)).trans hH; rw [show ((Ls.take _).map _).sum = preT tq Ls (k + 1) from rfl, preT_succ tq Ls k hk] at hsk
  obtain ⟨hkf, hhf, _, hwin, hbh⟩ := pre_fits hpre; obtain ⟨-, -, -, -, hLfit, hcells⟩ := hrL
  have hkL : k < L.length := by subst hLs; simp at hk; omega
  have hlenL : Ls.length ≤ L.length := by subst hLs; simp
  have hmd := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega); have hfp' : rfp c' = rfp c₁ := hmd.1.trans hm.1
  have hres : mm c' (rfp c' + (dst + 4)) = if P Ls[k] then 1 else 0 := disc_repr hd
  have hkeep : ∀ j < 4, mm c' (rfp c' + (dst + j)) = mm c (rfp c + (dst + j)) := fun j hj => by
    rw [hmd.1]; exact hd.2.2.2.2 _ (by have := hm.2.1; have := hm.1; omega) (Or.inl (by omega))
  have k0 : mm c' (rfp c' + dst) = mm c (rfp c + dst) := by simpa using hkeep 0 (by omega)
  have k1 := hkeep 1 (by omega); have k2 := hkeep 2 (by omega)
  set cp := cellPtr (mm c₁) (mm c₁ (mm c₁ (rfp c₁ + (dst + 1)) + 1)) k; obtain ⟨hcb, hcp2, hrx⟩ := hcells k hkL
  have hag1 := agree_of_mid (hm.trans hmd) hwin; have hnext : mm c' (cp + 1) = mm c₁ (cp + 1) := hag1 _ (by omega) (by omega)
  let ce := execs (postB dst) c'; let fp := rfp c'; let n' := mm c' (fp + (dst + 2)) - 1; let cur' := mm c' (mm c' (fp + (dst + 1)) + 1)
  have ⟨e1, e2, e3, er2, e4, e5, e6⟩ :
      mm ce = Upd (Upd (Upd (Upd (mm c') (fp + dst) (mm c' (fp + dst) + (1 - mm c' (fp + dst)) * mm c' (fp + (dst + 4)) * mm c' (fp + (dst + 1))))
        (fp + (dst + 1)) cur') (fp + (dst + 2)) n') (fp + (dst + 3)) (mm c' ((n' / n') * cur')) ∧
      rfp ce = fp ∧ rhp ce = rhp c' ∧ rg ce r2 = fp + dst ∧ rg ce r10 = n' ∧ rg ce r11 = 0 ∧ ce.queries = c'.queries := by ls_exec postB
  have hmid2 : Mid dst room 0 c' ce := mid_upd4 (by omega) e1 e2 e3
  dsimp only [ce, fp, n', cur'] at e1 e2 e3 er2 e4 e5 e6 hmid2
  have hn'eq : mm c' (rfp c' + (dst + 2)) - 1 = Ls.length - k - 1 := by rw [k2, h2]
  have hcur'eq : mm c' (mm c' (rfp c' + (dst + 1)) + 1) = mm c₁ (cp + 1) := by rw [k1, h1, hnext]
  rw [hn'eq, hcur'eq, k0, k1, hres, h1] at e1; rw [hn'eq] at e4
  have hmT : Mid dst room (preT tq Ls (k + 1)) c₁ (execs (postB dst) c') := by
    rw [preT_succ tq Ls k hk]; exact (by simpa using (hm.trans hmd).trans hmid2 : Mid dst room (preT tq Ls k + tq Ls[k]) c₁ _).mono (by omega)
  have hag2 := agree_of_mid hmT hwin; have hagc := agree_of_mid (hb := hb) (hmd.trans hmid2) (by rw [hm.1]; exact hwin)
  have hnxt : (n' / n') * cur' < rhp c₁ := by
    dsimp only [n', cur', fp]; rw [hn'eq, hcur'eq]
    exact mask_lt (by omega) fun _ => by have := (hcells (k + 1) (by omega)).2.1; rw [cellPtr_succ] at this; dsimp only [cp]; omega
  refine ⟨by
      have hone := fits_one hpre; have h0 := (hkf 0 (by omega)).1; have h4 := (hkf 4 (by omega)).2; rw [← hfp'] at h4
      have hH_fit := hhf H le_rfl; have hhp0 := hhf 0 (Nat.zero_le _); have hhm := hm.2.2.1; have hdiv := div_self_le_one n'
      have hm1 : (1 - mm c' (fp + dst)) * mm c' (fp + (dst + 4)) ≤ 1 := by
        simpa using Nat.mul_le_mul (Nat.sub_le 1 _) (show mm c' (fp + (dst + 4)) ≤ 1 by rw [hres]; split <;> omega)
      have hm2 : (1 - mm c' (fp + dst)) * mm c' (fp + (dst + 4)) * mm c' (fp + (dst + 1)) ≤ mm c' (fp + (dst + 1)) := by
        simpa using Nat.mul_le_mul_right _ hm1
      have hA' : mm c' (fp + dst) + (1 - mm c' (fp + dst)) * mm c' (fp + (dst + 4)) * mm c' (fp + (dst + 1)) < 2 ^ w := by
        rw [k0, k1, hres, h1, acc_step]; simp only [Fits] at hH_fit
        split_ifs with h0' hP'; · have := hm.2.1; omega
        · omega
        · cases hfk : (Ls.take k).find? P <;> (rw [hfk] at hA; simp only [Interface.Repr] at hA; omega)
      have hcur : mm c' (fp + (dst + 1)) + 1 < 2 ^ w := by rw [k1, h1]; simp only [Fits] at hhp0; omega
      have hn : mm c' (fp + (dst + 2)) < 2 ^ w := by rw [k2, h2]; simp only [Fits] at hLfit; omega
      have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at hone
      simp only [Fits, regFp, regHp, n', cur', fp] at h0 hone h4 hhp0 hcur hn hA' hm1 hm2 hdiv hnxt; ls_safe postB,
    by have hd4 : fp + (dst + 4) < rhp c₁ := by rw [show fp = rfp c₁ from hfp']; omega
       have hcp1 : mm c' (fp + (dst + 1)) + 1 < rhp c₁ := by rw [k1, h1]; omega
       ls_tch postB; simp only [regFp, regHp, Nat.add_assoc, n', cur', fp] at hd4 hcp1 hnxt ⊢
       exact ⟨by omega, by omega, by omega, by omega, hcp1, hnxt, by omega, by omega, by omega, by omega⟩,
    ⟨by rw [e6, hq, hq1], hmT, ?_, by rw [e1, e2]; upd_ne; rw [Function.update_self, cellPtr_succ],
     by rw [e1, e2]; upd_ne; rw [Function.update_self]; omega,
     fun hk1 => by
       rw [e1, e2, Function.update_self, Nat.div_self (by omega : 0 < Ls.length - k - 1), Nat.one_mul, cellPtr_succ]
       dsimp only [cp]; obtain ⟨g1, g2, -⟩ := hcells (k + 1) (by omega); rw [cellPtr_succ] at g1 g2; exact hag1 _ g1 (by omega),
     by rw [er2, hfp']⟩, by rw [e4]; omega, e5⟩
  rw [show mm ce (rfp ce + dst) = mm c (rfp c + dst) + (1 - mm c (rfp c + dst)) * (if P Ls[k] = true then 1 else 0) * cp by
        rw [e1, e2]; upd_ne; exact Function.update_self ..,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList, List.find?_append, List.find?_singleton]
  cases hfk : (Ls.take k).find? P with
  | some a =>
    rw [hfk] at hA; obtain ⟨a0, a1, a2, a3⟩ := hA
    simp only [acc_step, show mm c (rfp c + dst) ≠ 0 by omega, ↓reduceIte, Option.some_or, Interface.Repr]
    exact ⟨a0, a1, by have := (hmd.trans hmid2).2.1; omega, by rw [hagc _ a1 (by omega)]; exact Repr_transfer w enc hagc (hmd.trans hmid2).2.1 t a _ a3⟩
  | none =>
    rw [hfk] at hA; simp only [Interface.Repr] at hA; simp only [hA, acc_step, ↓reduceIte, Option.none_or]
    cases hPk : P Ls[k]
    · simp [Interface.Repr]
    · simp only [ite_true, Nat.one_mul, Interface.Repr]
      refine ⟨by omega, hcb, by have := hmT.2.1; omega, ?_⟩
      rw [show Ls[k] = L.get ⟨k, hkL⟩ by subst hLs; simp, hag2 _ hcb (by omega)]; exact Repr_transfer w enc hag2 hmT.2.1 t _ _ hrx

private theorem search_core_of {p : Prog} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {o ll lq T : Nat} {tl : Env Γ → Nat} {tq : Env (t :: Γ) → Nat}
    (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) (hroom : 5 ≤ room) (tr : Bool)
    (hL_ok : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl ∧ (tr = true → ExprTouched w M enc p o ll l offs (dst + 1) (room - 1) tl))
    (hQ_ok : ExprOK w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq ∧
      (tr = true → ExprTouched w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq))
    (hE : BlockAt p (o + ll) (entryB K dst)) (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst)) (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)))
    (hT : tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) ≤ T) :
    let Ls := (l.eval ρ).take K
    DetEx (spec := spec) w M p o (ll + lq + 49) (fun c => FP ρ offs hb dst room T c ∧ exprFitsW w enc (.findB K l q) ρ)
      (fun c c' => c'.queries = c.queries ∧ Mid dst room (tl ρ + searchT (fun x => tq (.cons x ρ)) Ls) c c' ∧
        RP hb (rhp c') (mm c') (.opt t) (Ls.find? (fun x => q.eval (.cons x ρ))) (mm c' (rfp c' + dst)) ∧
        rg c' r2 = rfp c + dst ∧ (tr = true → TB (rhp c + T) c c')) (tl ρ + searchT (fun x => tq (.cons x ρ)) Ls) := by
  set L := l.eval ρ; set Ls := L.take K; set tq' : t.denote → Nat := fun x => tq (.cons x ρ)
  set P : t.denote → Bool := fun x => q.eval (.cons x ρ); set oE := o + ll
  refine DetEx.of_pointwise fun c₀ _ ⟨hF0, hK, hfl, hfq⟩ => ?_
  set ceil := rhp c₀ + T
  have hPreL := FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hF0 (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega : tl ρ ≤ T)
  refine (DetEx.expr_pt (spec := spec) (ceil := ceil) hL_ok hPreL hfl (by omega)).seq_pw (l2 := lq + 49) (t2 := searchT tq' Ls) (fun c₁ _ ⟨hqL, hdL, htL⟩ => ?_) (by omega) le_rfl
  have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  have hctx : SCtx (w := w) (enc := enc) ρ offs hb dst room K (searchT tq' Ls) c₁ L Ls tq' := ⟨hroom, FramePre.mono_head (pre_of_mid hF0 hmL (by omega) le_rfl le_rfl) (by omega), disc_repr hdL, hK, rfl, by unfold searchT; omega⟩
  have hval : ∀ x ∈ Ls, ValFitsW w enc t x := fun x hx => (exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  have hcl : rhp c₁ + searchT tq' Ls ≤ ceil := by have := hmL.2.2.1; omega
  obtain ⟨hsafe0, htch0, hst0, e10, e11⟩ := search_entry P tq' hctx
  have htE : tr = true → TB ceil c₁ (execs (entryB K dst) c₁) := fun _ => (execs_touchedBelow htch0).mono (by unfold searchT at hcl; omega)
  have close : ∀ c', SSt c₁ Ls P tq' Ls.length c' ∧ (tr = true → TB ceil c₁ c') →
      c'.queries = c₀.queries ∧ Mid dst room (tl ρ + searchT tq' Ls) c₀ c' ∧ RP hb (rhp c') (mm c') (.opt t) (Ls.find? P) (mm c' (rfp c' + dst)) ∧
      rg c' r2 = rfp c₀ + dst ∧ (tr = true → TB ceil c₀ c') := fun c' ⟨⟨hqT, hmT, hrA, _, _, _, hr2T⟩, hTtail⟩ => by
    rw [List.take_length] at hrA
    exact ⟨hqT.trans hqL, (hmL.trans hmT).mono (by have := sum_map_take_le (fun x => tq' x + 27) Ls Ls.length; unfold searchT preT; omega),
      hrA, by rw [hr2T, hmL.1], fun ht => (htL ht).trans (hTtail ht)⟩
  let St := SSt c₁ Ls P tq'; have hent := DetEx.str_pt (spec := spec) (M := M) (entryB K dst) hE (entryB_length K dst) hsafe0
  rcases Nat.eq_zero_or_pos Ls.length with hL0 | hLpos
  · refine hent.seq_pw (fun _ _ hc => by
      subst hc; exact (DetEx.brT_pt (spec := spec) (len := lq + 28) (.lt r10 r11) hbr0 (by omega) (by omega)
        (by simp [condHolds, e10, e11, hL0])).mono rfl (fun _ _ h => h)
        (fun _ _ _ _ h => by subst h; exact close _ ⟨hL0 ▸ hst0, fun ht => tGR.2 (htE ht)⟩) le_rfl) (by omega) (by simp [searchT, hL0])
  · refine hent.seq_pw (l2 := lq + 28) (t2 := 1 + ((Ls.map tq').sum + 27 * Ls.length)) (fun _ _ hc => by
      subst hc; refine (DetEx.brF_pt (spec := spec) (.lt r10 r11) hbr0 (by omega) (by simp only [condHolds, e10, e11, decide_eq_false_iff_not]; omega)).seq_pw
        (l2 := lq + 27) (t2 := (Ls.map tq').sum + 27 * Ls.length) (fun _ _ hc => ?_) (by omega) le_rfl
      subst hc; refine (DetEx.dw_nat (spec := spec) (o := oE + 22) (lb := lq + 26) (n := Ls.length) (.lt r11 r10)
        (fun k => Option.elim Ls[k]? 0 tq' + 26) (fun k c => St k c ∧ (tr = true → TB ceil c₁ c))
        (fun k c => St (k + 1) c ∧ rg c r10 = Ls.length - (k + 1) ∧ rg c r11 = 0 ∧ (tr = true → TB ceil c₁ c))
        (fun c => St Ls.length c ∧ (tr = true → TB ceil c₁ c)) (by convert hbr1 using 2; omega) (by omega) hLpos
        (fun k hk => DetEx.of_pointwise fun c _ hI => by
          have hget : Ls[k]? = some Ls[k] := List.getElem?_eq_getElem hk
          have hsk := (sum_map_take_le (fun x => tq' x + 27) Ls (k + 1)).trans hctx.2.2.2.2.2
          rw [show ((Ls.take _).map _).sum = preT tq' Ls (k + 1) from rfl, preT_succ tq' Ls k hk] at hsk
          have hPreQ : FP (.cons Ls[k] ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tq' Ls[k]) c := by
            obtain ⟨hf, ho, hb0, hw, hbh, hfit, henv⟩ := pre_of_mid (dst' := dst + 4) (room' := room - 4) hctx.2.1 hI.1.2.1 (by omega) (by omega) (by omega)
            have hkL : k < L.length := by simp only [Ls, List.length_take] at hk; omega
            refine ⟨⟨?_, hf⟩, fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho' <;> [omega; (have := ho o' ho'; omega)],
              hb0, by omega, hbh, Nat.lt_of_le_of_lt (by omega) hfit, ⟨hval _ (List.getElem_mem hk), henv⟩⟩
            rw [hI.1.2.2.2.2.2.1 hk, show Ls[k] = L.get ⟨k, hkL⟩ by simp [Ls]]
            exact Repr_transfer w enc (agree_of_mid hI.1.2.1 hctx.2.1.2.2.2.1) hI.1.2.1.2.1 t _ _ (hctx.2.2.1.2.2.2.2.2 k hkL).2.2
          refine (DetEx.expr_pt (spec := spec) (ceil := ceil) hQ_ok hPreQ (hfq _ (List.getElem_mem hk))
            (by have := hI.1.2.1.2.2.1; unfold searchT at hsk hcl; dsimp only [tq'] at *; omega)).seq_pw
            (l2 := 26) (t2 := 26) (fun c' _ ⟨hq', hd, htQ⟩ => ?_) rfl (by simp only [hget, Option.elim, tq']; rfl)
          obtain ⟨hPs, htP, hst', h10, h11⟩ := search_step hctx hI.1 hk hq' hd
          exact (DetEx.str_pt (spec := spec) (postB dst) hpost (postB_length dst) hPs).mono rfl (fun _ _ h => h)
            (fun _ _ _ _ hc' => by subst hc'; exact ⟨hst', h10, h11, fun ht => (hI.2 ht).trans ((htQ ht).trans
              ((execs_touchedBelow htP).mono (by unfold searchT at hcl; omega)))⟩) le_rfl)
        (fun _ ⟨hst, h10, h11, hT⟩ => ⟨by simp [condHolds, h10, h11]; omega, by rwa [show Ls.length - 1 + 1 = Ls.length by omega] at hst, fun ht => tGR.2 (hT ht)⟩)
        (fun _ _ _ ⟨hst, h10, h11, hT⟩ => ⟨by simp [condHolds, h10, h11]; omega, hst, fun ht => tGR.2 (hT ht)⟩)).mono
        rfl (fun _ _ h => by subst h; exact ⟨hst0, fun ht => tGR.2 (htE ht)⟩) (fun _ _ _ _ h => close _ h) (by
          rw [sum_map_add_const (fun k => Option.elim Ls[k]? 0 tq') 26, sum_range_getElem?_map, List.length_range]; omega))
      (by omega) (by simp only [searchT, sum_map_add_const]; omega)

end SearchCore

@[expose] def codeFindB (K : Nat) (gl : Gen) (ll : Nat) (gq : Gen) (lq : Nat) : Gen := fun offs dst o =>
  gl offs (dst + 1) o ++ entryB K dst ++ ([.branch (.lt r10 r11) (o + ll + lq + 49)] : RIs) ++
    gq ((dst + 3) :: offs) (dst + 4) (o + ll + 22) ++ postB dst ++ ([.branch (.lt r11 r10) (o + ll + 22)] : RIs)
@[expose] def findBLen (_ ll lq : Nat) : Nat := ll + lq + 49
@[expose] def findBReq (_ rl rq : Nat) : Nat := max 5 (max (rl + 1) (rq + 4))
@[expose] def codeAnyB (K : Nat) (gl : Gen) (ll : Nat) (gq : Gen) (lq : Nat) : Gen := fun offs dst o =>
  codeFindB K gl ll gq lq offs dst o ++ anyExit dst
@[expose] def anyBLen (_ ll lq : Nat) : Nat := ll + lq + 52
@[expose] def anyBReq (_ rl rq : Nat) : Nat := max 5 (max (rl + 1) (rq + 4))

private theorem codeFindB_length (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll) (hlQ : ∀ offs dst o, (gq offs dst o).length = lq) (offs : Slots) (dst o : Nat) :
    (codeFindB K gl ll gq lq offs dst o).length = ll + lq + 49 := by
  simp only [codeFindB, List.length_append, List.length_cons, List.length_nil, hlL, hlQ, entryB_length, postB_length]; omega

private theorem codeFindB_pieces {p : Prog} {K ll lq dst o : Nat} {gl gq : Gen} {offs : Slots}
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll) (hlQ : ∀ offs dst o, (gq offs dst o).length = lq)
    (hblk : BlockAt p o (codeFindB K gl ll gq lq offs dst o)) :
    BlockAt p o (gl offs (dst + 1) o) ∧ BlockAt p (o + ll) (entryB K dst) ∧ p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)) ∧
    BlockAt p (o + ll + 22) (gq ((dst + 3) :: offs) (dst + 4) (o + ll + 22)) ∧ BlockAt p (o + ll + 22 + lq) (postB dst) ∧
    p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)) := by
  simp only [codeFindB] at hblk
  refine ⟨hblk.left.left.left.left.left, blockAt_cast _ hblk.left.left.left.left.right ?_,
    BlockAt.singleton (blockAt_cast _ hblk.left.left.left.right ?_), blockAt_cast _ hblk.left.left.right ?_,
    blockAt_cast _ hblk.left.right ?_, BlockAt.singleton (blockAt_cast _ hblk.right ?_)⟩ <;>
    (simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlQ, entryB_length, postB_length]; try omega)

private theorem searchT_cost_le (K c0 : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    {tL Xl : Env Γ → Nat} {tQ Xq : Env (t :: Γ) → Nat} (hbL : ∀ ρ, tL ρ ≤ B * l.cost + Xl ρ)
    (hbQ : ∀ ρ', tQ ρ' ≤ B * q.cost + Xq ρ') (hB27 : 27 ≤ B) (hc0 : c0 ≤ B) (ρ : Env Γ) :
    tL ρ + (((l.eval ρ).take K).map (fun x => tQ (.cons x ρ) + 27)).sum + c0 ≤
      B * (l.cost + K * (q.cost + 1) + 1) + (Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) := by
  have := sum_map_le_linear ((l.eval ρ).take K) (f := fun x => tQ (.cons x ρ) + 27) (g := fun x => Xq (.cons x ρ))
    (c := B * q.cost + 27) (fun x _ => by have := hbQ (.cons x ρ); omega)
  have := gen_cost_aux (fc := q.cost) hB27 (List.length_take_le K (l.eval ρ))
  have : B * (l.cost + K * (q.cost + 1) + 1) = B * l.cost + B * (K * (q.cost + 1)) + B := by simp only [Nat.mul_add, Nat.mul_one]
  have := hbL ρ; unfold loopX; omega

private theorem gen_findB_m (tr : Bool) (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    {gl gq ll rl lq rq Xl Xq} (hl : GenOKM w M enc B tr gl ll rl Xl l) (hq : GenOKM w M enc B tr gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOKM w M enc B tr (codeFindB K gl ll gq lq) (findBLen K ll lq) (findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (.findB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨codeFindB_length K hlL hlQ, fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K),
    fun ρ => by simp only [searchT, Expr.cost]; have := searchT_cost_le K 22 l q hbL hbQ hB27 (by omega) ρ; omega,
    fun p offs dst room o hr hblk => by
      simp only [findBReq] at hr; obtain ⟨hL, hE, hbr0, hQ, hP, hbr1⟩ := codeFindB_pieces hlL hlQ hblk
      exact toOKAndTouched fun ρ hb _ spec _ _ =>
        (search_core_of (spec := spec) (K := K) (ρ := ρ) (offs := offs) (hb := hb) (dst := dst) (room := room)
          l q (by omega) tr (okL p offs (dst + 1) (room - 1) o (by omega) hL)
          (okQ p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) hQ) hE hbr0 hP hbr1 le_rfl).mono
          rfl (fun _ _ h => h) (fun _ _ _ _ ⟨hq', hm, hr, _, hT⟩ => by rw [hm.1] at hr; exact ⟨hq', hm.discipline le_rfl hr, hT⟩) le_rfl⟩

private theorem gen_anyB_m (tr : Bool) (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    {gl gq ll rl lq rq Xl Xq} (hl : GenOKM w M enc B tr gl ll rl Xl l) (hq : GenOKM w M enc B tr gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOKM w M enc B tr (codeAnyB K gl ll gq lq) (anyBLen K ll lq) (anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (.anyB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨fun offs dst o => by simp only [codeAnyB, anyBLen, List.length_append, codeFindB_length K hlL hlQ, anyExit_length],
    fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K) + 3,
    fun ρ => by simp only [searchT, Expr.cost]; have := searchT_cost_le K 25 l q hbL hbQ hB27 (by omega) ρ; omega,
    fun p offs dst room o hr hblk => by
      simp only [anyBReq, codeAnyB] at hr hblk; obtain ⟨hL, hE, hbr0, hQ, hP, hbr1⟩ := codeFindB_pieces hlL hlQ hblk.left
      have hExit : BlockAt p (o + (ll + lq + 49)) (anyExit dst) := blockAt_cast _ hblk.right (by rw [codeFindB_length K hlL hlQ])
      exact toOKAndTouched fun ρ hb _ spec _ _ => DetEx.of_pointwise fun c _ ⟨hpre, hfit⟩ => by
        set Ls := (l.eval ρ).take K; set T := tL ρ + searchT (fun x => tQ (.cons x ρ)) Ls + 3
        refine ((search_core_of (spec := spec) (K := K) (ρ := ρ) (offs := offs) (hb := hb) (dst := dst) (room := room)
          (T := T) l q (by omega) tr (okL p offs (dst + 1) (room - 1) o (by omega) hL)
          (okQ p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) hQ) hE hbr0 hP hbr1 (by dsimp only [T, Ls]; omega)).mono
          (P' := (· = c)) rfl (fun _ _ hc => hc ▸ ⟨hpre, hfit⟩) (fun _ _ _ _ h => h) le_rfl).seq_pw
          (l2 := 3) (t2 := 3) (fun cM _ ⟨hqC, hmC, hrC, hr2C, hTC⟩ => ?_) (show ll + lq + 49 + 3 = ll + lq + 52 by omega) le_rfl
        have hr2 : rg cM r2 = rfp cM + dst := by rw [hr2C, hmC.1]
        have hExS : SafeAll w (anyExit dst) cM := by
          have hone := fits_one hpre; have hdv := div_self_le_one (mm cM (rg cM r2)); simp only [Fits, r2] at hone hdv; ls_safe anyExit
        refine (DetEx.str_pt (spec := spec) (anyExit dst) hExit (anyExit_length dst) hExS).mono rfl (fun _ _ h => h) (fun _ _ cX _ hcX => ?_) le_rfl
        subst hcX
        have ⟨e1, e2, e3, e4⟩ : mm (execs (anyExit dst) cM) = Upd (mm cM) (rfp cM + dst) (mm cM (rfp cM + dst) / mm cM (rfp cM + dst)) ∧
            rfp (execs (anyExit dst) cM) = rfp cM ∧ rhp (execs (anyExit dst) cM) = rhp cM ∧ (execs (anyExit dst) cM).queries = cM.queries := by
          rw [← hr2]; ls_exec anyExit
        have hmEx : Mid dst room 0 cM (execs (anyExit dst) cM) := ⟨e2, by omega, by omega, fun _ _ _ => by rw [e1]; upd_ne⟩
        refine ⟨e4.trans hqC, ((hmC.trans hmEx).mono (by dsimp only [T, Ls]; omega)).discipline le_rfl ?_,
          fun ht => (hTC ht).trans (execs_touchedBelow (by
            have hlt : rg cM r2 < rhp c + T := by rw [hr2C]; have := framePre_win_lt_hp hpre (j := 0) (by omega); omega
            ls_tch anyExit; simp only [r2] at hlt; exact ⟨hlt, hlt⟩))⟩
        rw [show mm (execs (anyExit dst) cM) (rfp c + dst) = (mm cM (rfp cM + dst)) / (mm cM (rfp cM + dst)) by rw [← hmC.1, e1, Function.update_self]]
        have ha : Ls.any (fun x => q.eval (.cons x ρ)) = (Ls.find? (fun x => q.eval (.cons x ρ))).isSome := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]
        simp only [Expr.eval, show (l.eval ρ).take K = Ls from rfl, ha]
        cases hf : Ls.find? (fun x => q.eval (.cons x ρ)) with
        | none => rw [hf] at hrC; simp only [Interface.Repr] at hrC ⊢; simp [hrC]
        | some _ => rw [hf] at hrC; simp only [Interface.Repr] at hrC ⊢; simp [Nat.div_self hrC.1]⟩

local macro "SrchT" G:term:max b:term:max K:term:max l:term:max q:term:max gl:term:max ll:term:max rl:term:max Xl:term:max gq:term:max lq:term:max rq:term:max Xq:term:max cd:term:max ln:term:max rqFn:term:max ex:term:max : term =>
  `($G $b $gl $ll $rl $Xl $l → $G $b $gq $lq $rq $Xq $q →
    $G $b ($cd $K $gl $ll $gq $lq) ($ln $K $ll $lq) ($rqFn $K $rl $rq)
      (fun ρ => $Xl ρ + loopX $K (($l).eval ρ) (fun x => $Xq (.cons x ρ))) $ex)
local macro "SrchTB" G:term:max b:term:max K:term:max l:term:max q:term:max gl:term:max ll:term:max rl:term:max Xl:term:max gq:term:max lq:term:max rq:term:max Xq:term:max cd:term:max ln:term:max rqFn:term:max ex:term:max : term =>
  `($G $b $gl $ll $rl $Xl $l → $G $b $gq $lq $rq $Xq $q → 27 ≤ $b →
    $G $b ($cd $K $gl $ll $gq $lq) ($ln $K $ll $lq) ($rqFn $K $rl $rq)
      (fun ρ => $Xl ρ + loopX $K (($l).eval ρ) (fun x => $Xq (.cons x ρ))) $ex)

theorem gen_findB (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) {gl gq ll rl lq rq Xl Xq} :
    SrchTB GO B K l q gl ll rl Xl gq lq rq Xq codeFindB findBLen findBReq (.findB K l q) :=
  fun hl hq hB => (gen_findB_m false K l q (.ofOK hl) (.ofOK hq) hB).toOK
theorem gen_findB_OKT (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) {gl gq ll rl lq rq Xl Xq} :
    SrchTB GOT B K l q gl ll rl Xl gq lq rq Xq codeFindB findBLen findBReq (.findB K l q) :=
  fun hl hq hB => (gen_findB_m true K l q (.ofOKT hl) (.ofOKT hq) hB).toOKT
theorem gen_anyB (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) {gl gq ll rl lq rq Xl Xq} :
    SrchTB GO B K l q gl ll rl Xl gq lq rq Xq codeAnyB anyBLen anyBReq (.anyB K l q) :=
  fun hl hq hB => (gen_anyB_m false K l q (.ofOK hl) (.ofOK hq) hB).toOK
theorem gen_anyB_OKT (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) {gl gq ll rl lq rq Xl Xq} :
    SrchTB GOT B K l q gl ll rl Xl gq lq rq Xq codeAnyB anyBLen anyBReq (.anyB K l q) :=
  fun hl hq hB => (gen_anyB_m true K l q (.ofOKT hl) (.ofOKT hq) hB).toOKT
theorem findB_ok (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq :
    SrchT GO 28 K l q gl ll rl Xl gq lq rq Xq codeFindB findBLen findBReq (.findB K l q) :=
  fun hl hq => gen_findB K l q hl hq (by omega)
theorem anyB_ok (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool) gl ll rl Xl gq lq rq Xq :
    SrchT GO 28 K l q gl ll rl Xl gq lq rq Xq codeAnyB anyBLen anyBReq (.anyB K l q) :=
  fun hl hq => gen_anyB K l q hl hq (by omega)

end Main
end Computational.Proofs.WordRAM.Compile.Templates.ListSearch
