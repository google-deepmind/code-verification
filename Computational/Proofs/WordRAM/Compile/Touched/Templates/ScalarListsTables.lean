/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
public import Computational.Proofs.WordRAM.Compile.Templates.Lists  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListAppend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Tables  -- proof-setup: allow-public-import

/-! # Touched-address sidecar for `Scalar`, `Lists`, `ListAppend`, and `Tables` (`ScalarListsTables`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables

open _root_.MainSecurity (RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp Slots)
open Spec (ExprOK)
open Prims (exec constR loadSlot storeSlot)
open MacroWord.Nav (set_regs set_mem)
open Templates.Common (ExprOKB)
open Templates.Scalar (r2 r4 unFin binFin boxFin projFin copyFin constFin addOp subOp mulKOp divKOp modKOp
  ltOp eqOp notOp andOp varSlot ExprOKB_add ExprOKB_sub ExprOKB_and ExprOKB_lt ExprOKB_eqN
  ExprOKB_mulK ExprOKB_divK ExprOKB_modK ExprOKB_not ExprOKB_var ExprOKB_fst ExprOKB_snd
  ExprOKB_pair ExprOKB_inl ExprOKB_inr ExprOKB_some)
open Templates.Lists (nilCode lenTail takeTail consTail nil_okB len_okB take_okB cons_okB)
open Templates.ListAppend (appendLTail appendL_okB)
open Templates.Tables (tconstTail tconst_okB tgetTail tget_okB tsetTail tset_okB)
open ExprCompile (Gen codeUn codeBin blockAt_cast)
open Touched.Basic (isSimpleAll InstrTouchedBelow InstrsTouchedBelow simple_blockTouched
  framePre_win_lt_hp ExprOKT GenOKT)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)

@[simp] theorem copyFin_isSimpleAll (k dst : Nat) : isSimpleAll (copyFin k dst) = true := rfl

theorem copyFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : Cfg}
    (hk : rfp c + k < B) (hdst : rfp c + dst < B) : InstrsTouchedBelow B (copyFin k dst) c := by
  simp only [regFp] at hk hdst
  simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, copyFin, loadSlot, storeSlot,
    List.cons_append, List.nil_append, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true, r2, r4, regFp]
  exact ⟨hk, hdst⟩

section Builders

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {p : Prog} {Γ : List (Ty S)}
local notation "EOK" => ExprOK w M enc
local notation "EOKT" => ExprOKT w M enc p
local notation "GT" => GenOKT w M enc B
local notation "BA" => BlockAt p

local macro "BinT" a:term:max b:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ offs dst room o la lb tA tB (hroom : 3 ≤ room) (hA : EOKT o la $a offs (dst + 1) (room - 1) tA)
      (hB : EOKT (o + la) lb $b offs (dst + 2) (room - 2) tB) (hfin : BA (o + la + lb) ($fin dst)),
      EOKT o (la + lb + $k) $e offs dst room (fun ρ => tA ρ + tB ρ + $k))
local macro "UnT" a:term:max e:term:max fin:term:max k:term:max : term =>
  `(∀ offs dst room o la tA (hroom : 2 ≤ room) (hA : EOKT o la $a offs (dst + 1) (room - 1) tA)
      (hfin : BA (o + la) ($fin dst)), EOKT o (la + $k) $e offs dst room (fun ρ => tA ρ + $k))

private theorem toBinT {t ta tb : Ty S} {a : Expr O Γ ta} {b : Expr O Γ tb} {e : Expr O Γ t}
    {fin : Nat → List Instr} {k}
    (h : ∀ {offs dst room o la lb tA tB}, 3 ≤ room → ExprOKB true w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOKB true w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB → BA (o + la + lb) (fin dst) →
      ExprOKB true w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + k)) :
    BinT a b e fin k := fun _ _ _ _ _ _ _ _ hr hA hB hf => .ofB (h hr hA.toB hB.toB hf)
private theorem toUnT {t ta : Ty S} {a : Expr O Γ ta} {e : Expr O Γ t} {fin : Nat → List Instr} {k}
    (h : ∀ {offs dst room o la tA}, 2 ≤ room → ExprOKB true w M enc p o la a offs (dst + 1) (room - 1) tA →
      BA (o + la) (fin dst) → ExprOKB true w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + k)) :
    UnT a e fin k := fun _ _ _ _ _ _ hr hA hf => .ofB (h hr hA.toB hf)

theorem mkGenUn {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) {ga la ra Xa}
    (fin : Slots → Nat → Nat → List Instr) k tk (hA : GT ga la ra Xa a)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k) (hcost : B * a.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : Prog) offs dst room o tA, 2 ≤ room → ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) → ExprOKT w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk)) :
    GT (codeUn ga la fin) (la + k) (max 2 (ra + 1)) Xa e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  exact ⟨fun offs dst o => by simp [codeUn, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; beta_reduce; omega, fun p offs dst room o hr hblk =>
      hok p offs dst room o tA (by omega) (okA p offs (dst + 1) (room - 1) o (by omega) hblk.left)
        (blockAt_cast (o + la) hblk.right (by rw [hlA]))⟩

theorem mkGenBin {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb la lb ra rb Xa Xb} (fin : Slots → Nat → Nat → List Instr) k tk
    (hA : GT ga la ra Xa a) (hB : GT gb lb rb Xb b)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k) (hcost : B * a.cost + B * b.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : Prog) offs dst room o tA tB, 3 ≤ room → ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ExprOKT w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk)) :
    GT (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  exact ⟨fun offs dst o => by simp [codeBin, hlA, hlB, hlen]; try omega, fun ρ => tA ρ + tB ρ + tk,
    fun ρ => by have := hbA ρ; have := hbB ρ; beta_reduce; omega, fun p offs dst room o hr hblk =>
      hok p offs dst room o tA tB (by omega) (okA p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
        (okB p offs (dst + 2) (room - 2) (o + la) (by omega) (blockAt_cast (o + la) hblk.left.right (by rw [hlA])))
        (blockAt_cast (o + la + lb) hblk.right (by simp only [List.length_append, hlA, hlB]; omega))⟩

theorem mkConstGen {t : Ty S} (e : Expr O Γ t) k (hk : 4 ≤ B * e.cost)
    (hok : ∀ (p : Prog) offs dst room o, 1 ≤ room → BlockAt p o (constFin k dst) → EOK p o 4 e offs dst room (fun _ => 4)) :
    GT (fun _ dst _ => constFin k dst) 4 1 (fun _ => 0) e :=
  ⟨fun _ _ _ => rfl, fun _ => 4, fun _ => hk, fun p offs dst room o hr hb =>
    ⟨hok p offs dst room o hr hb, fun _ _ _ _ _ _ => simple_blockTouched (constFin k dst) hb rfl fun _ _ hc => by
      have := framePre_win_lt_hp hc.1 (j := 0) (by omega); simp only [regFp, regHp] at this
      simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, constFin, constR, storeSlot, List.cons_append,
        List.nil_append, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false,
        true_and, and_true, r2, r4, regFp, regHp]; omega⟩⟩

theorem ExprOKT_add (a b : Expr O Γ .nat) : BinT a b (.add a b) (binFin (addOp w)) 10 := toBinT (ExprOKB_add a b)
theorem ExprOKT_sub (a b : Expr O Γ .nat) : BinT a b (.sub a b) (binFin (subOp w)) 10 := toBinT (ExprOKB_sub a b)
theorem ExprOKT_lt (a b : Expr O Γ .nat) : BinT a b (.lt a b) (binFin (ltOp w)) 11 := toBinT (ExprOKB_lt a b)
theorem ExprOKT_eqN (a b : Expr O Γ .nat) : BinT a b (.eqN a b) (binFin (eqOp w)) 15 := toBinT (ExprOKB_eqN a b)
theorem ExprOKT_and (a b : Expr O Γ .bool) : BinT a b (.and a b) (binFin (andOp w)) 10 := toBinT (ExprOKB_and a b)
theorem ExprOKT_mulK k (a : Expr O Γ .nat) : UnT a (.mulK k a) (unFin (mulKOp w k)) 8 := toUnT (ExprOKB_mulK k a)
theorem ExprOKT_divK k (a : Expr O Γ .nat) : UnT a (.divK k a) (unFin (divKOp w k)) 8 := toUnT (ExprOKB_divK k a)
theorem ExprOKT_modK k (a : Expr O Γ .nat) : UnT a (.modK k a) (unFin (modKOp w k)) 8 := toUnT (ExprOKB_modK k a)
theorem ExprOKT_not (a : Expr O Γ .bool) : UnT a (.not a) (unFin (notOp w)) 8 := toUnT (ExprOKB_not a)
theorem ExprOKT_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnT a (.fst a) (projFin 0) 9 := toUnT (ExprOKB_fst a)
theorem ExprOKT_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) : UnT a (.snd a) (projFin 1) 9 := toUnT (ExprOKB_snd a)
theorem ExprOKT_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) :
    BinT a b (.pair a b) (fun d => boxFin (.slot (d + 1)) (.slot (d + 2)) d) 18 :=
  toBinT fun hr hA hB hf => ExprOKB_pair a b _ _ _ _ _ _ _ _ hr hA hB hf
theorem ExprOKT_inl {t u : Ty S} (a : Expr O Γ t) :
    UnT a (.inl a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 0) (.slot (d + 1)) d) 16 := toUnT (ExprOKB_inl a)
theorem ExprOKT_inr {t u : Ty S} (a : Expr O Γ u) :
    UnT a (.inr a : Expr O Γ (.sum t u)) (fun d => boxFin (.const 1) (.slot (d + 1)) d) 16 := toUnT (ExprOKB_inr a)
theorem ExprOKT_some {t : Ty S} (a : Expr O Γ t) :
    UnT a (.some a) (fun d => boxFin (.slot (d + 1)) (.const 0) d) 16 := toUnT (ExprOKB_some a)

theorem genT_var {t : Ty S} (v : Var Γ t) (hB : 6 ≤ B) :
    GT (fun offs dst _ => copyFin (varSlot offs v) dst) 6 1 (fun _ => 0) (.var v : Expr O Γ t) :=
  ⟨fun _ _ _ => rfl, fun _ => 6, fun _ => by simp only [Expr.cost]; omega,
   fun _ _ _ _ _ hr hb => .ofB (ExprOKB_var v _ _ _ _ hr hb)⟩
theorem genT_nil {t : Ty S} (hB11 : 11 ≤ B) :
    GT (fun _ dst _ => nilCode dst) 11 1 (fun _ => 0) (.nil : Expr O Γ (.list t)) :=
  ⟨fun _ _ _ => rfl, fun _ => 11, fun _ => by simp only [Expr.cost]; omega,
   fun _ _ _ _ _ hr hb => .ofB (nil_okB hr hb)⟩
theorem ExprOKT_len {t : Ty S} {o len} {l : Expr O Γ (.list t)} {offs dst room time} (hroom : 1 ≤ room)
    (hl : EOKT o len l offs dst room time) (hp : BA (o + len) (lenTail dst)) :
    EOKT o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) := .ofB (len_okB hroom hl.toB hp)
theorem ExprOKT_take {t : Ty S} {o lenN lenL} {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    {offs dst room tn tl} (hroom : 2 ≤ room) (hn : EOKT o lenN n offs dst room tn)
    (hl : EOKT (o + lenN) lenL l offs (dst + 1) (room - 1) tl) (hp : BA (o + lenN + lenL) (takeTail dst)) :
    EOKT o (lenN + lenL + 19) (.take n l) offs dst room (fun ρ => tn ρ + tl ρ + 19) :=
  .ofB (take_okB hroom hn.toB hl.toB hp)
theorem ExprOKT_cons {t : Ty S} {o lx ll} {x : Expr O Γ t} {l : Expr O Γ (.list t)} {offs dst room tx tl}
    (hroom : 3 ≤ room) (hx : EOKT o lx x offs (dst + 1) (room - 1) tx)
    (hl : EOKT (o + lx) ll l offs (dst + 2) (room - 2) tl) (hp : BA (o + lx + ll) (consTail dst)) :
    EOKT o (lx + ll + 28) (.cons x l) offs dst room (fun ρ => tx ρ + tl ρ + 28) :=
  .ofB (cons_okB hroom hx.toB hl.toB hp)
theorem ExprOKT_appendL {t : Ty S} {o lenA lenB K} {a b : Expr O Γ (.list t)} {offs dst room tA tB}
    (hroom : 3 ≤ room) (hA : EOKT o lenA a offs (dst + 1) (room - 1) tA)
    (hB : EOKT (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BA (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    EOKT o (lenA + lenB + 37) (.appendL K a b) offs dst room (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  .ofB (appendL_okB hroom hA.toB hB.toB hp)
theorem ExprOKT_tconst {t : Ty S} {o la} {a : Expr O Γ t} {offs dst room ta} (hroom : 2 ≤ room)
    (ha : EOKT o la a offs (dst + 1) (room - 1) ta) (hp : BA (o + la) (tconstTail dst)) :
    EOKT o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) := .ofB (tconst_okB hroom ha.toB hp)
theorem ExprOKT_tget {t : Ty S} {o lm li} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {offs dst room tm ti}
    (hroom : 3 ≤ room) (hm : EOKT o lm m offs (dst + 1) (room - 1) tm)
    (hi : EOKT (o + lm) li i offs (dst + 2) (room - 2) ti) (hp : BA (o + lm + li) (tgetTail w dst (o + lm + li))) :
    EOKT o (lm + li + 26) (.tget m i) offs dst room (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  .ofB (tget_okB hroom hm.toB hi.toB hp)
theorem ExprOKT_tset {t : Ty S} {o lm li la} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat}
    {a : Expr O Γ t} {offs dst room tm ti ta} (hroom : 4 ≤ room)
    (hm : EOKT o lm m offs (dst + 1) (room - 1) tm) (hi : EOKT (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : EOKT (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BA (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    EOKT o (lm + li + la + 52) (.tset m i a) offs dst room (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  .ofB (tset_okB hroom hm.toB hi.toB ha.toB hp)

end Builders
end Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
