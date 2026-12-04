/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Lists  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListAppend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Tables  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `Scalar`, `Lists`, `ListAppend`, and `Tables` (`ScalarListsTables`)

Untrusted, strictly additive sidecar proving `ExprTouched`, `ExprOKT`, `GenTouched`, and `GenOKT`
for the core AST expression templates:
* `Loop` (`loopFn_touchedBelow`, `loop_blockExitsTouched`);
* `Scalar` (`var`, `unit`, `bool`, `nat`, `none`, `add`, `sub`, `lt`, `eqN`, `and`, `mulK`,
  `divK`, `modK`, `not`, `fst`, `snd`, `pair`, `inl`, `inr`, `some`);
* `Lists` (`nil`, `len`, `take`, `cons`);
* `ListAppend` (`appendLTail_blockExitsTouched`, `appendL`);
* `Tables` (`tconst`, `tgetTail_blockExitsTouched`, `tget`, `tsetTail_blockExitsTouched`, `tset`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr exprFitsW
  triePathBelow cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  repr_keep)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (RegOp unFin binFin Src boxFin projFin
  copyFin constFin addOp subOp mulKOp divKOp modKOp ltOp eqOp notOp andOp varSlot varSlot_repr
  pre_fits ExprOK_var ExprOK_unit ExprOK_bool ExprOK_nat ExprOK_none ExprOK_add ExprOK_sub
  ExprOK_lt ExprOK_eqN ExprOK_and ExprOK_mulK ExprOK_divK ExprOK_modK ExprOK_not ExprOK_fst
  ExprOK_snd ExprOK_pair ExprOK_inl ExprOK_inr ExprOK_some)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopFn loop_det)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (nilCode lenTail takeTail consTail
  takeTail_length consTail_length nil_ok len_ok take_ok cons_ok)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appSetup appBody appFin
  appendLTail appendLTail_length AppInv app_step AppPre appG appendLTail_spec appendL_ok)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tconstTail_length tconst_ok
  tgetSetup tgetBody tgetFin tgetTail tgetTail_length TgetInv tget_step TgetPre tgetG
  tgetTail_spec tget_ok tsetSetup tsetBody tsetFin tsetTail tsetTail_length TsetInv tset_step
  TsetPre tsetG tsetTail_spec tset_ok bit_le old_node trie_stable new_init)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen codeUn codeBin codeTern blockAt_cast
  bits_pos gen_leaf gen_un gen_bin gen_tset gen_len gen_take)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll isSimpleAll_append
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow BlockTouched BlockExitsTouched
  blockExitsTouched_of_det simple_blockExitsTouched blockExitsTouched_seq_of_left
  framePre_slot_lt_hp framePre_win_lt_hp repr_prod_bounds repr_list_bounds ExprTouched ExprOKT
  GenTouched GenOKT genTouched_leaf genTouched_un genTouched_un_simple genTouched_bin)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives (copyFin_isSimpleAll
  constFin_isSimpleAll projFin_isSimpleAll boxFin_isSimpleAll copyFin_instrsTouchedBelow
  constFin_instrsTouchedBelow projFin_instrsTouchedBelow srcTouchedOk boxFin_instrsTouchedBelow
  unFin_instrsTouchedBelow binFin_instrsTouchedBelow)

/-! ## 1. Counted straight-line loop helper (`Templates.Loop`) -/

section LoopHelpers

variable {r : Nat}

/-- Pure `TouchedBelow` induction along `Templates.Loop.loopFn`. -/
theorem loopFn_touchedBelow (o e : Nat) (B : List (RAMInstr r)) (Inv : Nat → RAMData r → Prop)
    (ceil : Nat)
    (hstep : ∀ k (c : RAMCfg r), Inv (k + 1) c.data →
      Inv k (execs B c).data ∧ InstrsTouchedBelow ceil B c) :
    ∀ (k : Nat) (c : RAMCfg r), Inv k c.data → TouchedBelow ceil c (loopFn o e B k c)
  | 0, c, _ => TouchedBelow.goto_self ceil c e
  | k + 1, c, hI => by
    simp only [loopFn]
    obtain ⟨hI', hT⟩ := hstep k (goto c (o + 1)) (by simpa using hI)
    exact (TouchedBelow.goto_left.1 (execs_touchedBelow hT)).trans
      (TouchedBelow.goto_left.1
        (loopFn_touchedBelow o e B Inv ceil hstep k _ (by simpa using hI')))

/-- `BlockExitsTouched` counterpart of `Templates.Loop.loop_det`. -/
theorem loop_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o : Nat} (rD rZ : Fin r) (B : List (RAMInstr r)) (Kmax : Nat)
    (K : RAMCfg r → Nat) (Pre : RAMCfg r → Prop) (I : RAMCfg r → Nat → RAMData r → Prop)
    (ceil : RAMCfg r → Nat)
    (hp : BlockAt p o (loopCode rD rZ o B))
    (hK : ∀ c, Pre c → K c ≤ Kmax)
    (hent : ∀ c, Pre c → I c (K c) c.data)
    (hcnt : ∀ c k d, I c k d → d.regs rD = k ∧ d.regs rZ = 0)
    (hstep : ∀ c₀ k c, I c₀ (k + 1) c.data → SafeAll w B c ∧ I c₀ k (execs B c).data)
    (htch : ∀ c₀ k c, Pre c₀ → I c₀ (k + 1) c.data → InstrsTouchedBelow (ceil c₀) B c) :
    BlockExitsTouched (spec := spec) w M p o (B.length + 2) Pre ceil :=
  blockExitsTouched_of_det (loop_det rD rZ B Kmax K Pre I hp hK hent hcnt hstep)
    fun c₀ _ hc₀ => loopFn_touchedBelow o (o + B.length + 2) B (I c₀) (ceil c₀)
      (fun k c hI => ⟨(hstep c₀ k c hI).2, htch c₀ k c hc₀ hI⟩) (K c₀) c₀ (hent c₀ hc₀)

end LoopHelpers

/-! ## 2. Generic `GenTouched` / `GenOKT` helpers -/

section GenericGen

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}

/-- `GenTouched` for a simple straight-line binary `codeBin ga gb la lb fin` generator. -/
theorem genTouched_bin_simple {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb : Gen} {la lb ra rb rfin : Nat} {Xa Xb Xfin : Env Γ → Nat}
    (fin : Slots → Nat → List (RAMInstr numRegs)) (k : Nat) (tk : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b)
    (hrfin : 3 ≤ rfin)
    (hlen : ∀ offs dst, (fin offs dst).length = k)
    (hsimp : ∀ offs dst, isSimpleAll (fin offs dst) = true)
    (hcost : ∀ ρ, B * a.cost + B * b.cost + tk ρ ≤ B * e.cost + Xfin ρ)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (htch : ∀ offs dst room (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs), rfin ≤ room →
      FramePre w enc ρ offs hb dst room (tk ρ) c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 2))) →
      InstrsTouchedBelow (c.data.regs regHp + tk ρ) (fin offs dst) c) :
    GenTouched w M enc B (codeBin ga gb la lb (fun offs dst _ => fin offs dst)) (la + lb + k)
      (max rfin (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ + Xfin ρ) e :=
  genTouched_bin e a b (fun offs dst _ => fin offs dst) k tk hA hB hrfin hcost hfits
    fun _ offs dst room _ hrf hblk ρ hb _ _ _ _ =>
      hlen offs dst ▸ simple_blockExitsTouched (fin offs dst) hblk (hsimp offs dst)
        (fun c _ hc => htch offs dst room ρ hb c hrf hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

theorem genT_leaf {t : Ty S} (e : Expr O Γ t) (fin : Slots → Nat → List (RAMInstr numRegs))
    (k tk : Nat) (hk : tk ≤ B * e.cost) (hlen : ∀ offs dst, (fin offs dst).length = k)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o, 1 ≤ room → BlockAt p o (fin offs dst) →
      ExprOKT w M enc p o k e offs dst room (fun _ => tk)) :
    GenOKT w M enc B (fun offs dst _ => fin offs dst) k 1 (fun _ => 0) e :=
  ⟨fun _ _ _ => hlen _ _, fun _ => tk, fun _ => hk, hok⟩

theorem genT_un {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) {ga : Gen} {la ra : Nat}
    {Xa : Env Γ → Nat} (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k tk : Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : B * a.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA, 2 ≤ room →
      ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      ExprOKT w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk)) :
    GenOKT w M enc B (codeUn ga la fin) (la + k) (max 2 (ra + 1)) Xa e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeUn, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeUn] at hblk
  have h1 := hblk.left
  have h2 := blockAt_cast (o + la) hblk.right (by rw [hlA])
  exact hok p offs dst room o tA (by omega) (okA p offs (dst + 1) (room - 1) o (by omega) h1) h2

theorem genT_bin {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k tk : Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : B * a.cost + B * b.cost + tk ≤ B * e.cost)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA tB, 3 ≤ room →
      ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ExprOKT w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk)) :
    GenOKT w M enc B (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2)))
      (fun ρ => Xa ρ + Xb ρ) e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeBin, hlA, hlB, hlen]; try omega,
    fun ρ => tA ρ + tB ρ + tk,
    fun ρ => by have := hbA ρ; have := hbB ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeBin] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + la) hblk.left.right (by rw [hlA])
  have h3 := blockAt_cast (o + la + lb) hblk.right
    (by simp only [List.length_append, hlA, hlB]; omega)
  exact hok p offs dst room o tA tB (by omega)
    (okA p offs (dst + 1) (room - 1) o (by omega) h1)
    (okB p offs (dst + 2) (room - 2) (o + la) (by omega) h2) h3

end GenericGen

/-! ## 3. `Scalar` templates (`var`, constants, arithmetic, projections, boxes) -/

section ScalarTemplates

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem varSlot_lt_hp {t : Ty S} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {c : RAMCfg numRegs} (h : FramePre w enc ρ offs hb dst room head c) (v : Var Γ t) :
    c.data.regs regFp + varSlot offs v < c.data.regs regHp :=
  framePre_slot_lt_hp h (varSlot_repr ρ v offs h.1).1

theorem ExprTouched_var {t : Ty S} (v : Var Γ t) (offs : Slots) (dst room o : Nat)
    (hroom : 1 ≤ room) (hfin : BlockAt p o (copyFin (varSlot offs v) dst)) :
    ExprTouched w M enc p o 6 (Expr.var v : Expr O Γ t) offs dst room (fun _ => 6) :=
  ExprTouched.leaf_simple (Expr.var v) offs dst room o 6 (copyFin (varSlot offs v) dst) hfin
    (copyFin_isSimpleAll _ _) fun _ _ c hP _ =>
      copyFin_instrsTouchedBelow (varSlot offs v) dst
        (by have := varSlot_lt_hp hP v; omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_var {t : Ty S} (v : Var Γ t) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (copyFin (varSlot offs v) dst)) :
    ExprOKT w M enc p o 6 (Expr.var v : Expr O Γ t) offs dst room (fun _ => 6) :=
  ⟨ExprOK_var v offs dst room o hroom hfin, ExprTouched_var v offs dst room o hroom hfin⟩

theorem ExprTouched_unit (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprTouched w M enc p o 4 (Expr.unit : Expr O Γ .unit) offs dst room (fun _ => 4) :=
  ExprTouched.leaf_simple Expr.unit offs dst room o 4 (constFin 0 dst) hfin
    (constFin_isSimpleAll _ _) fun _ _ c hP _ =>
      constFin_instrsTouchedBelow _ dst (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_unit (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprOKT w M enc p o 4 (Expr.unit : Expr O Γ .unit) offs dst room (fun _ => 4) :=
  ⟨ExprOK_unit offs dst room o hroom hfin, ExprTouched_unit offs dst room o hroom hfin⟩

theorem ExprTouched_bool (b : Bool) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin (if b then 1 else 0) dst)) :
    ExprTouched w M enc p o 4 (Expr.bool b : Expr O Γ .bool) offs dst room (fun _ => 4) :=
  ExprTouched.leaf_simple (Expr.bool b) offs dst room o 4 _ hfin
    (constFin_isSimpleAll _ _) fun _ _ c hP _ =>
      constFin_instrsTouchedBelow _ dst (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_bool (b : Bool) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin (if b then 1 else 0) dst)) :
    ExprOKT w M enc p o 4 (Expr.bool b : Expr O Γ .bool) offs dst room (fun _ => 4) :=
  ⟨ExprOK_bool b offs dst room o hroom hfin, ExprTouched_bool b offs dst room o hroom hfin⟩

theorem ExprTouched_nat (n : Nat) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin n dst)) :
    ExprTouched w M enc p o 4 (Expr.nat n : Expr O Γ .nat) offs dst room (fun _ => 4) :=
  ExprTouched.leaf_simple (Expr.nat n) offs dst room o 4 (constFin n dst) hfin
    (constFin_isSimpleAll _ _) fun _ _ c hP _ =>
      constFin_instrsTouchedBelow _ dst (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_nat (n : Nat) (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin n dst)) :
    ExprOKT w M enc p o 4 (Expr.nat n : Expr O Γ .nat) offs dst room (fun _ => 4) :=
  ⟨ExprOK_nat n offs dst room o hroom hfin, ExprTouched_nat n offs dst room o hroom hfin⟩

theorem ExprTouched_none {t : Ty S} (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprTouched w M enc p o 4 (Expr.none : Expr O Γ (.opt t)) offs dst room (fun _ => 4) :=
  ExprTouched.leaf_simple Expr.none offs dst room o 4 (constFin 0 dst) hfin
    (constFin_isSimpleAll _ _) fun _ _ c hP _ =>
      constFin_instrsTouchedBelow _ dst (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_none {t : Ty S} (offs : Slots) (dst room o : Nat) (hroom : 1 ≤ room)
    (hfin : BlockAt p o (constFin 0 dst)) :
    ExprOKT w M enc p o 4 (Expr.none : Expr O Γ (.opt t)) offs dst room (fun _ => 4) :=
  ⟨ExprOK_none offs dst room o hroom hfin, ExprTouched_none offs dst room o hroom hfin⟩

theorem unFin_isSimpleAll {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f)
    (dst : Nat) (hsimp : isSimpleAll op.ops = true) : isSimpleAll (unFin op dst) = true := by
  simp [unFin, hsimp, isSimpleAll_append]

theorem binFin_isSimpleAll {P : Nat → Nat → Prop} {f : Nat → Nat → Nat} (op : RegOp w P f)
    (dst : Nat) (hsimp : isSimpleAll op.ops = true) : isSimpleAll (binFin op dst) = true := by
  simp [binFin, hsimp, isSimpleAll_append]

private theorem ExprTouched_bin_op {t ta tb : Ty S} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb) (op : RegOp w P f) (offs : Slots)
    (dst room o la lb : Nat) (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hsimp : isSimpleAll op.ops = true)
    (htch : ∀ B' c', InstrsTouchedBelow B' op.ops c')
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin op dst)) :
    ExprTouched w M enc p o (la + lb + (binFin op dst).length) e offs dst room
      (fun ρ => tA ρ + tB ρ + (binFin op dst).length) :=
  ExprTouched.binary_simple e a b offs dst room o la lb tA tB (fun _ => (binFin op dst).length)
    (binFin op dst) hroom hA hTA hB hTB hfin (binFin_isSimpleAll op dst hsimp) hfits
    fun _ _ c hP _ _ _ => binFin_instrsTouchedBelow op dst (fun c' => htch _ c')
      (by have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
      (by have := framePre_win_lt_hp hP (j := 2) (by omega); omega)
      (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

private theorem ExprTouched_un_op {t ta : Ty S} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (e : Expr O Γ t) (a : Expr O Γ ta) (op : RegOp w P f) (offs : Slots)
    (dst room o la : Nat) (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hsimp : isSimpleAll op.ops = true)
    (htch : ∀ B' c', InstrsTouchedBelow B' op.ops c')
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin op dst)) :
    ExprTouched w M enc p o (la + (unFin op dst).length) e offs dst room
      (fun ρ => tA ρ + (unFin op dst).length) :=
  ExprTouched.unary_simple e a offs dst room o la tA (fun _ => (unFin op dst).length)
    (unFin op dst) hroom hA hTA hfin (unFin_isSimpleAll op dst hsimp) hfits
    fun _ _ c hP _ _ => unFin_instrsTouchedBelow op dst (fun c' => htch _ c')
      (by have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
      (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprTouched_add (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (addOp w) dst)) :
    ExprTouched w M enc p o (la + lb + 10) (Expr.add a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprTouched_bin_op (Expr.add a b) a b (addOp w) offs dst room o la lb tA tB hroom rfl
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => ⟨h.1, h.2.1⟩) hA hTA hB hTB hfin

theorem ExprOKT_add (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (addOp w) dst)) :
    ExprOKT w M enc p o (la + lb + 10) (Expr.add a b) offs dst room (fun ρ => tA ρ + tB ρ + 10) :=
  ⟨ExprOK_add a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_add a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_sub (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (subOp w) dst)) :
    ExprTouched w M enc p o (la + lb + 10) (Expr.sub a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprTouched_bin_op (Expr.sub a b) a b (subOp w) offs dst room o la lb tA tB hroom rfl
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => h) hA hTA hB hTB hfin

theorem ExprOKT_sub (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (subOp w) dst)) :
    ExprOKT w M enc p o (la + lb + 10) (Expr.sub a b) offs dst room (fun ρ => tA ρ + tB ρ + 10) :=
  ⟨ExprOK_sub a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_sub a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_lt (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (ltOp w) dst)) :
    ExprTouched w M enc p o (la + lb + 11) (Expr.lt a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 11) :=
  ExprTouched_bin_op (Expr.lt a b) a b (ltOp w) offs dst room o la lb tA tB hroom rfl
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ h => h) hA hTA hB hTB hfin

theorem ExprOKT_lt (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (ltOp w) dst)) :
    ExprOKT w M enc p o (la + lb + 11) (Expr.lt a b) offs dst room (fun ρ => tA ρ + tB ρ + 11) :=
  ⟨ExprOK_lt a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_lt a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_eqN (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (eqOp w) dst)) :
    ExprTouched w M enc p o (la + lb + 15) (Expr.eqN a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 15) :=
  ExprTouched_bin_op (Expr.eqN a b) a b (eqOp w) offs dst room o la lb tA tB hroom rfl
    (fun _ _ => by simp +decide [eqOp, InstrsTouchedBelow, InstrTouchedBelow])
    (fun _ h => h) hA hTA hB hTB hfin

theorem ExprOKT_eqN (a b : Expr O Γ .nat) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (eqOp w) dst)) :
    ExprOKT w M enc p o (la + lb + 15) (Expr.eqN a b) offs dst room (fun ρ => tA ρ + tB ρ + 15) :=
  ⟨ExprOK_eqN a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_eqN a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_and (a b : Expr O Γ .bool) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (andOp w) dst)) :
    ExprTouched w M enc p o (la + lb + 10) (Expr.and a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 10) :=
  ExprTouched_bin_op (Expr.and a b) a b (andOp w) offs dst room o la lb tA tB hroom rfl
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => h) hA hTA hB hTB hfin

theorem ExprOKT_and (a b : Expr O Γ .bool) (offs : Slots) (dst room o la lb : Nat)
    (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (binFin (andOp w) dst)) :
    ExprOKT w M enc p o (la + lb + 10) (Expr.and a b) offs dst room (fun ρ => tA ρ + tB ρ + 10) :=
  ⟨ExprOK_and a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_and a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_mulK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (mulKOp w k) dst)) :
    ExprTouched w M enc p o (la + 8) (Expr.mulK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprTouched_un_op (Expr.mulK k a) a (mulKOp w k) offs dst room o la tA hroom rfl
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ h => h.2.1) hA hTA hfin

theorem ExprOKT_mulK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (mulKOp w k) dst)) :
    ExprOKT w M enc p o (la + 8) (Expr.mulK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ⟨ExprOK_mulK k a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_mulK k a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_divK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (divKOp w k) dst)) :
    ExprTouched w M enc p o (la + 8) (Expr.divK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprTouched_un_op (Expr.divK k a) a (divKOp w k) offs dst room o la tA hroom rfl
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ h => h.2) hA hTA hfin

theorem ExprOKT_divK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (divKOp w k) dst)) :
    ExprOKT w M enc p o (la + 8) (Expr.divK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ⟨ExprOK_divK k a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_divK k a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_modK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (modKOp w k) dst)) :
    ExprTouched w M enc p o (la + 8) (Expr.modK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprTouched_un_op (Expr.modK k a) a (modKOp w k) offs dst room o la tA hroom rfl
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ h => h.2) hA hTA hfin

theorem ExprOKT_modK (k : Nat) (a : Expr O Γ .nat) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (modKOp w k) dst)) :
    ExprOKT w M enc p o (la + 8) (Expr.modK k a) offs dst room (fun ρ => tA ρ + 8) :=
  ⟨ExprOK_modK k a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_modK k a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_not (a : Expr O Γ .bool) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (notOp w) dst)) :
    ExprTouched w M enc p o (la + 8) (Expr.not a) offs dst room (fun ρ => tA ρ + 8) :=
  ExprTouched_un_op (Expr.not a) a (notOp w) offs dst room o la tA hroom rfl
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ h => h) hA hTA hfin

theorem ExprOKT_not (a : Expr O Γ .bool) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (unFin (notOp w) dst)) :
    ExprOKT w M enc p o (la + 8) (Expr.not a) offs dst room (fun ρ => tA ρ + 8) :=
  ⟨ExprOK_not a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_not a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 0 dst)) :
    ExprTouched w M enc p o (la + 9) (Expr.fst a) offs dst room (fun ρ => tA ρ + 9) :=
  ExprTouched.unary_simple (Expr.fst a) a offs dst room o la tA (fun _ => 9) (projFin 0 dst)
    hroom hA hTA hfin (projFin_isSimpleAll 0 dst) (fun _ h => h)
    fun _ _ c hP _ ha => by
      have hx := (repr_prod_bounds ha).2.2.1
      exact projFin_instrsTouchedBelow 0 dst
        (by have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 0 dst)) :
    ExprOKT w M enc p o (la + 9) (Expr.fst a) offs dst room (fun ρ => tA ρ + 9) :=
  ⟨ExprOK_fst a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_fst a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 1 dst)) :
    ExprTouched w M enc p o (la + 9) (Expr.snd a) offs dst room (fun ρ => tA ρ + 9) :=
  ExprTouched.unary_simple (Expr.snd a) a offs dst room o la tA (fun _ => 9) (projFin 1 dst)
    hroom hA hTA hfin (projFin_isSimpleAll 1 dst) (fun _ h => h)
    fun _ _ c hP _ ha => by
      have hx := (repr_prod_bounds ha).2.2.1
      exact projFin_instrsTouchedBelow 1 dst
        (by have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (projFin 1 dst)) :
    ExprOKT w M enc p o (la + 9) (Expr.snd a) offs dst room (fun ρ => tA ρ + 9) :=
  ⟨ExprOK_snd a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_snd a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) (offs : Slots)
    (dst room o la lb : Nat) (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)) :
    ExprTouched w M enc p o (la + lb + 18) (Expr.pair a b) offs dst room
      (fun ρ => tA ρ + tB ρ + 18) :=
  ExprTouched.binary_simple (Expr.pair a b) a b offs dst room o la lb tA tB (fun _ => 18)
    (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) hroom hA hTA hB hTB hfin
    (boxFin_isSimpleAll _ _ _) (fun _ h => h) fun _ _ c hP _ _ _ =>
      boxFin_instrsTouchedBelow (.slot (dst + 1)) (.slot (dst + 2)) dst
        (by dsimp [srcTouchedOk]; have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        (by dsimp [srcTouchedOk]; have := framePre_win_lt_hp hP (j := 2) (by omega); omega)
        (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) (offs : Slots)
    (dst room o la lb : Nat) (tA tB : Env Γ → Nat) (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)) :
    ExprOKT w M enc p o (la + lb + 18) (Expr.pair a b) offs dst room (fun ρ => tA ρ + tB ρ + 18) :=
  ⟨ExprOK_pair a b offs dst room o la lb tA tB hroom hA.1 hB.1 hfin,
    ExprTouched_pair a b offs dst room o la lb tA tB hroom hA.1 hA.2 hB.1 hB.2 hfin⟩

theorem ExprTouched_inl {t u : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 0) (.slot (dst + 1)) dst)) :
    ExprTouched w M enc p o (la + 16) (Expr.inl a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) :=
  ExprTouched.unary_simple (Expr.inl a : Expr O Γ (.sum t u)) a offs dst room o la tA (fun _ => 16)
    (boxFin (.const 0) (.slot (dst + 1)) dst) hroom hA hTA hfin (boxFin_isSimpleAll _ _ _)
    (fun _ h => h) fun _ _ c hP _ _ =>
      boxFin_instrsTouchedBelow (.const 0) (.slot (dst + 1)) dst trivial
        (by dsimp [srcTouchedOk]; have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_inl {t u : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 0) (.slot (dst + 1)) dst)) :
    ExprOKT w M enc p o (la + 16) (Expr.inl a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) :=
  ⟨ExprOK_inl a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_inl a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_inr {t u : Ty S} (a : Expr O Γ u) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 1) (.slot (dst + 1)) dst)) :
    ExprTouched w M enc p o (la + 16) (Expr.inr a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) :=
  ExprTouched.unary_simple (Expr.inr a : Expr O Γ (.sum t u)) a offs dst room o la tA (fun _ => 16)
    (boxFin (.const 1) (.slot (dst + 1)) dst) hroom hA hTA hfin (boxFin_isSimpleAll _ _ _)
    (fun _ h => h) fun _ _ c hP _ _ =>
      boxFin_instrsTouchedBelow (.const 1) (.slot (dst + 1)) dst trivial
        (by dsimp [srcTouchedOk]; have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_inr {t u : Ty S} (a : Expr O Γ u) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.const 1) (.slot (dst + 1)) dst)) :
    ExprOKT w M enc p o (la + 16) (Expr.inr a : Expr O Γ (.sum t u)) offs dst room
      (fun ρ => tA ρ + 16) :=
  ⟨ExprOK_inr a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_inr a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

theorem ExprTouched_some {t : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.slot (dst + 1)) (.const 0) dst)) :
    ExprTouched w M enc p o (la + 16) (Expr.some a) offs dst room (fun ρ => tA ρ + 16) :=
  ExprTouched.unary_simple (Expr.some a) a offs dst room o la tA (fun _ => 16)
    (boxFin (.slot (dst + 1)) (.const 0) dst) hroom hA hTA hfin (boxFin_isSimpleAll _ _ _)
    (fun _ h => h) fun _ _ c hP _ _ =>
      boxFin_instrsTouchedBelow (.slot (dst + 1)) (.const 0) dst
        (by dsimp [srcTouchedOk]; have := framePre_win_lt_hp hP (j := 1) (by omega); omega)
        trivial (by omega)
        (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_some {t : Ty S} (a : Expr O Γ t) (offs : Slots) (dst room o la : Nat)
    (tA : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) (boxFin (.slot (dst + 1)) (.const 0) dst)) :
    ExprOKT w M enc p o (la + 16) (Expr.some a) offs dst room (fun ρ => tA ρ + 16) :=
  ⟨ExprOK_some a offs dst room o la tA hroom hA.1 hfin,
    ExprTouched_some a offs dst room o la tA hroom hA.1 hA.2 hfin⟩

/-! ### `GenOKT` lemmas for `Scalar` -/

theorem genT_var {t : Ty S} (v : Var Γ t) (hB : 6 ≤ B) :
    GenOKT w M enc B (fun offs dst _ => copyFin (varSlot offs v) dst) 6 1 (fun _ => 0)
      (Expr.var v : Expr O Γ t) :=
  genT_leaf _ (fun offs dst => copyFin (varSlot offs v) dst) 6 6
    (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
    fun _ offs dst room o hr hb => ExprOKT_var v offs dst room o hr hb

theorem genT_unit (hB : 4 ≤ B) :
    GenOKT w M enc B (fun _ dst _ => constFin 0 dst) 4 1 (fun _ => 0)
      (Expr.unit : Expr O Γ .unit) :=
  genT_leaf _ (fun _ dst => constFin 0 dst) 4 4
    (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
    fun _ offs dst room o hr hb => ExprOKT_unit offs dst room o hr hb

theorem genT_bool (b : Bool) (hB : 4 ≤ B) :
    GenOKT w M enc B (fun _ dst _ => constFin (if b then 1 else 0) dst) 4 1 (fun _ => 0)
      (Expr.bool b : Expr O Γ .bool) :=
  genT_leaf _ (fun _ dst => constFin (if b then 1 else 0) dst) 4 4
    (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
    fun _ offs dst room o hr hb => ExprOKT_bool b offs dst room o hr hb

theorem genT_nat (n : Nat) (hB : 4 ≤ B) :
    GenOKT w M enc B (fun _ dst _ => constFin n dst) 4 1 (fun _ => 0)
      (Expr.nat n : Expr O Γ .nat) :=
  genT_leaf _ (fun _ dst => constFin n dst) 4 4
    (by have := Nat.mul_le_mul_left B (bits_pos n); simp only [Expr.cost]; omega)
    (fun _ _ => rfl)
    fun _ offs dst room o hr hb => ExprOKT_nat n offs dst room o hr hb

theorem genT_none {t : Ty S} (hB : 4 ≤ B) :
    GenOKT w M enc B (fun _ dst _ => constFin 0 dst) 4 1 (fun _ => 0)
      (Expr.none : Expr O Γ (.opt t)) :=
  genT_leaf _ (fun _ dst => constFin 0 dst) 4 4
    (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
    fun _ offs dst room o hr hb => ExprOKT_none offs dst room o hr hb

theorem genT_add (a b : Expr O Γ .nat) {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB10 : 10 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst _ => binFin (addOp w) dst)) (la + lb + 10)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.add a b) :=
  genT_bin _ a b (fun _ dst _ => binFin (addOp w) dst) 10 10 hA hB (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf => ExprOKT_add a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_sub (a b : Expr O Γ .nat) {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB10 : 10 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst _ => binFin (subOp w) dst)) (la + lb + 10)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.sub a b) :=
  genT_bin _ a b (fun _ dst _ => binFin (subOp w) dst) 10 10 hA hB (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf => ExprOKT_sub a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_lt (a b : Expr O Γ .nat) {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB11 : 11 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst _ => binFin (ltOp w) dst)) (la + lb + 11)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.lt a b) :=
  genT_bin _ a b (fun _ dst _ => binFin (ltOp w) dst) 11 11 hA hB (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf => ExprOKT_lt a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_eqN (a b : Expr O Γ .nat) {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB15 : 15 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst _ => binFin (eqOp w) dst)) (la + lb + 15)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.eqN a b) :=
  genT_bin _ a b (fun _ dst _ => binFin (eqOp w) dst) 15 15 hA hB (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf => ExprOKT_eqN a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_and (a b : Expr O Γ .bool) {ga gb : Gen} {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB10 : 10 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst _ => binFin (andOp w) dst)) (la + lb + 10)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.and a b) :=
  genT_bin _ a b (fun _ dst _ => binFin (andOp w) dst) 10 10 hA hB (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf => ExprOKT_and a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_pair {t u : Ty S} (a : Expr O Γ t) (b : Expr O Γ u) {ga gb : Gen}
    {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB18 : 18 ≤ B) :
    GenOKT w M enc B
      (codeBin ga gb la lb (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst))
      (la + lb + 18) (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.pair a b) :=
  genT_bin _ a b (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) 18 18 hA hB
    (fun _ _ _ => rfl) (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA tB hr hA' hB' hf =>
      ExprOKT_pair a b offs dst room o _ _ tA tB hr hA' hB' hf

theorem genT_mulK (k : Nat) (a : Expr O Γ .nat) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB8 : 8 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => unFin (mulKOp w k) dst)) (la + 8)
      (max 2 (ra + 1)) Xa (Expr.mulK k a) :=
  genT_un _ a (fun _ dst _ => unFin (mulKOp w k) dst) 8 8 hA (fun _ _ _ => rfl)
    (by have := Nat.mul_le_mul_left B (bits_pos k); simp only [Expr.cost, Nat.mul_add]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_mulK k a offs dst room o _ tA hr hA' hf

theorem genT_divK (k : Nat) (a : Expr O Γ .nat) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB8 : 8 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => unFin (divKOp w k) dst)) (la + 8)
      (max 2 (ra + 1)) Xa (Expr.divK k a) :=
  genT_un _ a (fun _ dst _ => unFin (divKOp w k) dst) 8 8 hA (fun _ _ _ => rfl)
    (by have := Nat.mul_le_mul_left B (bits_pos k); simp only [Expr.cost, Nat.mul_add]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_divK k a offs dst room o _ tA hr hA' hf

theorem genT_modK (k : Nat) (a : Expr O Γ .nat) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB8 : 8 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => unFin (modKOp w k) dst)) (la + 8)
      (max 2 (ra + 1)) Xa (Expr.modK k a) :=
  genT_un _ a (fun _ dst _ => unFin (modKOp w k) dst) 8 8 hA (fun _ _ _ => rfl)
    (by have := Nat.mul_le_mul_left B (bits_pos k); simp only [Expr.cost, Nat.mul_add]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_modK k a offs dst room o _ tA hr hA' hf

theorem genT_not (a : Expr O Γ .bool) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB8 : 8 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => unFin (notOp w) dst)) (la + 8)
      (max 2 (ra + 1)) Xa (Expr.not a) :=
  genT_un _ a (fun _ dst _ => unFin (notOp w) dst) 8 8 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_not a offs dst room o _ tA hr hA' hf

theorem genT_fst {t u : Ty S} (a : Expr O Γ (.prod t u)) {ga : Gen} {la ra : Nat}
    {Xa : Env Γ → Nat} (hA : GenOKT w M enc B ga la ra Xa a) (hB9 : 9 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => projFin 0 dst)) (la + 9)
      (max 2 (ra + 1)) Xa (Expr.fst a) :=
  genT_un _ a (fun _ dst _ => projFin 0 dst) 9 9 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_fst a offs dst room o _ tA hr hA' hf

theorem genT_snd {t u : Ty S} (a : Expr O Γ (.prod t u)) {ga : Gen} {la ra : Nat}
    {Xa : Env Γ → Nat} (hA : GenOKT w M enc B ga la ra Xa a) (hB9 : 9 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => projFin 1 dst)) (la + 9)
      (max 2 (ra + 1)) Xa (Expr.snd a) :=
  genT_un _ a (fun _ dst _ => projFin 1 dst) 9 9 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_snd a offs dst room o _ tA hr hA' hf

theorem genT_inl {t u : Ty S} (a : Expr O Γ t) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB16 : 16 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => boxFin (.const 0) (.slot (dst + 1)) dst))
      (la + 16) (max 2 (ra + 1)) Xa (Expr.inl a : Expr O Γ (.sum t u)) :=
  genT_un _ a (fun _ dst _ => boxFin (.const 0) (.slot (dst + 1)) dst) 16 16 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_inl a offs dst room o _ tA hr hA' hf

theorem genT_inr {t u : Ty S} (a : Expr O Γ u) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB16 : 16 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => boxFin (.const 1) (.slot (dst + 1)) dst))
      (la + 16) (max 2 (ra + 1)) Xa (Expr.inr a : Expr O Γ (.sum t u)) :=
  genT_un _ a (fun _ dst _ => boxFin (.const 1) (.slot (dst + 1)) dst) 16 16 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_inr a offs dst room o _ tA hr hA' hf

theorem genT_some {t : Ty S} (a : Expr O Γ t) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB16 : 16 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst))
      (la + 16) (max 2 (ra + 1)) Xa (Expr.some a) :=
  genT_un _ a (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst) 16 16 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ offs dst room o tA hr hA' hf => ExprOKT_some a offs dst room o _ tA hr hA' hf

end ScalarTemplates

/-! ## 4. `Lists` templates (`nil`, `len`, `take`, `cons`) -/

@[simp] theorem nilCode_isSimpleAll (dst : Nat) : isSimpleAll (nilCode dst) = true := rfl
@[simp] theorem lenTail_isSimpleAll (dst : Nat) : isSimpleAll (lenTail dst) = true := rfl
@[simp] theorem takeTail_isSimpleAll (dst : Nat) : isSimpleAll (takeTail dst) = true := rfl
@[simp] theorem consTail_isSimpleAll (dst : Nat) : isSimpleAll (consTail dst) = true := rfl

theorem nilCode_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hhp : c.data.regs regHp + 1 < B) (hdst : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (nilCode dst) c := by
  simp +decide only [nilCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true]
  exact ⟨by omega, hhp, hdst⟩

theorem lenTail_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hdst : c.data.regs regFp + dst < B)
    (hhdr : c.data.mem (c.data.regs regFp + dst) < B) :
    InstrsTouchedBelow B (lenTail dst) c := by
  simp +decide only [lenTail, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true]
  exact ⟨hdst, hhdr, hdst⟩

theorem takeTail_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hy : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (takeTail dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  simp +decide only [takeTail, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, true_and, and_true]
  exact ⟨by omega, hd1, by omega, hy, by omega, hhp, by omega⟩

theorem consTail_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd2 : c.data.regs regFp + (dst + 2) < B)
    (hy : c.data.mem (c.data.regs regFp + (dst + 2)) + 1 < B)
    (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (consTail dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  have hfd2 : c.data.regs regFp + dst + 2 = c.data.regs regFp + (dst + 2) := by omega
  simp +decide only [consTail, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, hfd2, true_and, and_true]
  exact ⟨hd2, hy, by omega, by omega, by omega, by omega, by omega, hhp, by omega⟩

section ListTemplates

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem ExprTouched_nil {t : Ty S} {o : Nat} {offs : Slots} {dst room : Nat} (hroom : 1 ≤ room)
    (hp : BlockAt p o (nilCode dst)) :
    ExprTouched w M enc p o 11 (.nil (t := t) (Γ := Γ) (O := O)) offs dst room (fun _ => 11) :=
  ExprTouched.leaf_simple Expr.nil offs dst room o 11 (nilCode dst) hp (nilCode_isSimpleAll dst)
    fun _ _ c hP _ => nilCode_instrsTouchedBelow dst _ (by omega)
      (by have := framePre_win_lt_hp hP (j := 0) (by omega); omega)

theorem ExprOKT_nil {t : Ty S} {o : Nat} {offs : Slots} {dst room : Nat} (hroom : 1 ≤ room)
    (hp : BlockAt p o (nilCode dst)) :
    ExprOKT w M enc p o 11 (.nil (t := t) (Γ := Γ) (O := O)) offs dst room (fun _ => 11) :=
  ⟨nil_ok hroom hp, ExprTouched_nil hroom hp⟩

theorem ExprTouched_len {t : Ty S} {o len : Nat} {l : Expr O Γ (.list t)} {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (hroom : 1 ≤ room)
    (hl : ExprOK w M enc p o len l offs dst room time)
    (hTl : ExprTouched w M enc p o len l offs dst room time)
    (hp : BlockAt p (o + len) (lenTail dst)) :
    ExprTouched w M enc p o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) := by
  intro ρ hb ι spec _ _
  obtain ⟨g, hg⟩ := hl ρ hb (spec := spec)
  have hPre : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (time ρ + 5) c ∧ exprFitsW w enc (.len l) ρ →
      FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc l ρ :=
    fun c h => ⟨FramePre.mono_head h.1 (by omega), h.2⟩
  have hg' := hg.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room (time ρ + 5) c ∧ exprFitsW w enc (.len l) ρ))
    (fun c h => ⟨h.1, hPre c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTl' := (hTl ρ hb (spec := spec)).mono (fun c _ h => hPre c h) (fun _ _ _ => le_rfl)
  have hFin : BlockExitsTouched (spec := spec) w M p (o + len) 5
      (fun c₁ => FramePre w enc ρ offs hb dst room 5 c₁ ∧
        Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) (l.eval ρ)
          (c₁.data.mem (c₁.data.regs regFp + dst)))
      (fun c₁ => c₁.data.regs regHp + 5) :=
    simple_blockExitsTouched (lenTail dst) hp (lenTail_isSimpleAll dst) fun c₁ _ ⟨hP₁, hR₁⟩ => by
      have hxp := (repr_list_bounds hR₁).2.2.1
      exact lenTail_instrsTouchedBelow dst _
        (by have := framePre_win_lt_hp hP₁ (j := 0) (by omega); omega)
        (by omega)
  refine (blockExitsTouched_seq_of_left hg' hTl' hFin
    (fun _ _ _ => by dsimp only; omega) ?_).toBlockTouched
  rintro c c₁ _ ⟨hP, _⟩ _ ⟨rfl, -, hd⟩
  have hm := Mid.ofDisc hd
  have hP₁ : FramePre w enc ρ offs hb dst room 5 (g c) :=
    FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega)
  have hhp : (g c).data.regs regHp ≤ c.data.regs regHp + time ρ := hd.2.2.1
  exact ⟨⟨hP₁, disc_repr hd⟩, by dsimp only; omega⟩

theorem ExprOKT_len {t : Ty S} {o len : Nat} {l : Expr O Γ (.list t)} {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (hroom : 1 ≤ room)
    (hl : ExprOKT w M enc p o len l offs dst room time)
    (hp : BlockAt p (o + len) (lenTail dst)) :
    ExprOKT w M enc p o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) :=
  ⟨len_ok hroom hl.1 hp, ExprTouched_len hroom hl.1 hl.2 hp⟩

theorem ExprTouched_take {t : Ty S} {o lenN lenL : Nat} {n : Expr O Γ .nat}
    {l : Expr O Γ (.list t)} {offs : Slots} {dst room : Nat} {tn tl : Env Γ → Nat}
    (hroom : 2 ≤ room)
    (hn : ExprOK w M enc p o lenN n offs dst room tn)
    (hTn : ExprTouched w M enc p o lenN n offs dst room tn)
    (hl : ExprOK w M enc p (o + lenN) lenL l offs (dst + 1) (room - 1) tl)
    (hTl : ExprTouched w M enc p (o + lenN) lenL l offs (dst + 1) (room - 1) tl)
    (hp : BlockAt p (o + lenN + lenL) (takeTail dst)) :
    ExprTouched w M enc p o (lenN + lenL + 19) (.take n l) offs dst room
      (fun ρ => tn ρ + tl ρ + 19) := by
  intro ρ hb ι spec _ _
  obtain ⟨gn, hgn⟩ := hn ρ hb (spec := spec)
  obtain ⟨gl, hgl⟩ := hl ρ hb (spec := spec)
  have hPreN : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧ exprFitsW w enc (.take n l) ρ →
      FramePre w enc ρ offs hb dst room (tn ρ) c ∧ exprFitsW w enc n ρ :=
    fun c h => ⟨FramePre.mono_head h.1 (by omega), h.2.1⟩
  have hgn' := hgn.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧ exprFitsW w enc (.take n l) ρ))
    (fun c h => ⟨h.1, hPreN c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTn' := (hTn ρ hb (spec := spec)).mono (fun c _ h => hPreN c h) (fun _ _ _ => le_rfl)
  let PreMid := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tl ρ + 19) c₁ ∧ exprFitsW w enc l ρ
  have hPreL : ∀ c₁ : RAMCfg numRegs, PreMid c₁ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c₁ ∧ exprFitsW w enc l ρ :=
    fun c₁ hc₁ => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      hc₁.1 (Mid.refl dst room c₁) (Nat.zero_le _) (by omega) (by omega)) (by omega), hc₁.2⟩
  have hgl' := hgl.mono (Pre' := fun c₁ => c₁.pc = o + lenN ∧ PreMid c₁)
    (fun c₁ hc₁ => ⟨hc₁.1, hPreL c₁ hc₁.2⟩) (fun _ _ _ h => h) le_rfl
  have hTl' := (hTl ρ hb (spec := spec)).mono (fun c₁ _ hc₁ => hPreL c₁ hc₁) (fun _ _ _ => le_rfl)
  have hp' : BlockAt p ((o + lenN) + lenL) (takeTail dst) := by
    simpa [Nat.add_assoc] using hp
  have hFin : BlockExitsTouched (spec := spec) w M p ((o + lenN) + lenL) 19
      (fun c₂ => FramePre w enc ρ offs hb dst room 19 c₂ ∧
        Repr w enc hb (c₂.data.regs regHp) c₂.data.mem (.list t) (l.eval ρ)
          (c₂.data.mem (c₂.data.regs regFp + (dst + 1))))
      (fun c₂ => c₂.data.regs regHp + 19) :=
    simple_blockExitsTouched (takeTail dst) hp' (takeTail_isSimpleAll dst) fun c₂ _ ⟨hP₂, hR₂⟩ => by
      have hyp := (repr_list_bounds hR₂).2.2.1
      exact takeTail_instrsTouchedBelow dst _
        (by have := framePre_win_lt_hp hP₂ (j := 1) (by omega); omega)
        (by omega) (by omega)
  have hLF : BlockExitsTouched (spec := spec) w M p (o + lenN) (lenL + 19) PreMid
      (fun c₁ => c₁.data.regs regHp + (tl ρ + 19)) := by
    refine blockExitsTouched_seq_of_left hgl' hTl' hFin (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hP₁, _⟩ _ ⟨rfl, -, hdL⟩
    have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
    have hP₂ : FramePre w enc ρ offs hb dst room 19 (gl c₁) :=
      FramePre.mono_head (pre_of_mid hP₁ hmL (by omega) le_rfl le_rfl) (by omega)
    have hhpL : (gl c₁).data.regs regHp ≤ c₁.data.regs regHp + tl ρ := hdL.2.2.1
    exact ⟨⟨hP₂, disc_repr hdL⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (lenN + (lenL + 19))
      (fun c => FramePre w enc ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧
        exprFitsW w enc (.take n l) ρ)
      (fun c => c.data.regs regHp + (tn ρ + tl ρ + 19)) := by
    refine blockExitsTouched_seq_of_left hgn' hTn' hLF (fun _ _ _ => by omega) ?_
    rintro c c₁ _ ⟨hP, hE⟩ _ ⟨rfl, -, hdN⟩
    have hmN := Mid.ofDisc hdN
    have hP₁ : FramePre w enc ρ offs hb dst room (tl ρ + 19) (gn c) :=
      FramePre.mono_head (pre_of_mid hP hmN (by omega) le_rfl le_rfl) (by omega)
    have hhpN : (gn c).data.regs regHp ≤ c.data.regs regHp + tn ρ := hdN.2.2.1
    exact ⟨⟨hP₁, hE.2⟩, by omega⟩
  simpa [Nat.add_assoc] using hAll.toBlockTouched

theorem ExprOKT_take {t : Ty S} {o lenN lenL : Nat} {n : Expr O Γ .nat}
    {l : Expr O Γ (.list t)} {offs : Slots} {dst room : Nat} {tn tl : Env Γ → Nat}
    (hroom : 2 ≤ room)
    (hn : ExprOKT w M enc p o lenN n offs dst room tn)
    (hl : ExprOKT w M enc p (o + lenN) lenL l offs (dst + 1) (room - 1) tl)
    (hp : BlockAt p (o + lenN + lenL) (takeTail dst)) :
    ExprOKT w M enc p o (lenN + lenL + 19) (.take n l) offs dst room
      (fun ρ => tn ρ + tl ρ + 19) :=
  ⟨take_ok hroom hn.1 hl.1 hp, ExprTouched_take hroom hn.1 hn.2 hl.1 hl.2 hp⟩

theorem ExprTouched_cons {t : Ty S} {o lx ll : Nat} {x : Expr O Γ t} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tx tl : Env Γ → Nat} (hroom : 3 ≤ room)
    (hx : ExprOK w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hTx : ExprTouched w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hl : ExprOK w M enc p (o + lx) ll l offs (dst + 2) (room - 2) tl)
    (hTl : ExprTouched w M enc p (o + lx) ll l offs (dst + 2) (room - 2) tl)
    (hp : BlockAt p (o + lx + ll) (consTail dst)) :
    ExprTouched w M enc p o (lx + ll + 28) (.cons x l) offs dst room
      (fun ρ => tx ρ + tl ρ + 28) :=
  ExprTouched.binary_simple (.cons x l) x l offs dst room o lx ll tx tl (fun _ => 28)
    (consTail dst) hroom hx hTx hl hTl hp (consTail_isSimpleAll dst)
    (fun _ h => ⟨h.1, h.2.1⟩) fun _ _ c hP _ _ hrl => by
      have hyp := (repr_list_bounds hrl).2.2.1
      exact consTail_instrsTouchedBelow dst _
        (by have := framePre_win_lt_hp hP (j := 2) (by omega); omega)
        (by omega) (by omega)

theorem ExprOKT_cons {t : Ty S} {o lx ll : Nat} {x : Expr O Γ t} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tx tl : Env Γ → Nat} (hroom : 3 ≤ room)
    (hx : ExprOKT w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hl : ExprOKT w M enc p (o + lx) ll l offs (dst + 2) (room - 2) tl)
    (hp : BlockAt p (o + lx + ll) (consTail dst)) :
    ExprOKT w M enc p o (lx + ll + 28) (.cons x l) offs dst room (fun ρ => tx ρ + tl ρ + 28) :=
  ⟨cons_ok hroom hx.1 hl.1 hp, ExprTouched_cons hroom hx.1 hx.2 hl.1 hl.2 hp⟩

theorem genT_nil {t : Ty S} (hB11 : 11 ≤ B) :
    GenOKT w M enc B (fun _ dst _ => nilCode dst) 11 1 (fun _ => 0)
      (Expr.nil : Expr O Γ (.list t)) :=
  genT_leaf _ (fun _ dst => nilCode dst) 11 11 (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
    fun _ _ _ _ _ hr hb => ExprOKT_nil hr hb

theorem genT_len {t : Ty S} (l : Expr O Γ (.list t)) {gl : Gen} {ll rl : Nat} {Xl : Env Γ → Nat}
    (hL : GenOKT w M enc B gl ll rl Xl l) (hB5 : 5 ≤ B) :
    GenOKT w M enc B (fun offs dst o => gl offs dst o ++ lenTail dst) (ll + 5) (max 1 rl) Xl
      (Expr.len l) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  refine ⟨fun offs dst o => by simp only [List.length_append, hlL]; rfl, fun ρ => tL ρ + 5,
    fun ρ => by have := hbL ρ; beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega,
    ?_⟩
  intro p offs dst room o hr hblk
  have h1 := hblk.left
  have h2 := blockAt_cast (o + ll) hblk.right (by rw [hlL])
  exact ExprOKT_len (by omega) (okL p offs dst room o (by omega) h1) h2

theorem genT_take {t : Ty S} (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) {gn gl : Gen}
    {ln ll rn rl : Nat} {Xn Xl : Env Γ → Nat} (hN : GenOKT w M enc B gn ln rn Xn n)
    (hL : GenOKT w M enc B gl ll rl Xl l) (hB19 : 19 ≤ B) :
    GenOKT w M enc B (fun offs dst o => gn offs dst o ++ gl offs (dst + 1) (o + ln) ++ takeTail dst)
      (ln + ll + 19) (max 2 (max rn (rl + 1))) (fun ρ => Xn ρ + Xl ρ) (Expr.take n l) := by
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  refine ⟨fun offs dst o => by simp only [List.length_append, hlN, hlL]; rfl,
    fun ρ => tN ρ + tL ρ + 19,
    fun ρ => by
      have := hbN ρ; have := hbL ρ
      beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega, ?_⟩
  intro p offs dst room o hr hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + ln) hblk.left.right (by rw [hlN])
  have h3 := blockAt_cast (o + ln + ll) hblk.right
    (by simp only [List.length_append, hlN, hlL]; omega)
  exact ExprOKT_take (by omega) (okN p offs dst room o (by omega) h1)
    (okL p offs (dst + 1) (room - 1) (o + ln) (by omega) h2) h3

theorem genT_cons {t : Ty S} (x : Expr O Γ t) (l : Expr O Γ (.list t)) {gx gl : Gen}
    {lx ll rx rl : Nat} {Xx Xl : Env Γ → Nat} (hX : GenOKT w M enc B gx lx rx Xx x)
    (hL : GenOKT w M enc B gl ll rl Xl l) (hB28 : 28 ≤ B) :
    GenOKT w M enc B (codeBin gx gl lx ll (fun _ dst _ => consTail dst)) (lx + ll + 28)
      (max 3 (max (rx + 1) (rl + 2))) (fun ρ => Xx ρ + Xl ρ) (Expr.cons x l) :=
  genT_bin _ x l (fun _ dst _ => consTail dst) 28 28 hX hL (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ _ _ _ _ _ _ hr hX' hL' hf => ExprOKT_cons hr hX' hL' hf

end ListTemplates

/-! ## 5. `ListAppend` templates (`appendLTail`, `appendL`) -/

section AppendTemplates

open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (r2 r4 r6 r7 r8 r9 r11 r12 r14 r15
  appSetup_exec)

theorem appSetup_instrsTouchedBelow (K dst B : Nat) {c : RAMCfg numRegs}
    (hd2 : c.data.regs regFp + (dst + 2) < B)
    (hxa : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hxb : c.data.mem (c.data.regs regFp + (dst + 2)) < B)
    (hhp : c.data.regs regHp < B) :
    InstrsTouchedBelow B (appSetup K dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  have hfd2 : c.data.regs regFp + dst + 2 = c.data.regs regFp + (dst + 2) := by omega
  simp +decide only [appSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, hfd2, true_and, and_true]
  exact ⟨by omega, hd2, by omega, hxb, hxa, hhp⟩

theorem appBody_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (h15 : c.data.regs r15 + 1 < B)
    (hhp : c.data.regs regHp < B)
    (h14 : c.data.regs r14 < B) :
    InstrsTouchedBelow B appBody c := by
  simp +decide only [appBody, r6, r7, r8, r9,
    r11, r14, r15, regHp, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at h6 h15 hhp h14 ⊢
  rw [h6]
  exact ⟨by omega, h15, hhp, h14⟩

theorem appFin_instrsTouchedBelow (B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (h4 : c.data.regs r4 + 1 < B)
    (h14 : c.data.regs r14 < B)
    (h2 : c.data.regs r2 < B) :
    InstrsTouchedBelow B appFin c := by
  simp +decide only [appFin, r2, r4, r6, r7,
    r12, r14, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true]
    at h6 h4 h14 h2 ⊢
  rw [h6]
  exact ⟨h4, h14, h2⟩

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem appendLTail_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {t : Ty S} (ρ : Env Γ) (offs : Slots)
    (hb dst room K o : Nat) (la lb : List t.denote) (X : Prop) (hroom : 3 ≤ room)
    (hp : BlockAt p o (appendLTail K dst o)) :
    BlockExitsTouched (spec := spec) w M p o 37 (AppPre w enc t ρ offs hb dst room K la lb X)
      (fun c => c.data.regs regHp + (10 * K + 28)) := by
  refine blockExitsTouched_of_det (appendLTail_spec t ρ offs hb dst room K o la lb X hroom hp) ?_
  intro c _ ⟨hpre, _, hra, hrb⟩
  obtain ⟨hk, hh, hb0, hwin, hbh⟩ := pre_fits hpre
  obtain ⟨_, _, hxa, hla, hacells⟩ := repr_list_bounds hra
  obtain ⟨_, _, hxb, _, _⟩ := repr_list_bounds hrb
  set ceil := c.data.regs regHp + (10 * K + 28)
  have hhK := hh (10 * K + 28) le_rfl
  simp only [Fits] at hhK
  have hT1 : TouchedBelow ceil c (execs (appSetup K dst) c) :=
    execs_touchedBelow (appSetup_instrsTouchedBelow K dst ceil
      (by have := framePre_win_lt_hp hpre (j := 2) (by omega); omega)
      (by omega) (by omega) (by omega))
  let Sc := execs (appSetup K dst) c
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := appSetup_exec K dst c
  have hI0 : AppInv w (Sc.data.regs regFp) (Sc.data.regs r2)
      (Sc.data.regs r4) (Sc.data.regs r12) K
      (Sc.data.regs r9) (Sc.data.regs r15) Sc.data.mem
      (Sc.data.regs r9) Sc.data := by
    refine ⟨rfl, rfl, rfl, e6, e7, e8, rfl, rfl, le_rfl, by rw [e10]; omega,
      by rw [e4, e9]; omega, by rw [e5, e9]; omega, by rw [e9, e10]; omega,
      fun i hi => ?_, by rw [e3, e9]; omega, by rw [e11, e9]; omega,
      by rw [Nat.sub_self]; rfl, fun _ _ => rfl, fun i hi => by omega⟩
    rw [e10] at hi
    rw [e1, e12, e9,
      Computational.Proofs.WordRAM.Compile.Prims.cellPtr_congr
        (fun a h1 h2 => by rw [Function.update_of_ne (by omega)]) _ i
        (fun j hj => ⟨(hacells j (by omega)).1, (hacells j (by omega)).2.1⟩)]
    exact (hacells i (by omega)).2.1
  have hstep : ∀ k (cL : RAMCfg numRegs),
      AppInv w (Sc.data.regs regFp) (Sc.data.regs r2) (Sc.data.regs r4)
        (Sc.data.regs r12) K (Sc.data.regs r9)
        (Sc.data.regs r15) Sc.data.mem (k + 1) cL.data →
      AppInv w (Sc.data.regs regFp) (Sc.data.regs r2) (Sc.data.regs r4)
        (Sc.data.regs r12) K (Sc.data.regs r9)
        (Sc.data.regs r15) Sc.data.mem k (execs appBody cL).data ∧
      InstrsTouchedBelow ceil appBody cL := by
    intro k cL hIk
    refine ⟨(app_step _ _ _ _ _ _ _ _ _ _ cL hIk).2, ?_⟩
    obtain ⟨_, _, _, g6, _, _, _, _, gk, gnK, _, _, _, gcb, ghp, g14, g15, _, _⟩ := hIk
    have hcell := gcb _ (by omega : Sc.data.regs r9 - (k + 1) < Sc.data.regs r9)
    exact appBody_instrsTouchedBelow ceil g6
      (by rw [g15]; rw [e9] at hcell; omega)
      (by rw [ghp, e9]; omega)
      (by rw [g14, e9]; omega)
  set Lc := loopFn (o + 23) (o + 23 + 8 + 2) appBody (Sc.data.regs r9) Sc
  have hT2 : TouchedBelow ceil Sc Lc :=
    loopFn_touchedBelow (o + 23) (o + 23 + 8 + 2) appBody _ ceil hstep
      (Sc.data.regs r9) Sc hI0
  have hIL : AppInv w (Sc.data.regs regFp) (Sc.data.regs r2)
      (Sc.data.regs r4) (Sc.data.regs r12) K
      (Sc.data.regs r9) (Sc.data.regs r15) Sc.data.mem 0 Lc.data := by
    suffices ∀ k (cL : RAMCfg numRegs),
        AppInv w (Sc.data.regs regFp) (Sc.data.regs r2) (Sc.data.regs r4)
          (Sc.data.regs r12) K (Sc.data.regs r9)
          (Sc.data.regs r15) Sc.data.mem k cL.data →
        AppInv w (Sc.data.regs regFp) (Sc.data.regs r2) (Sc.data.regs r4)
          (Sc.data.regs r12) K (Sc.data.regs r9)
          (Sc.data.regs r15) Sc.data.mem 0
          (loopFn (o + 23) (o + 23 + 8 + 2) appBody k cL).data from this _ Sc hI0
    intro k
    induction k with
    | zero => intro cL h; simpa [loopFn] using h
    | succ k ih =>
      intro cL h
      simp only [loopFn]
      exact ih _ (by simpa using (hstep k (goto cL (o + 23 + 1)) (by simpa using h)).1)
  obtain ⟨_, g2, g4, g6, _, _, _, _, _, gnK, _, _, _, _, _, g14, _, _, _⟩ := hIL
  have hT3 : TouchedBelow ceil Lc (execs appFin Lc) :=
    execs_touchedBelow (appFin_instrsTouchedBelow ceil g6
      (by rw [g4, e5]; omega)
      (by rw [g14, e9, Nat.sub_zero]; omega)
      (by rw [g2, e4]; omega))
  exact hT1.trans (hT2.trans hT3)

theorem ExprTouched_appendL {t : Ty S} {o lenA lenB K : Nat} {a b : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tA tB : Env Γ → Nat} (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hTA : ExprTouched w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BlockAt p (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    ExprTouched w M enc p o (lenA + lenB + 37) (.appendL K a b) offs dst room
      (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  ExprTouched.binary (.appendL K a b) a b offs dst room o lenA lenB 37 tA tB
    (fun _ => 10 * K + 28) hroom hA hTA hB hTB (fun _ h => ⟨h.2.1, h.2.2⟩)
    fun ρ hb _ _ _ _ => appendLTail_blockExitsTouched ρ offs hb dst room K (o + lenA + lenB)
      (a.eval ρ) (b.eval ρ) (exprFitsW w enc (.appendL K a b) ρ) hroom hp

theorem ExprOKT_appendL {t : Ty S} {o lenA lenB K : Nat} {a b : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tA tB : Env Γ → Nat} (hroom : 3 ≤ room)
    (hA : ExprOKT w M enc p o lenA a offs (dst + 1) (room - 1) tA)
    (hB : ExprOKT w M enc p (o + lenA) lenB b offs (dst + 2) (room - 2) tB)
    (hp : BlockAt p (o + lenA + lenB) (appendLTail K dst (o + lenA + lenB))) :
    ExprOKT w M enc p o (lenA + lenB + 37) (.appendL K a b) offs dst room
      (fun ρ => tA ρ + tB ρ + (10 * K + 28)) :=
  ⟨appendL_ok hroom hA.1 hB.1 hp, ExprTouched_appendL hroom hA.1 hA.2 hB.1 hB.2 hp⟩

theorem genT_appendL {t : Ty S} (K : Nat) (a b : Expr O Γ (.list t)) {ga gb : Gen}
    {la lb ra rb : Nat} {Xa Xb : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB28 : 28 ≤ B) :
    GenOKT w M enc B (codeBin ga gb la lb (fun _ dst o => appendLTail K dst o)) (la + lb + 37)
      (max 3 (max (ra + 1) (rb + 2))) (fun ρ => Xa ρ + Xb ρ) (Expr.appendL K a b) :=
  genT_bin _ a b (fun _ dst o => appendLTail K dst o) 37 (10 * K + 28) hA hB
    (fun _ dst o => appendLTail_length K dst o)
    (by have := Nat.mul_le_mul_right K hB28; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ _ _ _ _ _ _ hr hA' hB' hf => ExprOKT_appendL hr hA' hB' hf

end AppendTemplates

/-! ## 6. `Tables` templates (`tconst`, `tget`, `tset`) -/

section TableTemplates

open Computational.Proofs.WordRAM.Compile.Templates.Tables (r2 r3 r4 r5 r6 r7 r8 r10 r11 r12 r13
  r14 r15 tgetSetup_exec tsetSetup_exec)

@[simp] theorem tconstTail_isSimpleAll (dst : Nat) : isSimpleAll (tconstTail dst) = true := rfl

theorem tconstTail_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (tconstTail dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  simp +decide only [tconstTail, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, true_and, and_true]
  exact ⟨hd1, by omega, hhp, by omega⟩

theorem tgetSetup_instrsTouchedBelow (w dst B : Nat) {c : RAMCfg numRegs}
    (hd2 : c.data.regs regFp + (dst + 2) < B)
    (hx1 : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B) :
    InstrsTouchedBelow B (tgetSetup w dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  simp +decide only [tgetSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, true_and, and_true]
  exact ⟨by omega, hd2, hx1⟩

theorem tgetBody_instrsTouchedBelow (k P i B : Nat) {c : RAMCfg numRegs}
    (h4 : c.data.regs r4 = k + 1)
    (h6 : c.data.regs r6 = 1)
    (h3 : c.data.regs r3 = P)
    (h11 : c.data.regs r11 = i)
    (hload : P + ((i >>> k) &&& 1) < B) :
    InstrsTouchedBelow B tgetBody c := by
  simp +decide only [tgetBody, r3, r4, r6, r7, r8, r10,
    r11, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at h4 h6 h3 h11 ⊢
  rw [h4, h6, h3, h11]
  simpa using hload

theorem tgetFin_instrsTouchedBelow (x P a B : Nat) {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1)
    (h5 : c.data.regs r5 = x)
    (h3 : c.data.regs r3 = P)
    (h2 : c.data.regs r2 = a)
    (hload : x * (1 - P / P) + P < B)
    (hstore : a < B) :
    InstrsTouchedBelow B tgetFin c := by
  simp +decide only [tgetFin, r2, r3, r5, r6, r10,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at h6 h5 h3 h2 ⊢
  rw [h6, h5, h3, h2]
  exact ⟨hload, hstore⟩

theorem tsetSetup_instrsTouchedBelow (w dst B : Nat) {c : RAMCfg numRegs}
    (hd2 : c.data.regs regFp + (dst + 2) < B)
    (hx1 : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hhp : c.data.regs regHp + 2 < B) :
    InstrsTouchedBelow B (tsetSetup w dst) c := by
  have hfd1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  simp +decide only [tsetSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfd1, true_and, and_true]
  exact ⟨by omega, hd2, by omega, hx1, by omega, by omega, hhp⟩

theorem tsetBody_instrsTouchedBelow (k P i Z q B : Nat) {c : RAMCfg numRegs}
    (h4 : c.data.regs r4 = k + 1)
    (h6 : c.data.regs r6 = 1)
    (h3 : c.data.regs r3 = P)
    (h11 : c.data.regs r11 = i)
    (h12 : c.data.regs r12 = Z)
    (hq : c.data.regs regHp = q)
    (hPbit : P + ((i >>> k) &&& 1) < B)
    (hsib : (P + (1 - ((i >>> k) &&& 1))) * (P / P) + (1 - P / P) * Z < B)
    (hq1 : q + 1 < B) :
    InstrsTouchedBelow B tsetBody c := by
  have hbi := bit_le i k
  simp +decide only [tsetBody, r3, r4, r5, r6, r7, r8,
    r10, r11, r12, r14, r15, regHp, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
    ite_false, true_and, and_true] at h4 h6 h3 h11 h12 hq ⊢
  rw [h4, h6, h3, h11, h12, hq]
  simp only [Nat.add_sub_cancel]
  exact ⟨hPbit, hsib, by omega, by omega⟩

theorem tsetFin_instrsTouchedBelow (a L B : Nat) {c : RAMCfg numRegs}
    (h2 : c.data.regs r2 = a)
    (hL : c.data.regs regHp = L)
    (ha3 : a + 3 < B)
    (hLB : L < B) :
    InstrsTouchedBelow B tsetFin c := by
  simp +decide only [tsetFin, r2, r6, r7, r13, regHp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at h2 hL ⊢
  rw [h2, hL]
  exact ⟨ha3, hLB, by omega⟩

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem ExprTouched_tconst {t : Ty S} {o la : Nat} {a : Expr O Γ t} {offs : Slots}
    {dst room : Nat} {ta : Env Γ → Nat} (hroom : 2 ≤ room)
    (ha : ExprOK w M enc p o la a offs (dst + 1) (room - 1) ta)
    (hTa : ExprTouched w M enc p o la a offs (dst + 1) (room - 1) ta)
    (hp : BlockAt p (o + la) (tconstTail dst)) :
    ExprTouched w M enc p o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) :=
  ExprTouched.unary_simple (.tconst a) a offs dst room o la ta (fun _ => 13) (tconstTail dst)
    hroom ha hTa hp (tconstTail_isSimpleAll dst) (fun _ h => h) fun _ _ c hP _ _ =>
      tconstTail_instrsTouchedBelow dst _
        (by have := framePre_win_lt_hp hP (j := 1) (by omega); omega) (by omega)

theorem ExprOKT_tconst {t : Ty S} {o la : Nat} {a : Expr O Γ t} {offs : Slots}
    {dst room : Nat} {ta : Env Γ → Nat} (hroom : 2 ≤ room)
    (ha : ExprOKT w M enc p o la a offs (dst + 1) (room - 1) ta)
    (hp : BlockAt p (o + la) (tconstTail dst)) :
    ExprOKT w M enc p o (la + 13) (.tconst a) offs dst room (fun ρ => ta ρ + 13) :=
  ⟨tconst_ok hroom ha.1 hp, ExprTouched_tconst hroom ha.1 ha.2 hp⟩

theorem genT_tconst {t : Ty S} (a : Expr O Γ t) {ga : Gen} {la ra : Nat} {Xa : Env Γ → Nat}
    (hA : GenOKT w M enc B ga la ra Xa a) (hB13 : 13 ≤ B) :
    GenOKT w M enc B (codeUn ga la (fun _ dst _ => tconstTail dst)) (la + 13)
      (max 2 (ra + 1)) Xa (Expr.tconst a) :=
  genT_un _ a (fun _ dst _ => tconstTail dst) 13 13 hA (fun _ _ _ => rfl)
    (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
    fun _ _ _ _ _ _ hr hA' hf => ExprOKT_tconst hr hA' hf

theorem tgetTail_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {t : Ty S} (ρ : Env Γ) (offs : Slots)
    (hb dst room o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (X : Prop) (hroom : 3 ≤ room)
    (hp : BlockAt p o (tgetTail w dst o)) :
    BlockExitsTouched (spec := spec) w M p o 26 (TgetPre w enc t ρ offs hb dst room m n X)
      (fun c => c.data.regs regHp + (9 * w + 18)) := by
  refine blockExitsTouched_of_det (tgetTail_spec t ρ offs hb dst room o m n X hroom hp) ?_
  intro c _ ⟨hpre, _, hrm, hrn⟩
  obtain ⟨hk, hh, hb0, hwin, hbh⟩ := pre_fits hpre
  obtain ⟨_, hx1, hx2, hall⟩ := hrm
  obtain ⟨hn1, hn2⟩ := hrn
  set ceil := c.data.regs regHp + (9 * w + 18)
  have hhp3 : 3 ≤ c.data.regs regHp := by omega
  have hT1 : TouchedBelow ceil c (execs (tgetSetup w dst) c) :=
    execs_touchedBelow (tgetSetup_instrsTouchedBelow w dst ceil
      (by have := framePre_win_lt_hp hpre (j := 2) (by omega); omega)
      (by omega))
  set Sc := execs (tgetSetup w dst) c
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := tgetSetup_exec w dst c
  simp only [Nat.add_assoc] at e5 e8 e10
  have hh1 := hh 1 (by omega)
  unfold Fits at hh1 hn2
  rw [← hn1] at hn2
  have hI0 : TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
      (Sc.data.regs r5) (Sc.data.regs r11) w Sc.data := by
    refine ⟨rfl, rfl, rfl, by rw [e4, e2], rfl, e6, e7, rfl, e9, le_rfl, by rw [e3]; omega,
      by rw [e5, e3]; omega, by rw [e8]; exact hn2, ?_, ?_⟩
    · rw [e10, e5, e1]
    · rw [e10, e1, e3, e8]; exact (hall _ hn2).1
  have hstep : ∀ k (cL : RAMCfg numRegs),
      TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
        (Sc.data.regs r5) (Sc.data.regs r11) (k + 1) cL.data →
      TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
        (Sc.data.regs r5) (Sc.data.regs r11) k (execs tgetBody cL).data ∧
      InstrsTouchedBelow ceil tgetBody cL := by
    intro k cL hIk
    refine ⟨(tget_step _ _ _ _ _ _ _ _ _ cL hIk).2, ?_⟩
    obtain ⟨_, _, _, _, _, g6, _, g11, g4, _, _, _, _, _, gt⟩ := hIk
    have hbi := bit_le (Sc.data.regs r11) k
    have hP : cL.data.regs r3 + ((Sc.data.regs r11 >>> k) &&& 1) < ceil := by
      rcases Nat.eq_zero_or_pos (cL.data.regs r3) with h0 | h0
      · rw [h0]; omega
      · simp only [triePathBelow] at gt
        obtain ⟨_, hP2, _⟩ := gt (by omega)
        rw [e3] at hP2
        omega
    exact tgetBody_instrsTouchedBelow k (cL.data.regs r3) (Sc.data.regs r11) ceil
      g4 g6 rfl g11 hP
  set Lc := loopFn (o + 11) (o + 11 + 7 + 2) tgetBody w Sc
  have hT2 : TouchedBelow ceil Sc Lc :=
    loopFn_touchedBelow (o + 11) (o + 11 + 7 + 2) tgetBody _ ceil hstep w Sc hI0
  have hIL : TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
      (Sc.data.regs r5) (Sc.data.regs r11) 0 Lc.data := by
    suffices ∀ k (cL : RAMCfg numRegs),
        TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
          (Sc.data.regs r5) (Sc.data.regs r11) k cL.data →
        TgetInv w hb (Sc.data.regs regFp) (Sc.data.regs regHp) Sc.data.mem dst
          (Sc.data.regs r5) (Sc.data.regs r11) 0
          (loopFn (o + 11) (o + 11 + 7 + 2) tgetBody k cL).data from this w Sc hI0
    intro k
    induction k with
    | zero => intro cL h; simpa [loopFn] using h
    | succ k ih =>
      intro cL h
      simp only [loopFn]
      exact ih _ (by simpa using (hstep k (goto cL (o + 11 + 1)) (by simpa using h)).1)
  obtain ⟨_, _, _, g2, g5, g6, _, _, _, _, _, gx, _, _, gt⟩ := hIL
  have hload : Sc.data.regs r5 * (1 - Lc.data.regs r3 / Lc.data.regs r3) +
      Lc.data.regs r3 < ceil := by
    rcases Nat.eq_zero_or_pos (Lc.data.regs r3) with h0 | h0
    · rw [h0, Nat.div_zero, Nat.sub_zero, Nat.mul_one, Nat.add_zero]
      rw [e3] at gx; omega
    · rw [Nat.div_self h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      simp only [triePathBelow] at gt
      have hP1 := (gt (by omega)).2
      rw [e3] at hP1; omega
  have hT3 : TouchedBelow ceil Lc (execs tgetFin Lc) :=
    execs_touchedBelow (tgetFin_instrsTouchedBelow (Sc.data.regs r5)
      (Lc.data.regs r3) (Sc.data.regs regFp + dst) ceil g6 g5 rfl g2 hload
      (by rw [e2]; have := framePre_win_lt_hp hpre (j := 0) (by omega); omega))
  exact hT1.trans (hT2.trans hT3)

theorem ExprTouched_tget {t : Ty S} {o lm li : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat}
    {offs : Slots} {dst room : Nat} {tm ti : Env Γ → Nat} (hroom : 3 ≤ room)
    (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hTm : ExprTouched w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hTi : ExprTouched w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hp : BlockAt p (o + lm + li) (tgetTail w dst (o + lm + li))) :
    ExprTouched w M enc p o (lm + li + 26) (.tget m i) offs dst room
      (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  ExprTouched.binary (.tget m i) m i offs dst room o lm li 26 tm ti (fun _ => 9 * w + 18)
    hroom hm hTm hi hTi (fun _ h => ⟨h.1, h.2⟩)
    fun ρ hb _ _ _ _ => tgetTail_blockExitsTouched ρ offs hb dst room (o + lm + li)
      (m.eval ρ) (i.eval ρ) (exprFitsW w enc (.tget m i) ρ) hroom hp

theorem ExprOKT_tget {t : Ty S} {o lm li : Nat} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat}
    {offs : Slots} {dst room : Nat} {tm ti : Env Γ → Nat} (hroom : 3 ≤ room)
    (hm : ExprOKT w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOKT w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hp : BlockAt p (o + lm + li) (tgetTail w dst (o + lm + li))) :
    ExprOKT w M enc p o (lm + li + 26) (.tget m i) offs dst room
      (fun ρ => tm ρ + ti ρ + (9 * w + 18)) :=
  ⟨tget_ok hroom hm.1 hi.1 hp, ExprTouched_tget hroom hm.1 hm.2 hi.1 hi.2 hp⟩

theorem genT_tget {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) {gm gi : Gen}
    {lm li rm ri : Nat} {Xm Xi : Env Γ → Nat}
    (hM : GenOKT w M enc B gm lm rm Xm m) (hI : GenOKT w M enc B gi li ri Xi i)
    (hw : 9 * w + 18 ≤ 64 * B) :
    GenOKT w M enc B (codeBin gm gi lm li (fun _ dst o => tgetTail w dst o)) (lm + li + 26)
      (max 3 (max (rm + 1) (ri + 2))) (fun ρ => Xm ρ + Xi ρ) (Expr.tget m i) :=
  genT_bin _ m i (fun _ dst o => tgetTail w dst o) 26 (9 * w + 18) hM hI
    (fun _ dst o => tgetTail_length w dst o)
    (by simp only [Expr.cost, Nat.mul_add]; omega)
    fun _ _ _ _ _ _ _ hr hM' hI' hf => ExprOKT_tget hr hM' hI' hf

theorem tsetTail_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {t : Ty S} (ρ : Env Γ) (offs : Slots)
    (hb dst room o : Nat) (m : (Ty.tbl t).denote) (n : Nat) (av : t.denote) (X : Prop)
    (hroom : 4 ≤ room) (hp : BlockAt p o (tsetTail w dst o)) :
    BlockExitsTouched (spec := spec) w M p o 52 (TsetPre w enc t ρ offs hb dst room m n av X)
      (fun c => c.data.regs regHp + (23 * w + 30)) := by
  refine blockExitsTouched_of_det (tsetTail_spec t ρ offs hb dst room o m n av X hroom hp) ?_
  intro c _ ⟨hpre, _, hrm, hrn, _⟩
  obtain ⟨hk, hh, hb0, hwin, hbh⟩ := pre_fits hpre
  obtain ⟨_, hx1, hx2, hall⟩ := hrm
  obtain ⟨hn1, hn2⟩ := hrn
  set ceil := c.data.regs regHp + (23 * w + 30)
  have hhp3 : 3 ≤ c.data.regs regHp := by omega
  have hT1 : TouchedBelow ceil c (execs (tsetSetup w dst) c) :=
    execs_touchedBelow (tsetSetup_instrsTouchedBelow w dst ceil
      (by have := framePre_win_lt_hp hpre (j := 2) (by omega); omega)
      (by omega) (by omega))
  set Sc := execs (tsetSetup w dst) c
  obtain ⟨e1, e2, e3, e6, e9, e11, e12, e13, e15, e4, e3', em⟩ := tsetSetup_exec w dst c
  have hfit := hh (23 * w + 30) le_rfl
  unfold Fits at hfit hn2
  rw [← hn1] at hn2
  have hag : ∀ a, hb ≤ a → a < c.data.regs regHp → Sc.data.mem a = c.data.mem a := by
    intro a h1 h2
    rw [em, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hI0 : TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
      (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) w Sc.data := by
    refine ⟨rfl, by rw [e2, e13]; simp, rfl, e6, e9, rfl, by rw [e12, e13], rfl, e15, e4, le_rfl,
      by rw [e11]; exact hn2, hb0, by rw [e13]; exact hbh, by rw [e13]; omega,
      fun _ _ => rfl, by rw [e13, em]; simp, ?_, ?_⟩
    · intro j hj _
      have ht := (hall j hj).1
      obtain ⟨_, e⟩ := trie_stable hag le_rfl w _ ht
      refine ⟨rfl, ?_⟩
      rw [e3', e13]
      rw [← hag _ (by omega) (by omega)] at e ⊢
      exact e
    · rw [e13]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact new_init
  have hstep : ∀ k (cL : RAMCfg numRegs),
      TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
        (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) (k + 1) cL.data →
      TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
        (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) k (execs tsetBody cL).data ∧
      InstrsTouchedBelow ceil tsetBody cL := by
    intro k cL hIk
    refine ⟨(tset_step _ _ _ _ _ _ _ _ _ cL hIk).2, ?_⟩
    obtain ⟨_, ghp, _, g6, _, g11, g12, _, _, g4, gkw, gi, _, _, _, _, _, gold, _⟩ := hIk
    have hbi := bit_le (Sc.data.regs r11) k
    have hPbit : cL.data.regs r3 + ((Sc.data.regs r11 >>> k) &&& 1) < ceil := by
      rcases Nat.eq_zero_or_pos (cL.data.regs r3) with h0 | h0
      · rw [h0]; omega
      · obtain ⟨_, hP2⟩ := old_node gi gold (by omega)
        rw [e13] at hP2; omega
    have hsib : (cL.data.regs r3 + (1 - ((Sc.data.regs r11 >>> k) &&& 1))) *
        (cL.data.regs r3 / cL.data.regs r3) +
        (1 - cL.data.regs r3 / cL.data.regs r3) *
        (Sc.data.regs r13 + 2) < ceil := by
      rcases Nat.eq_zero_or_pos (cL.data.regs r3) with h0 | h0
      · rw [h0, Nat.div_zero, Nat.mul_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_add, e13]
        omega
      · rw [Nat.div_self h0, Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        obtain ⟨_, hP2⟩ := old_node gi gold (by omega)
        rw [e13] at hP2; omega
    exact tsetBody_instrsTouchedBelow k (cL.data.regs r3) (Sc.data.regs r11)
      (Sc.data.regs r13 + 2) (Sc.data.regs r13 + 3 + 2 * (w - (k + 1))) ceil
      g4 g6 rfl g11 g12 ghp hPbit hsib (by rw [e13]; omega)
  set Lc := loopFn (o + 23) (o + 23 + 21 + 2) tsetBody w Sc
  have hT2 : TouchedBelow ceil Sc Lc :=
    loopFn_touchedBelow (o + 23) (o + 23 + 21 + 2) tsetBody _ ceil hstep w Sc hI0
  have hIL : TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
      (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) 0 Lc.data := by
    suffices ∀ k (cL : RAMCfg numRegs),
        TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
          (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) k cL.data →
        TsetInv w hb (Sc.data.regs regFp) dst (Sc.data.regs r13)
          (Sc.data.regs r11) Sc.data.mem (Sc.data.regs r3) 0
          (loopFn (o + 23) (o + 23 + 21 + 2) tsetBody k cL).data from this w Sc hI0
    intro k
    induction k with
    | zero => intro cL h; simpa [loopFn] using h
    | succ k ih =>
      intro cL h
      simp only [loopFn]
      exact ih _ (by simpa using (hstep k (goto cL (o + 23 + 1)) (by simpa using h)).1)
  obtain ⟨_, ghp, g2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hIL
  have hT3 : TouchedBelow ceil Lc (execs tsetFin Lc) :=
    execs_touchedBelow (tsetFin_instrsTouchedBelow (Sc.data.regs regFp + dst)
      (Sc.data.regs r13 + 3 + 2 * (w - 0)) ceil g2 ghp
      (by rw [e1]; have := framePre_win_lt_hp hpre (j := 3) (by omega); omega)
      (by rw [e13]; omega))
  exact hT1.trans (hT2.trans hT3)

theorem ExprTouched_tset {t : Ty S} {o lm li la : Nat} {m : Expr O Γ (.tbl t)}
    {i : Expr O Γ .nat} {a : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {tm ti ta : Env Γ → Nat} (hroom : 4 ≤ room)
    (hm : ExprOK w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hTm : ExprTouched w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOK w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (hTi : ExprTouched w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : ExprOK w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hTa : ExprTouched w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BlockAt p (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    ExprTouched w M enc p o (lm + li + la + 52) (.tset m i a) offs dst room
      (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  ExprTouched.ternary (.tset m i a) m i a offs dst room o lm li la 52 tm ti ta
    (fun _ => 23 * w + 30) hroom hm hTm hi hTi ha hTa (fun _ h => ⟨h.1, h.2.1, h.2.2⟩)
    fun ρ hb _ _ _ _ => tsetTail_blockExitsTouched ρ offs hb dst room (o + lm + li + la)
      (m.eval ρ) (i.eval ρ) (a.eval ρ) (exprFitsW w enc (.tset m i a) ρ) hroom hp

theorem ExprOKT_tset {t : Ty S} {o lm li la : Nat} {m : Expr O Γ (.tbl t)}
    {i : Expr O Γ .nat} {a : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {tm ti ta : Env Γ → Nat} (hroom : 4 ≤ room)
    (hm : ExprOKT w M enc p o lm m offs (dst + 1) (room - 1) tm)
    (hi : ExprOKT w M enc p (o + lm) li i offs (dst + 2) (room - 2) ti)
    (ha : ExprOKT w M enc p (o + lm + li) la a offs (dst + 3) (room - 3) ta)
    (hp : BlockAt p (o + lm + li + la) (tsetTail w dst (o + lm + li + la))) :
    ExprOKT w M enc p o (lm + li + la + 52) (.tset m i a) offs dst room
      (fun ρ => tm ρ + ti ρ + ta ρ + (23 * w + 30)) :=
  ⟨tset_ok hroom hm.1 hi.1 ha.1 hp, ExprTouched_tset hroom hm.1 hm.2 hi.1 hi.2 ha.1 ha.2 hp⟩

theorem genT_tset {t : Ty S} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) (a : Expr O Γ t)
    {gm gi ga : Gen} {lm li la rm ri ra : Nat} {Xm Xi Xa : Env Γ → Nat}
    (hM : GenOKT w M enc B gm lm rm Xm m) (hI : GenOKT w M enc B gi li ri Xi i)
    (hA : GenOKT w M enc B ga la ra Xa a)
    (hcost : B * m.cost + B * i.cost + B * a.cost + (23 * w + 30) ≤ B * (Expr.tset m i a).cost) :
    GenOKT w M enc B (codeTern gm gi ga lm li la (fun _ dst o => tsetTail w dst o))
      (lm + li + la + 52) (max 4 (max (rm + 1) (max (ri + 2) (ra + 3))))
      (fun ρ => Xm ρ + Xi ρ + Xa ρ) (Expr.tset m i a) := by
  obtain ⟨hlM, tM, hbM, okM⟩ := hM
  obtain ⟨hlI, tI, hbI, okI⟩ := hI
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeTern, hlM, hlI, hlA, tsetTail_length]; try omega,
    fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
    fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeTern] at hblk
  have h1 := hblk.left.left.left
  have h2 := blockAt_cast (o + lm) hblk.left.left.right (by rw [hlM])
  have h3 := blockAt_cast (o + lm + li) hblk.left.right
    (by simp only [List.length_append, hlM, hlI]; try omega)
  have h4 := blockAt_cast (o + lm + li + la) hblk.right
    (by simp only [List.length_append, hlM, hlI, hlA]; try omega)
  exact ExprOKT_tset (by omega) (okM p offs (dst + 1) (room - 1) o (by omega) h1)
    (okI p offs (dst + 2) (room - 2) (o + lm) (by omega) h2)
    (okA p offs (dst + 3) (room - 3) (o + lm + li) (by omega) h3) h4

end TableTemplates

end Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
