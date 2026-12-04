/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.Lists

/-!
# Op-relativized expression compiler (`ExtOKOn`, `compileExpr_okOn`)

Untrusted. `ExtOK` asks the `.op` hole to be correct for *every* op of the signature; `ExtOKOn P`
asks it only for ops with `P o`. `compileExpr_okOn` is `compileExpr_ok` for expressions whose ops
all satisfy `P` (`ExprOps P e`). This lets an ExtCode that inlines only the ops a program uses
(e.g. the macro-free PQXDH table under `RAMMacros.none`) feed the compiler correctness chain.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ExprCompileOn

open _root_.MainSecurity (RAMMacros RAMProgram RAMInstr RAMCond)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 binFin unFin constFin boxFin
  projFin copyFin varSlot addOp subOp mulKOp divKOp modKOp ltOp eqOp notOp andOp ExprOK_add
  ExprOK_sub ExprOK_and ExprOK_lt ExprOK_eqN ExprOK_mulK ExprOK_divK ExprOK_modK ExprOK_not
  ExprOK_unit ExprOK_none ExprOK_bool ExprOK_nat ExprOK_var ExprOK_fst ExprOK_snd ExprOK_pair
  ExprOK_inl ExprOK_inr ExprOK_some copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (lenTail nilCode takeTail consTail
  len_ok nil_ok take_ok cons_ok)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail tconst_ok
  tget_ok tgetTail_length tsetTail tset_ok tsetTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appendLTail appendL_ok
  appendLTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead sumHead payloadCopy
  iteHead_length sumHead_length payloadCopy_length ExprOK_ite ExprOK_letE ExprOK_caseOpt
  ExprOK_caseSum caseOptArm caseSumArm)

open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK loopX foldrX
  compileExpr exprLen exprReq exprExtra gen_leaf gen_tset gen_bin gen_un gen_ite gen_letE
  gen_caseOpt gen_caseSum gen_len gen_take bits_pos)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)

variable {S : Sig}

/-- Correctness of the hole code, with the `.op` field required only on ops satisfying `P`. -/
structure ExtOKOn {O : Ops S} (P : O.Op → Prop) (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (B : Nat) (E : ExtCode O) : Prop where
  findB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
    GenOK w M enc B (E.findB K gl ll gq lq) (E.findBLen K ll lq) (E.findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q)
  anyB_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gq : Gen)
    (lq rq : Nat) (Xq : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gq lq rq Xq q →
    GenOK w M enc B (E.anyB K gl ll gq lq) (E.anyBLen K ll lq) (E.anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q)
  mapB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gf lf rf Xf f →
    GenOK w M enc B (E.mapB K gl ll gf lf) (E.mapBLen K ll lf) (E.mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f)
  foldrB_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gz lz rz Xz z →
    GenOK w M enc B gf lf rf Xf f →
    GenOK w M enc B (E.foldrB K gl ll gz lz gf lf) (E.foldrBLen K ll lz lf)
      (E.foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f)
  op_ok : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat)
    (Xa : Env Γ → Nat), P o →
    GenOK w M enc B ga la ra Xa a →
    GenOK w M enc B (E.op o ga la) (E.opLen o la) (E.opReq o ra)
      (fun ρ => Xa ρ + E.opX o (a.eval ρ)) (Expr.op o a)

/-- A full `ExtOK` is `ExtOKOn P` for every `P`. -/
theorem ExtOK.toOn {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {B : Nat} {E : ExtCode O} (P : O.Op → Prop) (h : ExtOK w M enc B E) : ExtOKOn P w M enc B E where
  findB_ok := h.findB_ok
  anyB_ok := h.anyB_ok
  mapB_ok := h.mapB_ok
  foldrB_ok := h.foldrB_ok
  op_ok o a ga la ra Xa _ ha := h.op_ok o a ga la ra Xa ha

/-- A full `ExtOK` coerces to `ExtOKOn P` (so structure fields relaxed to `ExtOKOn` still accept
`ExtOK` producers). -/
instance ExtOK.coeOn {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {B : Nat} {E : ExtCode O} {P : O.Op → Prop} :
    Coe (ExtOK w M enc B E) (ExtOKOn P w M enc B E) := ⟨ExtOK.toOn P⟩

section Main

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {B : Nat} {P : O.Op → Prop}

/-- **Op-relativized compiler correctness**: `compileExpr_ok` for expressions all of whose ops
satisfy `P`, given hole correctness only on those ops. -/
theorem compileExpr_okOn (E : ExtCode O) (hE : ExtOKOn P w M enc B E) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e
  | _, _, .var v, _ => gen_leaf _ (fun offs dst => copyFin (varSlot offs v) dst) 6 6
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_var v offs dst room o hr hb)
  | _, _, .unit, _ => gen_leaf _ (fun _ dst => constFin 0 dst) 4 4
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_unit offs dst room o hr hb)
  | _, _, .bool b, _ => gen_leaf _ (fun _ dst => constFin (if b then 1 else 0) dst) 4 4
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_bool b offs dst room o hr hb)
  | _, _, .nat n, _ => gen_leaf _ (fun _ dst => constFin n dst) 4 4
      (by have := Nat.mul_le_mul_left B (bits_pos n); simp only [Expr.cost]; omega)
      (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_nat n offs dst room o hr hb)
  | _, _, .none, _ => gen_leaf _ (fun _ dst => constFin 0 dst) 4 4
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ offs dst room o hr hb => ExprOK_none offs dst room o hr hb)
  | _, _, .nil, _ => gen_leaf _ (fun _ dst => nilCode dst) 11 11
      (by simp only [Expr.cost]; omega) (fun _ _ => rfl)
      (fun _ _ _ _ _ hr hb => nil_ok hr hb)
  | _, _, .add a b, h => gen_bin _ a b (fun _ dst _ => binFin (addOp w) dst) 10 10
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_add a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .sub a b, h => gen_bin _ a b (fun _ dst _ => binFin (subOp w) dst) 10 10
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_sub a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .lt a b, h => gen_bin _ a b (fun _ dst _ => binFin (ltOp w) dst) 11 11
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_lt a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .eqN a b, h => gen_bin _ a b (fun _ dst _ => binFin (eqOp w) dst) 15 15
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_eqN a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .and a b, h => gen_bin _ a b (fun _ dst _ => binFin (andOp w) dst) 10 10
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_and a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .pair a b, h => gen_bin _ a b (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst)
      18 18 (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOK_pair a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .cons x l, h => gen_bin _ x l (fun _ dst _ => consTail dst) 28 28
      (compileExpr_okOn E hE hB hw x h.1) (compileExpr_okOn E hE hB hw l h.2) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => cons_ok hr hA hB' hf)
  | _, _, .tget m i, h => gen_bin _ m i (fun _ dst o => tgetTail w dst o) 26 (9 * w + 18)
      (compileExpr_okOn E hE hB hw m h.1) (compileExpr_okOn E hE hB hw i h.2)
      (fun _ dst o => tgetTail_length w dst o)
      (by simp only [Expr.cost, Nat.mul_add]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => tget_ok hr hA hB' hf)
  | _, _, .mulK k a, h => gen_un _ a (fun _ dst _ => unFin (mulKOp w k) dst) 8 8
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [Expr.cost, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_mulK k a offs dst room o _ tA hr hA hf)
  | _, _, .divK k a, h => gen_un _ a (fun _ dst _ => unFin (divKOp w k) dst) 8 8
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [Expr.cost, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_divK k a offs dst room o _ tA hr hA hf)
  | _, _, .modK k a, h => gen_un _ a (fun _ dst _ => unFin (modKOp w k) dst) 8 8
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [Expr.cost, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_modK k a offs dst room o _ tA hr hA hf)
  | _, _, .not a, h => gen_un _ a (fun _ dst _ => unFin (notOp w) dst) 8 8
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_not a offs dst room o _ tA hr hA hf)
  | _, _, .fst a, h => gen_un _ a (fun _ dst _ => projFin 0 dst) 9 9
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_fst a offs dst room o _ tA hr hA hf)
  | _, _, .snd a, h => gen_un _ a (fun _ dst _ => projFin 1 dst) 9 9
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_snd a offs dst room o _ tA hr hA hf)
  | _, _, .inl a, h => gen_un _ a (fun _ dst _ => boxFin (.const 0) (.slot (dst + 1)) dst) 16 16
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_inl a offs dst room o _ tA hr hA hf)
  | _, _, .inr a, h => gen_un _ a (fun _ dst _ => boxFin (.const 1) (.slot (dst + 1)) dst) 16 16
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_inr a offs dst room o _ tA hr hA hf)
  | _, _, .some a, h => gen_un _ a (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst) 16 16
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOK_some a offs dst room o _ tA hr hA hf)
  | _, _, .tconst a, h => gen_un _ a (fun _ dst _ => tconstTail dst) 13 13
      (compileExpr_okOn E hE hB hw a h) (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ hr hA hf => tconst_ok hr hA hf)
  | _, _, .ite c a b, h => gen_ite c a b (compileExpr_okOn E hE hB hw c h.1) (compileExpr_okOn E hE hB hw a h.2.1)
      (compileExpr_okOn E hE hB hw b h.2.2) (by omega)
  | _, _, .letE x b, h => gen_letE x b (compileExpr_okOn E hE hB hw x h.1) (compileExpr_okOn E hE hB hw b h.2)
      (by omega)
  | _, _, .caseOpt e n s, h => gen_caseOpt e n s (compileExpr_okOn E hE hB hw e h.1)
      (compileExpr_okOn E hE hB hw n h.2.1) (compileExpr_okOn E hE hB hw s h.2.2) (by omega)
  | _, _, .caseSum e l r, h => gen_caseSum e l r (compileExpr_okOn E hE hB hw e h.1)
      (compileExpr_okOn E hE hB hw l h.2.1) (compileExpr_okOn E hE hB hw r h.2.2) (by omega)
  | _, _, .len l, h => gen_len l (compileExpr_okOn E hE hB hw l h) (by omega)
  | _, _, .take n l, h => gen_take n l (compileExpr_okOn E hE hB hw n h.1) (compileExpr_okOn E hE hB hw l h.2)
      (by omega)
  | _, _, .op o a, h => hE.op_ok o a _ _ _ _ h.1 (compileExpr_okOn E hE hB hw a h.2)
  | _, _, .appendL K a b, h => gen_bin _ a b (fun _ dst o => appendLTail K dst o) 37 (10 * K + 28)
      (compileExpr_okOn E hE hB hw a h.1) (compileExpr_okOn E hE hB hw b h.2)
      (fun _ dst o => appendLTail_length K dst o)
      (by
        have hK : 28 * K ≤ B * K := Nat.mul_le_mul_right K hB
        simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => appendL_ok hr hA hB' hf)
  | _, _, .findB K l q, h => hE.findB_ok K l q _ _ _ _ _ _ _ _ (compileExpr_okOn E hE hB hw l h.1)
      (compileExpr_okOn E hE hB hw q h.2)
  | _, _, .anyB K l q, h => hE.anyB_ok K l q _ _ _ _ _ _ _ _ (compileExpr_okOn E hE hB hw l h.1)
      (compileExpr_okOn E hE hB hw q h.2)
  | _, _, .mapB K l f, h => hE.mapB_ok K l f _ _ _ _ _ _ _ _ (compileExpr_okOn E hE hB hw l h.1)
      (compileExpr_okOn E hE hB hw f h.2)
  | _, _, .foldrB K l z f, h => hE.foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_okOn E hE hB hw l h.1) (compileExpr_okOn E hE hB hw z h.2.1) (compileExpr_okOn E hE hB hw f h.2.2)
  | _, _, .tset m i a, h => gen_tset m i a (compileExpr_okOn E hE hB hw m h.1)
      (compileExpr_okOn E hE hB hw i h.2.1) (compileExpr_okOn E hE hB hw a h.2.2)
      (by simp only [Expr.cost, Nat.mul_add]; omega)

end Main

end Computational.Proofs.WordRAM.Compile.ExprCompileOn
