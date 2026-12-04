/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Reflective `evalExprCk` & `evalCompCk` Evaluators and Soundness for `Auth.ck` (`AuthCkSimBase2`, `#17`)

Untrusted proof module (`std3` axioms only). Defines the symbolic-free expression and computation
shape evaluators (`evalExprCk`, `evalCompCk`), static cap checker (`compCapsList`), and proves
their soundness (`evalExprCk_sound`, `evalCompCk_sound`) yielding `compFitsW`, `compQFit`, and
`gsupp` post-state shape bounds simultaneously.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSamplers pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen EnvCkShift EnvCkShp LN TyCk
  ValCkShift auCkTyOk envCkCapOk envCkShift_get envCkShift_mono_sh evalOpCk evalOpCk_flat
  evalOpCk_sound evalOpCk_unfold flat_ty_io_le tyCkBot tyCkCapOk tyCkCapOk_bot tyCkCapOk_join
  tyCkIncH tyCkIncM0 tyCkJoin tyCkLeB tyCkStepHB valCkShift_join_left valCkShift_join_right
  valCkShift_mono_sh valCkShift_rel valCkShift_stepHB valCkShift_to_incH valCkShift_to_incM0
  valCkShift_valFitsW)

section Evaluators

set_option linter.unusedSimpArgs false

/-! ## §1. Expression & Computation Evaluators (`evalExprCk`, `evalCompCk`) -/

@[expose] def exprNatLit? {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    Expr pqAtomicOps Γ t → Option ℕ
  | .nat c => some c
  | _ => none

private theorem exprNatLit?_eq_some {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ t) {c : ℕ} (h : exprNatLit? b = some c) :
    ∃ ht : t = .nat, ht ▸ b = Expr.nat (O := pqAtomicOps) c := by
  cases b <;> simp [exprNatLit?] at h
  exact ⟨rfl, congrArg Expr.nat h⟩

@[expose] def tyCkNormLq : (t : Ty pqAtomicSig) → TyCk t → TyCk t
  | .base (.pbytes _), b | .base (.bytes _), b => b.normLq
  | .base _, a => a | .unit, _ | .bool, _ => () | .nat, l => l
  | .opt t, a | .tbl t, a => tyCkNormLq t a
  | .prod t u, a | .sum t u, a => (tyCkNormLq t a.1, tyCkNormLq u a.2)
  | .list t, a => (a.1, tyCkNormLq t a.2)

@[expose] def evalExprCk (litConst oneLip : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvCkShp Γ → Expr pqAtomicOps Γ t → Option (TyCk t)
  | _, _, sh, .var v => some (sh.get v)
  | _, _, _, .unit | _, _, _, .bool _ => some ()
  | _, _, _, .nat n =>
      let l := if litConst then LN.const n else LN.lit0
      if l.okCap then some l else none
  | _, _, _, .none (t := t) => if auCkTyOk t then some (tyCkBot (.const 0) .zero t) else none
  | _, _, _, .nil (t := t) => if auCkTyOk t then some (.zero, tyCkBot (.const 0) .zero t) else none
  | _, _, sh, .add a b =>
      match exprNatLit? b with
      | some c =>
          match evalExprCk litConst oneLip sh a with
          | some sa => let r := sa.inc c; if r.okCap then some r else none
          | none => none
      | none =>
          if oneLip then none else
          match evalExprCk litConst false sh a, evalExprCk litConst false sh b with
          | some sa, some sb => let r := sa.add sb; if r.okCap then some r else none
          | _, _ => none
  | _, _, sh, .sub a b =>
      match evalExprCk litConst oneLip sh a, evalExprCk litConst oneLip sh b with
      | some sa, some _ => some sa | _, _ => none
  | _, _, sh, .lt a b | _, _, sh, .eqN a b | _, _, sh, .and a b =>
      match evalExprCk litConst oneLip sh a, evalExprCk litConst oneLip sh b with
      | some _, some _ => some () | _, _ => none
  | _, _, _, .mulK _ _ => none
  | _, _, sh, .divK _ a | _, _, sh, .modK _ a => evalExprCk litConst oneLip sh a
  | _, _, sh, .not a => (evalExprCk litConst oneLip sh a).map fun _ => ()
  | _, _, sh, .len a => (evalExprCk litConst oneLip sh a).map Prod.fst
  | _, _, sh, .pair a b =>
      match evalExprCk litConst oneLip sh a, evalExprCk litConst oneLip sh b with
      | some sa, some sb => some (sa, sb) | _, _ => none
  | _, _, sh, .fst a => (evalExprCk litConst oneLip sh a).map Prod.fst
  | _, _, sh, .snd a => (evalExprCk litConst oneLip sh a).map Prod.snd
  | _, _, sh, .inl (u := u) a =>
      if auCkTyOk u then (evalExprCk litConst oneLip sh a).map (·, tyCkBot (.const 0) .zero u) else none
  | _, _, sh, .inr (t := t) b =>
      if auCkTyOk t then (evalExprCk litConst oneLip sh b).map (tyCkBot (.const 0) .zero t, ·) else none
  | _, _, sh, .some (t := t0) a => (evalExprCk litConst oneLip sh a).map fun sa => (show TyCk (.opt t0) from sa)
  | _, t, sh, .ite c a b =>
      match evalExprCk litConst oneLip sh c, evalExprCk litConst oneLip sh a, evalExprCk litConst oneLip sh b with
      | some _, some sa, some sb => some (tyCkJoin t sa sb) | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprCk litConst oneLip sh e with
      | some se =>
          match evalExprCk litConst oneLip sh n, evalExprCk litConst oneLip (.cons (show TyCk t0 from se) sh) s with
          | some sn, some ss => some (tyCkJoin t sn ss) | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprCk litConst oneLip sh e with
      | some se =>
          match evalExprCk litConst oneLip (.cons se.1 sh) l, evalExprCk litConst oneLip (.cons se.2 sh) r with
          | some sl, some sr => some (tyCkJoin t sl sr) | _, _ => none
      | none => none
  | _, _, sh, .letE e b =>
      match evalExprCk litConst oneLip sh e with
      | some se => evalExprCk litConst oneLip (.cons se sh) b | none => none
  | _, _, sh, .op o a =>
      match evalExprCk litConst oneLip sh a with
      | some sa => evalOpCk o sa | none => none
  | _, _, sh, .cons (t := t) x l =>
      match evalExprCk litConst oneLip sh x, evalExprCk litConst oneLip sh l with
      | some sx, some sl =>
          let rlen := sl.1.inc 1
          let sx' := tyCkNormLq t sx
          if rlen.okCap && tyCkCapOk t sx' then some (rlen, tyCkJoin t sx' sl.2) else none
      | _, _ => none
  | _, _, sh, .take n l =>
      match evalExprCk litConst oneLip sh n, evalExprCk litConst oneLip sh l with
      | some _, some sl => some sl | _, _ => none
  | _, _, sh, .appendL (t := t) _ a b =>
      if oneLip then none else
      match evalExprCk litConst false sh a, evalExprCk litConst false sh b with
      | some sa, some sb => some (LN.lit0, tyCkJoin t sa.2 sb.2)
      | _, _ => none
  | _, _, sh, .findB (t := t0) _ l p =>
      match evalExprCk litConst oneLip sh l with
      | some sl => (evalExprCk litConst oneLip (.cons sl.2 sh) p).map fun _ => (show TyCk (.opt t0) from sl.2)
      | none => none
  | _, _, sh, .anyB _ l p =>
      match evalExprCk litConst oneLip sh l with
      | some sl => (evalExprCk litConst oneLip (.cons sl.2 sh) p).map fun _ => ()
      | none => none
  | _, _, sh, .mapB _ l f =>
      match evalExprCk litConst oneLip sh l with
      | some sl => (evalExprCk litConst oneLip (.cons sl.2 sh) f).map (sl.1, ·)
      | none => none
  | _, t, sh, .foldrB _ l z f =>
      if oneLip then none else
      match evalExprCk litConst false sh l, evalExprCk litConst false sh z with
      | some sl, some sz =>
          match evalExprCk true true (.cons sl.2 (.cons sz sh)) f with
          | some s1 =>
              let inv := tyCkJoin t sz s1
              match evalExprCk true true (.cons sl.2 (.cons inv sh)) f with
              | some s2 =>
                  if sl.1.leB ⟨0, 0, 0, 1, 0⟩ then
                    let res := tyCkIncH 2 t inv
                    if tyCkStepHB 2 t inv s2 && tyCkCapOk t res then some res else none
                  else
                    let res := tyCkIncM0 1 t inv
                    if tyCkStepHB 1 t inv s2 && tyCkCapOk t res then some res else none
              | none => none
          | none => none
      | _, _ => none
  | _, _, sh, .tconst (t := t0) a => (evalExprCk litConst oneLip sh a).map fun sa => (show TyCk (.tbl t0) from sa)
  | _, _, sh, .tget m i =>
      match evalExprCk litConst oneLip sh m, evalExprCk litConst oneLip sh i with
      | some sm, some _ => some sm | _, _ => none
  | _, _, sh, .tset (t := t) m i a =>
      match evalExprCk litConst oneLip sh m, evalExprCk litConst oneLip sh i, evalExprCk litConst oneLip sh a with
      | some sm, some _, some sa =>
          let sa' := tyCkNormLq t sa
          if tyCkCapOk t sa' then some (tyCkJoin t sm sa') else none
      | _, _, _ => none

@[expose] def sampleOutCk : (s : pqAtomicSamplers.Samp) → TyCk (pqAtomicSamplers.sTy s)
  | .bool => ()
  | .index _ => LN.lit0
  | .base b => by cases b <;> exact ()

abbrev sampleOutMk := sampleOutCk

@[expose] def queryOutCk (spqrSendCap : ℕ) : (g : AuthPTag) → TyCk g.cod
  | .inr (.spqrInitSend _ _) => (.const spqrSendCap, (.const spqrSendCap, .const spqrSendCap))
  | .inr (.spqrInitRecv _ _) => (.const 932068, .const 932068)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => .const 932068
  | .inl .kemKeyGen | .inl .kemEncaps => (.const 29128, .const 29128)
  | g => tyCkBot (.const 14564) .zero g.cod

@[expose] def queryOutMk (spqrSendCap : ℕ) : (g : pqPrfMkIface.Tag) → TyCk (pqPrfMkIface.cod g)
  | .inl g => queryOutCk spqrSendCap g
  | .inr _ => (.const 14564, (.const 14564, .const 14564))

@[expose] def qArgCkChk (tight : Bool) : (g : AuthPTag) → TyCk g.dom → Bool
  | .inl (.sigSign _), (_, (bm, _)) | .inl (.sigVerify _), (_, (bm, _)) =>
      bm.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩
  | .inl (.hkdfDerive96 _), bm => bm.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩
  | .inl _, _ => true
  | .inr (.spqrInitSend _ _), (bk, br) => bk.normLq.leB (.const 32) && br.normLq.leB (.const 32)
  | .inr (.spqrInitRecv _ _), (bk, bm) =>
      bk.normLq.leB (.const 32) && bm.normLq.leB ⟨0, 0, 0, 0, 0, 1⟩
  | .inr (.deriveMsgKeys _), (_, bs) => bs.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩
  | .inr (.aeadEnc _ _ _), ((bck, (bmk, biv)), (bad, bpt)) =>
      bad.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩ && bpt.normLq.leB ⟨0, 0, 0, 0, 0, 1⟩ &&
        (!tight || (bck.normLq.leB (.const 16384) && bmk.normLq.leB (.const 16384) &&
          biv.normLq.leB (.const 16384) && bad.normLq.leB ⟨63000, 0, 0, 0, 0, 1⟩))
  | .inr (.aeadDec _ _ _), ((bck, (bmk, biv)), (bad, bct)) =>
      bad.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩ && bct.normLq.leB ⟨0, 0, 0, 0, 0, 1⟩ &&
        (!tight || (bck.normLq.leB (.const 16384) && bmk.normLq.leB (.const 16384) &&
          biv.normLq.leB (.const 16384) && bad.normLq.leB ⟨63000, 0, 0, 0, 0, 1⟩))
  | .inr _, _ => true

@[expose] def qArgMkChk (tight : Bool) : (g : pqPrfMkIface.Tag) → TyCk (pqPrfMkIface.dom g) → Bool
  | .inl g, se => qArgCkChk tight g se
  | .inr _, se => se.normLq.leB ⟨1000000, 0, 0, 0, 0, 2⟩

@[expose] def tyCkInc2H2 : (t : Ty pqAtomicSig) → TyCk t → TyCk t
  | .base (.fin _), l => (l.inc 2).incH 2
  | .base _, a => a
  | .unit, _ | .bool, _ => ()
  | .nat, l => (l.inc 2).incH 2
  | .opt t, a | .tbl t, a => tyCkInc2H2 t a
  | .prod t u, a | .sum t u, a => (tyCkInc2H2 t a.1, tyCkInc2H2 u a.2)
  | .list t, a => ((a.1.inc 2).incH 2, tyCkInc2H2 t a.2)

@[expose] def evalCompGen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (sOut : (s : I.smp.Samp) → TyCk (I.smp.sTy s))
    (qOut : (g : I.Tag) → TyCk (I.cod g))
    (qChk : (g : I.Tag) → TyCk (I.dom g) → Bool)
    (oneLip : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvCkShp Γ → Comp pqAtomicOps I Γ t → Option (TyCk t)
  | _, _, sh, .ret e => evalExprCk false oneLip sh e
  | _, _, sh, .bind c k =>
      match evalCompGen sOut qOut qChk oneLip sh c with
      | some sc => evalCompGen sOut qOut qChk oneLip (.cons sc sh) k | none => none
  | _, t, sh, .ite b c d =>
      match evalExprCk false oneLip sh b, evalCompGen sOut qOut qChk oneLip sh c,
          evalCompGen sOut qOut qChk oneLip sh d with
      | some _, some sc, some sd => some (tyCkJoin t sc sd) | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprCk false oneLip sh e with
      | some se =>
          match evalCompGen sOut qOut qChk oneLip sh n,
              evalCompGen sOut qOut qChk oneLip (.cons (show TyCk t0 from se) sh) s with
          | some sn, some ss => some (tyCkJoin t sn ss) | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprCk false oneLip sh e with
      | some se =>
          match evalCompGen sOut qOut qChk oneLip (.cons se.1 sh) l,
              evalCompGen sOut qOut qChk oneLip (.cons se.2 sh) r with
          | some sl, some sr => some (tyCkJoin t sl sr) | _, _ => none
      | none => none
  | _, _, sh, .sample s e => (evalExprCk false oneLip sh e).map fun _ => sOut s
  | _, _, sh, .query g e =>
      match evalExprCk false oneLip sh e with
      | some se => if qChk g se then some (qOut g) else none
      | none => none
  | _, t, sh, .iter _ e body =>
      if oneLip then none else
      match evalExprCk false false sh e with
      | some se =>
          match evalCompGen sOut qOut qChk true (.cons se sh) body with
          | some s1 =>
              let inv := tyCkJoin t se s1
              match evalCompGen sOut qOut qChk true (.cons inv sh) body with
              | some s2 =>
                  let res := tyCkIncH 1 t inv
                  if tyCkStepHB 1 t inv s2 && tyCkCapOk t res then some res else none
              | none => none
          | none => none
      | none => none
  | _, _, sh, .findM (t := t0) _ l p =>
      match evalExprCk false oneLip sh l with
      | some sl => (evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) p).map fun _ => (show TyCk (.opt t0) from sl.2)
      | none => none
  | _, _, sh, .anyM _ l p =>
      match evalExprCk false oneLip sh l with
      | some sl => (evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) p).map fun _ => ()
      | none => none
  | _, _, sh, .mapM _ l f =>
      match evalExprCk false oneLip sh l with
      | some sl => (evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) f).map (sl.1, ·)
      | none => none
  | _, _, sh, .consumeFirstM (t := u) _ l p mk =>
      match evalExprCk false oneLip sh l with
      | some sl =>
          match evalCompGen sOut qOut qChk oneLip (.cons sl.2 sh) p, evalExprCk false oneLip (.cons sl.2 sh) mk with
          | some _, some sm => some ((), (sl.1, tyCkJoin u sl.2 sm)) | _, _ => none
      | none => none
  | _, b, sh, .foldM _ l z f =>
      if oneLip then none else
      match evalExprCk false false sh l, evalExprCk false false sh z with
      | some sl, some sz =>
          if sl.1.leB ⟨1, 0, 0, 1, 0⟩ then
            match evalCompGen sOut qOut qChk true (.cons sl.2 (.cons sz sh)) f with
            | some s1 =>
                let inv := tyCkJoin b sz s1
                match evalCompGen sOut qOut qChk true (.cons sl.2 (.cons inv sh)) f with
                | some s2 =>
                    let res := tyCkInc2H2 b inv
                    if tyCkStepHB 2 b inv s2 && tyCkCapOk b res then some res else none
                | none => none
            | none => none
          else
            match evalCompGen sOut qOut qChk false (.cons sl.2 (.cons sz sh)) f with
            | some s1 =>
                let inv := tyCkJoin b sz s1
                match evalCompGen sOut qOut qChk false (.cons sl.2 (.cons inv sh)) f with
                | some s2 => if tyCkLeB b s2 inv then some inv else none
                | none => none
            | none => none
      | _, _ => none

abbrev evalCompCk (spqrSendCap : ℕ) (tight oneLip : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvCkShp Γ) (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Option (TyCk t) :=
  evalCompGen sampleOutCk (queryOutCk spqrSendCap) (qArgCkChk tight) oneLip sh c

abbrev evalCompMk (spqrSendCap : ℕ) (tight oneLip : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvCkShp Γ) (c : Comp pqAtomicOps pqPrfMkIface Γ t) : Option (TyCk t) :=
  evalCompGen sampleOutMk (queryOutMk spqrSendCap) (qArgMkChk tight) oneLip sh c

/-! ## §2. Static Cap Guard (`ExprCapsOK`, `CompCapsOK`, `compCapsList`) -/

@[expose] def ExprCapsOK {S₀ : Sig} {O : Ops S₀} (M0 : ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => n ≤ M0
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      ExprCapsOK M0 a ∧ ExprCapsOK M0 b
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k ≤ M0 ∧ ExprCapsOK M0 a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => ExprCapsOK M0 a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      ExprCapsOK M0 c ∧ ExprCapsOK M0 a ∧ ExprCapsOK M0 b
  | _, _, .letE e b => ExprCapsOK M0 e ∧ ExprCapsOK M0 b
  | _, _, .appendL K a b => K ≤ M0 ∧ ExprCapsOK M0 a ∧ ExprCapsOK M0 b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K ≤ M0 ∧ ExprCapsOK M0 l ∧ ExprCapsOK M0 p
  | _, _, .foldrB K l z f => K ≤ M0 ∧ ExprCapsOK M0 l ∧ ExprCapsOK M0 z ∧ ExprCapsOK M0 f

@[expose] def sampCapOK (M0 : ℕ) : pqAtomicSamplers.Samp → Prop
  | .index k => k ≤ M0
  | _ => True

@[expose] def CompCapsOKGen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (sCap : I.smp.Samp → Prop) (M0 H : ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => ExprCapsOK M0 e
  | _, _, .sample s e => sCap s ∧ ExprCapsOK M0 e
  | _, _, .bind c k => CompCapsOKGen sCap M0 H c ∧ CompCapsOKGen sCap M0 H k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ExprCapsOK M0 b ∧ CompCapsOKGen sCap M0 H c ∧ CompCapsOKGen sCap M0 H d
  | _, _, .iter n e body => n ≤ H ∧ n ≤ M0 ∧ ExprCapsOK M0 e ∧ CompCapsOKGen sCap M0 H body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      K ≤ M0 ∧ ExprCapsOK M0 l ∧ CompCapsOKGen sCap M0 H p
  | _, _, .consumeFirstM K l p mk =>
      K ≤ M0 ∧ ExprCapsOK M0 l ∧ CompCapsOKGen sCap M0 H p ∧ ExprCapsOK M0 mk
  | _, _, .foldM K l z f => K ≤ M0 ∧ ExprCapsOK M0 l ∧ ExprCapsOK M0 z ∧ CompCapsOKGen sCap M0 H f

abbrev CompCapsOK (M0 H : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Prop :=
  CompCapsOKGen (sampCapOK M0) M0 H c

abbrev CompCapsOKMk (M0 H : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) : Prop :=
  CompCapsOKGen (sampCapOK M0) M0 H c

@[expose] def appFast (xs ys : List ℕ) : List ℕ :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | _, _ => xs ++ ys

private theorem mem_appFast {x : ℕ} {xs ys : List ℕ} : x ∈ appFast xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold appFast; split <;> simp

@[expose] def exprCapsList {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Option (List ℕ)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => some []
  | _, _, .nat n => if decide (n ≤ 4294967296) then some [] else none
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b =>
      match exprCapsList a, exprCapsList b with
      | some la, some lb => some (appFast la lb) | _, _ => none
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a =>
      if decide (k ≤ 4294967296) then exprCapsList a else none
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => exprCapsList a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      match exprCapsList c, exprCapsList a, exprCapsList b with
      | some lc, some la, some lb => some (appFast lc (appFast la lb)) | _, _, _ => none
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      match exprCapsList a, exprCapsList b with
      | some la, some lb => some (K :: appFast la lb) | _, _ => none
  | _, _, .foldrB K l z f =>
      match exprCapsList l, exprCapsList z, exprCapsList f with
      | some ll, some lz, some lf => some (K :: appFast ll (appFast lz lf)) | _, _, _ => none

@[expose] def sampCapsList : pqAtomicSamplers.Samp → List ℕ
  | .index k => [k]
  | _ => []

@[expose] def compCapsListGen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sList : I.smp.Samp → List ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} →
    Comp O I Γ t → Option (List ℕ × List ℕ)
  | _, _, .ret e | _, _, .query _ e => (exprCapsList e).map (·, [])
  | _, _, .sample s e => (exprCapsList e).map (fun le => (appFast (sList s) le, []))
  | _, _, .bind c k =>
      match compCapsListGen sList c, compCapsListGen sList k with
      | some sc, some sk => some (appFast sc.1 sk.1, appFast sc.2 sk.2) | _, _ => none
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      match exprCapsList b, compCapsListGen sList c, compCapsListGen sList d with
      | some lb, some sc, some sd =>
          some (appFast lb (appFast sc.1 sd.1), appFast sc.2 sd.2)
      | _, _, _ => none
  | _, _, .iter n e body =>
      match exprCapsList e, compCapsListGen sList body with
      | some le, some sb => some (n :: appFast le sb.1, n :: sb.2) | _, _ => none
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      match exprCapsList l, compCapsListGen sList p with
      | some ll, some sp => some (K :: appFast ll sp.1, sp.2) | _, _ => none
  | _, _, .consumeFirstM K l p mk =>
      match exprCapsList l, compCapsListGen sList p, exprCapsList mk with
      | some ll, some sp, some lm => some (K :: appFast ll (appFast sp.1 lm), sp.2) | _, _, _ => none
  | _, _, .foldM K l z f =>
      match exprCapsList l, exprCapsList z, compCapsListGen sList f with
      | some ll, some lz, some sf => some (K :: appFast ll (appFast lz sf.1), sf.2) | _, _, _ => none

abbrev compCapsList {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Option (List ℕ × List ℕ) :=
  compCapsListGen (I := pqAuthPrimIface) sampCapsList c

abbrev compCapsListMk {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) : Option (List ℕ × List ℕ) :=
  compCapsListGen (I := pqPrfMkIface) sampCapsList c

theorem exprCapsOK_of_capsList {S₀ : Sig} {O : Ops S₀} {M0 : ℕ} (h32 : 4294967296 ≤ M0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) {ms : List ℕ},
      exprCapsList e = some ms → (∀ x ∈ ms, x ≤ M0) → ExprCapsOK M0 e
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => trivial
  | _, _, .nat n, _, he, _ => by
      rcases Decidable.em (n ≤ 4294967296) with hn | hn <;> simp [exprCapsList, hn] at he
      exact le_trans hn h32
  | _, _, .add a b, _, he, hm | _, _, .sub a b, _, he, hm | _, _, .lt a b, _, he, hm
  | _, _, .eqN a b, _, he, hm | _, _, .and a b, _, he, hm | _, _, .pair a b, _, he, hm
  | _, _, .cons a b, _, he, hm | _, _, .take a b, _, he, hm | _, _, .tget a b, _, he, hm
  | _, _, .letE a b, _, he, hm => by
      rcases ha : exprCapsList a with _ | la <;>
        rcases hb : exprCapsList b with _ | lb <;> simp [exprCapsList, ha, hb] at he
      subst he
      exact ⟨exprCapsOK_of_capsList h32 a ha (fun x hx => hm x (mem_appFast.2 (.inl hx))),
        exprCapsOK_of_capsList h32 b hb (fun x hx => hm x (mem_appFast.2 (.inr hx)))⟩
  | _, _, .mulK k a, _, he, hm | _, _, .divK k a, _, he, hm | _, _, .modK k a, _, he, hm => by
      rcases Decidable.em (k ≤ 4294967296) with hk | hk <;> simp [exprCapsList, hk] at he
      exact ⟨le_trans hk h32, exprCapsOK_of_capsList h32 a he hm⟩
  | _, _, .not a, _, he, hm | _, _, .fst a, _, he, hm | _, _, .snd a, _, he, hm
  | _, _, .inl a, _, he, hm | _, _, .inr a, _, he, hm | _, _, .some a, _, he, hm
  | _, _, .len a, _, he, hm | _, _, .tconst a, _, he, hm | _, _, .op _ a, _, he, hm =>
      exprCapsOK_of_capsList h32 a he hm
  | _, _, .ite c a b, _, he, hm | _, _, .caseOpt c a b, _, he, hm
  | _, _, .caseSum c a b, _, he, hm | _, _, .tset c a b, _, he, hm => by
      rcases hc : exprCapsList c with _ | lc <;>
        rcases ha : exprCapsList a with _ | la <;>
        rcases hb : exprCapsList b with _ | lb <;> simp [exprCapsList, hc, ha, hb] at he
      subst he
      exact ⟨exprCapsOK_of_capsList h32 c hc (fun x hx => hm x (mem_appFast.2 (.inl hx))),
        exprCapsOK_of_capsList h32 a ha (fun x hx => hm x (mem_appFast.2 (.inr (mem_appFast.2 (.inl hx))))),
        exprCapsOK_of_capsList h32 b hb (fun x hx => hm x (mem_appFast.2 (.inr (mem_appFast.2 (.inr hx)))))⟩
  | _, _, .appendL K a b, _, he, hm | _, _, .findB K a b, _, he, hm
  | _, _, .anyB K a b, _, he, hm | _, _, .mapB K a b, _, he, hm => by
      rcases ha : exprCapsList a with _ | la <;>
        rcases hb : exprCapsList b with _ | lb <;> simp [exprCapsList, ha, hb] at he
      subst he
      exact ⟨hm K List.mem_cons_self,
        exprCapsOK_of_capsList h32 a ha (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        exprCapsOK_of_capsList h32 b hb (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr hx))))⟩
  | _, _, .foldrB K l z f, _, he, hm => by
      rcases hl : exprCapsList l with _ | ll <;>
        rcases hz : exprCapsList z with _ | lz <;>
        rcases hf : exprCapsList f with _ | lf <;> simp [exprCapsList, hl, hz, hf] at he
      subst he
      exact ⟨hm K List.mem_cons_self,
        exprCapsOK_of_capsList h32 l hl (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        exprCapsOK_of_capsList h32 z hz (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inl hx)))))),
        exprCapsOK_of_capsList h32 f hf (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inr hx))))))⟩

theorem compCapsOKGen_of_capsList {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {sCap : I.smp.Samp → Prop} {sList : I.smp.Samp → List ℕ}
    {M0 H : ℕ} (h32 : 4294967296 ≤ M0)
    (hs : ∀ s, (∀ x ∈ sList s, x ≤ M0) → sCap s) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}
      (c : Comp O I Γ t) {ms hsL : List ℕ},
      compCapsListGen sList c = some (ms, hsL) → (∀ x ∈ ms, x ≤ M0) → (∀ x ∈ hsL, x ≤ H) →
      CompCapsOKGen sCap M0 H c
  | _, _, .ret e, _, _, he, hm, _ | _, _, .query _ e, _, _, he, hm, _ => by
      rcases h0 : exprCapsList e with _ | le <;> simp [compCapsListGen, h0] at he
      obtain ⟨rfl, rfl⟩ := he; exact exprCapsOK_of_capsList h32 e h0 hm
  | _, _, .sample s e, _, _, he, hm, _ => by
      rcases h0 : exprCapsList e with _ | le <;> simp [compCapsListGen, h0] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hs s (fun x hx => hm x (mem_appFast.2 (.inl hx))),
        exprCapsOK_of_capsList h32 e h0 (fun x hx => hm x (mem_appFast.2 (.inr hx)))⟩
  | _, _, .bind c k, _, _, he, hm, hh => by
      rcases hc : compCapsListGen sList c with _ | sc <;>
        rcases hk : compCapsListGen sList k with _ | sk <;> simp [compCapsListGen, hc, hk] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨compCapsOKGen_of_capsList h32 hs c hc
          (fun x hx => hm x (mem_appFast.2 (.inl hx))) (fun x hx => hh x (mem_appFast.2 (.inl hx))),
        compCapsOKGen_of_capsList h32 hs k hk
          (fun x hx => hm x (mem_appFast.2 (.inr hx))) (fun x hx => hh x (mem_appFast.2 (.inr hx)))⟩
  | _, _, .ite b c d, _, _, he, hm, hh | _, _, .caseOpt b c d, _, _, he, hm, hh
  | _, _, .caseSum b c d, _, _, he, hm, hh => by
      rcases hb : exprCapsList b with _ | lb <;>
        rcases hc : compCapsListGen sList c with _ | sc <;>
        rcases hd : compCapsListGen sList d with _ | sd <;> simp [compCapsListGen, hb, hc, hd] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨exprCapsOK_of_capsList h32 b hb (fun x hx => hm x (mem_appFast.2 (.inl hx))),
        compCapsOKGen_of_capsList h32 hs c hc
          (fun x hx => hm x (mem_appFast.2 (.inr (mem_appFast.2 (.inl hx)))))
          (fun x hx => hh x (mem_appFast.2 (.inl hx))),
        compCapsOKGen_of_capsList h32 hs d hd
          (fun x hx => hm x (mem_appFast.2 (.inr (mem_appFast.2 (.inr hx)))))
          (fun x hx => hh x (mem_appFast.2 (.inr hx)))⟩
  | _, _, .iter n e body, _, _, he, hm, hh => by
      rcases he0 : exprCapsList e with _ | le <;>
        rcases hb : compCapsListGen sList body with _ | sb <;> simp [compCapsListGen, he0, hb] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hh n List.mem_cons_self, hm n List.mem_cons_self,
        exprCapsOK_of_capsList h32 e he0 (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        compCapsOKGen_of_capsList h32 hs body hb
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr hx))))
          (fun x hx => hh x (List.mem_cons_of_mem _ hx))⟩
  | _, _, .findM K l p, _, _, he, hm, hh | _, _, .anyM K l p, _, _, he, hm, hh
  | _, _, .mapM K l p, _, _, he, hm, hh => by
      rcases hl : exprCapsList l with _ | ll <;>
        rcases hp : compCapsListGen sList p with _ | sp <;> simp [compCapsListGen, hl, hp] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hm K List.mem_cons_self,
        exprCapsOK_of_capsList h32 l hl (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        compCapsOKGen_of_capsList h32 hs p hp
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr hx)))) hh⟩
  | _, _, .consumeFirstM K l p mk, _, _, he, hm, hh => by
      rcases hl : exprCapsList l with _ | ll <;>
        rcases hp : compCapsListGen sList p with _ | sp <;>
        rcases hmk : exprCapsList mk with _ | lm <;> simp [compCapsListGen, hl, hp, hmk] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hm K List.mem_cons_self,
        exprCapsOK_of_capsList h32 l hl (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        compCapsOKGen_of_capsList h32 hs p hp
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inl hx)))))) hh,
        exprCapsOK_of_capsList h32 mk hmk
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inr hx))))))⟩
  | _, _, .foldM K l z f, _, _, he, hm, hh => by
      rcases hl : exprCapsList l with _ | ll <;>
        rcases hz : exprCapsList z with _ | lz <;>
        rcases hf : compCapsListGen sList f with _ | sf <;> simp [compCapsListGen, hl, hz, hf] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hm K List.mem_cons_self,
        exprCapsOK_of_capsList h32 l hl (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inl hx)))),
        exprCapsOK_of_capsList h32 z hz
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inl hx)))))),
        compCapsOKGen_of_capsList h32 hs f hf
          (fun x hx => hm x (List.mem_cons_of_mem _ (mem_appFast.2 (.inr (mem_appFast.2 (.inr hx)))))) hh⟩

private theorem sampCapOK_of_capsList {M0 : ℕ} (s : pqAtomicSamplers.Samp)
    (h : ∀ x ∈ sampCapsList s, x ≤ M0) : sampCapOK M0 s := by
  cases s with
  | index k => exact h k (by simp [sampCapsList])
  | _ => trivial

theorem compCapsOK_of_capsList {M0 H : ℕ} (h32 : 4294967296 ≤ M0)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {ms hs : List ℕ}
    (he : compCapsList c = some (ms, hs)) (hm : ∀ x ∈ ms, x ≤ M0) (hh : ∀ x ∈ hs, x ≤ H) :
    CompCapsOK M0 H c :=
  compCapsOKGen_of_capsList h32 sampCapOK_of_capsList c he hm hh

theorem compCapsOKMk_of_capsList {M0 H : ℕ} (h32 : 4294967296 ≤ M0)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) {ms hs : List ℕ}
    (he : compCapsListMk c = some (ms, hs)) (hm : ∀ x ∈ ms, x ≤ M0) (hh : ∀ x ∈ hs, x ≤ H) :
    CompCapsOKMk M0 H c :=
  compCapsOKGen_of_capsList h32 sampCapOK_of_capsList c he hm hh

/-! ## §3. `evalExprCk_sound` & `evalCompCk_sound` -/

theorem envCkCapOk_cons {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {s : TyCk t} {sh : EnvCkShp Γ} (hs : tyCkCapOk t s = true) (hsh : envCkCapOk sh = true) :
    envCkCapOk (.cons s sh) = true :=
  Bool.and_eq_true_iff.2 ⟨hs, hsh⟩

theorem evalExprCk_capOk {litConst oneLip : Bool} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvCkShp Γ) {s : TyCk t},
      envCkCapOk sh = true → evalExprCk litConst oneLip sh e = some s → tyCkCapOk t s = true
  | _, _, .var .zero, .cons _ _, _, hc, he => by cases he; exact (Bool.and_eq_true_iff.1 hc).1
  | _, _, .var (.succ v), .cons _ sh, _, hc, he =>
      evalExprCk_capOk (litConst := litConst) (oneLip := oneLip) (.var v) sh
        (Bool.and_eq_true_iff.1 hc).2 he
  | _, _, .unit, _, _, _, he | _, _, .bool _, _, _, _, he => by cases he; rfl
  | _, _, .nat _, _, _, _, he => by
      dsimp only [evalExprCk] at he; split_ifs at he <;> simp_all [tyCkCapOk]
  | _, _, .none (t := t), _, _, _, he => by
      dsimp only [evalExprCk] at he; split_ifs at he with ht
      simp at he; subst he
      exact tyCkCapOk_bot (b := .const 0) (l := .zero) rfl rfl t ht
  | _, _, .nil (t := t), _, _, _, he => by
      dsimp only [evalExprCk] at he; split_ifs at he with ht
      simp at he; subst he
      exact Bool.and_eq_true_iff.2 ⟨rfl, tyCkCapOk_bot (b := .const 0) (l := .zero) rfl rfl t ht⟩
  | _, _, .add a b, sh, _, _, he => by
      dsimp only [evalExprCk] at he
      rcases hlit : exprNatLit? b with _ | c <;> simp only [hlit] at he
      · split_ifs at he
        rcases ha : evalExprCk litConst false sh a with _ | sa <;>
          rcases hb : evalExprCk litConst false sh b with _ | sb <;> simp [ha, hb] at he
        exact he.2 ▸ he.1
      · rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [ha] at he
        exact he.2 ▸ he.1
  | _, _, .sub a b, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;>
        rcases hb : evalExprCk litConst oneLip sh b with _ | sb <;> simp [evalExprCk, ha, hb] at he
      cases he; exact evalExprCk_capOk a sh hc ha
  | _, _, .lt _ _, _, _, _, _ | _, _, .eqN _ _, _, _, _, _ | _, _, .and _ _, _, _, _, _
  | _, _, .not _, _, _, _, _ | _, _, .anyB _ _ _, _, _, _, _ => by cases ‹Unit›; rfl
  | _, _, .mulK _ _, _, _, _, he => nomatch he
  | _, _, .divK _ a, sh, _, hc, he | _, _, .modK _ a, sh, _, hc, he => evalExprCk_capOk a sh hc he
  | _, _, .len a, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; exact (Bool.and_eq_true_iff.1 (evalExprCk_capOk a sh hc ha)).1
  | _, _, .pair a b, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;>
        rcases hb : evalExprCk litConst oneLip sh b with _ | sb <;> simp [evalExprCk, ha, hb] at he
      cases he; simp [tyCkCapOk, evalExprCk_capOk a sh hc ha, evalExprCk_capOk b sh hc hb]
  | _, _, .fst a, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; exact (Bool.and_eq_true_iff.1 (evalExprCk_capOk a sh hc ha)).1
  | _, _, .snd a, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; exact (Bool.and_eq_true_iff.1 (evalExprCk_capOk a sh hc ha)).2
  | _, _, .inl (u := u) a, sh, _, hc, he => by
      dsimp only [evalExprCk] at he; split_ifs at he with hu
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [ha] at he
      subst he
      exact Bool.and_eq_true_iff.2 ⟨evalExprCk_capOk a sh hc ha,
        tyCkCapOk_bot (b := .const 0) (l := .zero) rfl rfl u hu⟩
  | _, _, .inr (t := t) b, sh, _, hc, he => by
      dsimp only [evalExprCk] at he; split_ifs at he with ht
      rcases hb : evalExprCk litConst oneLip sh b with _ | sb <;> simp [hb] at he
      subst he
      exact Bool.and_eq_true_iff.2 ⟨tyCkCapOk_bot (b := .const 0) (l := .zero) rfl rfl t ht,
        evalExprCk_capOk b sh hc hb⟩
  | _, _, .some a, sh, _, hc, he | _, _, .tconst a, sh, _, hc, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; exact evalExprCk_capOk a sh hc ha
  | _, t, .ite c a b, sh, _, hc, he => by
      rcases hc0 : evalExprCk litConst oneLip sh c with _ | _ <;>
        rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;>
        rcases hb : evalExprCk litConst oneLip sh b with _ | sb <;> simp [evalExprCk, hc0, ha, hb] at he
      cases he; exact tyCkCapOk_join t sa sb (evalExprCk_capOk a sh hc ha) (evalExprCk_capOk b sh hc hb)
  | _, t, .caseOpt (t := t0) e n s0, sh, _, hc, he => by
      rcases he0 : evalExprCk litConst oneLip sh e with _ | se <;> simp [evalExprCk, he0] at he
      have hce : tyCkCapOk t0 se = true := evalExprCk_capOk e sh hc he0
      rcases hn : evalExprCk litConst oneLip sh n with _ | sn <;>
        rcases hs : evalExprCk litConst oneLip (.cons (show TyCk t0 from se) sh) s0 with _ | ss <;> simp [hn, hs] at he
      cases he; exact tyCkCapOk_join t sn ss (evalExprCk_capOk n sh hc hn)
        (evalExprCk_capOk s0 (.cons _ sh) (envCkCapOk_cons hce hc) hs)
  | _, t, .caseSum e l r, sh, _, hc, he => by
      rcases he0 : evalExprCk litConst oneLip sh e with _ | se <;> simp [evalExprCk, he0] at he
      have hce := Bool.and_eq_true_iff.1 (evalExprCk_capOk e sh hc he0)
      rcases hl : evalExprCk litConst oneLip (.cons se.1 sh) l with _ | sl <;>
        rcases hr : evalExprCk litConst oneLip (.cons se.2 sh) r with _ | sr <;> simp [hl, hr] at he
      cases he; exact tyCkCapOk_join t sl sr
        (evalExprCk_capOk l (.cons _ sh) (envCkCapOk_cons hce.1 hc) hl)
        (evalExprCk_capOk r (.cons _ sh) (envCkCapOk_cons hce.2 hc) hr)
  | _, _, .letE e b, sh, _, hc, he => by
      rcases he0 : evalExprCk litConst oneLip sh e with _ | se <;> simp [evalExprCk, he0] at he
      exact evalExprCk_capOk b (.cons _ sh) (envCkCapOk_cons (evalExprCk_capOk e sh hc he0) hc) he
  | _, _, .op o a, sh, _, _, he => by
      rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, ha] at he
      exact (evalOpCk_unfold he).2
  | _, _, .cons (t := t) x l, sh, _, hc, he => by
      rcases hx : evalExprCk litConst oneLip sh x with _ | sx <;>
        rcases hl : evalExprCk litConst oneLip sh l with _ | sl <;> simp [evalExprCk, hx, hl] at he
      obtain ⟨⟨hcap, hcx'⟩, rfl⟩ := he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      exact Bool.and_eq_true_iff.2 ⟨hcap, tyCkCapOk_join t _ sl.2 hcx' hcl.2⟩
  | _, _, .take n l, sh, _, hc, he => by
      rcases hn : evalExprCk litConst oneLip sh n with _ | _ <;>
        rcases hl : evalExprCk litConst oneLip sh l with _ | sl <;> simp [evalExprCk, hn, hl] at he
      cases he; exact evalExprCk_capOk l sh hc hl
  | _, _, .appendL (t := t) _ a b, sh, _, hc, he => by
      dsimp only [evalExprCk] at he; split_ifs at he
      rcases ha : evalExprCk litConst false sh a with _ | sa <;>
        rcases hb : evalExprCk litConst false sh b with _ | sb <;> simp [ha, hb] at he
      cases he
      have hca := Bool.and_eq_true_iff.1 (evalExprCk_capOk a sh hc ha)
      have hcb := Bool.and_eq_true_iff.1 (evalExprCk_capOk b sh hc hb)
      exact Bool.and_eq_true_iff.2 ⟨rfl, tyCkCapOk_join t sa.2 sb.2 hca.2 hcb.2⟩
  | _, _, .findB _ l p, sh, _, hc, he => by
      rcases hl : evalExprCk litConst oneLip sh l with _ | sl <;> simp [evalExprCk, hl] at he
      obtain ⟨_, _, rfl⟩ := he; exact (Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)).2
  | _, _, .mapB _ l f, sh, _, hc, he => by
      rcases hl : evalExprCk litConst oneLip sh l with _ | sl <;> simp [evalExprCk, hl] at he
      obtain ⟨sf, hf, rfl⟩ := he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      exact Bool.and_eq_true_iff.2 ⟨hcl.1, evalExprCk_capOk f (.cons _ sh) (envCkCapOk_cons hcl.2 hc) hf⟩
  | _, t, .foldrB _ l z f, sh, _, _, he => by
      dsimp only [evalExprCk] at he; split_ifs at he
      rcases hl : evalExprCk litConst false sh l with _ | sl <;>
        rcases hz : evalExprCk litConst false sh z with _ | sz <;> simp [hl, hz] at he
      rcases hf1 : evalExprCk true true (.cons sl.2 (.cons sz sh)) f with _ | s1 <;> simp [hf1] at he
      rcases hf2 : evalExprCk true true (.cons sl.2 (.cons (tyCkJoin t sz s1) sh)) f with _ | s2 <;> simp [hf2] at he
      split_ifs at he with _ h1 h2 <;> simp at he
      · exact he ▸ h1.2
      · exact he ▸ h2.2
  | _, _, .tget m i, sh, _, hc, he => by
      rcases hm : evalExprCk litConst oneLip sh m with _ | sm <;>
        rcases hi : evalExprCk litConst oneLip sh i with _ | _ <;> simp [evalExprCk, hm, hi] at he
      cases he; exact evalExprCk_capOk m sh hc hm
  | _, _, .tset (t := t) m i a, sh, _, hc, he => by
      rcases hm : evalExprCk litConst oneLip sh m with _ | sm <;>
        rcases hi : evalExprCk litConst oneLip sh i with _ | _ <;>
        rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [evalExprCk, hm, hi, ha] at he
      obtain ⟨hca', rfl⟩ := he
      exact tyCkCapOk_join t sm _ (evalExprCk_capOk m sh hc hm) hca'

private theorem valCkShift_normLq {L1 L2 L3 L4 M0 Mst H Lq sh0 : ℕ} (hsum : L1 + L2 + L3 + L4 ≤ Lq)
    (t : Ty pqAtomicSig) (s : TyCk t) {v : t.denote}
    (hv : ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s v) :
    ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t (tyCkNormLq t s) v := by
  refine valCkShift_rel (RB := fun x y => y = x.normLq) (RN := Eq)
    (fun x _ h => h ▸ BLen.eval_le_normLq hsum x) (fun _ _ h => h ▸ le_rfl)
    t s (tyCkNormLq t s) ?_ hv
  clear v hv; revert s
  induction t with
  | base b => intro s; cases b <;> trivial
  | unit | bool | nat => intros; trivial
  | opt _ ih | tbl _ ih => intro s; exact ih s
  | prod _ _ iht ihu | sum _ _ iht ihu => intro s; exact ⟨iht s.1, ihu s.2⟩
  | list _ ih => intro s; exact ⟨rfl, ih s.2⟩

theorem evalExprCk_sound {w L1 L2 L3 L4 M0 Mst H Lq : ℕ}
    (hsum : L1 + L2 + L3 + L4 ≤ Lq) (hM0 : 4294967296 ≤ M0) (hH : H ≤ 400)
    (hOpFit : Fits w (opFitsK * w * (16 * ((4000000 + 8 * Lq) / 32 + 6) + 2)))
    (hB : Fits w (9 * (4000000 + 8 * Lq) + 513))
    (hN : Fits w (4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq))
    (hlog192 : ∀ k, k ≤ 4000000 + 8 * M0 + 4 * Mst + 4 * H + 8 * Lq → Nat.log 2 k < 192) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      {litConst oneLip : Bool} (sh : EnvCkShp Γ) {s : TyCk t} (ρ : Env Γ) {sh0 : ℕ},
      (oneLip = false → sh0 = 0) → sh0 ≤ M0 →
      envCkCapOk sh = true → ExprCapsOK M0 e →
      evalExprCk litConst oneLip sh e = some s →
      EnvCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 sh ρ →
      ValCkShift L1 L2 L3 L4 M0 Mst H Lq sh0 t s (e.eval ρ) ∧ exprFitsW w sEnc e ρ := by
  have fitM0 : ∀ {k}, k ≤ M0 → Fits w k := fun hk => fits_mono (by omega) hN
  intro Γ t e; induction e with
  | var v =>
      intro _ _ sh _ ρ _ _ _ _ _ he hρ; cases he; exact ⟨envCkShift_get sh ρ v hρ, trivial⟩
  | unit | bool _ =>
      intro _ _ _ _ _ _ _ _ _ _ he _; cases he; exact ⟨trivial, trivial⟩
  | nat n =>
      intro litConst _ _ s _ sh0 _ _ _ hcap he _
      have hnM0 : n ≤ M0 := hcap
      dsimp only [evalExprCk] at he; split_ifs at he with hlc hc hc <;> simp at he <;> subst he
      · refine ⟨?_, fitM0 hnM0⟩
        simp only [ValCkShift, Expr.eval, LN.const, LN.eval, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_add_right n sh0
      · refine ⟨?_, fitM0 hnM0⟩
        simp only [ValCkShift, Expr.eval, LN.lit0, LN.eval, Nat.one_mul, Nat.zero_mul,
          Nat.zero_add, Nat.add_zero]
        exact le_trans hnM0 (Nat.le_add_right M0 sh0)
  | none =>
      intro _ _ _ _ _ _ _ _ _ _ he _; dsimp only [evalExprCk] at he; split_ifs at he
      cases he; exact ⟨trivial, trivial⟩
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ he _; dsimp only [evalExprCk] at he; split_ifs at he
      cases he; exact ⟨⟨Nat.zero_le _, fun _ hx => nomatch hx⟩, trivial⟩
  | add a b iha ihb =>
      intro litConst oneLip sh s ρ sh0 hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he
      rcases hlit : exprNatLit? b with _ | c <;> simp only [hlit] at he
      · split_ifs at he with h1
        have rfl0 := hol (Bool.eq_false_iff.2 h1); subst rfl0
        rcases ha : evalExprCk litConst false sh a with _ | sa <;>
          rcases hb : evalExprCk litConst false sh b with _ | sb <;> simp [ha, hb] at he
        obtain ⟨hrcap, rfl⟩ := he
        obtain ⟨hva, hfa⟩ := iha sh ρ (fun _ => rfl) hsh hc hcap.1 ha hρ
        obtain ⟨hvb, hfb⟩ := ihb sh ρ (fun _ => rfl) hsh hc hcap.2 hb hρ
        have hval : (a.add b).eval ρ ≤ (sa.add sb).eval M0 Mst H Lq + 0 := by
          simp only [ValCkShift] at hva hvb
          simp only [Expr.eval]
          have heq : (sa.add sb).eval M0 Mst H Lq + 0 =
              (sa.eval M0 Mst H Lq + 0) + (sb.eval M0 Mst H Lq + 0) := by
            simp only [LN.add, LN.eval]; ring
          rw [heq]; exact Nat.add_le_add hva hvb
        exact ⟨hval, hfa, hfb,
          fits_mono (le_trans hval (LN.eval_le_cap_shift hrcap hsh Mst H Lq)) hN⟩
      · obtain ⟨ht, hb_eq⟩ := exprNatLit?_eq_some b hlit
        cases ht; subst hb_eq
        rcases ha : evalExprCk litConst oneLip sh a with _ | sa <;> simp [ha] at he
        obtain ⟨hrcap, rfl⟩ := he
        obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.1 ha hρ
        have hcM0 : c ≤ M0 := hcap.2
        have hval : (a.add (.nat c)).eval ρ ≤ (sa.inc c).eval M0 Mst H Lq + sh0 := by
          simp only [ValCkShift] at hva
          simp only [Expr.eval]
          have heq : (sa.inc c).eval M0 Mst H Lq + sh0 =
              (sa.eval M0 Mst H Lq + sh0) + c := by
            simp only [LN.inc, LN.eval]; ring
          rw [heq]; exact Nat.add_le_add_right hva c
        exact ⟨hval, hfa, fitM0 hcM0,
          fits_mono (le_trans hval (LN.eval_le_cap_shift hrcap hsh Mst H Lq)) hN⟩
  | sub a b iha ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;>
        rcases hb : evalExprCk lc ol sh b with _ | sb <;> simp [evalExprCk, ha, hb] at he
      cases he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.1 ha hρ
      obtain ⟨_, hfb⟩ := ihb sh ρ hol hsh hc hcap.2 hb hρ
      exact ⟨le_trans (Nat.sub_le _ _) hva, hfa, hfb⟩
  | mulK _ _ _ => intro _ _ _ _ _ _ _ _ _ _ he _; nomatch he
  | divK k a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.2 he hρ
      exact ⟨le_trans (Nat.div_le_self _ _) hva, fitM0 hcap.1, hfa⟩
  | modK k a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.2 he hρ
      exact ⟨le_trans (Nat.mod_le _ _) hva, fitM0 hcap.1, hfa⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;>
        rcases hb : evalExprCk lc ol sh b with _ | sb <;> simp [evalExprCk, ha, hb] at he
      exact ⟨trivial, (iha sh ρ hol hsh hc hcap.1 ha hρ).2, (ihb sh ρ hol hsh hc hcap.2 hb hρ).2⟩
  | not a iha =>
      intro lc ol sh _ ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      exact ⟨trivial, (iha sh ρ hol hsh hc hcap ha hρ).2⟩
  | len a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      obtain ⟨_, rfl, rfl⟩ := he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ
      exact ⟨hva.1, hfa⟩
  | pair a b iha ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;>
        rcases hb : evalExprCk lc ol sh b with _ | sb <;> simp [evalExprCk, ha, hb] at he
      cases he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.1 ha hρ
      obtain ⟨hvb, hfb⟩ := ihb sh ρ hol hsh hc hcap.2 hb hρ
      exact ⟨⟨hva, hvb⟩, hfa, hfb⟩
  | fst a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      obtain ⟨_, rfl, rfl⟩ := he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ; exact ⟨hva.1, hfa⟩
  | snd a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      obtain ⟨_, rfl, rfl⟩ := he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ; exact ⟨hva.2, hfa⟩
  | inl a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he; split_ifs at he
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [ha] at he
      cases he; obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ; exact ⟨hva, hfa⟩
  | inr b ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he; split_ifs at he
      rcases hb : evalExprCk lc ol sh b with _ | sb <;> simp [hb] at he
      cases he; obtain ⟨hvb, hfb⟩ := ihb sh ρ hol hsh hc hcap hb hρ; exact ⟨hvb, hfb⟩
  | some a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; exact iha sh ρ hol hsh hc hcap ha hρ
  | ite c a b ihc iha ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hc0 : evalExprCk lc ol sh c with _ | _ <;>
        rcases ha : evalExprCk lc ol sh a with _ | sa <;>
        rcases hb : evalExprCk lc ol sh b with _ | sb <;> simp [evalExprCk, hc0, ha, hb] at he
      cases he
      have hfc := (ihc sh ρ hol hsh hc hcap.1 hc0 hρ).2
      simp only [Expr.eval, exprFitsW]
      split
      · obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.2.1 ha hρ
        exact ⟨valCkShift_join_left _ sa sb hva, hfc, hfa⟩
      · obtain ⟨hvb, hfb⟩ := ihb sh ρ hol hsh hc hcap.2.2 hb hρ
        exact ⟨valCkShift_join_right _ sa sb hvb, hfc, hfb⟩
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases he0 : evalExprCk lc ol sh e with _ | se <;> simp [evalExprCk, he0] at he
      have hce : tyCkCapOk t0 se = true := evalExprCk_capOk e sh hc he0
      rcases hn : evalExprCk lc ol sh n with _ | sn <;>
        rcases hs : evalExprCk lc ol (.cons (show TyCk t0 from se) sh) s0 with _ | ss <;> simp [hn, hs] at he
      cases he
      obtain ⟨hve, hfe⟩ := ihe sh ρ hol hsh hc hcap.1 he0 hρ
      simp only [Expr.eval, exprFitsW]
      rcases hx : e.eval ρ with _ | x
      · obtain ⟨hvn, hfn⟩ := ihn sh ρ hol hsh hc hcap.2.1 hn hρ
        exact ⟨valCkShift_join_left _ sn ss hvn, hfe, hfn⟩
      · rw [hx] at hve
        obtain ⟨hvs, hfs⟩ := ihs (.cons (show TyCk t0 from se) sh) (.cons x ρ) hol hsh
          (envCkCapOk_cons hce hc) hcap.2.2 hs ⟨hve, hρ⟩
        exact ⟨valCkShift_join_right _ sn ss hvs, hfe, hfs⟩
  | caseSum e l r ihe ihl ihr =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases he0 : evalExprCk lc ol sh e with _ | se <;> simp [evalExprCk, he0] at he
      have hce := Bool.and_eq_true_iff.1 (evalExprCk_capOk e sh hc he0)
      rcases hl : evalExprCk lc ol (.cons se.1 sh) l with _ | sl <;>
        rcases hr : evalExprCk lc ol (.cons se.2 sh) r with _ | sr <;> simp [hl, hr] at he
      cases he
      obtain ⟨hve, hfe⟩ := ihe sh ρ hol hsh hc hcap.1 he0 hρ
      simp only [Expr.eval, exprFitsW]
      rcases hx : e.eval ρ with x | y
      · rw [hx] at hve
        obtain ⟨hvl, hfl⟩ := ihl (.cons se.1 sh) (.cons x ρ) hol hsh
          (envCkCapOk_cons hce.1 hc) hcap.2.1 hl ⟨hve, hρ⟩
        exact ⟨valCkShift_join_left _ sl sr hvl, hfe, hfl⟩
      · rw [hx] at hve
        obtain ⟨hvr, hfr⟩ := ihr (.cons se.2 sh) (.cons y ρ) hol hsh
          (envCkCapOk_cons hce.2 hc) hcap.2.2 hr ⟨hve, hρ⟩
        exact ⟨valCkShift_join_right _ sl sr hvr, hfe, hfr⟩
  | letE e b ihe ihb =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases he0 : evalExprCk lc ol sh e with _ | se <;> simp [evalExprCk, he0] at he
      obtain ⟨hve, hfe⟩ := ihe sh ρ hol hsh hc hcap.1 he0 hρ
      obtain ⟨hvb, hfb⟩ := ihb (.cons se sh) (.cons (e.eval ρ) ρ) hol hsh
        (envCkCapOk_cons (evalExprCk_capOk e sh hc he0) hc) hcap.2 he ⟨hve, hρ⟩
      exact ⟨hvb, hfe, hfb⟩
  | op o a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      have hca := evalExprCk_capOk a sh hc ha
      have hcs := (evalOpCk_unfold he).2
      obtain ⟨hfd, hfc, hnc⟩ := evalOpCk_flat he
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ
      have hvs := evalOpCk_sound hsum hsh hM0 hlog192 o sa he hca (a.eval ρ) hva
      have hio1 := flat_ty_io_le hsum hsh hlog192 _ sa (a.eval ρ) hfd hca hva
      have hio2 := flat_ty_io_le hsum hsh hlog192 _ s (pqAtomicOps.eval o (a.eval ρ)) hfc hcs hvs
      have hiow : pqAtomicOps.ioW o (a.eval ρ) + 1 ≤ 16 * ((4000000 + 8 * Lq) / 32 + 6) + 2 := by
        unfold Ops.ioW
        have hmul := Nat.mul_le_mul_right ((4000000 + 8 * Lq) / 32 + 6) hnc
        rw [Nat.add_mul] at hmul; omega
      exact ⟨hvs, hfa, valCkShift_valFitsW hsum hsh hB hN hlog192 _ s hcs hvs,
        fits_mono (Nat.mul_le_mul_left (opFitsK * w) hiow) hOpFit⟩
  | @cons _ t0 x l ihx ihl =>
      intro lc ol sh s ρ sh0 hol hsh hc hcap he hρ
      rcases hx : evalExprCk lc ol sh x with _ | sx <;>
        rcases hl : evalExprCk lc ol sh l with _ | sl <;> simp [evalExprCk, hx, hl] at he
      obtain ⟨⟨hrcap, _⟩, rfl⟩ := he
      obtain ⟨hvx, hfx⟩ := ihx sh ρ hol hsh hc hcap.1 hx hρ
      obtain ⟨hvl, hfl⟩ := ihl sh ρ hol hsh hc hcap.2 hl hρ
      have hlen : (l.eval ρ).length + 1 ≤ (sl.1.inc 1).eval M0 Mst H Lq + sh0 := by
        have := hvl.1; dsimp only [LN.inc, LN.eval] at *; omega
      refine ⟨⟨hlen, fun y hy => ?_⟩, hfx, hfl,
        fits_mono (le_trans hlen (LN.eval_le_cap_shift hrcap hsh Mst H Lq)) hN⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact valCkShift_join_left t0 (tyCkNormLq t0 sx) sl.2 (valCkShift_normLq hsum t0 sx hvx)
      · exact valCkShift_join_right t0 (tyCkNormLq t0 sx) sl.2 (hvl.2 y hy')
  | take n l ihn ihl =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hn : evalExprCk lc ol sh n with _ | _ <;>
        rcases hl : evalExprCk lc ol sh l with _ | sl <;> simp [evalExprCk, hn, hl] at he
      cases he
      obtain ⟨_, hfn⟩ := ihn sh ρ hol hsh hc hcap.1 hn hρ
      obtain ⟨hvl, hfl⟩ := ihl sh ρ hol hsh hc hcap.2 hl hρ
      exact ⟨⟨le_trans (List.length_take_le' _ _) hvl.1,
        fun y hy => hvl.2 y (List.mem_of_mem_take hy)⟩, hfn, hfl⟩
  | @appendL _ t0 K a b iha ihb =>
      intro lc ol sh s ρ sh0 hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he; split_ifs at he with h1
      have rfl0 := hol (Bool.eq_false_iff.2 h1); subst rfl0
      rcases ha : evalExprCk lc false sh a with _ | sa <;>
        rcases hb : evalExprCk lc false sh b with _ | sb <;> simp [ha, hb] at he
      cases he
      obtain ⟨hva, hfa⟩ := iha sh ρ (fun _ => rfl) hsh hc hcap.2.1 ha hρ
      obtain ⟨hvb, hfb⟩ := ihb sh ρ (fun _ => rfl) hsh hc hcap.2.2 hb hρ
      have hKM0 : K ≤ M0 := hcap.1
      have hlen : ((a.eval ρ ++ b.eval ρ).take K).length ≤ LN.lit0.eval M0 Mst H Lq + 0 := by
        have h1' := List.length_take_le K (a.eval ρ ++ b.eval ρ)
        dsimp only [LN.lit0, LN.eval]; omega
      refine ⟨⟨hlen, fun y hy => ?_⟩, fitM0 hKM0, hfa, hfb⟩
      rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy' | hy'
      · exact valCkShift_join_left t0 sa.2 sb.2 (hva.2 y hy')
      · exact valCkShift_join_right t0 sa.2 sb.2 (hvb.2 y hy')
  | @findB _ t0 K l p ihl ihp =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk lc ol sh l with _ | sl <;> simp [evalExprCk, hl] at he
      rcases hp : evalExprCk lc ol (.cons sl.2 sh) p with _ | _ <;> simp [hp] at he
      subst he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := ihl sh ρ hol hsh hc hcap.2.1 hl hρ
      refine ⟨?_, fitM0 hcap.1, hfl, fun x hx =>
        (ihp (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hp ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).2⟩
      simp only [Expr.eval]
      rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
      · trivial
      · exact hvl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | anyB K l p ihl ihp =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk lc ol sh l with _ | sl <;> simp [evalExprCk, hl] at he
      rcases hp : evalExprCk lc ol (.cons sl.2 sh) p with _ | _ <;> simp [hp] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := ihl sh ρ hol hsh hc hcap.2.1 hl hρ
      exact ⟨trivial, fitM0 hcap.1, hfl, fun x hx =>
        (ihp (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hp ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | mapB K l f ihl ihf =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hl : evalExprCk lc ol sh l with _ | sl <;> simp [evalExprCk, hl] at he
      obtain ⟨sf, hf, rfl⟩ := he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      obtain ⟨hvl, hfl⟩ := ihl sh ρ hol hsh hc hcap.2.1 hl hρ
      have hstep := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihf (.cons sl.2 sh) (.cons x ρ) hol hsh (envCkCapOk_cons hcl.2 hc)
          hcap.2.2 hf ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩
      refine ⟨⟨by simp only [Expr.eval, List.length_map]; exact le_trans (List.length_take_le' _ _) hvl.1, ?_⟩,
        fitM0 hcap.1, hfl, fun x hx => (hstep x hx).2⟩
      simp only [Expr.eval, List.mem_map]; rintro y ⟨x, hx, rfl⟩; exact (hstep x hx).1
  | @foldrB _ t0 u0 K l z f ihl ihz ihf =>
      intro lc ol sh s ρ sh0 hol hsh hc hcap he hρ
      dsimp only [evalExprCk] at he; split_ifs at he with h1
      have rfl0 := hol (Bool.eq_false_iff.2 h1); subst rfl0
      rcases hl : evalExprCk lc false sh l with _ | sl <;>
        rcases hz : evalExprCk lc false sh z with _ | sz <;> simp [hl, hz] at he
      rcases hf1 : evalExprCk true true (.cons sl.2 (.cons sz sh)) f with _ | s1 <;> simp [hf1] at he
      set inv := tyCkJoin u0 sz s1
      rcases hf2 : evalExprCk true true (.cons sl.2 (.cons inv sh)) f with _ | s2 <;> simp [hf2] at he
      have hcl := Bool.and_eq_true_iff.1 (evalExprCk_capOk l sh hc hl)
      have hcz := evalExprCk_capOk z sh hc hz
      have hcinv := tyCkCapOk_join u0 sz s1 hcz
        (evalExprCk_capOk f (.cons _ (.cons _ sh)) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcz hc)) hf1)
      obtain ⟨hvl, hfl⟩ := ihl sh ρ (fun _ => rfl) hsh hc hcap.2.1 hl hρ
      obtain ⟨hvz0, hfz⟩ := ihz sh ρ (fun _ => rfl) hsh hc hcap.2.2.1 hz hρ
      have hvz : ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 u0 inv (z.eval ρ) :=
        valCkShift_join_left u0 sz s1 hvz0
      split_ifs at he with hlenH hst1 hst2 <;> simp at he
      · subst he
        have hstB := hst1.1
        have hlen_le_H : ((l.eval ρ).take K).length ≤ H := by
          have h1' : ((l.eval ρ).take K).length ≤ sl.1.eval M0 Mst H Lq + 0 :=
            le_trans (List.length_take_le' K (l.eval ρ)) hvl.1
          have h2' := LN.eval_le_of_leB hlenH M0 Mst H Lq
          dsimp only [LN.eval] at h1' h2'; omega
        have hfold : ∀ (ys : List t0.denote), ys.length ≤ H →
            (∀ x ∈ ys, ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t0 sl.2 x) →
            ValCkShift L1 L2 L3 L4 M0 Mst H Lq (2 * ys.length) u0 inv
              (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) := by
          intro ys; induction ys with
          | nil => intros; exact hvz
          | cons y ys ih =>
              intro hyl hys
              have hacc := ih (by simp at hyl; omega) (fun x hx => hys x (List.mem_cons_of_mem y hx))
              have hy := valCkShift_mono_sh (Nat.zero_le (2 * ys.length)) t0 sl.2 (hys y List.mem_cons_self)
              have hρ' := envCkShift_mono_sh (Nat.zero_le (2 * ys.length)) sh ρ hρ
              have hsh' : 2 * ys.length ≤ M0 := by simp at hyl; omega
              let acc0 := ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
              have hv2 := (ihf (.cons sl.2 (.cons inv sh)) (.cons y (.cons acc0 ρ)) (by intro h; nomatch h)
                hsh' (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
                hcap.2.2.2 hf2 (And.intro hy (And.intro hacc hρ'))).1
              simpa only [List.length_cons, List.foldr_cons] using valCkShift_stepHB u0 inv s2 hstB hv2
        refine ⟨valCkShift_to_incH hlen_le_H u0 inv
            (hfold ((l.eval ρ).take K) hlen_le_H (fun x hx => hvl.2 x (List.mem_of_mem_take hx))),
          fitM0 hcap.1, hfl, hfz, fun j x hx => ?_⟩
        have hxMem := List.mem_of_getElem? hx
        have hdlen : (((l.eval ρ).take K).drop (j + 1)).length < H :=
          lt_of_lt_of_le (by
            have hj : j < ((l.eval ρ).take K).length := (List.getElem?_eq_some_iff.1 hx).1
            simp only [List.length_drop]; omega) hlen_le_H
        let accJ := (((l.eval ρ).take K).drop (j + 1)).foldr
          (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
        let shJ := 2 * (((l.eval ρ).take K).drop (j + 1)).length
        have hacc : ValCkShift L1 L2 L3 L4 M0 Mst H Lq shJ u0 inv accJ :=
          hfold (((l.eval ρ).take K).drop (j + 1)) (Nat.le_of_lt hdlen)
            (fun y hy => hvl.2 y (List.mem_of_mem_take (List.mem_of_mem_drop hy)))
        have hy := valCkShift_mono_sh (Nat.zero_le shJ) t0 sl.2 (hvl.2 x (List.mem_of_mem_take hxMem))
        have hρ' := envCkShift_mono_sh (Nat.zero_le shJ) sh ρ hρ
        exact (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons accJ ρ)) (by intro h; nomatch h)
          (by omega) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
          hcap.2.2.2 hf2 (And.intro hy (And.intro hacc hρ'))).2
      · subst he
        have hstB := hst2.1
        have hKM0 : K ≤ M0 := hcap.1
        have hlen_le_M0 : ((l.eval ρ).take K).length ≤ M0 :=
          le_trans (List.length_take_le K (l.eval ρ)) hKM0
        have hfold : ∀ (ys : List t0.denote), ys.length ≤ M0 →
            (∀ x ∈ ys, ValCkShift L1 L2 L3 L4 M0 Mst H Lq 0 t0 sl.2 x) →
            ValCkShift L1 L2 L3 L4 M0 Mst H Lq (1 * ys.length) u0 inv
              (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) := by
          intro ys; induction ys with
          | nil => intros; exact hvz
          | cons y ys ih =>
              intro hyl hys
              have hacc := ih (by simp at hyl; omega) (fun x hx => hys x (List.mem_cons_of_mem y hx))
              have hy := valCkShift_mono_sh (Nat.zero_le (1 * ys.length)) t0 sl.2 (hys y List.mem_cons_self)
              have hρ' := envCkShift_mono_sh (Nat.zero_le (1 * ys.length)) sh ρ hρ
              have hsh' : 1 * ys.length ≤ M0 := by simp at hyl; omega
              let acc0 := ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
              have hv2 := (ihf (.cons sl.2 (.cons inv sh)) (.cons y (.cons acc0 ρ)) (by intro h; nomatch h)
                hsh' (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
                hcap.2.2.2 hf2 (And.intro hy (And.intro hacc hρ'))).1
              simpa only [List.length_cons, List.foldr_cons] using valCkShift_stepHB u0 inv s2 hstB hv2
        refine ⟨valCkShift_to_incM0 hlen_le_M0 u0 inv
            (hfold ((l.eval ρ).take K) hlen_le_M0 (fun x hx => hvl.2 x (List.mem_of_mem_take hx))),
          fitM0 hcap.1, hfl, hfz, fun j x hx => ?_⟩
        have hxMem := List.mem_of_getElem? hx
        have hdlen : (((l.eval ρ).take K).drop (j + 1)).length < M0 :=
          lt_of_lt_of_le (by
            have hj : j < ((l.eval ρ).take K).length := (List.getElem?_eq_some_iff.1 hx).1
            simp only [List.length_drop]; omega) hlen_le_M0
        let accJ := (((l.eval ρ).take K).drop (j + 1)).foldr
          (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
        let shJ := 1 * (((l.eval ρ).take K).drop (j + 1)).length
        have hacc : ValCkShift L1 L2 L3 L4 M0 Mst H Lq shJ u0 inv accJ :=
          hfold (((l.eval ρ).take K).drop (j + 1)) (Nat.le_of_lt hdlen)
            (fun y hy => hvl.2 y (List.mem_of_mem_take (List.mem_of_mem_drop hy)))
        have hy := valCkShift_mono_sh (Nat.zero_le shJ) t0 sl.2 (hvl.2 x (List.mem_of_mem_take hxMem))
        have hρ' := envCkShift_mono_sh (Nat.zero_le shJ) sh ρ hρ
        exact (ihf (.cons sl.2 (.cons inv sh)) (.cons x (.cons accJ ρ)) (by intro h; nomatch h)
          (by omega) (envCkCapOk_cons hcl.2 (envCkCapOk_cons hcinv hc))
          hcap.2.2.2 hf2 (And.intro hy (And.intro hacc hρ'))).2
  | tconst a iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, ha] at he
      cases he; obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap ha hρ
      exact ⟨fun _ => hva, hfa⟩
  | tget m i ihm ihi =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hm : evalExprCk lc ol sh m with _ | sm <;>
        rcases hi : evalExprCk lc ol sh i with _ | _ <;> simp [evalExprCk, hm, hi] at he
      cases he
      obtain ⟨hvm, hfm⟩ := ihm sh ρ hol hsh hc hcap.1 hm hρ
      exact ⟨hvm (i.eval ρ), hfm, (ihi sh ρ hol hsh hc hcap.2 hi hρ).2⟩
  | @tset _ t0 m i a ihm ihi iha =>
      intro lc ol sh s ρ _ hol hsh hc hcap he hρ
      rcases hm : evalExprCk lc ol sh m with _ | sm <;>
        rcases hi : evalExprCk lc ol sh i with _ | _ <;>
        rcases ha : evalExprCk lc ol sh a with _ | sa <;> simp [evalExprCk, hm, hi, ha] at he
      obtain ⟨_, rfl⟩ := he
      obtain ⟨hvm, hfm⟩ := ihm sh ρ hol hsh hc hcap.1 hm hρ
      obtain ⟨_, hfi⟩ := ihi sh ρ hol hsh hc hcap.2.1 hi hρ
      obtain ⟨hva, hfa⟩ := iha sh ρ hol hsh hc hcap.2.2 ha hρ
      refine ⟨fun j => ?_, hfm, hfi, hfa⟩
      simp only [Expr.eval]; split
      · exact valCkShift_join_right t0 sm (tyCkNormLq t0 sa) (valCkShift_normLq hsum t0 sa hva)
      · exact valCkShift_join_left t0 sm (tyCkNormLq t0 sa) (hvm j)

end Evaluators

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2
