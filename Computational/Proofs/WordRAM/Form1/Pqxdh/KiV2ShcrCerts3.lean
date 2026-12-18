/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import

/-!
# Split Kernel-Reduced `evalCompDXG` Certificates (`KiV2ShcrCerts3`)

Untrusted proof module (`std3` axioms only). Isolates `cert_roArm2`, `cert_tryPause`,
`cert_resume`, and `cert_finish` so `PqCanonKiShcrCerts` stays `<= 60s` and `< 4.5 GB` RSS.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy pauseTy)
open _root_.ReductionDsl (AtomicPureOp Comp Expr PTag Ty Var pqAtomicOps pqAtomicSig pqPrimIface)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open SignalPqxdh.AtomicLift (compRename embedCtx embedTy embedVar exprRename liftRen mapComp
  tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (runAt3 runAt6 shcrActiveGenSpkLeg shcrKindFinishC shcrRevSessLeg shcrTestLeg)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrKindResumeCH)
open AuthMkSimDynXEval (BLin BShp DXRes EnvBShp FuelPoly LoopCapTag evalCompDXG evalExprDXG
  natAdd natJoin natLe natMulK)
open AuthMkSimDynXHooks (auMkOpFuel auMkOpH auMkOutShp bcapS capShp eqFuel ltFuel)
open AuthCkSimStepDynXCore (auCkSOut bcapQCk)
open CanonComp (mapQueryComp tightWidths)
open CanonCompWidenX (canonAuthPTagQueryG wdX widenPBEX widenSigDomG)
open PqCanonKiShcrCerts (CC CCtx CTy bytesBot canonX certPairOK certPairOK_congr_cXP csResume
  csTryPause erase_resume2G erase_roArm2G kiHonestCH kiHonestQOut kiPauseShp kiQFuel kiQOut kiRawCH
  kiS0 legCertOK legCertOK_congr polyFin polyLe polyResume polyRo polyTryPause resume2G roArm2G
  rShpHon rShpRaw stShpHon stShpRaw tryPauseBody)
open WireIso (pqPrimToAuthC)

local elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← g.getType
  let some (_, _, rhs) := tgt.eq? | throwError "krfl expects an equality"
  let rhsTy ← Lean.Meta.inferType rhs
  let lvl ← Lean.Meta.getLevel rhsTy
  g.assign (Lean.mkApp2 (.const ``Eq.refl [lvl]) rhsTy rhs)

section FastDXEval

private def optB {α β : Type} (x : Option α) (f : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => f a

private def bIf {α : Type} (c : Bool) (t e : α) : α :=
  match c with
  | true => t
  | false => e

private theorem optB_eq_bind {α β : Type} {x y : Option α} (hxy : x = y)
    {f g : α → Option β} (hfg : ∀ a, f a = g a) :
    optB x f = Option.bind y g := by
  subst hxy; cases x with | none => rfl | some a => exact hfg a

private theorem optB_congr {α β : Type} {x y : Option α} (hxy : x = y)
    {f g : α → Option β} (hfg : ∀ a, f a = g a) :
    optB x f = optB y g := by
  subst hxy; cases x with | none => rfl | some a => exact hfg a

private def fMax (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b
  | false => a

private theorem fMax_eq (a b : ℕ) : fMax a b = Nat.max a b := by
  unfold fMax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h]; exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

private def fBLinAdd (a b : BLin) : BLin := ⟨Nat.add a.c b.c, Nat.add a.kq b.kq⟩

private def fBLinMax (a b : BLin) : BLin := ⟨fMax a.c b.c, fMax a.kq b.kq⟩
private theorem fBLinMax_eq (a b : BLin) : fBLinMax a b = a.max b := by
  unfold fBLinMax BLin.max; simp only [fMax_eq]

private def fBLinLe (a b : BLin) : Bool :=
  match Nat.ble a.c b.c with
  | true => Nat.ble a.kq b.kq
  | false => false

private theorem fBLinLe_eq (a b : BLin) : fBLinLe a b = a.le b := by
  unfold fBLinLe BLin.le
  by_cases h1 : a.c ≤ b.c
  · rw [Nat.ble_eq.mpr h1, decide_eq_true h1, Bool.true_and]
    by_cases h2 : a.kq ≤ b.kq
    · rw [Nat.ble_eq.mpr h2, decide_eq_true h2]
    · have hf : Nat.ble a.kq b.kq = false := by
        cases hb : Nat.ble a.kq b.kq; rfl; exact absurd (Nat.ble_eq.mp hb) h2
      rw [hf, decide_eq_false h2]
  · have hf : Nat.ble a.c b.c = false := by
      cases hb : Nat.ble a.c b.c; rfl; exact absurd (Nat.ble_eq.mp hb) h1
    rw [hf, decide_eq_false h1, Bool.false_and]

private def fBLinPick (a b : BLin) : BLin :=
  match Nat.ble (Nat.add a.kq 1) b.kq with
  | true => a
  | false =>
    match Nat.ble (Nat.add b.kq 1) a.kq with
    | true => b
    | false =>
      match Nat.ble a.c b.c with
      | true => a
      | false => b

private theorem fBLinPick_eq (a b : BLin) : fBLinPick a b = AuthMkSimDynXHooks.BLin.pick a b := by
  unfold fBLinPick AuthMkSimDynXHooks.BLin.pick
  by_cases h1 : a.kq < b.kq
  · have hb : Nat.ble (Nat.add a.kq 1) b.kq = true := Nat.ble_eq.mpr h1
    simp only [hb, h1, ↓reduceIte]
  · have hf1 : Nat.ble (Nat.add a.kq 1) b.kq = false := by
      cases hb : Nat.ble (Nat.add a.kq 1) b.kq; rfl; exact absurd (Nat.ble_eq.mp hb) h1
    simp only [hf1, h1, ↓reduceIte]
    by_cases h2 : b.kq < a.kq
    · have hb : Nat.ble (Nat.add b.kq 1) a.kq = true := Nat.ble_eq.mpr h2
      simp only [hb, h2, ↓reduceIte]
    · have hf2 : Nat.ble (Nat.add b.kq 1) a.kq = false := by
        cases hb : Nat.ble (Nat.add b.kq 1) a.kq; rfl; exact absurd (Nat.ble_eq.mp hb) h2
      simp only [hf2, h2, ↓reduceIte]
      by_cases h3 : a.c ≤ b.c
      · simp only [Nat.ble_eq.mpr h3, h3, ↓reduceIte]
      · have hf3 : Nat.ble a.c b.c = false := by
          cases hb : Nat.ble a.c b.c; rfl; exact absurd (Nat.ble_eq.mp hb) h3
        simp only [hf3, h3, ↓reduceIte]

private def fNatAdd : Option BLin → Option BLin → Option BLin
  | some a, some b => some (fBLinAdd a b)
  | _, _ => none

private theorem fNatAdd_eq (a b : Option BLin) : fNatAdd a b = natAdd a b := by
  cases a <;> cases b <;> rfl

private def fNatMulK (k : ℕ) : Option BLin → Option BLin
  | some a => some ⟨Nat.mul k a.c, Nat.mul k a.kq⟩
  | none => none

private theorem fNatMulK_eq (k : ℕ) (a : Option BLin) : fNatMulK k a = natMulK k a := by
  cases a <;> rfl

private def fNatJoin : Option BLin → Option BLin → Option BLin
  | some a, some b => some (fBLinMax a b)
  | _, _ => none

private theorem fNatJoin_eq (a b : Option BLin) : fNatJoin a b = natJoin a b := by
  cases a <;> cases b <;> simp only [fNatJoin, natJoin, fBLinMax_eq]

private def fNatLe : Option BLin → Option BLin → Bool
  | _, none => true
  | some a, some b => fBLinLe a b
  | none, some _ => false

private theorem fNatLe_eq (a b : Option BLin) : fNatLe a b = natLe a b := by
  cases a <;> cases b <;> simp only [fNatLe, natLe, fBLinLe_eq]

private def fBShpJoin : (t : CTy) → BShp t → BShp t → BShp t
  | .base _, a, b => fBLinMax a b
  | .nat, a, b => fNatJoin a b
  | .prod t u, a, b => (fBShpJoin t a.1 b.1, fBShpJoin u a.2 b.2)
  | .sum t u, a, b => (fBShpJoin t a.1 b.1, fBShpJoin u a.2 b.2)
  | .opt t, a, b => fBShpJoin t a b
  | .list t, a, b => fBShpJoin t a b
  | .tbl t, a, b => fBShpJoin t a b
  | .unit, _, _ => ()
  | .bool, _, _ => ()

private theorem fBShpJoin_eq (t : CTy) (a b : BShp t) : fBShpJoin t a b = BShp.join t a b := by
  induction t with
  | base _ => exact fBLinMax_eq a b
  | nat => exact fNatJoin_eq a b
  | prod t u iht ihu => exact Prod.ext (iht a.1 b.1) (ihu a.2 b.2)
  | sum t u iht ihu => exact Prod.ext (iht a.1 b.1) (ihu a.2 b.2)
  | opt _ ih | list _ ih | tbl _ ih => exact ih a b
  | unit | bool => rfl

private def fBShpLe : (t : CTy) → BShp t → BShp t → Bool
  | .base _, a, b => fBLinLe a b
  | .nat, a, b => fNatLe a b
  | .prod t u, a, b => match fBShpLe t a.1 b.1 with | true => fBShpLe u a.2 b.2 | false => false
  | .sum t u, a, b => match fBShpLe t a.1 b.1 with | true => fBShpLe u a.2 b.2 | false => false
  | .opt t, a, b => fBShpLe t a b
  | .list t, a, b => fBShpLe t a b
  | .tbl t, a, b => fBShpLe t a b
  | .unit, _, _ => true
  | .bool, _, _ => true

private theorem fBShpLe_eq (t : CTy) (a b : BShp t) : fBShpLe t a b = BShp.le t a b := by
  induction t with
  | base _ => exact fBLinLe_eq a b
  | nat => exact fNatLe_eq a b
  | prod t u iht ihu =>
      simp only [fBShpLe, BShp.le, iht, ihu]
      cases BShp.le t a.1 b.1 <;> rfl
  | sum t u iht ihu =>
      simp only [fBShpLe, BShp.le, iht, ihu]
      cases BShp.le t a.1 b.1 <;> rfl
  | opt _ ih | list _ ih | tbl _ ih => exact ih a b
  | unit | bool => rfl

private def fFuelAdd (p q : FuelPoly) : FuelPoly :=
  ⟨Nat.add p.c q.c, Nat.add p.kOn q.kOn, Nat.add p.kOn2 q.kOn2, Nat.add p.kDh q.kDh,
   Nat.add p.kDh2 q.kDh2, Nat.add p.kRo q.kRo, Nat.add p.kH q.kH, Nat.add p.kL q.kL,
   Nat.add p.kHL q.kHL, Nat.add p.kOnL q.kOnL, Nat.add p.kDhL q.kDhL⟩

private theorem fFuelAdd_eq (p q : FuelPoly) : fFuelAdd p q = p.add q := rfl

private theorem fFuelAdd_zero_right (p : FuelPoly) : fFuelAdd p FuelPoly.zero = p := by
  cases p; rfl

private theorem fFuelAdd_zero_left (p : FuelPoly) : fFuelAdd FuelPoly.zero p = p := by
  rw [fFuelAdd_eq]; cases p; simp only [FuelPoly.add, FuelPoly.zero, Nat.zero_add]

private theorem fFuelAdd_assoc (a b c : FuelPoly) :
    fFuelAdd (fFuelAdd a b) c = fFuelAdd a (fFuelAdd b c) := by
  simp only [fFuelAdd_eq]; cases a; cases b; cases c; simp only [FuelPoly.add, Nat.add_assoc]

private def fFuelMax (p q : FuelPoly) : FuelPoly :=
  ⟨fMax p.c q.c, fMax p.kOn q.kOn, fMax p.kOn2 q.kOn2, fMax p.kDh q.kDh,
   fMax p.kDh2 q.kDh2, fMax p.kRo q.kRo, fMax p.kH q.kH, fMax p.kL q.kL,
   fMax p.kHL q.kHL, fMax p.kOnL q.kOnL, fMax p.kDhL q.kDhL⟩

private theorem fFuelMax_eq (p q : FuelPoly) : fFuelMax p q = p.max q := by
  unfold fFuelMax FuelPoly.max; simp only [fMax_eq]

private def fFuelSmul (k : ℕ) (p : FuelPoly) : FuelPoly :=
  ⟨Nat.mul k p.c, Nat.mul k p.kOn, Nat.mul k p.kOn2, Nat.mul k p.kDh,
   Nat.mul k p.kDh2, Nat.mul k p.kRo, Nat.mul k p.kH, Nat.mul k p.kL,
   Nat.mul k p.kHL, Nat.mul k p.kOnL, Nat.mul k p.kDhL⟩

private def fFuelMulTag : LoopCapTag → FuelPoly → Option FuelPoly
  | .const k, p => some (fFuelSmul k p)
  | .kOn, p =>
      match Nat.beq p.kOn2 0 with
      | false => none
      | true => match Nat.beq p.kDh 0 with
        | false => none
        | true => match Nat.beq p.kDh2 0 with
          | false => none
          | true => match Nat.beq p.kRo 0 with
            | false => none
            | true => match Nat.beq p.kH 0 with
              | false => none
              | true => match Nat.beq p.kHL 0 with
                | false => none
                | true => match Nat.beq p.kOnL 0 with
                  | false => none
                  | true => match Nat.beq p.kDhL 0 with
                    | false => none
                    | true => some ⟨0, p.c, p.kOn, 0, 0, 0, 0, 0, 0, p.kL, 0⟩
  | .kDh, p =>
      match Nat.beq p.kOn 0 with
      | false => none
      | true => match Nat.beq p.kOn2 0 with
        | false => none
        | true => match Nat.beq p.kDh2 0 with
          | false => none
          | true => match Nat.beq p.kRo 0 with
            | false => none
            | true => match Nat.beq p.kH 0 with
              | false => none
              | true => match Nat.beq p.kHL 0 with
                | false => none
                | true => match Nat.beq p.kOnL 0 with
                  | false => none
                  | true => match Nat.beq p.kDhL 0 with
                    | false => none
                    | true => some ⟨0, 0, 0, p.c, p.kDh, 0, 0, 0, 0, 0, p.kL⟩
  | .kDh4, p =>
      match Nat.beq p.kOn 0 with
      | false => none
      | true => match Nat.beq p.kOn2 0 with
        | false => none
        | true => match Nat.beq p.kDh2 0 with
          | false => none
          | true => match Nat.beq p.kRo 0 with
            | false => none
            | true => match Nat.beq p.kH 0 with
              | false => none
              | true => match Nat.beq p.kHL 0 with
                | false => none
                | true => match Nat.beq p.kOnL 0 with
                  | false => none
                  | true => match Nat.beq p.kDhL 0 with
                    | false => none
                    | true => some ⟨0, 0, 0, Nat.mul 4 p.c, Nat.mul 4 p.kDh, 0, 0, 0, 0, 0, Nat.mul 4 p.kL⟩
  | .kRo, p =>
      match Nat.beq p.kOn 0 with
      | false => none
      | true => match Nat.beq p.kOn2 0 with
        | false => none
        | true => match Nat.beq p.kDh 0 with
          | false => none
          | true => match Nat.beq p.kDh2 0 with
            | false => none
            | true => match Nat.beq p.kRo 0 with
              | false => none
              | true => match Nat.beq p.kH 0 with
                | false => none
                | true => match Nat.beq p.kL 0 with
                  | false => none
                  | true => match Nat.beq p.kHL 0 with
                    | false => none
                    | true => match Nat.beq p.kOnL 0 with
                      | false => none
                      | true => match Nat.beq p.kDhL 0 with
                        | false => none
                        | true => some ⟨0, 0, 0, 0, 0, p.c, 0, 0, 0, 0, 0⟩
  | .hCap, p =>
      match Nat.beq p.kOn 0 with
      | false => none
      | true => match Nat.beq p.kOn2 0 with
        | false => none
        | true => match Nat.beq p.kDh 0 with
          | false => none
          | true => match Nat.beq p.kDh2 0 with
            | false => none
            | true => match Nat.beq p.kRo 0 with
              | false => none
              | true => match Nat.beq p.kH 0 with
                | false => none
                | true => match Nat.beq p.kHL 0 with
                  | false => none
                  | true => match Nat.beq p.kOnL 0 with
                    | false => none
                    | true => match Nat.beq p.kDhL 0 with
                      | false => none
                      | true => some ⟨0, 0, 0, 0, 0, 0, p.c, 0, p.kL, 0, 0⟩

private theorem m_eq_if {α : Type} (b : Bool) (t : Option α) :
    (match b with | false => none | true => t) = (if b = true then t else none) := by
  cases b <;> rfl

private theorem fFuelMulTag_eq (tg : LoopCapTag) (p : FuelPoly) :
    fFuelMulTag tg p = FuelPoly.mulTag tg p := by
  cases tg
  · rfl
  all_goals
    unfold fFuelMulTag FuelPoly.mulTag
    simp only [m_eq_if, BEq.beq, Bool.and_eq_true]
    split_ifs <;> first | rfl | (exfalso; simp_all)

private def fPolyLe (a b : FuelPoly) : Bool :=
  match Nat.ble a.c b.c with
  | false => false
  | true => match Nat.ble a.kOn b.kOn with
    | false => false
    | true => match Nat.ble a.kOn2 b.kOn2 with
      | false => false
      | true => match Nat.ble a.kDh b.kDh with
        | false => false
        | true => match Nat.ble a.kDh2 b.kDh2 with
          | false => false
          | true => match Nat.ble a.kRo b.kRo with
            | false => false
            | true => match Nat.ble a.kH b.kH with
              | false => false
              | true => match Nat.ble a.kL b.kL with
                | false => false
                | true => match Nat.ble a.kHL b.kHL with
                  | false => false
                  | true => match Nat.ble a.kOnL b.kOnL with
                    | false => false
                    | true => Nat.ble a.kDhL b.kDhL

private theorem fPolyLe_eq (a b : FuelPoly) : fPolyLe a b = polyLe a b := by
  unfold fPolyLe polyLe
  cases a.c.ble b.c <;> try rfl
  cases a.kOn.ble b.kOn <;> try rfl
  cases a.kOn2.ble b.kOn2 <;> try rfl
  cases a.kDh.ble b.kDh <;> try rfl
  cases a.kDh2.ble b.kDh2 <;> try rfl
  cases a.kRo.ble b.kRo <;> try rfl
  cases a.kH.ble b.kH <;> try rfl
  cases a.kL.ble b.kL <;> try rfl
  cases a.kHL.ble b.kHL <;> try rfl
  cases a.kOnL.ble b.kOnL <;> rfl

private def fFuelLin (c kL : ℕ) : FuelPoly := ⟨c, 0, 0, 0, 0, 0, 0, kL, 0, 0, 0⟩
private def fFuelConst (c : ℕ) : FuelPoly := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def fBaseIo (s : BLin) : BLin :=
  ⟨Nat.add (Nat.div (Nat.add s.c 31) 32) 1, Nat.div (Nat.add s.kq 31) 32⟩

private def fEqFuel (p : BLin) : FuelPoly :=
  fFuelLin (Nat.mul 139 (Nat.add (Nat.div p.c 64) 2)) (Nat.mul 3 p.kq)

private def fLtFuel (p : BLin) : FuelPoly :=
  fFuelLin (Nat.add (Nat.mul 63 p.c) 86) (Nat.mul 63 p.kq)

private def fGenFuel2 (cost : ℕ) (a b : BLin) : FuelPoly :=
  fFuelLin (Nat.add (Nat.mul 1377 cost) (Nat.mul 1377 (Nat.add a.c b.c))) (Nat.mul 1377 (Nat.add a.kq b.kq))

private def fAuMkOpH : (o : AtomicPureOp) → BShp (pqAtomicOps.dom o) →
    Option (FuelPoly × BShp (pqAtomicOps.cod o))
  | .pbytesLit w v, _ =>
      match Nat.ble v.length 36 with
      | false => none
      | true =>
          let s' : BLin := ⟨v.length, 0⟩
          some (fGenFuel2 (Nat.add w.val v.length) ⟨1, 0⟩ (fBaseIo s'), s')
  | .pbytesCat _ _, s =>
      let s' := fBLinAdd s.1 s.2
      some (fFuelLin (Nat.add (Nat.mul 38 s'.c) 66) (Nat.mul 38 s'.kq), s')
  | .pbytesCons _ _, s =>
      some (fFuelLin (Nat.add (Nat.mul 38 s.c) 66) (Nat.mul 38 s.kq), ⟨Nat.add s.c 1, s.kq⟩)
  | .pbytesWiden _ _, s => some (fFuelConst 6, s)
  | .pbytesToBytes _, s => some (fFuelConst 6, s)
  | .bytesToPbytes w, s => some (fGenFuel2 w.val (fBaseIo s) (fBaseIo s), s)
  | .pbytesTakeK _ k, s =>
      some (fFuelLin (Nat.add (Nat.mul 38 s.c) 66) (Nat.mul 38 s.kq), ⟨k.val, 0⟩)
  | .pbytesTake w, s =>
      match s.1 with
      | none => none
      | some bn =>
          let ia1 : BLin := ⟨Nat.add (Nat.div (Nat.add bn.c 256) 256) 1, Nat.div (Nat.add bn.kq 255) 256⟩
          let ia2 := fBaseIo s.2
          some (fGenFuel2 (Nat.add w.val 1) ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.kq ia2.kq⟩ ia2, s.2)
  | .pbytesDrop _, s => some (fFuelLin (Nat.add (Nat.mul 38 s.2.c) 66) (Nat.mul 38 s.2.kq), s.2)
  | .pbytesLen _, s => some (fFuelConst 13, some s)
  | .pbytesEq _ _, s => some (fEqFuel (fBLinPick s.1 s.2), ())
  | .bytesEq _ _, s => some (fEqFuel (fBLinPick s.1 s.2), ())
  | .bytesLtOp _ _, s => some (fLtFuel (fBLinPick s.1 s.2), ())
  | .pbVarint, s =>
      match s with
      | none => none
      | some b =>
          let s' : BLin := ⟨Nat.add b.c 2, b.kq⟩
          let ia : BLin := ⟨Nat.add (Nat.div (Nat.add b.c 256) 256) 1, Nat.div (Nat.add b.kq 255) 256⟩
          some (fGenFuel2 10 ia (fBaseIo s'), s')
  | .bv256ToPbytes32, _ => some (fFuelConst 1436, ⟨32, 0⟩)
  | .pu32OfNat, _ => some (fFuelConst 16, ⟨0, 0⟩)
  | .pu32Lit _, _ => some (fGenFuel2 1 ⟨1, 0⟩ ⟨1, 0⟩, ⟨0, 0⟩)
  | .pu32ToNat, _ => some (fGenFuel2 32 ⟨1, 0⟩ ⟨16777217, 0⟩, some ⟨4294967295, 0⟩)
  | .pu32Eq, _ => some (fGenFuel2 1 ⟨3, 0⟩ ⟨1, 0⟩, ())
  | o, s => auMkOpH o s

private theorem fAuMkOpH_eq (o : AtomicPureOp) (s : BShp (pqAtomicOps.dom o)) :
    fAuMkOpH o s = auMkOpH o s := by
  cases o with
  | pbytesLit w v =>
      have h : Nat.ble v.length 36 =
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB (.pbytesLit w v) := by
        simp only [Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB, Bool.or_false]
        apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]
      change (match Nat.ble v.length 36 with
        | false => none
        | true => some (fGenFuel2 (Nat.add w.val v.length) ⟨1, 0⟩ (fBaseIo ⟨v.length, 0⟩), ⟨v.length, 0⟩)) =
        auMkOpH (.pbytesLit w v) s
      unfold auMkOpH; rw [← h]
      cases Nat.ble v.length 36 <;> krfl
  | pbytesTake _ => rcases s with ⟨s1, s2⟩; cases s1 <;> krfl
  | pbVarint => cases s <;> krfl
  | pbytesEq _ _ =>
      change some (fEqFuel (fBLinPick s.1 s.2), ()) = some (eqFuel (AuthMkSimDynXHooks.BLin.pick s.1 s.2), ())
      rw [fBLinPick_eq]; rfl
  | bytesEq _ _ =>
      change some (fEqFuel (fBLinPick s.1 s.2), ()) = some (eqFuel (AuthMkSimDynXHooks.BLin.pick s.1 s.2), ())
      rw [fBLinPick_eq]; rfl
  | bytesLtOp _ _ =>
      change some (fLtFuel (fBLinPick s.1 s.2), ()) = some (ltFuel (AuthMkSimDynXHooks.BLin.pick s.1 s.2), ())
      rw [fBLinPick_eq]; rfl
  | _ => krfl

private def fAuCkSOut : (s : pqPrimIface.smp.Samp) → BShp (pqPrimIface.smp.sDom s) →
    Option (FuelPoly × BShp (pqPrimIface.smp.sTy s))
  | .bool, _ => some (fFuelConst 6, ())
  | .index N, _ => some (fFuelConst 6, some ⟨N, 0⟩)
  | .base _, _ => some (fFuelConst 6, (⟨0, 0⟩ : BLin))

private theorem fAuCkSOut_eq (s : pqPrimIface.smp.Samp) (sh : BShp (pqPrimIface.smp.sDom s)) :
    fAuCkSOut s sh = auCkSOut s sh := by
  cases s <;> rfl

private def fWidenCost (k M : ℕ+) (s : BLin) : FuelPoly × BLin :=
  match Nat.beq k.val M.val with
  | true => (FuelPoly.zero, s)
  | false =>
    match Nat.ble (Nat.add k.val 1) M.val with
    | true => (fFuelConst 6, s)
    | false => (fFuelLin (Nat.add (Nat.mul 38 s.c) 66) (Nat.mul 38 s.kq), ⟨M.val, 0⟩)

private theorem evalExprDXG_castPB_widen {Γ : CCtx} {k d M : ℕ+} (h : k + d = M)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ (CanonComp.PBT k)) :
    evalExprDXG auMkOpH cs sh
        (CanonComp.castPB h (.op (O := pqAtomicOps) (.pbytesWiden k d) e)) =
      optB (evalExprDXG auMkOpH cs sh e) fun re =>
        some (fFuelAdd re.1 (fFuelConst 6), re.2.1, re.2.2) := by
  subst h
  dsimp only [CanonComp.castPB, evalExprDXG]
  cases evalExprDXG auMkOpH cs sh e with | none => rfl | some _ => rfl

private theorem evalExprDXG_widenPBEX {Γ : CCtx} (k M : ℕ+)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ (CanonComp.PBT k)) :
    evalExprDXG auMkOpH cs sh (widenPBEX k M e) =
      optB (evalExprDXG auMkOpH cs sh e) fun re =>
        let r := fWidenCost k M re.2.1
        some (fFuelAdd re.1 r.1, r.2, re.2.2) := by
  unfold widenPBEX fWidenCost
  by_cases h : k = M
  · subst h
    have hb : Nat.beq k.val k.val = true := Nat.beq_refl k.val
    simp only [↓reduceDIte, hb, CanonComp.castPB]
    cases evalExprDXG auMkOpH cs sh e with
    | none => rfl
    | some r => exact congrArg (fun p => some (p, r.2.1, r.2.2)) (fFuelAdd_zero_right r.1).symm
  · have hne : k.val ≠ M.val := fun hv => h (Subtype.ext hv)
    have hbf : Nat.beq k.val M.val = false := by
      cases hb : Nat.beq k.val M.val; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne
    by_cases hlt : k.val < M.val
    · have hble : Nat.ble (Nat.add k.val 1) M.val = true := Nat.ble_eq.mpr hlt
      simp only [h, hlt, ↓reduceDIte, hbf, hble]
      exact evalExprDXG_castPB_widen (CanonCompWidenX.k_add_pnatSubX hlt) cs sh e
    · have hble : Nat.ble (Nat.add k.val 1) M.val = false := by
        cases hb : Nat.ble (Nat.add k.val 1) M.val; rfl; exact absurd (Nat.ble_eq.mp hb) hlt
      simp only [h, hlt, ↓reduceDIte, hbf, hble]
      dsimp only [evalExprDXG]
      cases evalExprDXG auMkOpH cs sh e with | none => rfl | some _ => rfl

private def fWidenSigDom (m M : ℕ+) (s : BLin × BLin × BLin) : FuelPoly × (BLin × BLin × BLin) :=
  match Nat.beq m.val M.val with
  | true => (FuelPoly.zero, s)
  | false =>
      let r := fWidenCost m M s.2.1
      (r.1, (s.1, r.2, s.2.2))

private theorem evalExprDXG_widenSigDomG {Γ : CCtx} (m M : ℕ+)
    (cs : List LoopCapTag) (sh : EnvBShp Γ)
    (e : Expr pqAtomicOps Γ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    evalExprDXG auMkOpH cs sh (widenSigDomG wdX m M e) =
      optB (evalExprDXG auMkOpH cs sh e) fun re =>
        let r := fWidenSigDom m M re.2.1
        some (fFuelAdd re.1 r.1, r.2, re.2.2) := by
  unfold widenSigDomG fWidenSigDom
  by_cases h : m = M
  · subst h
    have hb : Nat.beq m.val m.val = true := Nat.beq_refl m.val
    simp only [↓reduceDIte, hb]
    cases evalExprDXG auMkOpH cs sh e with
    | none => rfl
    | some r => exact congrArg (fun p => some (p, r.2.1, r.2.2)) (fFuelAdd_zero_right r.1).symm
  · have hne : m.val ≠ M.val := fun hv => h (Subtype.ext hv)
    have hbf : Nat.beq m.val M.val = false := by
      cases hb : Nat.beq m.val M.val; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne
    simp only [h, ↓reduceDIte, hbf]
    dsimp only [evalExprDXG, wdX]
    cases evalExprDXG auMkOpH cs sh e with
    | none => rfl
    | some r =>
      rcases r with ⟨p, s, cs'⟩
      dsimp only [Option.bind, optB]
      rw [evalExprDXG_widenPBEX]
      dsimp only [evalExprDXG, Option.bind, optB, EnvBShp.get]
      change some (fFuelAdd p (fFuelAdd FuelPoly.zero (fFuelAdd (fFuelAdd FuelPoly.zero (fWidenCost m M s.2.1).1) FuelPoly.zero)),
          (s.1, (fWidenCost m M s.2.1).2, s.2.2), cs') =
        some (fFuelAdd p (fWidenCost m M s.2.1).1, (s.1, (fWidenCost m M s.2.1).2, s.2.2), cs')
      rw [fFuelAdd_zero_left, fFuelAdd_zero_right, fFuelAdd_zero_left]

private def fKiQFuel (bc bkq : ℕ) : FuelPoly :=
  fFuelLin (Nat.add (Nat.add (Nat.add (Nat.mul 49 (Nat.add bc 12)) 8912896) 192) 14306) (Nat.mul 49 bkq)

private def fKiRawQOut : (g : PTag) → BShp (pqPrimIface.dom g) →
    Option (FuelPoly × BShp (pqPrimIface.cod g))
  | .x25519, (a, b) =>
      let bc := Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1)
      let bkq := Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)
      some (fKiQFuel bc bkq, ⟨14563, 0⟩)
  | .x25519Base, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .isCanonical, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ())
  | .pow8, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .sigPkGen, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .sigSign m, s =>
      let r := fWidenSigDom m tightWidths.sig s
      let (a, b, c) := r.2
      let bc := Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.add (Nat.mul 9 b.c) 1) (Nat.add (Nat.mul 9 c.c) 1))
      let bkq := Nat.add (Nat.mul 9 a.kq) (Nat.add (Nat.mul 9 b.kq) (Nat.mul 9 c.kq))
      some (fFuelAdd r.1 (fKiQFuel bc bkq), ⟨14563, 0⟩)
  | .sigVerify m, s =>
      let r := fWidenSigDom m tightWidths.sig s
      let (a, b, c) := r.2
      let bc := Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.add (Nat.mul 9 b.c) 1) (Nat.add (Nat.mul 9 c.c) 1))
      let bkq := Nat.add (Nat.mul 9 a.kq) (Nat.add (Nat.mul 9 b.kq) (Nat.mul 9 c.kq))
      some (fFuelAdd r.1 (fKiQFuel bc bkq), ())
  | .kemKeyGen, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), (⟨14563, 0⟩, ⟨14563, 0⟩))
  | .kemEncaps, (a, b) =>
      let bc := Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1)
      let bkq := Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)
      some (fKiQFuel bc bkq, (⟨14563, 0⟩, ⟨14563, 0⟩))
  | .kemDecaps, (a, b) =>
      let bc := Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1)
      let bkq := Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)
      some (fKiQFuel bc bkq, ⟨14563, 0⟩)
  | .hkdfDerive96 m, s =>
      let r := fWidenCost m tightWidths.hkdf s
      let bc := Nat.add (Nat.mul 9 r.2.c) 1
      let bkq := Nat.mul 9 r.2.kq
      some (fFuelAdd r.1 (fKiQFuel bc bkq), (⟨14563, 0⟩, (⟨14563, 0⟩, ⟨14563, 0⟩)))

private def fKiHonQOut : (g : PTag) → BShp (pqPrimIface.dom g) →
    Option (FuelPoly × BShp (pqPrimIface.cod g))
  | .x25519, _ | .x25519Base, _ | .pow8, _ | .sigPkGen, _ | .kemDecaps, _ => some (FuelPoly.zero, ⟨64, 0⟩)
  | .isCanonical, _ => some (FuelPoly.zero, ())
  | .sigSign m, s => some ((fWidenSigDom m tightWidths.sig s).1, ⟨64, 0⟩)
  | .sigVerify m, s => some ((fWidenSigDom m tightWidths.sig s).1, ())
  | .kemKeyGen, _ => some (FuelPoly.zero, (⟨1568, 0⟩, ⟨3168, 0⟩))
  | .kemEncaps, _ => some (FuelPoly.zero, (⟨32, 0⟩, ⟨1568, 0⟩))
  | .hkdfDerive96 m, s => some ((fWidenCost m tightWidths.hkdf s).1, (⟨64, 0⟩, (⟨64, 0⟩, ⟨64, 0⟩)))

private def fKiRawDirect : (g : PTag) → BShp (pqPrimIface.dom g) →
    Option (FuelPoly × BShp (pqPrimIface.cod g))
  | .x25519, (a, b) => some (fKiQFuel (Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1))
      (Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)), ⟨14563, 0⟩)
  | .x25519Base, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .isCanonical, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ())
  | .pow8, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .sigPkGen, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), ⟨14563, 0⟩)
  | .sigSign _, (a, b, c) => some (fKiQFuel
      (Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.add (Nat.mul 9 b.c) 1) (Nat.add (Nat.mul 9 c.c) 1)))
      (Nat.add (Nat.mul 9 a.kq) (Nat.add (Nat.mul 9 b.kq) (Nat.mul 9 c.kq))), ⟨14563, 0⟩)
  | .sigVerify _, (a, b, c) => some (fKiQFuel
      (Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.add (Nat.mul 9 b.c) 1) (Nat.add (Nat.mul 9 c.c) 1)))
      (Nat.add (Nat.mul 9 a.kq) (Nat.add (Nat.mul 9 b.kq) (Nat.mul 9 c.kq))), ())
  | .kemKeyGen, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq), (⟨14563, 0⟩, ⟨14563, 0⟩))
  | .kemEncaps, (a, b) => some (fKiQFuel (Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1))
      (Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)), (⟨14563, 0⟩, ⟨14563, 0⟩))
  | .kemDecaps, (a, b) => some (fKiQFuel (Nat.add (Nat.add (Nat.mul 9 a.c) 1) (Nat.add (Nat.mul 9 b.c) 1))
      (Nat.add (Nat.mul 9 a.kq) (Nat.mul 9 b.kq)), ⟨14563, 0⟩)
  | .hkdfDerive96 _, a => some (fKiQFuel (Nat.add (Nat.mul 9 a.c) 1) (Nat.mul 9 a.kq),
      (⟨14563, 0⟩, (⟨14563, 0⟩, ⟨14563, 0⟩)))

private theorem kiQOut_inl_eq (g : PTag) (s : BShp (pqPrimIface.dom g)) :
    kiQOut (.inl g) s = fKiRawDirect g s := by
  cases g <;> krfl

private theorem fKiQOut_eq_canon (isRaw : Bool) {Γ : CCtx} (g : PTag)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ (pqPrimIface.dom g)) :
    evalCompDXG auMkOpH (bIf isRaw kiRawCH kiHonestCH) cs sh
      (canonAuthPTagQueryG wdX tightWidths (fun g' e' => Comp.query (I := pqAuthPrimIface) g' e')
        (.inl g) e) =
      optB (evalExprDXG auMkOpH cs sh e) fun re =>
        optB ((bIf isRaw fKiRawQOut fKiHonQOut) g re.2.1) fun ro =>
          some (fFuelAdd re.1 ro.1, ro.2, re.2.2) := by
  cases isRaw
  · cases g
    all_goals
      dsimp only [bIf, canonAuthPTagQueryG, evalCompDXG, wdX, kiHonestCH, kiHonestQOut, fKiHonQOut]
    all_goals try rw [evalExprDXG_widenSigDomG]
    all_goals try rw [evalExprDXG_widenPBEX]
    all_goals
      cases evalExprDXG auMkOpH cs sh e with
      | none => rfl
      | some re =>
        rcases re with ⟨p, s, cs'⟩
        dsimp only [optB, Option.bind]
        rfl
  · cases g
    all_goals
      dsimp only [bIf, canonAuthPTagQueryG, evalCompDXG, wdX, kiRawCH, fKiRawQOut]
    all_goals try rw [evalExprDXG_widenSigDomG]
    all_goals try rw [evalExprDXG_widenPBEX]
    all_goals
      cases evalExprDXG auMkOpH cs sh e with
      | none => rfl
      | some re =>
        rcases re with ⟨p, s, cs'⟩
        dsimp only [optB, Option.bind]
        rw [kiQOut_inl_eq]
        dsimp only [fKiRawDirect, Option.bind]
        first
          | exact congrArg (fun fp => some (fp, _, cs')) (fFuelAdd_assoc _ _ _)
          | rfl

private noncomputable def fEvalExprDX {Γ : CCtx} {t : CTy} (e : Expr pqAtomicOps Γ t) :
    List LoopCapTag → EnvBShp Γ → Option (DXRes t) :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun Γ t _ => List LoopCapTag → EnvBShp Γ → Option (DXRes t))
    (fun v cs sh => some (FuelPoly.zero, sh.get v, cs))
    (fun cs _ => some (FuelPoly.zero, (), cs))
    (fun _ cs _ => some (FuelPoly.zero, (), cs))
    (fun n cs _ => some (FuelPoly.zero, some ⟨n, 0⟩, cs))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, fNatAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, ra.2.1, rb.2.2))
    (fun k _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, fNatMulK k ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (), ra.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun {_ t} _ _ _ fc fa fb cs sh => optB (fc cs sh) fun rc => optB (fa rc.2.2 sh) fun ra =>
      optB (fb ra.2.2 sh) fun rb =>
        some (fFuelAdd rc.1 (fFuelMax ra.1 rb.1), fBShpJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (ra.2.1, rb.2.1), rb.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1.1, ra.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1.2, ra.2.2))
    (fun {_ _ u} _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (ra.2.1, BShp.bot u), ra.2.2))
    (fun {_ t _} _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (BShp.bot t, ra.2.1), ra.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, BShp.bot t, cs))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs cs sh => optB (fe cs sh) fun re => optB (fn re.2.2 sh) fun rn =>
      optB (fs rn.2.2 (.cons re.2.1 sh)) fun rs =>
        some (fFuelAdd re.1 (fFuelMax rn.1 rs.1), fBShpJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr cs sh => optB (fe cs sh) fun re =>
      optB (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      optB (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
        some (fFuelAdd re.1 (fFuelMax rl.1 rr.1), fBShpJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun _ _ fx fb cs sh => optB (fx cs sh) fun rx => optB (fb rx.2.2 (.cons rx.2.1 sh)) fun rb =>
      some (fFuelAdd rx.1 rb.1, rb.2.1, rb.2.2))
    (fun o _ fa cs sh => optB (fa cs sh) fun ra => optB (fAuMkOpH o ra.2.1) fun ro =>
      some (fFuelAdd ra.1 ro.1, ro.2, ra.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, BShp.bot t, cs))
    (fun {_ t} _ _ fx fl cs sh => optB (fx cs sh) fun rx => optB (fl rx.2.2 sh) fun rl =>
      some (fFuelAdd rx.1 rl.1, fBShpJoin t rx.2.1 rl.2.1, rl.2.2))
    (fun _ fl cs sh => optB (fl cs sh) fun rl => some (rl.1, none, rl.2.2))
    (fun _ _ fn fl cs sh => optB (fn cs sh) fun rn => optB (fl rn.2.2 sh) fun rl =>
      some (fFuelAdd rn.1 rl.1, rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, fBShpJoin t ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, rl.2.1, rp.2.2))
    (fun _ _ _ fl fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, (), rp.2.2))
    (fun _ _ _ fl ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (ff rl.2.2 (.cons rl.2.1 sh)) fun rf =>
          optB (fFuelMulTag tg rf.1) fun m => some (fFuelAdd rl.1 m, rf.2.1, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fz rl.2.2 sh) fun rz =>
          optB (ff rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let j := fBShpJoin u rz.2.1 rf0.2.1
          optB (ff rz.2.2 (.cons rl.2.1 (.cons j sh))) fun rf =>
          match fBShpLe u rf.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rf.1) fun m =>
              some (fFuelAdd (fFuelAdd rl.1 rz.1) m, j, rf.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fm fi cs sh => optB (fm cs sh) fun rm => optB (fi rm.2.2 sh) fun ri =>
      some (fFuelAdd rm.1 ri.1, rm.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fa cs sh => optB (fm cs sh) fun rm => optB (fi rm.2.2 sh) fun ri =>
      optB (fa ri.2.2 sh) fun ra =>
        some (fFuelAdd (fFuelAdd rm.1 ri.1) ra.1, fBShpJoin t rm.2.1 ra.2.1, ra.2.2))
    Γ t e

private theorem fEvalExprDX_eq {Γ : CCtx} {t : CTy} (e : Expr pqAtomicOps Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalExprDX e cs sh = evalExprDXG auMkOpH cs sh e := by
  induction e generalizing cs with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb =>
      exact optB_eq_bind (iha cs sh) fun ra => optB_eq_bind (ihb _ sh) fun rb => by
        simp only [fFuelAdd_eq, fNatAdd_eq]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_eq_bind (iha cs sh) fun _ => optB_eq_bind (ihb _ sh) fun _ => rfl
  | mulK k _ ih =>
      exact optB_eq_bind (ih cs sh) fun _ => by simp only [fNatMulK_eq]
  | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih =>
      exact optB_eq_bind (ih cs sh) fun _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_eq_bind (ihc cs sh) fun _ => optB_eq_bind (iha _ sh) fun _ =>
        optB_eq_bind (ihb _ sh) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_eq_bind (ihe cs sh) fun _ => optB_eq_bind (ihn _ sh) fun _ =>
        optB_eq_bind (ihs _ _) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_eq_bind (ihe cs sh) fun _ => optB_eq_bind (ihl _ _) fun _ =>
        optB_eq_bind (ihr _ _) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | letE _ _ ihx ihb =>
      exact optB_eq_bind (ihx cs sh) fun _ => optB_eq_bind (ihb _ _) fun _ => rfl
  | op o _ ih =>
      exact optB_eq_bind (ih cs sh) fun _ => optB_eq_bind (fAuMkOpH_eq o _) fun _ => rfl
  | cons _ _ ihx ihl | appendL _ _ _ ihx ihl =>
      exact optB_eq_bind (ihx cs sh) fun _ => optB_eq_bind (ihl _ sh) fun _ => by
        simp only [fFuelAdd_eq, fBShpJoin_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (ihl cs0 sh) fun _ => optB_eq_bind (ihp _ _) fun _ =>
          optB_eq_bind (fFuelMulTag_eq tg _) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (ihl cs0 sh) fun rl => optB_eq_bind (ihz _ sh) fun rz =>
          optB_eq_bind (ihf _ _) fun rf0 => by
            dsimp only
            rw [fBShpJoin_eq]
            exact optB_eq_bind (ihf _ _) fun rf => by
              rw [fBShpLe_eq]
              cases BShp.le _ rf.2.1 (BShp.join _ rz.2.1 rf0.2.1)
              · rfl
              · exact optB_eq_bind (fFuelMulTag_eq tg _) fun _ => rfl
  | tset _ _ _ ihm ihi iha =>
      exact optB_eq_bind (ihm cs sh) fun _ => optB_eq_bind (ihi _ sh) fun _ =>
        optB_eq_bind (iha _ sh) fun _ => by simp only [fFuelAdd_eq, fBShpJoin_eq]

private noncomputable def fEvalCompDX (isRaw : Bool) {Γ : CCtx} {t : CTy} (c : CC Γ t) :
    List LoopCapTag → EnvBShp Γ → Option (DXRes t) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqPrimIface
    (fun Γ t _ => List LoopCapTag → EnvBShp Γ → Option (DXRes t))
    (fun e cs sh => fEvalExprDX e cs sh)
    (fun _ _ fc fk cs sh => optB (fc cs sh) fun rc => optB (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
      some (fFuelAdd rc.1 rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh => optB (fEvalExprDX b cs sh) fun rb =>
      optB (fc rb.2.2 sh) fun rc => optB (fd rc.2.2 sh) fun rd =>
        some (fFuelAdd rb.1 (fFuelMax rc.1 rd.1), fBShpJoin t rc.2.1 rd.2.1, rd.2.2))
    (fun {_ _ u} e _ _ fn fs cs sh => optB (fEvalExprDX e cs sh) fun re =>
      optB (fn re.2.2 sh) fun rn => optB (fs rn.2.2 (.cons re.2.1 sh)) fun rs =>
        some (fFuelAdd re.1 (fFuelMax rn.1 rs.1), fBShpJoin u rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr cs sh => optB (fEvalExprDX e cs sh) fun re =>
      optB (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      optB (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
        some (fFuelAdd re.1 (fFuelMax rl.1 rr.1), fBShpJoin v rl.2.1 rr.2.1, rr.2.2))
    (fun s e cs sh => optB (fEvalExprDX e cs sh) fun re => optB (fAuCkSOut s re.2.1) fun ro =>
      some (fFuelAdd re.1 ro.1, ro.2, re.2.2))
    (fun g e cs sh => optB (fEvalExprDX e cs sh) fun re =>
      optB ((bIf isRaw fKiRawQOut fKiHonQOut) g re.2.1) fun ro =>
        some (fFuelAdd re.1 ro.1, ro.2, re.2.2))
    (fun {_ t} _ e _ fbd cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX e cs0 sh) fun re =>
          optB (fbd re.2.2 (.cons re.2.1 sh)) fun rb0 =>
          let j := fBShpJoin t re.2.1 rb0.2.1
          optB (fbd re.2.2 (.cons j sh)) fun rb =>
          match fBShpLe t rb.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rb.1) fun m => some (fFuelAdd re.1 m, j, rb.2.2))
    (fun _ l _ fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, rl.2.1, rp.2.2))
    (fun _ l _ fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, (), rp.2.2))
    (fun _ l _ ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX l cs0 sh) fun rl =>
          optB (ff rl.2.2 (.cons rl.2.1 sh)) fun rf =>
          optB (fFuelMulTag tg rf.1) fun m => some (fFuelAdd rl.1 m, rf.2.1, rf.2.2))
    (fun {_ t} _ l _ mk fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fEvalExprDX mk rp.2.2 (.cons rl.2.1 sh)) fun rm =>
          optB (fFuelMulTag tg (fFuelAdd rp.1 rm.1)) fun m =>
            some (fFuelAdd rl.1 m, ((), fBShpJoin t rl.2.1 rm.2.1), rm.2.2))
    (fun {_ _ u} _ l z _ ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalExprDX l cs0 sh) fun rl => optB (fEvalExprDX z rl.2.2 sh) fun rz =>
          optB (ff rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let j := fBShpJoin u rz.2.1 rf0.2.1
          optB (ff rz.2.2 (.cons rl.2.1 (.cons j sh))) fun rf =>
          match fBShpLe u rf.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rf.1) fun m =>
              some (fFuelAdd (fFuelAdd rl.1 rz.1) m, j, rf.2.2))
    Γ t c

private theorem fEvalCompDX_eq (isRaw : Bool) {Γ : CCtx} {t : CTy} (c : CC Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalCompDX isRaw c cs sh =
      evalCompDXG auMkOpH (bIf isRaw kiRawCH kiHonestCH) cs sh (canonX (pqPrimToAuthC c)) := by
  induction c generalizing cs with
  | ret e => exact fEvalExprDX_eq e cs sh
  | bind _ _ ihc ihk =>
      exact optB_eq_bind (ihc cs sh) fun _ => optB_eq_bind (ihk _ _) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_eq_bind (fEvalExprDX_eq b cs sh) fun _ => optB_eq_bind (ihc _ sh) fun _ =>
        optB_eq_bind (ihd _ sh) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optB_eq_bind (fEvalExprDX_eq e cs sh) fun _ => optB_eq_bind (ihn _ sh) fun _ =>
        optB_eq_bind (ihs _ _) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | caseSum e _ _ ihl ihr =>
      exact optB_eq_bind (fEvalExprDX_eq e cs sh) fun _ => optB_eq_bind (ihl _ _) fun _ =>
        optB_eq_bind (ihr _ _) fun _ => by simp only [fFuelAdd_eq, fFuelMax_eq, fBShpJoin_eq]
  | sample s e =>
      have hs : ∀ a, fAuCkSOut s a = (bIf isRaw kiRawCH kiHonestCH).sOut s a := by
        cases isRaw <;> exact fAuCkSOut_eq s
      exact optB_eq_bind (fEvalExprDX_eq e cs sh) fun _ => optB_eq_bind (hs _) fun _ => rfl
  | query g e =>
      dsimp only [fEvalCompDX, pqPrimToAuthC, canonX, mapQueryComp]
      rw [fKiQOut_eq_canon isRaw g cs sh e, fEvalExprDX_eq e cs sh]
  | iter _ e _ ih =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (fEvalExprDX_eq e cs0 sh) fun re => optB_eq_bind (ih _ _) fun rb0 => by
          dsimp only
          rw [fBShpJoin_eq]
          exact optB_eq_bind (ih _ _) fun rb => by
            rw [fBShpLe_eq]
            cases BShp.le _ rb.2.1 (BShp.join _ re.2.1 rb0.2.1)
            · rfl
            · exact optB_eq_bind (fFuelMulTag_eq tg _) fun _ => rfl
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (fEvalExprDX_eq l cs0 sh) fun _ => optB_eq_bind (ih _ _) fun _ =>
          optB_eq_bind (fFuelMulTag_eq tg _) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (fEvalExprDX_eq l cs0 sh) fun _ => optB_eq_bind (ihp _ _) fun _ =>
          optB_eq_bind (fEvalExprDX_eq mk _ _) fun _ =>
            optB_eq_bind (fFuelMulTag_eq tg _) fun _ => by simp only [fFuelAdd_eq, fBShpJoin_eq]
  | foldM _ l z _ ihf =>
      cases cs with
      | nil => rfl
      | cons tg cs0 =>
        exact optB_eq_bind (fEvalExprDX_eq l cs0 sh) fun rl => optB_eq_bind (fEvalExprDX_eq z _ sh) fun rz =>
          optB_eq_bind (ihf _ _) fun rf0 => by
            dsimp only
            rw [fBShpJoin_eq]
            exact optB_eq_bind (ihf _ _) fun rf => by
              rw [fBShpLe_eq]
              cases BShp.le _ rf.2.1 (BShp.join _ rz.2.1 rf0.2.1)
              · rfl
              · exact optB_eq_bind (fFuelMulTag_eq tg _) fun _ => rfl

private def envRen {Γ Δ : CCtx} (ρ : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvBShp Δ) : EnvBShp Γ :=
  match Γ with
  | [] => .nil
  | _ :: _ => .cons (sh.get (ρ .zero)) (envRen (fun v => ρ (.succ v)) sh)

private theorem envRen_get {Γ Δ : CCtx} (ρ : ∀ {a}, Var Γ a → Var Δ a) (sh : EnvBShp Δ)
    {t : CTy} (v : Var Γ t) : (envRen ρ sh).get v = sh.get (ρ v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact ih (fun w => ρ (.succ w))

private theorem envRen_succ {Γ Δ : CCtx} {a : CTy} (ρ : ∀ {b}, Var Γ b → Var Δ b)
    (s : BShp a) (sh : EnvBShp Δ) :
    envRen (fun v => Var.succ (ρ v)) (.cons s sh) = envRen ρ sh := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (EnvBShp.cons _) (ih (fun v => ρ (.succ v)))

private theorem envRen_lift (a : CTy) {Γ Δ : CCtx} (ρ : ∀ {b}, Var Γ b → Var Δ b)
    (s : BShp a) (sh : EnvBShp Δ) :
    envRen (liftRen (u := a) ρ) (.cons s sh) = .cons s (envRen ρ sh) :=
  congrArg (EnvBShp.cons s) (envRen_succ ρ s sh)

private theorem envRen_lift2 {Γ Δ : CCtx} {a b : CTy} (ρ : ∀ {c}, Var Γ c → Var Δ c)
    (s1 : BShp a.list) (s2 : BShp b) (sh : EnvBShp Δ) :
    envRen (liftRen (u := a) (liftRen (u := b) ρ)) (.cons (t := a) s1 (.cons s2 sh)) =
      .cons (t := a) s1 (.cons s2 (envRen ρ sh)) :=
  (envRen_lift a (liftRen (u := b) ρ) s1 (.cons s2 sh)).trans
    (congrArg (EnvBShp.cons (t := a) s1) (envRen_lift b ρ s2 sh))

private theorem envRen_lift_opt {Γ Δ : CCtx} {a : CTy} (ρ : ∀ {b}, Var Γ b → Var Δ b)
    (s : BShp (.opt a)) (sh : EnvBShp Δ) :
    envRen (liftRen (u := a) ρ) (.cons (t := a) s sh) = .cons (t := a) s (envRen ρ sh) :=
  envRen_lift a ρ s sh

private theorem envRen_lift_list {Γ Δ : CCtx} {a : CTy} (ρ : ∀ {b}, Var Γ b → Var Δ b)
    (s : BShp (.list a)) (sh : EnvBShp Δ) :
    envRen (liftRen (u := a) ρ) (.cons (t := a) s sh) = .cons (t := a) s (envRen ρ sh) :=
  envRen_lift a ρ s sh

private theorem fEvalExprDX_rename {Γ Δ : CCtx} {t : CTy} (ρ : ∀ {a}, Var Γ a → Var Δ a)
    (e : Expr pqAtomicOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp Δ) :
    fEvalExprDX (exprRename ρ e) cs sh = fEvalExprDX e cs (envRen ρ sh) := by
  induction e generalizing Δ cs with
  | var v => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (envRen_get ρ sh v).symm
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_congr (iha ρ cs sh) fun _ => optB_congr (ihb ρ _ sh) fun _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | op _ _ ih | len _ ih | tconst _ ih =>
      exact optB_congr (ih ρ cs sh) fun _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_congr (ihc ρ cs sh) fun _ => optB_congr (iha ρ _ sh) fun _ =>
        optB_congr (ihb ρ _ sh) fun _ => rfl
  | caseOpt _ _ s ihe ihn ihs =>
      exact optB_congr (ihe ρ cs sh) fun re => optB_congr (ihn ρ _ sh) fun rn =>
        optB_congr ((ihs (liftRen ρ) rn.2.2 (.cons re.2.1 sh)).trans
          (congrArg (fEvalExprDX s rn.2.2) (envRen_lift_opt ρ re.2.1 sh))) fun _ => rfl
  | caseSum _ l r ihe ihl ihr =>
      exact optB_congr (ihe ρ cs sh) fun re =>
        optB_congr ((ihl (liftRen ρ) re.2.2 (.cons re.2.1.1 sh)).trans
          (congrArg (fEvalExprDX l re.2.2) (envRen_lift _ ρ re.2.1.1 sh))) fun rl =>
        optB_congr ((ihr (liftRen ρ) rl.2.2 (.cons re.2.1.2 sh)).trans
          (congrArg (fEvalExprDX r rl.2.2) (envRen_lift _ ρ re.2.1.2 sh))) fun _ => rfl
  | letE _ b ihx ihb =>
      exact optB_congr (ihx ρ cs sh) fun rx =>
        optB_congr ((ihb (liftRen ρ) rx.2.2 (.cons rx.2.1 sh)).trans
          (congrArg (fEvalExprDX b rx.2.2) (envRen_lift _ ρ rx.2.1 sh))) fun _ => rfl
  | findB _ _ p ihl ihp | anyB _ _ p ihl ihp | mapB _ _ p ihl ihp =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (ihl ρ cs0 sh) fun rl =>
          optB_congr ((ihp (liftRen ρ) rl.2.2 (.cons rl.2.1 sh)).trans
            (congrArg (fEvalExprDX p rl.2.2) (envRen_lift_list ρ rl.2.1 sh))) fun _ => rfl
  | foldrB _ _ _ f ihl ihz ihf =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (ihl ρ cs0 sh) fun rl => optB_congr (ihz ρ rl.2.2 sh) fun rz =>
          optB_congr ((ihf (liftRen (liftRen ρ)) rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))).trans
            (congrArg (fEvalExprDX f rz.2.2) (envRen_lift2 ρ rl.2.1 rz.2.1 sh))) fun rf0 =>
          optB_congr ((ihf (liftRen (liftRen ρ)) rz.2.2 (.cons rl.2.1 (.cons (fBShpJoin _ rz.2.1 rf0.2.1) sh))).trans
            (congrArg (fEvalExprDX f rz.2.2) (envRen_lift2 ρ rl.2.1 (fBShpJoin _ rz.2.1 rf0.2.1) sh))) fun _ => rfl
  | tset _ _ _ ihm ihi iha =>
      exact optB_congr (ihm ρ cs sh) fun _ => optB_congr (ihi ρ _ sh) fun _ =>
        optB_congr (iha ρ _ sh) fun _ => rfl

private theorem fEvalCompDX_rename (isRaw : Bool) {Γ Δ : CCtx} {t : CTy}
    (ρ : ∀ {a}, Var Γ a → Var Δ a) (c : CC Γ t) (cs : List LoopCapTag) (sh : EnvBShp Δ) :
    fEvalCompDX isRaw (compRename ρ c) cs sh = fEvalCompDX isRaw c cs (envRen ρ sh) := by
  induction c generalizing Δ cs with
  | ret e => exact fEvalExprDX_rename ρ e cs sh
  | bind _ k ihc ihk =>
      exact optB_congr (ihc ρ cs sh) fun rc =>
        optB_congr ((ihk (liftRen ρ) rc.2.2 (.cons rc.2.1 sh)).trans
          (congrArg (fEvalCompDX isRaw k rc.2.2) (envRen_lift _ ρ rc.2.1 sh))) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_congr (fEvalExprDX_rename ρ b cs sh) fun _ => optB_congr (ihc ρ _ sh) fun _ =>
        optB_congr (ihd ρ _ sh) fun _ => rfl
  | caseOpt e _ s ihn ihs =>
      exact optB_congr (fEvalExprDX_rename ρ e cs sh) fun re => optB_congr (ihn ρ _ sh) fun rn =>
        optB_congr ((ihs (liftRen ρ) rn.2.2 (.cons re.2.1 sh)).trans
          (congrArg (fEvalCompDX isRaw s rn.2.2) (envRen_lift_opt ρ re.2.1 sh))) fun _ => rfl
  | caseSum e l r ihl ihr =>
      exact optB_congr (fEvalExprDX_rename ρ e cs sh) fun re =>
        optB_congr ((ihl (liftRen ρ) re.2.2 (.cons re.2.1.1 sh)).trans
          (congrArg (fEvalCompDX isRaw l re.2.2) (envRen_lift _ ρ re.2.1.1 sh))) fun rl =>
        optB_congr ((ihr (liftRen ρ) rl.2.2 (.cons re.2.1.2 sh)).trans
          (congrArg (fEvalCompDX isRaw r rl.2.2) (envRen_lift _ ρ re.2.1.2 sh))) fun _ => rfl
  | sample _ e | query _ e =>
      exact optB_congr (fEvalExprDX_rename ρ e cs sh) fun _ => rfl
  | iter _ e bd ih =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalExprDX_rename ρ e cs0 sh) fun re =>
          optB_congr ((ih (liftRen ρ) re.2.2 (.cons re.2.1 sh)).trans
            (congrArg (fEvalCompDX isRaw bd re.2.2) (envRen_lift _ ρ re.2.1 sh))) fun rb0 =>
          optB_congr ((ih (liftRen ρ) re.2.2 (.cons (fBShpJoin _ re.2.1 rb0.2.1) sh)).trans
            (congrArg (fEvalCompDX isRaw bd re.2.2) (envRen_lift _ ρ (fBShpJoin _ re.2.1 rb0.2.1) sh)))
            fun _ => rfl
  | findM _ l p ih | anyM _ l p ih | mapM _ l p ih =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalExprDX_rename ρ l cs0 sh) fun rl =>
          optB_congr ((ih (liftRen ρ) rl.2.2 (.cons rl.2.1 sh)).trans
            (congrArg (fEvalCompDX isRaw p rl.2.2) (envRen_lift_list ρ rl.2.1 sh))) fun _ => rfl
  | consumeFirstM _ l p mk ihp =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalExprDX_rename ρ l cs0 sh) fun rl =>
          optB_congr ((ihp (liftRen ρ) rl.2.2 (.cons rl.2.1 sh)).trans
            (congrArg (fEvalCompDX isRaw p rl.2.2) (envRen_lift_list ρ rl.2.1 sh))) fun rp =>
          optB_congr ((fEvalExprDX_rename (liftRen ρ) mk rp.2.2 (.cons rl.2.1 sh)).trans
            (congrArg (fEvalExprDX mk rp.2.2) (envRen_lift_list ρ rl.2.1 sh)))
            fun _ => rfl
  | foldM _ l z f ihf =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalExprDX_rename ρ l cs0 sh) fun rl =>
          optB_congr (fEvalExprDX_rename ρ z rl.2.2 sh) fun rz =>
          optB_congr ((ihf (liftRen (liftRen ρ)) rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))).trans
            (congrArg (fEvalCompDX isRaw f rz.2.2) (envRen_lift2 ρ rl.2.1 rz.2.1 sh))) fun rf0 =>
          optB_congr ((ihf (liftRen (liftRen ρ)) rz.2.2 (.cons rl.2.1 (.cons (fBShpJoin _ rz.2.1 rf0.2.1) sh))).trans
            (congrArg (fEvalCompDX isRaw f rz.2.2) (envRen_lift2 ρ rl.2.1 (fBShpJoin _ rz.2.1 rf0.2.1) sh))) fun _ => rfl

private def fLegOpDX : (o : pqxdhOps.Op) → BShp (embedTy (pqxdhOps.dom o)) →
    Option (FuelPoly × BShp (embedTy (pqxdhOps.cod o)))
  | .inl (.lit w v), _ =>
      match Nat.ble v.length 36 with
      | false => none
      | true =>
          let s' : BLin := ⟨v.length, 0⟩
          some (fGenFuel2 (Nat.add w.val v.length) ⟨1, 0⟩ (fBaseIo s'), s')
  | .inl (.cat _ _), s =>
      let s' := fBLinAdd s.1 s.2
      some (fFuelLin (Nat.add (Nat.mul 38 s'.c) 66) (Nat.mul 38 s'.kq), s')
  | .inl (.cons _ _), s =>
      some (fFuelLin (Nat.add (Nat.mul 38 s.c) 66) (Nat.mul 38 s.kq), ⟨Nat.add s.c 1, s.kq⟩)
  | .inl (.widen _ _), s => some (fFuelConst 6, s)
  | .inl (.takeK _ k), s =>
      some (fFuelLin (Nat.add (Nat.mul 38 s.c) 66) (Nat.mul 38 s.kq), ⟨k.val, 0⟩)
  | .inl (.take w), s =>
      match s.1 with
      | none => none
      | some bn =>
          let ia1 : BLin := ⟨Nat.add (Nat.div (Nat.add bn.c 256) 256) 1, Nat.div (Nat.add bn.kq 255) 256⟩
          let ia2 := fBaseIo s.2
          some (fGenFuel2 (Nat.add w.val 1) ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.kq ia2.kq⟩ ia2, s.2)
  | .inl (.drop _), s => some (fFuelLin (Nat.add (Nat.mul 38 s.2.c) 66) (Nat.mul 38 s.2.kq), s.2)
  | .inl (.len _), s => some (fFuelConst 13, some s)
  | .inl (.eq _ _), s => some (fEqFuel (fBLinPick s.1 s.2), ())
  | .inl .varint, s =>
      match s with
      | none => none
      | some b =>
          let s' : BLin := ⟨Nat.add b.c 2, b.kq⟩
          let ia : BLin := ⟨Nat.add (Nat.div (Nat.add b.c 256) 256) 1, Nat.div (Nat.add b.kq 255) 256⟩
          some (fGenFuel2 10 ia (fBaseIo s'), s')
  | .inr (.lit _), _ => some (fGenFuel2 1 ⟨1, 0⟩ ⟨1, 0⟩, ⟨0, 0⟩)
  | .inr .ofNat, _ => some (fFuelConst 16, ⟨0, 0⟩)
  | .inr .toNat, _ => some (fGenFuel2 32 ⟨1, 0⟩ ⟨16777217, 0⟩, some ⟨4294967295, 0⟩)
  | .inr .eq, _ => some (fGenFuel2 1 ⟨3, 0⟩ ⟨1, 0⟩, ())

private def fLegEnvGet : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    EnvBShp (embedCtx Γ) → Var Γ t → BShp (embedTy t)
  | _ :: _, _, .cons s _, .zero => s
  | _ :: _, _, .cons _ sh, .succ v => fLegEnvGet sh v

private theorem fLegEnvGet_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (sh : EnvBShp (embedCtx Γ)) (v : Var Γ t) :
    fLegEnvGet sh v = sh.get (embedVar v) := by
  induction v with
  | zero => cases sh; rfl
  | succ v ih => cases sh with | cons _ sh' => exact ih sh'

private noncomputable def fEvalLegExprDX {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) :
    List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Expr.rec pqSig pqxdhOps (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun v cs sh => some (FuelPoly.zero, fLegEnvGet sh v, cs))
    (fun cs _ => some (FuelPoly.zero, (), cs))
    (fun _ cs _ => some (FuelPoly.zero, (), cs))
    (fun n cs _ => some (FuelPoly.zero, some ⟨n, 0⟩, cs))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, fNatAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, ra.2.1, rb.2.2))
    (fun k _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, fNatMulK k ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (), ra.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (), rb.2.2))
    (fun {_ t} _ _ _ fc fa fb cs sh => optB (fc cs sh) fun rc => optB (fa rc.2.2 sh) fun ra =>
      optB (fb ra.2.2 sh) fun rb =>
        some (fFuelAdd rc.1 (fFuelMax ra.1 rb.1), fBShpJoin (embedTy t) ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, (ra.2.1, rb.2.1), rb.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1.1, ra.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1.2, ra.2.2))
    (fun {_ _ u} _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (ra.2.1, BShp.bot (embedTy u)), ra.2.2))
    (fun {_ t _} _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, (BShp.bot (embedTy t), ra.2.1), ra.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, BShp.bot (embedTy t), cs))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs cs sh => optB (fe cs sh) fun re => optB (fn re.2.2 sh) fun rn =>
      optB (fs rn.2.2 (.cons re.2.1 sh)) fun rs =>
        some (fFuelAdd re.1 (fFuelMax rn.1 rs.1), fBShpJoin (embedTy u) rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr cs sh => optB (fe cs sh) fun re =>
      optB (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      optB (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
        some (fFuelAdd re.1 (fFuelMax rl.1 rr.1), fBShpJoin (embedTy v) rl.2.1 rr.2.1, rr.2.2))
    (fun _ _ fx fb cs sh => optB (fx cs sh) fun rx => optB (fb rx.2.2 (.cons rx.2.1 sh)) fun rb =>
      some (fFuelAdd rx.1 rb.1, rb.2.1, rb.2.2))
    (fun o _ fa cs sh => optB (fa cs sh) fun ra => optB (fLegOpDX o ra.2.1) fun ro =>
      some (fFuelAdd ra.1 ro.1, ro.2, ra.2.2))
    (fun {_ t} cs _ => some (FuelPoly.zero, BShp.bot (embedTy t), cs))
    (fun {_ t} _ _ fx fl cs sh => optB (fx cs sh) fun rx => optB (fl rx.2.2 sh) fun rl =>
      some (fFuelAdd rx.1 rl.1, fBShpJoin (embedTy t) rx.2.1 rl.2.1, rl.2.2))
    (fun _ fl cs sh => optB (fl cs sh) fun rl => some (rl.1, none, rl.2.2))
    (fun _ _ fn fl cs sh => optB (fn cs sh) fun rn => optB (fl rn.2.2 sh) fun rl =>
      some (fFuelAdd rn.1 rl.1, rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb cs sh => optB (fa cs sh) fun ra => optB (fb ra.2.2 sh) fun rb =>
      some (fFuelAdd ra.1 rb.1, fBShpJoin (embedTy t) ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, rl.2.1, rp.2.2))
    (fun _ _ _ fl fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, (), rp.2.2))
    (fun _ _ _ fl ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (ff rl.2.2 (.cons rl.2.1 sh)) fun rf =>
          optB (fFuelMulTag tg rf.1) fun m => some (fFuelAdd rl.1 m, rf.2.1, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fl cs0 sh) fun rl => optB (fz rl.2.2 sh) fun rz =>
          optB (ff rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let j := fBShpJoin (embedTy u) rz.2.1 rf0.2.1
          optB (ff rz.2.2 (.cons rl.2.1 (.cons j sh))) fun rf =>
          match fBShpLe (embedTy u) rf.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rf.1) fun m =>
              some (fFuelAdd (fFuelAdd rl.1 rz.1) m, j, rf.2.2))
    (fun _ fa cs sh => optB (fa cs sh) fun ra => some (ra.1, ra.2.1, ra.2.2))
    (fun _ _ fm fi cs sh => optB (fm cs sh) fun rm => optB (fi rm.2.2 sh) fun ri =>
      some (fFuelAdd rm.1 ri.1, rm.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fa cs sh => optB (fm cs sh) fun rm => optB (fi rm.2.2 sh) fun ri =>
      optB (fa ri.2.2 sh) fun ra =>
        some (fFuelAdd (fFuelAdd rm.1 ri.1) ra.1, fBShpJoin (embedTy t) rm.2.1 ra.2.1, ra.2.2))
    Γ t e

private theorem fEvalLegExprDX_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    fEvalLegExprDX e cs sh = fEvalExprDX (SignalPqxdh.AtomicLift.mapExpr e) cs sh := by
  induction e generalizing cs with
  | var v => exact congrArg (fun x => some (FuelPoly.zero, x, cs)) (fLegEnvGet_eq sh v)
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      exact optB_congr (iha cs sh) fun _ => optB_congr (ihb _ sh) fun _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih =>
      exact optB_congr (ih cs sh) fun _ => rfl
  | op o _ ih =>
      cases o with
      | inl o => cases o <;> exact optB_congr (ih cs sh) fun _ => rfl
      | inr o => cases o <;> exact optB_congr (ih cs sh) fun _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact optB_congr (ihc cs sh) fun _ => optB_congr (iha _ sh) fun _ =>
        optB_congr (ihb _ sh) fun _ => rfl
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optB_congr (ihe cs sh) fun _ => optB_congr (ihn _ sh) fun _ =>
        optB_congr (ihs _ _) fun _ => rfl
  | caseSum _ _ _ ihe ihl ihr =>
      exact optB_congr (ihe cs sh) fun _ => optB_congr (ihl _ _) fun _ =>
        optB_congr (ihr _ _) fun _ => rfl
  | letE _ _ ihx ihb =>
      exact optB_congr (ihx cs sh) fun _ => optB_congr (ihb _ _) fun _ => rfl
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases cs with
      | nil => rfl
      | cons _ cs0 => exact optB_congr (ihl cs0 sh) fun _ => optB_congr (ihp _ _) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (ihl cs0 sh) fun _ => optB_congr (ihz _ sh) fun _ =>
          optB_congr (ihf _ _) fun _ => optB_congr (ihf _ _) fun _ => rfl
  | tset _ _ _ ihm ihi iha =>
      exact optB_congr (ihm cs sh) fun _ => optB_congr (ihi _ sh) fun _ =>
        optB_congr (iha _ sh) fun _ => rfl

private def fLegSampDX : (s : _root_.SignalPqxdh.LegacyCosted.PSamp) →
    Option (FuelPoly × BShp (embedTy s.ty))
  | .bool => some (fFuelConst 6, ())
  | .index N => some (fFuelConst 6, some ⟨N, 0⟩)
  | .bytes32 => some (fFuelConst 1442, ⟨32, 0⟩)
  | .random64 => some (fFuelConst 5382, ⟨64, 0⟩)
  | .drKey96 => some (fFuelConst 4326, (⟨32, 0⟩, (⟨32, 0⟩, ⟨32, 0⟩)))
  | .msgKeys80 => some (fFuelConst 35938, (⟨32, 0⟩, (⟨32, 0⟩, ⟨16, 0⟩)))

private def fLegKeyIndQOut (isRaw : Bool) : (g : _root_.SignalPqxdh.LegacyCosted.PTag) →
    BShp (embedTy g.dom) → Option (FuelPoly × BShp (embedTy g.cod))
  | .x25519, s => (bIf isRaw fKiRawQOut fKiHonQOut) .x25519 s
  | .x25519Base, s => (bIf isRaw fKiRawQOut fKiHonQOut) .x25519Base s
  | .isCanonical, s => (bIf isRaw fKiRawQOut fKiHonQOut) .isCanonical s
  | .pow8, s => (bIf isRaw fKiRawQOut fKiHonQOut) .pow8 s
  | .sigPkGen, s => (bIf isRaw fKiRawQOut fKiHonQOut) .sigPkGen s
  | .sigSign m, s => (bIf isRaw fKiRawQOut fKiHonQOut) (.sigSign m) s
  | .sigVerify m, s => (bIf isRaw fKiRawQOut fKiHonQOut) (.sigVerify m) s
  | .kemKeyGen, s => (bIf isRaw fKiRawQOut fKiHonQOut) .kemKeyGen s
  | .kemEncaps, s => (bIf isRaw fKiRawQOut fKiHonQOut) .kemEncaps s
  | .kemDecaps, s => (bIf isRaw fKiRawQOut fKiHonQOut) .kemDecaps s
  | .hkdfDerive96 w, s => (bIf isRaw fKiRawQOut fKiHonQOut) (.hkdfDerive96 w) s
  | .rootCreateChain, _ => some (fFuelConst 93636, (⟨0, 0⟩, ⟨0, 0⟩))
  | .chainKdfSeed, _ => some (fFuelConst 46818, ⟨0, 0⟩)
  | .chainKdfNext, _ => some (fFuelConst 46818, ⟨0, 0⟩)
  | .spqrInitSend _ _, _ => some (FuelPoly.zero, (⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩)))
  | .spqrInitRecv _ _, _ => some (FuelPoly.zero, (⟨0, 0⟩, ⟨0, 0⟩))
  | .deriveMsgKeys _, _ => some (fFuelConst 118422, (⟨0, 0⟩, (⟨0, 0⟩, ⟨0, 0⟩)))
  | .aeadEnc _ _ _, _ => some (fFuelConst 46818, ⟨0, 0⟩)
  | .aeadDec _ _ _, _ => some (FuelPoly.zero, ⟨0, 0⟩)

private noncomputable def fEvalLegCompDX (isRaw : Bool) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)) :=
  @Comp.rec pqSig _ _ pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
    (fun Γ t _ => List LoopCapTag → EnvBShp (embedCtx Γ) → Option (DXRes (embedTy t)))
    (fun e cs sh => fEvalLegExprDX e cs sh)
    (fun _ _ fc fk cs sh => optB (fc cs sh) fun rc => optB (fk rc.2.2 (.cons rc.2.1 sh)) fun rk =>
      some (fFuelAdd rc.1 rk.1, rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd cs sh => optB (fEvalLegExprDX b cs sh) fun rb =>
      optB (fc rb.2.2 sh) fun rc => optB (fd rc.2.2 sh) fun rd =>
        some (fFuelAdd rb.1 (fFuelMax rc.1 rd.1), fBShpJoin (embedTy t) rc.2.1 rd.2.1, rd.2.2))
    (fun {_ _ u} e _ _ fn fs cs sh => optB (fEvalLegExprDX e cs sh) fun re =>
      optB (fn re.2.2 sh) fun rn => optB (fs rn.2.2 (.cons re.2.1 sh)) fun rs =>
        some (fFuelAdd re.1 (fFuelMax rn.1 rs.1), fBShpJoin (embedTy u) rn.2.1 rs.2.1, rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr cs sh => optB (fEvalLegExprDX e cs sh) fun re =>
      optB (fl re.2.2 (.cons re.2.1.1 sh)) fun rl =>
      optB (fr rl.2.2 (.cons re.2.1.2 sh)) fun rr =>
        some (fFuelAdd re.1 (fFuelMax rl.1 rr.1), fBShpJoin (embedTy v) rl.2.1 rr.2.1, rr.2.2))
    (fun s _ cs sh => match s with
      | .msgKeys80 => fEvalCompDX isRaw (SignalPqxdh.AtomicLift.mapSampCast tlPrimKeyInd .msgKeys80) cs sh
      | s => optB (fLegSampDX s) fun ro => some (ro.1, ro.2, cs))
    (fun g e cs sh =>
      match g, e with
      | .rootCreateChain, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery .rootCreateChain (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .chainKdfSeed, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery .chainKdfSeed (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .chainKdfNext, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery .chainKdfNext (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .spqrInitSend a b, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery (.spqrInitSend a b) (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .spqrInitRecv a b, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery (.spqrInitRecv a b) (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .deriveMsgKeys a, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery (.deriveMsgKeys a) (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .aeadEnc a b c, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery (.aeadEnc a b c) (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | .aeadDec a b c, e => fEvalCompDX isRaw (tlPrimKeyInd.mapQuery (.aeadDec a b c) (SignalPqxdh.AtomicLift.mapExpr e)) cs sh
      | g, e => optB (fEvalLegExprDX e cs sh) fun re =>
          optB (fLegKeyIndQOut isRaw g re.2.1) fun ro =>
            some (fFuelAdd re.1 ro.1, ro.2, re.2.2))
    (fun {_ t} _ e _ fbd cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX e cs0 sh) fun re =>
          optB (fbd re.2.2 (.cons re.2.1 sh)) fun rb0 =>
          let j := fBShpJoin (embedTy t) re.2.1 rb0.2.1
          optB (fbd re.2.2 (.cons j sh)) fun rb =>
          match fBShpLe (embedTy t) rb.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rb.1) fun m => some (fFuelAdd re.1 m, j, rb.2.2))
    (fun _ l _ fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, rl.2.1, rp.2.2))
    (fun _ l _ fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fFuelMulTag tg rp.1) fun m => some (fFuelAdd rl.1 m, (), rp.2.2))
    (fun _ l _ ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX l cs0 sh) fun rl =>
          optB (ff rl.2.2 (.cons rl.2.1 sh)) fun rf =>
          optB (fFuelMulTag tg rf.1) fun m => some (fFuelAdd rl.1 m, rf.2.1, rf.2.2))
    (fun {_ t} _ l _ mk fp cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX l cs0 sh) fun rl =>
          optB (fp rl.2.2 (.cons rl.2.1 sh)) fun rp =>
          optB (fEvalLegExprDX mk rp.2.2 (.cons rl.2.1 sh)) fun rm =>
          optB (fFuelMulTag tg (fFuelAdd rp.1 rm.1)) fun m =>
            some (fFuelAdd rl.1 m, ((), fBShpJoin (embedTy t) rl.2.1 rm.2.1), rm.2.2))
    (fun {_ _ u} _ l z _ ff cs sh => match cs with
      | [] => none
      | tg :: cs0 => optB (fEvalLegExprDX l cs0 sh) fun rl => optB (fEvalLegExprDX z rl.2.2 sh) fun rz =>
          optB (ff rz.2.2 (.cons rl.2.1 (.cons rz.2.1 sh))) fun rf0 =>
          let j := fBShpJoin (embedTy u) rz.2.1 rf0.2.1
          optB (ff rz.2.2 (.cons rl.2.1 (.cons j sh))) fun rf =>
          match fBShpLe (embedTy u) rf.2.1 j with
          | false => none
          | true => optB (fFuelMulTag tg rf.1) fun m =>
              some (fFuelAdd (fFuelAdd rl.1 rz.1) m, j, rf.2.2))
    Γ t c

private theorem fEvalLegCompDX_eq (isRaw : Bool) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    fEvalLegCompDX isRaw c cs sh = fEvalCompDX isRaw (mapComp tlPrimKeyInd c) cs sh := by
  induction c generalizing cs with
  | ret e => exact fEvalLegExprDX_eq e cs sh
  | bind _ _ ihc ihk =>
      exact optB_congr (ihc cs sh) fun _ => optB_congr (ihk _ _) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optB_congr (fEvalLegExprDX_eq b cs sh) fun _ => optB_congr (ihc _ sh) fun _ =>
        optB_congr (ihd _ sh) fun _ => rfl
  | caseOpt e _ _ ihn ihs =>
      exact optB_congr (fEvalLegExprDX_eq e cs sh) fun _ => optB_congr (ihn _ sh) fun _ =>
        optB_congr (ihs _ _) fun _ => rfl
  | caseSum e _ _ ihl ihr =>
      exact optB_congr (fEvalLegExprDX_eq e cs sh) fun _ => optB_congr (ihl _ _) fun _ =>
        optB_congr (ihr _ _) fun _ => rfl
  | sample s _ =>
      cases s with
      | bool | index _ | bytes32 | random64 | drKey96 => krfl
      | msgKeys80 => rfl
  | query g e =>
      cases g with
      | rootCreateChain | chainKdfSeed | chainKdfNext | spqrInitSend _ _ | spqrInitRecv _ _
      | deriveMsgKeys _ | aeadEnc _ _ _ | aeadDec _ _ _ => rfl
      | _ => exact optB_congr (fEvalLegExprDX_eq e cs sh) fun _ => rfl
  | iter _ e _ ih =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalLegExprDX_eq e cs0 sh) fun _ => optB_congr (ih _ _) fun _ =>
          optB_congr (ih _ _) fun _ => rfl
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      cases cs with
      | nil => rfl
      | cons _ cs0 => exact optB_congr (fEvalLegExprDX_eq l cs0 sh) fun _ => optB_congr (ih _ _) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalLegExprDX_eq l cs0 sh) fun _ => optB_congr (ihp _ _) fun _ =>
          optB_congr (fEvalLegExprDX_eq mk _ _) fun _ => rfl
  | foldM _ l z _ ihf =>
      cases cs with
      | nil => rfl
      | cons _ cs0 =>
        exact optB_congr (fEvalLegExprDX_eq l cs0 sh) fun _ => optB_congr (fEvalLegExprDX_eq z _ sh) fun _ =>
          optB_congr (ihf _ _) fun _ => optB_congr (ihf _ _) fun _ => rfl

private def fCertPairOK {t : CTy}
    (out1 out2 : BShp t) (fp : FuelPoly) (r1 r2 : Option (DXRes t)) : Bool :=
  match r1, r2 with
  | some (p1, s1, []), some (_, s2, []) =>
      match fPolyLe p1 fp with
      | false => false
      | true => match fBShpLe t s1 out1 with
        | false => false
        | true => fBShpLe t s2 out2
  | _, _ => false

private theorem certPairOK_of_fEval {Γ : CCtx} {t : CTy}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp Γ) (out1 out2 : BShp t) (fp : FuelPoly)
    (c : CC Γ t)
    (h : fCertPairOK out1 out2 fp (fEvalCompDX true c cs sh1) (fEvalCompDX false c cs sh2) = true) :
    certPairOK cs sh1 sh2 out1 out2 fp (canonX (pqPrimToAuthC c)) = true := by
  unfold certPairOK
  have he1 : evalCompDXG auMkOpH kiRawCH cs sh1 (canonX (pqPrimToAuthC c)) = fEvalCompDX true c cs sh1 :=
    (fEvalCompDX_eq true c cs sh1).symm
  have he2 : evalCompDXG auMkOpH kiHonestCH cs sh2 (canonX (pqPrimToAuthC c)) = fEvalCompDX false c cs sh2 :=
    (fEvalCompDX_eq false c cs sh2).symm
  rw [he1, he2]
  unfold fCertPairOK at h
  cases hr1 : fEvalCompDX true c cs sh1 with
  | none => rw [hr1] at h; cases h
  | some r1 =>
    rcases r1 with ⟨p1, s1, cs1⟩
    cases cs1 with
    | cons _ _ => rw [hr1] at h; cases h
    | nil =>
      cases hr2 : fEvalCompDX false c cs sh2 with
      | none => rw [hr1, hr2] at h; cases h
      | some r2 =>
        rcases r2 with ⟨p2, s2, cs2⟩
        cases cs2 with
        | cons _ _ => rw [hr1, hr2] at h; cases h
        | nil =>
          rw [hr1, hr2] at h
          dsimp only at h ⊢
          rw [fPolyLe_eq, fBShpLe_eq, fBShpLe_eq] at h
          cases hp : polyLe p1 fp <;> rw [hp] at h <;> try cases h
          cases hs1 : BShp.le t s1 out1 <;> rw [hs1] at h <;> try cases h
          simpa [hp, hs1] using h

private theorem certPairOK_of_fEvalLeg {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (cs : List LoopCapTag) (sh1 sh2 : EnvBShp (embedCtx Γ))
    (out1 out2 : BShp (embedTy t)) (fp : FuelPoly)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (h : fCertPairOK out1 out2 fp (fEvalLegCompDX true c cs sh1) (fEvalLegCompDX false c cs sh2) = true) :
    certPairOK cs sh1 sh2 out1 out2 fp (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd c))) = true :=
  certPairOK_of_fEval cs sh1 sh2 out1 out2 fp (mapComp tlPrimKeyInd c)
    (by rwa [← fEvalLegCompDX_eq true, ← fEvalLegCompDX_eq false])

private theorem envRen_id {Γ : CCtx} (sh : EnvBShp Γ) : envRen (fun v => v) sh = sh := by
  induction sh with
  | nil => rfl
  | cons s sh' ih => exact congrArg (EnvBShp.cons s) ((envRen_succ (fun v => v) s sh').trans ih)

private theorem optB_assoc {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ) :
    optB (optB x f) g = optB x fun a => optB (f a) g := by
  cases x <;> rfl

private theorem fEvalCompDX_ret (isRaw : Bool) {Γ : CCtx} {a : CTy}
    (e : Expr pqAtomicOps Γ a) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalCompDX isRaw (.ret e) cs sh = fEvalExprDX e cs sh := rfl

private theorem fEvalCompDX_bind (isRaw : Bool) {Γ : CCtx} {a b : CTy}
    (c : CC Γ a) (k : CC (a :: Γ) b) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalCompDX isRaw (.bind c k) cs sh =
      optB (fEvalCompDX isRaw c cs sh) fun rc =>
        optB (fEvalCompDX isRaw k rc.2.2 (.cons rc.2.1 sh)) fun rk =>
          some (fFuelAdd rc.1 rk.1, rk.2.1, rk.2.2) := rfl

private theorem fEvalCompDX_runAt3 (isRaw : Bool) {Γ : CCtx} {A B C R : CTy}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : CC [A, B, C] R) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalCompDX isRaw (runAt3 aE bE cE m) cs sh =
      optB (fEvalExprDX cE cs sh) fun rc =>
      optB (fEvalExprDX bE rc.2.2 sh) fun rb =>
      optB (fEvalExprDX aE rb.2.2 sh) fun ra =>
      optB (fEvalCompDX isRaw m ra.2.2 (.cons ra.2.1 (.cons rb.2.1 (.cons rc.2.1 .nil)))) fun rm =>
        some (fFuelAdd rc.1 (fFuelAdd rb.1 (fFuelAdd ra.1 rm.1)), rm.2.1, rm.2.2) := by
  unfold runAt3
  simp only [fEvalCompDX_bind, fEvalCompDX_ret, fEvalExprDX_rename, envRen_succ, envRen_id,
    fEvalCompDX_rename, optB_assoc]
  rfl

private theorem fEvalCompDX_runAt6 (isRaw : Bool) {Γ : CCtx} {A B C D E F R : CTy}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : CC [A, B, C, D, E, F] R) (cs : List LoopCapTag) (sh : EnvBShp Γ) :
    fEvalCompDX isRaw (runAt6 aE bE cE dE eE fE m) cs sh =
      optB (fEvalExprDX fE cs sh) fun rf =>
      optB (fEvalExprDX eE rf.2.2 sh) fun re =>
      optB (fEvalExprDX dE re.2.2 sh) fun rd =>
      optB (fEvalExprDX cE rd.2.2 sh) fun rc =>
      optB (fEvalExprDX bE rc.2.2 sh) fun rb =>
      optB (fEvalExprDX aE rb.2.2 sh) fun ra =>
      optB (fEvalCompDX isRaw m ra.2.2
        (.cons ra.2.1 (.cons rb.2.1 (.cons rc.2.1 (.cons rd.2.1 (.cons re.2.1 (.cons rf.2.1 .nil))))))) fun rm =>
        some (fFuelAdd rf.1 (fFuelAdd re.1 (fFuelAdd rd.1 (fFuelAdd rc.1 (fFuelAdd rb.1 (fFuelAdd ra.1 rm.1))))),
          rm.2.1, rm.2.2) := by
  unfold runAt6
  simp only [fEvalCompDX_bind, fEvalCompDX_ret, fEvalExprDX_rename, envRen_succ, envRen_id,
    fEvalCompDX_rename, optB_assoc]
  rfl

private theorem fEvalCompDX_mapComp (isRaw : Bool) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (cs : List LoopCapTag) (sh : EnvBShp (embedCtx Γ)) :
    fEvalCompDX isRaw (mapComp tlPrimKeyInd c) cs sh = fEvalLegCompDX isRaw c cs sh :=
  (fEvalLegCompDX_eq isRaw c cs sh).symm

end FastDXEval

theorem cert_genSpk (S : Setup) (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrActiveGenSpkLeg S M) = true := by
  rw [legCertOK_congr _ (shcrActiveGenSpkLeg S M) (shcrActiveGenSpkLeg kiS0 0) rfl]
  exact certPairOK_of_fEvalLeg _ _ _ _ _ _ (shcrActiveGenSpkLeg kiS0 0) (by krfl)

theorem cert_test (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrTestLeg M) = true := by
  rw [legCertOK_congr _ (shcrTestLeg M) (shcrTestLeg 0) rfl]
  exact certPairOK_of_fEvalLeg _ _ _ _ _ _ (shcrTestLeg 0) (by krfl)

theorem cert_revSess (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn] (shcrRevSessLeg M) = true := by
  rw [legCertOK_congr _ (shcrRevSessLeg M) (shcrRevSessLeg 0) rfl]
  exact certPairOK_of_fEvalLeg _ _ _ _ _ _ (shcrRevSessLeg 0) (by krfl)

theorem cert_roArm2 (K : ℕ) :
    certPairOK [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpRaw .nil))
      (.cons (⟨0, 1⟩ : BLin) (.cons stShpHon .nil)) (rShpRaw _, stShpRaw) (rShpHon _, stShpHon)
      polyRo (canonX (pqPrimToAuthC (roArm2G K))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_roArm2G K)]
  refine certPairOK_of_fEval _ _ _ _ _ _ (roArm2G 0) ?_
  unfold roArm2G
  simp only [fEvalCompDX_bind, fEvalCompDX_runAt3, fEvalCompDX_mapComp]
  krfl

theorem cert_tryPause (S : Setup) (M : ℕ) (opk : Bool) :
    certPairOK (t := .opt (embedTy pauseTy)) csTryPause
      (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (.cons stShpHon.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (kiPauseShp 14563) (kiPauseShp 64) polyTryPause
      (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd (tryPauseBody S M opk)))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ (mapComp tlPrimKeyInd (tryPauseBody S M opk))
    (mapComp tlPrimKeyInd (tryPauseBody kiS0 0 opk)) (by cases opk <;> rfl)]
  refine certPairOK_of_fEvalLeg _ _ _ _ _ _ (tryPauseBody kiS0 0 opk) ?_
  cases opk <;> krfl

theorem cert_resume (S : Setup) (M K : ℕ) :
    certPairOK csResume
      (.cons stShpRaw (.cons (kiPauseShp 14563) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (.cons stShpHon (.cons (kiPauseShp 64) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyResume
      (canonX (pqPrimToAuthC (resume2G S M K))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_resume2G S M K)]
  refine certPairOK_of_fEval _ _ _ _ _ _ (resume2G kiS0 0 0) ?_
  unfold resume2G shcrKindResumeCH
  simp only [fEvalCompDX_bind, fEvalCompDX_runAt3, fEvalCompDX_runAt6, fEvalCompDX_mapComp]
  krfl

theorem cert_finish (M : ℕ) :
    certPairOK [.kOn]
      (.cons stShpRaw (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (.cons stShpHon (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (⟨1568, 1⟩ : BLin) (⟨1568, 1⟩ : BLin) polyFin
      (canonX (pqPrimToAuthC (shcrKindFinishC M))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ (shcrKindFinishC M) (shcrKindFinishC 0) rfl]
  exact certPairOK_of_fEval _ _ _ _ _ _ (shcrKindFinishC 0) (by krfl)

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3
